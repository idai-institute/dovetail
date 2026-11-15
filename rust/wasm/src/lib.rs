//! Browser adapter for the existing Rust instruction interpreter.
//! Five machine states and bounded FIFO channels; no threads or OS networking.
//! This scheduler/transport adapter is tested, not covered by the native proof.
use dovetail_machine::runtime::{step, Input, Program, Status};
use serde_json::{json, Value};
use std::{cell::RefCell, collections::VecDeque};

thread_local! { static RESULT: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) }; }

fn execute(bids: [u32; 4], values: [u32; 4]) -> Result<Value, String> {
    if bids.iter().any(|b| *b > 4) || values.iter().any(|v| *v > 3) {
        return Err("Bids must be 0..4 and private values 0..3.".into());
    }
    let program: Program = serde_json::from_str(include_str!(env!("DOVETAIL_AUCTION_OBJECT")))
        .map_err(|e| e.to_string())?;
    let auction = program.functions.iter().position(|f| f.name == "auction").ok_or("Missing auction")?;
    let bidder = program.functions.iter().position(|f| f.name == "bidder").ok_or("Missing bidder")?;
    let functions = [auction, bidder, bidder, bidder, bidder];
    let mut states = Vec::new();
    for (node, function) in functions.iter().enumerate() {
        let args = if node == 0 { vec![0] } else { vec![(node - 1) as u64, bids[node - 1] as u64] };
        states.push(program.functions[*function].initial(&args).map_err(|e| e.to_string())?);
    }
    let mut queues: Vec<VecDeque<u64>> = (0..8).map(|_| VecDeque::new()).collect();
    let mut announced = [false; 5];
    let mut events: Vec<Value> = (0..5).map(|node| json!({"kind":"hello","node":node})).collect();
    let mut fuel = 10000;
    while !announced.iter().all(|done| *done) {
        let mut progressed = false;
        for node in 0..5 {
            let state = &mut states[node];
            while state.status == Status::Running {
                if fuel == 0 { return Err("Browser execution step limit reached.".into()); }
                fuel -= 1;
                step(&program.functions[functions[node]].code, state, Input::Tick);
                progressed = true;
            }
            if let Status::Waiting { request, .. } = state.status.clone() {
                let input = match (request.effect, request.arguments.as_slice()) {
                    (op @ (4 | 5), [channel, rest @ ..]) => {
                        let route = match *channel {
                            0..=3 => Some((*channel as usize, *channel as usize + 1, 0)),
                            10..=13 => Some((*channel as usize - 6, 0, *channel as usize - 9)),
                            _ => None,
                        };
                        match route {
                            Some((queue, sender, _receiver)) if op == 4 && sender == node && rest.len() == 1 => {
                                if queues[queue].is_empty() {
                                    queues[queue].push_back(rest[0]);
                                    events.push(json!({"kind":"sent","node":node,"channel":channel,"value":rest[0]}));
                                    Some(Input::Reply { value: 0 })
                                } else { None }
                            }
                            Some((queue, sender, receiver)) if op == 5 && receiver == node && rest.is_empty() => {
                                queues[queue].pop_front().map(|value| {
                                    events.push(json!({"kind":"delivered","node":node,"sender":sender,"channel":channel,"value":value}));
                                    Input::Reply { value }
                                })
                            }
                            _ => Some(Input::Failure { code: 6 }),
                        }
                    }
                    (14, [value]) => {
                        events.push(json!({"kind":"emitted","node":node,"value":value}));
                        Some(Input::Reply { value: 0 })
                    }
                    _ => Some(Input::Failure { code: 8 }),
                };
                if let Some(input) = input {
                    step(&[], state, input);
                    progressed = true;
                }
            }
            match &state.status {
                Status::Returned { .. } if !announced[node] => {
                    events.push(json!({"kind":"complete","node":node,"task":0,"status":state.status}));
                    announced[node] = true;
                    progressed = true;
                }
                Status::Fault { code } => return Err(format!("Node {node} faulted with code {code}")),
                Status::Cancelled => return Err(format!("Node {node} was cancelled")),
                _ => (),
            }
        }
        if !progressed { return Err("No node can make progress.".into()); }
    }
    let Status::Returned { value: encoded } = states[0].status else { return Err("No outcome".into()); };
    if states.iter().any(|s| s.status != (Status::Returned { value: encoded })) {
        return Err("Nodes disagree on settlement.".into());
    }
    let settlement = if encoded == 16 {
        json!({"status":"aborted","winner":null,"price":null,"utilities":[0,0,0,0]})
    } else if encoded < 16 {
        let (winner, price) = (encoded as usize / 4, encoded % 4);
        let utilities: Vec<i64> = values.iter().enumerate().map(|(i, value)|
            if i == winner { *value as i64 - price as i64 } else { 0 }).collect();
        json!({"status":"settled","winner":winner,"price":price,"utilities":utilities})
    } else { return Err("Invalid settlement encoding.".into()); };
    Ok(json!({"bids":bids,"values":values,"settlement":settlement,"trace":{
        "status":"completed","transport":"wasm-fifo","events":events,"faults":[],
        "scope":"Concrete WebAssembly execution with simulated FIFO channels; not a network or Wasm correctness proof."
    }}))
}

/// The returned buffer remains valid until the next call. JavaScript must copy
/// or decode it immediately; this module has no imported callbacks or threads.
#[no_mangle]
pub extern "C" fn run_auction(a: u32, b: u32, c: u32, d: u32, v0: u32, v1: u32, v2: u32, v3: u32) -> *const u8 {
    let result = execute([a, b, c, d], [v0, v1, v2, v3]).unwrap_or_else(|error| json!({"error":error}));
    RESULT.with(|buffer| {
        let mut buffer = buffer.borrow_mut();
        *buffer = serde_json::to_vec(&result).expect("JSON result contains only serializable values");
        buffer.as_ptr()
    })
}

#[no_mangle]
pub extern "C" fn result_len() -> usize { RESULT.with(|buffer| buffer.borrow().len()) }
