pub enum Message {
    Empty,
    Vote { ballot: u64, value: u64 },
    Pair(u64, u64),
}

fn combine(accepted: u64, previous: u64) -> u64 {
    accepted + previous
}

pub async fn messages(value: u64) -> u64 {
    let message = Message::Vote { ballot: 2, value };
    let saved = Some(value);
    dovetail_machine::yield_now().await;
    let accepted = match message {
        Message::Empty => 0,
        Message::Vote { ballot, value: offered } => ballot + offered,
        Message::Pair(left, right) => left + right,
    };
    let result: Result<u64, u64> = Ok(accepted);
    let selected = match result { Ok(ok) => ok, Err(code) => code };
    let previous = match saved { Some(old) if old > 0 => old, None => 0, _ => 0 };
    combine(selected, previous)
}

pub async fn rejection(code: u64) -> u64 {
    let result: Result<u64, u64> = Err(code);
    match result { Ok(value) => value, Err(error) => error + 1 }
}

pub async fn nullary(value: u64) -> u64 {
    let saved = Some(value);
    match saved { None => 0, Some(present) => present }
}

fn revise(message: Message) -> Message {
    match message {
        Message::Empty => Message::Pair(0, 0),
        Message::Vote { ballot, value } => Message::Vote { ballot: ballot + 1, value },
        Message::Pair(first, second) => Message::Pair(second, first),
    }
}
fn choose_message(value: u64) -> Message {
    if value > 0 { revise(Message::Vote { ballot: 1, value }) }
    else { revise(Message::Empty) }
}
pub async fn helper_records(value: u64) -> u64 {
    let message = choose_message(value);
    dovetail_machine::yield_now().await;
    match message {
        Message::Empty => 0,
        Message::Vote { ballot, value: accepted } => ballot + accepted,
        Message::Pair(first, second) => first + second,
    }
}
pub async fn aggregate_buffer(index: u64) -> u64 {
    let mut messages = [(10u64, 20u64), (30u64, 40u64)];
    let old = messages[index as usize];
    messages[index as usize] = (old.1, old.0);
    let updated = messages[index as usize];
    updated.0
}
