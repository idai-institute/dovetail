// keep: Four one-shot bidders, values and bids 0..3, fixed lower-index tie breaking.
// Settlement here is an in-memory calculation, not a payment adapter.
pub async fn bidder(id: u64, value: u64) -> u64 {
    dovetail_machine::send(id, value).await;
    let outcome = dovetail_machine::recv(id + 10).await;
    outcome
}

pub async fn auction(_unused: u64) -> u64 {
    let a = dovetail_machine::recv(0).await;
    let b = dovetail_machine::recv(1).await;
    let c = dovetail_machine::recv(2).await;
    let d = dovetail_machine::recv(3).await;
    if a > 3 || b > 3 || c > 3 || d > 3 {
        let mut rejected = 0;
        while rejected < 4 {
            dovetail_machine::send(rejected + 10, 16).await;
            rejected = rejected + 1;
        }
        return 16;
    }
    let mut winner = 0;
    let mut highest = a;
    let mut price = 0;
    if b > highest { price = highest; highest = b; winner = 1; }
    else { price = b; }
    if c > highest { price = highest; highest = c; winner = 2; }
    else { if c > price { price = c; } }
    if d > highest { price = highest; winner = 3; }
    else { if d > price { price = d; } }
    let outcome = winner * 4 + price;
    let mut id = 0;
    while id < 4 { dovetail_machine::send(id + 10, outcome).await; id = id + 1; }
    dovetail_machine::emit(outcome).await;
    outcome
}
