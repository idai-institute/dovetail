// keep: Worked source → native nodes → Lean example: docs/RUST_CHANNEL_MACHINE.md.
pub async fn increment() -> u64 {
    let value = dovetail_machine::recv(0).await;
    value + 1
}

pub async fn sender(value: u64) -> u64 {
    dovetail_machine::send(0, value).await;
    0
}
