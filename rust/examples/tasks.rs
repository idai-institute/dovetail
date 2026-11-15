pub async fn worker(value: u64) -> u64 {
    dovetail_machine::yield_now().await;
    value + 1
}

pub async fn parent(value: u64) -> u64 {
    let child = dovetail_machine::spawn(worker, value).await;
    let result = dovetail_machine::join(child).await;
    dovetail_machine::emit(result).await;
    result
}

pub async fn cancelled(value: u64) -> u64 {
    let child = dovetail_machine::spawn(waiting, value).await;
    dovetail_machine::yield_now().await;
    dovetail_machine::cancel(child).await;
    0
}

pub async fn waiting(channel: u64) -> u64 {
    dovetail_machine::recv(channel).await
}

pub async fn awaited_helper(value: u64) -> u64 {
    dovetail_machine::yield_now().await;
    value + 1
}
pub async fn awaits(value: u64) -> u64 {
    let first = awaited_helper(value).await;
    awaited_helper(first).await
}
