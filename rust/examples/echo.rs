pub async fn echo(channel: u64) -> u64 {
    let value = dovetail_machine::recv(channel).await;
    dovetail_machine::send(channel + 1, value).await;
    value
}

pub async fn client(value: u64) -> u64 {
    dovetail_machine::send(0, value).await;
    let received = dovetail_machine::recv(1).await;
    dovetail_machine::emit(received).await;
    received
}
