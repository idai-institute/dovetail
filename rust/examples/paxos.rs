// keep: Single-decree demonstration, one proposer, three non-Byzantine acceptors.
// Each inbound FIFO has one writer. The test driver has no crash recovery.
pub async fn acceptor(id: u64) -> u64 {
    let mut promised = 0;
    let mut accepted_ballot = 0;
    let mut accepted_value = 0;
    loop {
        let kind = dovetail_machine::recv(id).await;
        if kind == 0 { return accepted_value; }
        let ballot = dovetail_machine::recv(id).await;
        let value = dovetail_machine::recv(id).await;
        let mut ok = 0;
        if kind == 1 && ballot > promised {
            promised = ballot;
            ok = 1;
        }
        if kind == 2 && ballot >= promised {
            promised = ballot;
            accepted_ballot = ballot;
            accepted_value = value;
            ok = 1;
        }
        dovetail_machine::send(id + 10, ok).await;
        dovetail_machine::send(id + 10, accepted_ballot).await;
        dovetail_machine::send(id + 10, accepted_value).await;
    }
}

pub async fn proposer(offered: u64) -> u64 {
    let mut id = 1;
    while id <= 3 {
        dovetail_machine::send(id, 1).await;
        dovetail_machine::send(id, 1).await;
        dovetail_machine::send(id, 0).await;
        id = id + 1;
    }
    let mut highest = 0;
    let mut selected = offered;
    id = 1;
    while id <= 3 {
        let ok = dovetail_machine::recv(id + 10).await;
        let ballot = dovetail_machine::recv(id + 10).await;
        let value = dovetail_machine::recv(id + 10).await;
        if ok == 0 { return 0; }
        if ballot > highest { highest = ballot; selected = value; }
        id = id + 1;
    }
    id = 1;
    while id <= 3 {
        dovetail_machine::send(id, 2).await;
        dovetail_machine::send(id, 1).await;
        dovetail_machine::send(id, selected).await;
        id = id + 1;
    }
    let mut votes: u64 = 0;
    id = 1;
    while id <= 3 {
        let ok = dovetail_machine::recv(id + 10).await;
        let ballot = dovetail_machine::recv(id + 10).await;
        let value = dovetail_machine::recv(id + 10).await;
        if ok == 1 && ballot == 1 && value == selected { votes = votes + 1; }
        id = id + 1;
    }
    if votes >= 2 { dovetail_machine::emit(selected).await; }
    id = 1;
    while id <= 3 { dovetail_machine::send(id, 0).await; id = id + 1; }
    selected
}
