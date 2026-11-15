pub struct Vote {
    ballot: u64,
    value: u64,
}

pub async fn records(value: u64) -> u64 {
    let mut vote = Vote { ballot: 1, value };
    let mut pair = (vote.ballot, vote.value);
    pair = (pair.1, pair.0);
    let mut votes = [pair.0, pair.1, 0];
    {
        let ballot = &mut vote.ballot;
        *ballot = *ballot + 1;
        let cell = &mut votes[2];
        *cell = vote.ballot;
    }
    dovetail_machine::yield_now().await;
    let copy = votes;
    copy[0] + copy[1] + copy[2]
}
