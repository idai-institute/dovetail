pub async fn counter(value: u64) -> u64 {
    let mut n = value;
    while n < 10 {
        n = n + 1;
    }
    n
}

pub async fn choose(value: u64) -> u64 {
    if value > 3 { 1 } else { 0 }
}

pub async fn overflow(value: u64) -> u64 {
    value + 1
}

pub async fn short_circuit(value: u64) -> u64 {
    if value == 0 || 10 / value > 1 { 1 } else { 0 }
}
