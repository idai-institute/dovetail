pub async fn buffer(value: u64) -> u64 {
    let mut cells = [0u64; 4];
    let mut index = 0usize;
    while index < 4 {
        cells[index] = value;
        index = index + 1;
    }
    let mut total = 0;
    index = 0;
    while index < 4 {
        let cell = cells[index];
        total = total + cell;
        index = index + 1;
    }
    total
}

pub async fn bounds(index: u64) -> u64 {
    let cells = [10u64, 20, 30];
    cells[index as usize]
}

pub async fn assignment_order(index: u64) -> u64 {
    let mut cells = [0u64; 1];
    cells[index as usize] = dovetail_machine::emit(9).await;
    cells[0]
}
