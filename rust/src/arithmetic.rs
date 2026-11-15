//! Pure arithmetic kernel shared by the native interpreter and extraction proof.
pub fn binary(op: u8, a: u64, b: u64) -> Option<u64> {
    match op {
        0 => a.checked_add(b),
        1 => a.checked_sub(b),
        2 => a.checked_mul(b),
        3 => a.checked_div(b),
        4 => a.checked_rem(b),
        5 => Some((a == b) as u64),
        6 => Some((a != b) as u64),
        7 => Some((a < b) as u64),
        8 => Some((a <= b) as u64),
        9 => Some((a > b) as u64),
        10 => Some((a >= b) as u64),
        11 => Some((a != 0 && b != 0) as u64),
        12 => Some((a != 0 || b != 0) as u64),
        _ => None,
    }
}
