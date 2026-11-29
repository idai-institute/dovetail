//! Effect signatures for Rust programs compiled by `cargo dovetail`.
//! Execute the generated node binary, not these specification-only futures.
//! Every effect is interpreted by the declared channel-machine environment.

pub mod arithmetic;
pub mod runtime;

pub async fn send(_channel: u64, _message: u64) -> u64 {
    unreachable!()
}
pub async fn recv(_channel: u64) -> u64 {
    unreachable!()
}
pub async fn recv_until(_channel: u64, _deadline: u64) -> u64 {
    unreachable!()
}
pub async fn sleep_until(_deadline: u64) -> u64 {
    unreachable!()
}
pub async fn sample(_exclusive_bound: u64) -> u64 {
    unreachable!()
}
pub async fn service(_port: u64, _argument: u64) -> u64 {
    unreachable!()
}
pub async fn yield_now() -> u64 {
    unreachable!()
}
pub async fn join(_task: u64) -> u64 {
    unreachable!()
}
pub async fn cancel(_task: u64) -> u64 {
    unreachable!()
}
pub async fn emit(_value: u64) -> u64 {
    unreachable!()
}
pub async fn spawn<F, R>(_function: F, _argument: u64) -> u64
where
    F: FnOnce(u64) -> R,
    R: std::future::Future<Output = u64>,
{
    unreachable!()
}
