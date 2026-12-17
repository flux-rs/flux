//@run-rustfix
//@normalize-stderr-test: "(?s).*" -> ""
//@rustfix-only-machine-applicable
//@compile-flags: -Fsuggestions=true -Ffix-suggestions

#[flux::no_suggestions]
#[path = "../../../lib/rvec.rs"]
mod rvec;

use rvec::RVec;

#[flux::trusted]
#[flux::sig(fn(n: usize, F) -> f64 where F: Fn(usize{v: v < n}) -> f64)]
fn sum<F: Fn(usize) -> f64>(n: usize, f: F) -> f64 {
    (0..n).map(f).sum()
}

fn mean_squared_error(predicted: &RVec<f64>, actual: &RVec<f64>) -> f64 {
    let n = predicted.len();
    sum(n, |i| (predicted[i] - actual[i]).powi(2)) / n as f64
}
