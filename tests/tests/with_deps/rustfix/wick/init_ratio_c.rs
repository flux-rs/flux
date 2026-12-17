#[flux::no_suggestions]
#[path = "../../../lib/rmat.rs"]
mod rmat;

use rmat::RMat;

fn init_ratio_c(n: usize, a: &RMat<f32>, j: usize, i: usize) -> f32 {
    *a.get(i, j) / *a.get(i, n - 1)
}
