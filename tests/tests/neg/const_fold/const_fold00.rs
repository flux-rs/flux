#[flux::spec(fn() -> i32[-7 / 2])]
pub fn div_truncated() -> i32 {
    -3 //~ ERROR refinement type error
}

#[flux::spec(fn() -> i32[-7 / -2])]
pub fn div_neg_both_truncated() -> i32 {
    3 //~ ERROR refinement type error
}

#[flux::spec(fn() -> i32[-7 % 2])]
pub fn mod_truncated() -> i32 {
    -1 //~ ERROR refinement type error
}

#[flux::spec(fn() -> i32[-7 % -2])]
pub fn mod_neg_both_truncated() -> i32 {
    -1 //~ ERROR refinement type error
}

#[flux::spec(fn() -> i32[-7 * 3])]
pub fn mul_wrong() -> i32 {
    21 //~ ERROR refinement type error
}
