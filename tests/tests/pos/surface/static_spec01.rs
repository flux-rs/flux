// Arithmetic in the initializer of a static uses overflow-checked operations in MIR

pub static NO_SPEC: usize = 64 * 1024;

#[flux::spec(usize[65536])]
static MUL: usize = 64 * 1024;

#[flux::spec(u32[67])]
static ADD: u32 = 60 + 7;

#[flux::spec(i32[-7])]
static SUB: i32 = 60 - 67;

#[flux::spec(usize[131071])]
static NESTED: usize = 2 * (64 * 1024) - 1;

#[flux::sig(fn () -> usize[65536])]
pub fn test_mul() -> usize {
    MUL
}

const fn any() -> u8 {
    7
}

#[flux::opts(check_overflow = "strict")]
#[flux::spec(u8[255])]
static STRICT: u8 = 15 * 16 + 15;

// The result is exact because the operation is followed by an assert that it didn't overflow
#[flux::opts(check_overflow = "lazy")]
#[flux::spec(u8{v: v > 0})]
static LAZY: u8 = any() + 1;
