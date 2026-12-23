#[flux::spec(usize[65535])]
static MUL: usize = 64 * 1024; //~ ERROR refinement type

#[flux::spec(u32[66])]
static ADD: u32 = 60 + 7; //~ ERROR refinement type

#[flux::spec(i32{v: v > 0})]
static SUB: i32 = 60 - 67; //~ ERROR refinement type

const fn any() -> u8 {
    7
}

static UNDERFLOW: u8 = any() - 1; //~ ERROR arithmetic operation may underflow

#[flux::opts(check_overflow = "strict")]
#[flux::spec(u8)]
static STRICT: u8 = any() + 1; //~ ERROR arithmetic operation may overflow
