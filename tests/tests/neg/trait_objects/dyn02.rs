trait Shape {
    #[flux::sig(fn(self: _) -> i32{v: 0 <= v})]
    fn vertices(&self) -> i32;
}

struct Circle;

impl Shape for Circle {
    #[flux::sig(fn(self: _) -> i32{v: 0 <= v})]
    fn vertices(&self) -> i32 {
        0
    }
}

#[flux::sig(fn() -> i32{v: 0 <= v})]
pub fn count() -> i32 {
    let shape: Box<dyn Shape> = Box::new(Circle);
    shape.vertices()
}

#[flux::sig(fn() -> i32{v: 10 <= v})]
pub fn count_bad() -> i32 {
    let shape: Box<dyn Shape> = Box::new(Circle);
    shape.vertices()
} //~ ERROR refinement type
