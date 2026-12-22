// The same lifetime parameter is matched against an erased region and `'static`

pub trait W {}

pub trait Q {
    type Assoc;
    fn f(&self) -> Self::Assoc;
}

pub struct S<'a, T: ?Sized>(&'a u32, Box<T>);

impl<'a> Q for S<'a, dyn W + 'a> {
    type Assoc = u32;
    fn f(&self) -> u32 {
        0
    }
}

impl<'a> Q for &'a u32
where
    'a: 'static,
{
    type Assoc = <S<'a, dyn W + 'static> as Q>::Assoc;
    fn f(&self) -> u32 {
        0
    }
}

pub fn test(x: &'static u32) -> u32 {
    x.f()
}
