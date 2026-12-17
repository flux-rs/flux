//@run-rustfix
//@normalize-stderr-test: "(?s).*" -> ""
//@rustfix-only-machine-applicable
//@compile-flags: -Fsuggestions=true -Ffix-suggestions

#[flux::refined_by(i: int, o: int)]
struct Layer {
    #[flux::field(usize[i])]
    inputs: usize,
    #[flux::field(usize[o])]
    outputs: usize,
}

impl Layer {
    fn new(inputs: usize, outputs: usize) -> Self {
        Self { inputs, outputs }
    }
}

#[flux::no_suggestions]
#[flux::sig(fn(i: usize, o: usize) -> Layer[i, o])]
fn layer(i: usize, o: usize) -> Layer {
    Layer::new(i, o)
}
