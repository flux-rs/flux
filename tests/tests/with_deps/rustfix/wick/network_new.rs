//@run-rustfix
//@normalize-stderr-test: "(?s).*" -> ""
//@rustfix-only-machine-applicable
//@compile-flags: -Fsuggestions=true -Ffix-suggestions

#[flux::refined_by(i: int, o: int)]
enum NeuralNetwork {
    #[flux::variant((usize[@i], usize[@o]) -> NeuralNetwork[i, o])]
    Single(usize, usize),
}

impl NeuralNetwork {
    fn new(inputs: usize, outputs: usize) -> Self {
        Self::Single(inputs, outputs)
    }
}

#[flux::no_suggestions]
#[flux::sig(fn(i: usize, usize) -> NeuralNetwork[i, #o])]
fn network(i: usize, o: usize) -> NeuralNetwork {
    NeuralNetwork::new(i, o)
}
