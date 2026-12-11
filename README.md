# Choice Trees in Lean 4

Choice trees are a cousin of interaction trees with built-in nondeterministic choice.
This is a Lean 4 port of the [Rocq library](https://github.com/vellvm/ctrees).
A `CTree E B X` can perform events from `E`, branch on choices from `B`, and return a value of type `X`.

## Meta

- Author(s):
  - Nicolas Chappe
  - Paul He
  - Ludovic Henrio
  - Eleftherios Ioannidis
  - Roger Burtonpatel
  - Yannick Zakowski
  - Steve Zdancewic
- Indexed effects and coeffects: [DeepSpec/InteractionTrees](https://github.com/DeepSpec/InteractionTrees).
- Coinduction by tower induction: Damien Pous's Rocq library [coinduction](https://github.com/damien-pous/coinduction).
- Coinductive types: [QPFTypes](https://github.com/alexkeizer/QPFTypes), vendored and extended.
- License: [MIT](LICENSE).
- Lean and Mathlib version: `v4.36.0`.
- Imports: `import CTree` for choice trees; `import Event` for indexed effects, subeffects, and event handlers alone; `import Coinduction` for tower induction and its tactics alone.

## Related papers

- [HAL preprint](https://hal.science/hal-05154458)
- [Earlier paper (ACM)](https://dl.acm.org/doi/10.1145/3571254)

## Building instructions

### Obtaining the project

```sh
git clone https://github.com/vellvm/lean-ctrees
cd lean-ctrees
```

### Installing dependencies and building

```sh
lake exe cache get
lake build
```

The default build checks `Coinduction`, `Event`, `CTree`, `Tests`, and all six
[ported examples](Examples/), including the coffee machines, CCS, and the cooperative scheduler.

## Design

`CTree E B X` is a coinductive type declared with the `codata` command of QPFTypes, as in Rocq.
`observe` exposes the outermost layer of a tree, `corec` builds a tree from a state machine, and
two trees related by a bisimulation are equal (`bisim`): Lean's `=` is Rocq's `equ`. For example,
`spin = .guard spin` (`unfold_spin`).

`iter` is a combinator: `iter body i = body i >>= iterK body` (`unfold_iter`), where `iterK`
guards the back edge. A tree can serve as the state of a loop in its own universe, so `interp`,
`Misc/Head`, and the CCS parallel composition are loops on trees, as in Rocq.

Strong bisimulation (`~`) compares labelled transitions. It is defined with Mathlib's greatest
fixpoint `OrderHom.gfp (sb Eq)`, and proofs use tower induction: `Coinduction/` provides the final
chain, `tower`, up-to principles on chain elements, and the tactics `coinduction`, `accumulate`,
`symmetric`, and `step` from the Rocq coinduction library. For example, a hidden choice between two
copies of `t` satisfies `br2 t t ~ t`, while a visible choice retains a step: `brS2 t t ~ step t`.

### QPFTypes

This repository vendors an updated version of [QPFTypes](https://github.com/alexkeizer/QPFTypes),
ported to Lean and Mathlib `v4.36.0` and extended with support for dependent constructor binders.
That extension lets `codata` accept constructors whose continuation domain depends on an earlier
argument, as in `vis (e : E.I) (k : E.O e → CTree E B ρ)` and
`br (c : B.I) (k : B.O c → CTree E B ρ)`.

For a thorough discussion about the foundations and implementation of this library, see the
accompanying MSc. Thesis by Alex C. Keizer: [Implementing a definitional (co)datatype package in
Lean 4, based on quotients of polynomial functors](https://eprints.illc.uva.nl/id/eprint/2239/1/MoL-2023-03.text.pdf).

The foundations of this library come from [avigad/qpf](https://github.com/avigad/qpf). There it was
described as

> This repository contains a formalization of data type constructions in Lean, by Jeremy Avigad, Mario Carneiro, and Simon Hudon. A preliminary version of the work is described in this talk: [http://www.andrew.cmu.edu/user/avigad/Talks/qpf.pdf](http://www.andrew.cmu.edu/user/avigad/Talks/qpf.pdf)

See the [porting notes](PORTING.md) for the correspondence between Rocq and Lean files.
