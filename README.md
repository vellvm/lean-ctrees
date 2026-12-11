# Choice Trees in Lean 4

Choice trees are a cousin of interaction trees with built-in nondeterministic choice.
This is a Lean 4 port of the [Rocq library](https://github.com/vellvm/ctrees).
A `CTree E B X` can perform events from `E`, branch on choices from `B`, and return a value of type `X`.

## Meta

- Rocq library authors: Nicolas Chappe, Paul He, Ludovic Henrio, Eleftherios Ioannidis, Yannick Zakowski, and Steve Zdancewic.
- Indexed effects and coeffects: [DeepSpec/InteractionTrees](https://github.com/DeepSpec/InteractionTrees).
- Coinduction by tower induction: Damien Pous's Rocq library [coinduction](https://github.com/damien-pous/coinduction).
- License: [MIT](LICENSE).
- Lean and Mathlib version: `v4.36.0`.
- Coinductive types: [QPFTypes](https://github.com/alexkeizer/QPFTypes), vendored in `plugins/qpftypes`
  (branch `dependent-binders`, commit `1ac6dd7`).
- Imports: `import CTree` for choice trees; `import Event` for indexed effects, subeffects, and event
  handlers alone; `import Coinduction` for tower induction and its tactics alone.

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

`CTree E B X` is a coinductive type, declared with the `codata` command of QPFTypes, as in Rocq.
`observe` exposes the outermost layer of a tree, `corec` builds a tree from a state machine, and
two trees related by a bisimulation are equal (`bisim`): Lean's `=` is Rocq's `equ`. For example
`spin = .guard spin` (`unfold_spin`).

`iter` is a combinator, not a constructor: `iter body i = body i >>= iterK body` (`unfold_iter`),
where `iterK` guards the back edge. A tree can be the loop state of a loop in its own universe, so
`interp`, `Misc/Head` and the CCS parallel composition are loops on trees, as in Rocq.

Strong bisimulation (`~`) compares labelled transitions. It is Mathlib's greatest fixpoint
`OrderHom.gfp (sb Eq)`, and proofs about it use tower induction: `Coinduction/` restates the final
chain, `tower`, the up-to principles on chain elements, and the tactics `coinduction`,
`accumulate`, `symmetric` and `step` of the Rocq coinduction library. For example, a hidden choice
between two copies of `t` satisfies `br2 t t ~ t`, while a visible choice retains a step:
`brS2 t t ~ step t`.

See the [porting notes](PORTING.md) for the correspondence between Rocq and Lean files.
