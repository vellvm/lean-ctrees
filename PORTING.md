# Porting notes

This port covers the choice-tree theory and the eleven example files in
[vellvm/ctrees](https://github.com/vellvm/ctrees). Paths in the layout table are relative to
Rocq's `theories/`; the [examples table](#examples) uses `examples/`.

The indexed effects, subeffects and event handlers come from the Rocq library
[DeepSpec/InteractionTrees](https://github.com/DeepSpec/InteractionTrees).
Choice trees are coinductive: `CTree E B R` is the final coalgebra of `CTreeF E B R`, declared with
the `codata` command of QPFTypes.

## Layout

| Rocq | Lean |
|---|---|
| `coinduction` library (`tower.v`, `rel.v`, `tactics.v`, `tests.v`) | `Coinduction/{Tower,Rel,Tactics}.lean`, `Tests/Coinduction.lean` |
| `Core/{Utils,Index,CTreeDefinitions}.v`, `Eq/Shallow.v` | `CTree/Core/{Utils,Index,Definitions}.lean` |
| `Eq/Equ.v` | `CTree/Core/Definitions.lean` (`equ` is `=`; `bisim_clo` proves equations between trees by coinduction up to constructors and `bind`) |
| `Eq/{Trans,SBisim}.v` | `CTree/Eq/{Trans,SBisim}.lean` (strong transitions and bisimulation) |
| `Eq/{SSim,Trace,Visible,IterFacts}.v` | `CTree/SSim/{SSim,Trace,Visible,IterFacts}.lean` |
| `Eq/{Epsilon,SSimAlt,SBisimAlt}.v` | `CTree/SSim/SBisimAlt.lean` (alternative bisimulation and its equivalence with `sbisim`) |
| `Misc/Head.v` | `CTree/Misc/Head.lean` (`head`: the first observable action of a tree) |
| `Misc/Pure.v`, `Eq/Epsilon.v` | `CTree/Misc/Pure.lean` (simple handlers and deterministic silent returns) |
| `Interp/{Fold,FoldCTree}.v` | `CTree/Interp/Fold.lean` (`translate`, `interp` and their laws) |
| `Interp/FoldStateT.v` | `CTree/Interp/Fold.lean` (`interp_state` and its laws), `CTree/Interp/FoldStateT.lean` (state effect; congruence for simple handlers) |
| `Interp/{Recursion,RecursionFacts}.v` | `CTree/Interp/{Recursion,RecursionFacts}.lean` |
| Not ported | `Eq/{CSSim,WBisim}.v`, `Interp/{ITree,Internalize,Refine}.v` |

## Conventions

- `CTree.{u} E B R` has its events, branches, return values and the tree itself in `Type u`.
  `observe : CTree E B R → CTreeF E B R (CTree E B R)` exposes one layer; `go`, `corec` and
  `corec'` build trees; `observe_inj` and `bisim` prove equations. `observe`, `go` and `corec` are
  irreducible: compute with `observe_ret`, `observe_bind`, `observe_corec`, and so on.
- Trees are not an inductive type: `.ret`, `.step`, `.vis`, … are functions. Match on `t.observe`.
  `simp [observe_inj_iff]` decides an equation between two constructors, such as
  `pure r ≠ .stuck`.
- Use `=` where Rocq uses `≅`. To prove an equation by coinduction, apply `bisim_clo` to the
  relation `fun a b => ∃ xs, a = lhs ∧ b = rhs`; `Clo.of` is the coinduction hypothesis, and
  `Clo.eq`, `Clo.step`, …, `Clo.bind` are the up-to principles.
- `iter body i` takes the body first, as in Rocq, and `unfold_iter` is an equation.
  `MonadIter.iter` is `CTree.iter` on trees; its `StateT` instance threads the updated state
  through restarts and returns `(result, finalState)` on exit.
- Iteration guards back edges. `spinS`, `spinS_gen`, and `iterS` have a `guard` after each `step`
  on a back edge; `~` ignores it.
- `interp h` runs in any monad with `MonadIter`, `MonadBr`, `MonadStep` and `MonadStuck`
  instances, as in Rocq. `interp_state h` is `interp h` in `StateT S (CTree F D)`.
- The greatest fixpoint is Mathlib's `OrderHom.gfp`, with `OrderHom.map_gfp` and
  `OrderHom.le_gfp`. `gfp_chain` shows that it is the least element of the final chain, which is
  what `tower`, `coinduction`, `accumulate`, `symmetric` and `step` use. `lattice.v` is Mathlib's
  `CompleteLattice`; `companion.v`, `C_leq`/`C_weq`, `step in` and `unstep` are not restated.
- `ss L` is the forward simulation operator; `sbisim L := OrderHom.gfp (sb L)` checks both
  directions. `~` specialises it to equal labels and is scoped to `CTree`. With
  `coinduction R hR CIH`, leave the arguments and hypotheses of the coinductive statement
  quantified in the goal (`∀ t u, P t u → t ~ u`).
- `trans l t u` is `HeadStep l t.observe u`, where `HeadStep` is the inductive relation on one
  layer (Rocq `trans_`). Invert a transition from a known constructor with `trans_ret_inv`,
  `trans_vis_inv`, …; otherwise use `induction` on `trans_iff_headStep.1 h`.
- Effects are `Event.Effect` (`I`, `O`); `Event.Handler E M` sends each `e : E.I` to `M (E.O e)`.
  Rocq's `-<` is `Event.Subeffect`. Lemmas that need every branch of an injected `br'` to be
  reachable also take `[LawfulSubeffect B₁ B]`; Rocq gets this for free.
- The port retains Rocq's top-level `sbisim` equational theory rather than a lemma-for-lemma
  translation: constructor congruences, guard laws, choice algebra, loop unfoldings, bind
  congruence for equal labels, and inversions.
- Rocq typeclass instances that only package lemmas (`Equivalence_*`, `PreOrder_*`, `Transitive_*`,
  `Reflexive_*`, `Proper` instances over `eq`) are theorems. `Proper` instances for `~` are
  `@[gcongr]` rules: use `gcongr` and `grw`.

## Not ported

- Weak transitions and weak bisimulation. The Rocq Yield language imports weak bisimulation
  but does not use it.
- The general `fold` and `refine`; `interp` is defined directly.
- **Rocq-only tooling**: Ltac and tactic notations (`play`, `inv_trans`, `upto_bind`, `break`, …),
  printing-only notations, and `Arguments`/`Opaque`/`Typeclasses Opaque` directives.
- Chain-specialised duplicates of constructor rules and general label-update machinery for bind.

Run `lake build` for all default targets, or `lake build Examples` for the ports below.

## Examples

| Rocq (`examples/`) | Lean (`Examples/`) |
|---|---|
| `AltBisim/BisimExample.v` | `AltBisim/BisimExample.lean` |
| `CCS/Syntax.v` | `CCS/Syntax.lean` |
| `CCS/Operational.v` | `CCS/Operational.lean` |
| `CCS/Denotation.v` | `CCS/Denotation.lean`, re-exporting `CCS/Denotation/{Defs,Para,Bang}.lean` |
| `CCS/OpDenot.v` | `CCS/OpDenot.lean` |
| `Coffee/coffeeCTree.v` | `Coffee/CoffeeCTree.lean` (capital `C`) |
| `ImpBr/ImpBr.v` | `ImpBr/ImpBr.lean` |
| `SimpleSim/SimExample.v` | `SimpleSim/SimExample.lean` |
| `Yield/Util.v` | `Yield/Util.lean` |
| `Yield/Par.v` | `Yield/Par.lean` |
| `Yield/Lang.v` | `Yield/Lang.lean` |

When comparing statements across the two ports:

1. Example hypotheses and conclusions that Rocq states with the structural equivalence `≅` are
   stated with `~`.
2. A transition rule of `Para.lean` or `Bang.lean` that constructs a composite target returns an
   actual residual `r` and proves `r ~ target`. `trans_para_iff` and `trans_parabang_iff` in
   `Defs.lean` give the exact residuals.
3. There are no `Proper` instances for `equ`. Loop unfoldings are equations (`unfold_iter`,
   `observe_schedule`).
4. A `Proper` instance over a bisimulation approximant becomes a theorem with an explicit
   `hR : Chain (sb Eq) R` and a premise `R p p'` for each process argument.
5. Ltac, hints and printing notations are omitted. Use constructors instead of `↑`, `↓`, `!`,
   `⊕`, `0` and `⊢` where the Rocq notation clashes with Lean.
6. State transformers return `(value, state)`. `Fin.F1` and `Fin.FS i` are `0` and `i.succ`;
   `void1` is `Event.voidE`.

CCS uses `ccsC = B2`. `para` and `parabang` are `iter` loops whose state is the residual
processes; each turn reads the next action of a component with `CTree.head` and makes a binary
choice between the left and right processes, with synchronization available when their actions
are opposite. `equiv_bisims` relates this implementation to the operational semantics of terms.

The Yield scheduler is an `iter` loop on a `SchedState`: the pool of threads and the focused
thread. `Yield/Util.lean` uses `Fin n → α` for vectors and `Equiv.Perm (Fin n)` for permutations.
Removing a thread reindexes the remaining slots with `Fin.succAbove`.

Rocq's two pairs of trees in `AltBisim` become the same `iter` loops in Lean, so `t'` and `u'`
are not redeclared. `bisim_t_u` uses alternative bisimulation; `bisim_t'_u'_simple` proves the
same statement by iteration congruence.
