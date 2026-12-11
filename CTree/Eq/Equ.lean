/- SPDX-License-Identifier: MIT -/
import CTree.Core.Definitions
import Coinduction

/-!
# Equality of trees by tower induction (← `Eq/Equ.v`)

`equ` is the greatest fixpoint of `equF`, and coincides with `=`. Stating an equation as
`equ t u` gives access to `coinduction`, `accumulate` and the up-to principles `equ_chain_*`.
-/

universe u
namespace CTree
open Event (Effect Subeffect Handler)
open Coinduction CTree

variable {E B : Effect.{u}} {X Y : Type u}

/-- One layer of constructor matching. -/
def equF : Rel (CTree E B X) (CTree E B X) →o Rel (CTree E B X) (CTree E B X) where
  toFun r t u := CTreeF.Matches r t.observe u.observe
  monotone' _ _ h _ _ hm := hm.mono h

/-- Strong equality of trees as a greatest fixpoint (Rocq `equ eq`). -/
def equ : Rel (CTree E B X) (CTree E B X) := OrderHom.gfp equF

theorem equ_iff_eq {t u : CTree E B X} : equ t u ↔ t = u :=
  ⟨bisim equ (fun _ _ h => (equF.map_gfp.ge : OrderHom.gfp equF ≤ _) _ _ h) t u, fun h => h ▸
    (equF.le_gfp (a := Eq) fun _ _ h => h ▸ CTreeF.Matches.refl (fun _ => rfl) _) t t rfl⟩

alias ⟨eq_of_equ, _⟩ := equ_iff_eq

/-- Elements of the chain are reflexive. -/
theorem equ_chain_refl {R} (hR : Chain (equF (E := E) (B := B) (X := X)) R) (t : CTree E B X) :
    R t t :=
  refl_chain (fun _ _ ih _ => CTreeF.Matches.refl ih _) R hR t

theorem equ_chain_of_eq {R} (hR : Chain (equF (E := E) (B := B) (X := X)) R) {t u : CTree E B X}
    (h : t = u) : R t u := h ▸ equ_chain_refl hR t

/-- Elements of the chain are closed under a common prefix (up-to bind). -/
theorem equ_chain_bind {R} (hR : Chain (equF (E := E) (B := B) (X := Y)) R) (t : CTree E B X)
    {k k' : X → CTree E B Y} (h : ∀ x, R (k x) (k' x)) : R (t >>= k) (t >>= k') := by
  revert t k k'
  refine tower (P := fun R => ∀ (t : CTree E B X) {k k' : X → CTree E B Y},
    (∀ x, R (k x) (k' x)) → R (t >>= k) (t >>= k')) ?_ ?_ R hR
  · intro T hT t k k' h
    exact Rel.sInf_apply.2 fun R hR => hT R hR t fun x => Rel.sInf_apply.1 (h x) R hR
  · intro R hR ih t k k' h
    change CTreeF.Matches R _ _
    rw [observe_bind, observe_bind]
    cases observe t with
    | ret x => exact h x
    | stuck => exact .stuck
    | step t => exact .step (ih t fun x => b_chain hR _ _ (h x))
    | guard t => exact .guard (ih t fun x => b_chain hR _ _ (h x))
    | vis e g => exact .vis e fun y => ih (g y) fun x => b_chain hR _ _ (h x)
    | br c g => exact .br c fun y => ih (g y) fun x => b_chain hR _ _ (h x)

/-! Constructor rules, at any element of the chain. -/
section Rules
variable {R : Rel (CTree E B X) (CTree E B X)}

theorem equF_step {t u : CTree E B X} (h : R t u) : equF R t.step u.step := by
  change CTreeF.Matches R _ _; rw [observe_step, observe_step]; exact .step h
theorem equF_guard {t u : CTree E B X} (h : R t u) : equF R t.guard u.guard := by
  change CTreeF.Matches R _ _; rw [observe_guard, observe_guard]; exact .guard h
theorem equF_vis {e : E.I} {k k' : E.O e → CTree E B X} (h : ∀ x, R (k x) (k' x)) :
    equF R (.vis e k) (.vis e k') := by
  change CTreeF.Matches R _ _; rw [observe_vis, observe_vis]; exact .vis e h
theorem equF_br {c : B.I} {k k' : B.O c → CTree E B X} (h : ∀ x, R (k x) (k' x)) :
    equF R (.br c k) (.br c k') := by
  change CTreeF.Matches R _ _; rw [observe_br, observe_br]; exact .br c h

end Rules

/-! ## `iter` is natural in its continuation -/

/-- Continuation used by `bind` inside a loop body. -/
def CTree.bindK {I : Type u} (k : X → CTree E B Y) : I ⊕ X → CTree E B (I ⊕ Y)
  | .inl j => pure (.inl j)
  | .inr r => Sum.inr <$> k r

theorem iter_bind {I : Type u} (body : I → CTree E B (I ⊕ X)) (k : X → CTree E B Y) (i : I) :
    iter body i >>= k = iter (fun j => body j >>= bindK k) i := by
  refine eq_of_equ ?_
  revert i
  coinduction R hR CIH
  intro i
  rw [unfold_iter, unfold_iter, bind_assoc, bind_assoc]
  refine equ_chain_bind (.step hR) _ fun x => ?_
  cases x with
  | inl j =>
    simp only [bindK, iterK, pure_bind, guard_bind]
    exact equF_guard (CIH j)
  | inr x =>
    refine equ_chain_of_eq (.step hR) ?_
    simp [bindK, iterK]

@[simp] theorem spin_bind (k : X → CTree E B Y) : CTree.spin >>= k = .spin := by
  simp [CTree.spin, iter_bind, bindK]

@[simp] theorem spinS_bind (k : X → CTree E B Y) : CTree.spinS >>= k = .spinS := by
  simp [CTree.spinS, iter_bind, bindK]

@[simp] theorem spin_gen_bind (c : B.I) (k : X → CTree E B Y) :
    CTree.spin_gen c >>= k = .spin_gen c := by
  simp [CTree.spin_gen, iter_bind, bindK]

@[simp] theorem spinS_gen_bind (c : B.I) (k : X → CTree E B Y) :
    CTree.spinS_gen c >>= k = .spinS_gen c := by
  simp [CTree.spinS_gen, CTree.brS, iter_bind, bindK]

@[simp] theorem map_spin (f : X → Y) : f <$> (CTree.spin : CTree E B X) = .spin := spin_bind _

@[simp] theorem map_spinS (f : X → Y) : f <$> (CTree.spinS : CTree E B X) = .spinS := spinS_bind _
end CTree
