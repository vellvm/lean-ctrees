/- SPDX-License-Identifier: MIT -/

import Logic.Refinement.Refines

/-!
# Specs whose events are predicates on labels

A spec over `PredE E` emits predicates on the visible labels of `E`; `LPred RR` relates a program
label to a spec label by predicate application.
-/

universe u
namespace CTree
open Event (Effect)

variable {E C A B : Effect.{u}} {X Y : Type u}

/-- Spec events for programs over `E`: predicates on an event of `E` and its response. -/
@[implicit_reducible] def PredE (E : Effect.{u}) : Effect.{u} :=
  ⟨((e : E.I) × E.O e) → Prop, fun _ => PUnit⟩

/-- Predicate application as a label relation. Silent labels match silent labels, and return
values are related by `RR`. -/
inductive LPred (RR : X → Y → Prop) : Label.{u} E → Label.{u} (PredE E) → Prop
  | tau : LPred RR .tau .tau
  | obs {e : E.I} {x : E.O e} {p : (PredE E).I} : p ⟨e, x⟩ → LPred RR (.obs e x) (.obs p ⟨⟩)
  | val {x : X} {y : Y} : RR x y → LPred RR (.val x) (.val y)

/-- The side condition of `refines_all` and `refines_and`. -/
theorem LPred.tau_right {RR : X → Y → Prop} {l : Label.{u} E} {l' : Label.{u} (PredE E)}
    (h : LPred RR l .tau) (h' : LPred RR l l') : l' = .tau := by
  cases h; cases h'; rfl

theorem refines_pred {RR : X → Y → Prop} {e : E.I} {p : (PredE E).I} {k : E.O e → CTree E C X}
    {k' : (PredE E).O p → Spec (PredE E) A B Y}
    (h : ∀ x, p ⟨e, x⟩ ∧ refines (LPred RR) (k x) (k' ⟨⟩)) :
    refines (LPred RR) (.vis e k) (.vis p k') :=
  refines_vis fun x => ⟨⟨⟩, .obs (h x).1, (h x).2⟩

end CTree
