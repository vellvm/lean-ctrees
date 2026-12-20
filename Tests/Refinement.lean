/- SPDX-License-Identifier: MIT -/

import Logic

namespace Test
open CTree
open Event (Effect)

variable {E C : Effect.{0}}

/-! A disjunction is refined by choosing a disjunct, a conjunction by refining both. -/

example : refines Eq (pure 1 : CTree E C Nat) (Spec.or (pure 2) (pure 1) : Spec E B2 B2 Nat) :=
  refines_or_right (refines_ret rfl)

example : refines Eq (pure 1 : CTree E C Nat)
    (Spec.and (pure 1) (Spec.or (pure 2) (pure 1)) : Spec E B2 B2 Nat) :=
  refines_and (fun _ _ h h' => h' ▸ h) (refines_ret rfl) (refines_or_right (refines_ret rfl))

/-! A conjunction is not refined by a program that fails one conjunct. -/

example : ¬ refines Eq (pure 1 : CTree E C Nat)
    (Spec.and (pure 1) (pure 2) : Spec E B2 B2 Nat) := by
  intro h
  have h := refines_unfold.1 (refines_sle h Spec.and_sle_right) (.val 1) .stuck (trans_ret 1)
  rcases answer_true_iff.1 h with ⟨h, _⟩ | h
  · cases h
  · unfold answer at h; rw [observe_pure] at h
    cases h with | val hl _ => simp at hl

/-! Predicate events: the spec accepts the responses that satisfy its predicate. -/

example (e : E.I) : refines (LPred (@Eq Nat)) (.vis e fun _ => pure 0 : CTree E C Nat)
    (.vis (fun _ => True) fun _ => pure 0 : Spec (PredE E) B2 B2 Nat) :=
  refines_pred fun _ => ⟨trivial, refines_ret (.val rfl)⟩

example (e : E.I) (x : E.O e) : ¬ refines (LPred (@Eq Nat))
    (.vis e fun _ => pure 0 : CTree E C Nat)
    (.vis (fun _ => False) fun _ => pure 0 : Spec (PredE E) B2 B2 Nat) := by
  intro h
  have h := refines_unfold.1 h (.obs e x) _ (trans_vis x _)
  rcases answer_true_iff.1 h with ⟨h, _⟩ | h
  · cases h
  · unfold answer at h; rw [observe_vis] at h
    cases h with | obs _ hl _ => cases hl with | obs hp => exact hp

/-! `Spec.dual` is not antitone: `stuck` forces nothing, so it is below every spec, and it is
its own dual. -/

example : (.stuck : Spec E B2 B2 Nat) ⊑ (pure 1 : Spec E B2 B2 Nat) ∧
    ¬ Spec.dual (pure 1 : Spec E B2 B2 Nat) ⊑ Spec.dual (.stuck : Spec E B2 B2 Nat) := by
  refine ⟨sle_unfold.2 fun T h => ?_, fun h => ?_⟩
  · unfold forces at h; rw [observe_stuck] at h; cases h
  · have h := sle_unfold.1 h (fun l _ => l = .val 1) (by
      unfold forces; rw [Spec.observe_dual, observe_pure]; exact .val rfl)
    unfold forces at h; rw [Spec.observe_dual, observe_stuck] at h; cases h

/-! Satisfaction does not preserve `or`: each program branch picks its own disjunct. -/

private def twoRets : CTree E B2 Nat := .br (⟨⟩ : B2.I) fun b => if b.down then pure 1 else pure 2

example : refines Eq (twoRets : CTree E B2 Nat) (Spec.or (pure 1) (pure 2) : Spec E B2 B2 Nat) ∧
    ¬ refines Eq (twoRets : CTree E B2 Nat) (pure 1 : Spec E B2 B2 Nat) ∧
    ¬ refines Eq (twoRets : CTree E B2 Nat) (pure 2 : Spec E B2 B2 Nat) := by
  refine ⟨refines_br_l fun b => ?_, fun h => ?_, fun h => ?_⟩
  · split
    · exact refines_or_left (refines_ret rfl)
    · exact refines_or_right (refines_ret rfl)
  · have h := refines_unfold.1 h (.val 2) .stuck (trans_br (.up false) (trans_ret 2))
    rcases answer_true_iff.1 h with ⟨h, _⟩ | h
    · cases h
    · unfold answer at h; rw [observe_pure] at h
      cases h with | val hl _ => simp at hl
  · have h := refines_unfold.1 h (.val 1) .stuck (trans_br (.up true) (trans_ret 1))
    rcases answer_true_iff.1 h with ⟨h, _⟩ | h
    · cases h
    · unfold answer at h; rw [observe_pure] at h
      cases h with | val hl _ => simp at hl

end Test
