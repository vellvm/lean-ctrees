/- SPDX-License-Identifier: MIT -/

import Logic.Refinement.Order
import Logic.WP.DWP

/-!
# Preconditions as specification trees

`Spec.ofWP θ Q s` is the spec of the programs that are partially correct for `Q` from the state
`s`. It chooses an action allowed in `s`: a return `x` with `Q x s`, or an event `e` that `θ`
enables. After the answer `o` to `e` it continues from every state that `θ` permits.

Partial correctness is refinement of that spec (`DWLP_iff_refines`, for demonic events). Total
correctness implies it (`DWP.refines_ofWP`) and is not implied by it (`not_DWP_of_refines_ofWP`):
refinement is a simulation, and `stuck` refines every spec.
-/

universe u
namespace CTree
open Event (Effect)
open Coinduction
open EffectWP (wp_mono wp_permitted)

variable {E C : Effect.{u}} {X : Type u}

/-- The spec of partial correctness for `Q` from a state `s`: an existential choice between the
returns `x` with `Q x s` and the events `e` enabled in `s`; after the answer `o` to `e`, a
universal choice of a state permitted by `θ`. A branch index is a set and its answers are the
elements of the set. -/
def Spec.ofWP (θ : EffectWP.{u, u} E) (Q : θ.Post X) :
    θ.State → Spec E ⟨θ.State → Prop, Subtype⟩ ⟨X ⊕ E.I → Prop, Subtype⟩ X :=
  CTree.iter fun s => .br (.exists (Sum.elim (Q · s) (θ.wp · (fun _ _ => True) s))) fun a =>
    match a.1 with
    | .inl x => pure (.inr x)
    | .inr e => .vis e fun o => .br (.forall (θ.Permitted e s o)) fun s' => pure (.inl s'.1)

variable {θ : EffectWP.{u, u} E} {Q : θ.Post X} {s : θ.State}

theorem Spec.ofWP_unfold : Spec.ofWP θ Q s =
    .br (.exists (Sum.elim (Q · s) (θ.wp · (fun _ _ => True) s))) fun a =>
      match a.1 with
      | .inl x => .ret x
      | .inr e => .vis e fun o =>
          .br (.forall (θ.Permitted e s o)) fun s' => .guard (Spec.ofWP θ Q s'.1) := by
  rw [Spec.ofWP, unfold_iter, br_bind]
  refine congrArg (CTree.br _) (funext fun a => ?_)
  rcases a with ⟨x | e, h⟩
  · simp only [pure_bind, CTree.iterK]
  · simp only [vis_bind, br_bind, pure_bind, CTree.iterK]

/-- The answers of `Spec.ofWP`: stop, return a result allowed by `Q`, or perform an enabled event
and stop at its permitted states. -/
private theorem answer_ofWP {Λ : Label.{u} E → Prop} {P : Label.{u} E → _ → Prop}
    (h : answer Λ P true .tau (Spec.ofWP θ Q s)) :
    P .tau (Spec.ofWP θ Q s) ∨ (∃ x, Q x s ∧ Λ (.val x)) ∨
      ∃ e o, θ.wp e (fun _ _ => True) s ∧ Λ (.obs e o) ∧ ∀ s', θ.Permitted e s o s' →
        P (.obs e o)
          (.br (.forall (θ.Permitted e s o)) fun s' => .guard (Spec.ofWP θ Q s'.1)) := by
  refine (answer_true_iff.1 h).imp_right fun h => ?_
  unfold answer at h; rw [Spec.ofWP_unfold, observe_br] at h
  cases h with | any a h => ?_
  rcases a with ⟨x | e, ha⟩
  · change HeadAnswer _ _ _ _ (CTree.ret x).observe at h
    rw [observe_ret] at h
    cases h with | val hl _ => exact .inl ⟨x, ha, hl⟩
  · change HeadAnswer _ _ _ _ (CTree.vis e _).observe at h
    rw [observe_vis] at h
    cases h with | obs o hl h => ?_
    refine .inr ⟨e, o, ha, hl, fun s' hp => ?_⟩
    refine (answer_true_iff.1 h).resolve_right fun h => ?_
    unfold answer at h; rw [observe_br] at h
    cases h with | all h => ?_
    have h : HeadAnswer _ _ _ _ (CTree.guard (Spec.ofWP θ Q s')).observe := h ⟨s', hp⟩
    rw [observe_guard] at h
    cases h with | guard h => ?_
    rw [Spec.ofWP_unfold, observe_br] at h
    cases h with | any a h => ?_
    rcases a with ⟨x | e', _⟩
    · change HeadAnswer _ _ _ _ (CTree.ret x).observe at h
      rw [observe_ret] at h
      cases h
    · change HeadAnswer _ _ _ _ (CTree.vis e' _).observe at h
      rw [observe_vis] at h
      cases h

variable [θ.Monotonic] {t : CTree E C X}

private theorem refines_forall_ofWP {S : θ.State → Prop} (h : ∀ s, S s → DWLP θ t Q s) :
    refines Eq t (.br (.forall S) fun s => .guard (Spec.ofWP θ Q s.1)) := by
  revert t S
  coinduction R hR ih
  intro t S h l t' ht
  cases l with
  | tau => exact .stop ⟨rfl, ih fun s hs => (DWLP.unfold.1 (h s hs)).2.2.1 t' ht⟩
  | obs e o =>
    unfold answer; rw [observe_br]
    refine .all fun s => ?_
    have hwp := (DWLP.unfold.1 (h s.1 s.2)).2.2.2 e ⟨o, t', ht⟩
    rw [observe_guard]
    refine .guard ?_
    rw [Spec.ofWP_unfold, observe_br]
    refine .any ⟨.inr e, wp_mono (fun _ _ _ => trivial) hwp⟩ ?_
    change HeadAnswer _ _ _ _ (CTree.vis e _).observe
    rw [observe_vis]
    exact .obs o rfl (.stop ⟨rfl, ih fun s' hp => hp _ hwp t' ht⟩)
  | val x =>
    obtain rfl := trans_val_invT ht
    obtain rfl := trans_val_inv ht
    unfold answer; rw [observe_br]
    refine .all fun s => ?_
    rw [observe_guard]
    refine .guard ?_
    rw [Spec.ofWP_unfold, observe_br]
    refine .any ⟨.inl x, (DWLP.unfold.1 (h s.1 s.2)).2.1 x _ ht⟩ ?_
    change HeadAnswer _ _ _ _ (CTree.ret x).observe
    rw [observe_ret]
    exact .val rfl ⟨rfl, gfp_le_chain hR _ _ refines_stuck⟩

/-- A partially correct program refines the spec of its precondition. -/
theorem DWLP.refines_ofWP (h : DWLP θ t Q s) : refines Eq t (Spec.ofWP θ Q s) :=
  refines_sle (refines_forall_ofWP (S := (· = s)) fun _ hs => hs ▸ h)
    (sle_of_forces fun _ hT => forces_guard.1 (forces_all.1 hT ⟨s, rfl⟩))

/-- A program that refines the spec of a precondition is partially correct, when events are
demonic. -/
theorem DWLP.of_refines_ofWP [θ.Conjunctive] (h : refines Eq t (Spec.ofWP θ Q s)) :
    DWLP θ t Q s := by
  refine DWLP.coinduction (fun t s => refines Eq t (Spec.ofWP θ Q s)) (fun t s h => ?_) h
  have inv l t' (ht : trans l t t') := answer_ofWP (refines_unfold.1 h l t' ht)
  refine ⟨.inl trivial, fun x u ht => ?_, fun u ht => ?_, fun e ⟨o, u, ht⟩ => ?_⟩
  · obtain ⟨hl, _⟩ | ⟨y, hq, hl⟩ | ⟨e, o, _, hl, _⟩ := inv _ _ ht
    · cases hl
    · cases hl; exact hq
    · cases hl
  · obtain ⟨_, hr⟩ | ⟨y, _, hl⟩ | ⟨e, o, _, hl, _⟩ := inv _ _ ht
    · exact hr
    · cases hl
    · cases hl
  · have hen : θ.wp e (fun _ _ => True) s := by
      obtain ⟨hl, _⟩ | ⟨y, _, hl⟩ | ⟨e', o', hen, hl, _⟩ := inv _ _ ht
      · cases hl
      · cases hl
      · cases hl; exact hen
    refine wp_mono (fun o' s' hp u' hu => ?_) (wp_permitted hen)
    obtain ⟨hl, _⟩ | ⟨y, _, hl⟩ | ⟨e', o'', _, hl, hr⟩ := inv _ _ hu
    · cases hl
    · cases hl
    · cases hl
      exact refines_sle (hr s' hp).2
        (sle_of_forces fun _ hT => forces_guard.1 (forces_all.1 hT ⟨s', hp⟩))

/-- Partial correctness is refinement of the spec of the precondition. -/
theorem DWLP_iff_refines [θ.Conjunctive] : DWLP θ t Q s ↔ refines Eq t (Spec.ofWP θ Q s) :=
  ⟨DWLP.refines_ofWP, DWLP.of_refines_ofWP⟩

/-- A totally correct program refines the spec of its precondition. -/
theorem DWP.refines_ofWP (h : DWP θ t Q s) : refines Eq t (Spec.ofWP θ Q s) :=
  h.toDWLP.refines_ofWP

/-- Refinement does not give total correctness: `stuck` refines every spec and never
terminates. -/
theorem not_DWP_of_refines_ofWP :
    ¬ ∀ t : CTree E C X, refines Eq t (Spec.ofWP θ Q s) → DWP θ t Q s := fun h =>
  DWP.not_of_isStuck (fun _ _ ht => trans_stuck_inv ht) (h .stuck refines_stuck)

end CTree
