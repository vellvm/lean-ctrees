/- SPDX-License-Identifier: MIT -/

import Logic.Refinement.Refines

/-!
# The order on specification trees

`s₁ ⊑ s₂`: every forced transition of `s₁` is a forced transition of `s₂`, coinductively. It is
a strong order, so that the combinators of `Logic.Refinement.Lattice` are monotone, and
refinement transfers along it (`refines_sle`).
-/

universe u
namespace CTree
open Event (Effect)
open Coinduction

variable {E F C A B A' B' : Effect.{u}} {X Y Y' : Type u}

/-- One forced transition of a spec node: through guards, every universal branch and one
existential branch, down to the first `step`, `vis` or `ret`, where `T` holds of the label and
the next spec. -/
inductive HeadForce (T : Label.{u} F → Spec F A B Y → Prop) :
    CTreeF F (A ⊕ₐ B) Y (Spec F A B Y) → Prop
  | guard {s} : HeadForce T s.observe → HeadForce T (.guard s)
  | all {a : A.I} {k : A.O a → Spec F A B Y} :
      (∀ x, HeadForce T (k x).observe) → HeadForce T (.br (.forall a) k)
  | any {c : B.I} {k : B.O c → Spec F A B Y} (x : B.O c) :
      HeadForce T (k x).observe → HeadForce T (.br (.exists c) k)
  | step {s} : T .tau s → HeadForce T (.step s)
  | obs {e : F.I} {k : F.O e → Spec F A B Y} (y : F.O e) :
      T (.obs e y) (k y) → HeadForce T (.vis e k)
  | val {r : Y} : T (.val r) .stuck → HeadForce T (.ret r)

/-- `forces s T`: the spec `s` forces a transition into `T`, see `HeadForce`. -/
def forces (s : Spec F A B Y) (T : Label.{u} F → Spec F A B Y → Prop) : Prop :=
  HeadForce T s.observe

section Forces
variable {T T' : Label.{u} F → Spec F A B Y → Prop} {s : Spec F A B Y}

theorem HeadForce.mono (hT : ∀ l s, T l s → T' l s) {o} (h : HeadForce T o) :
    HeadForce T' o := by
  induction h with
  | guard _ ih => exact .guard ih
  | all _ ih => exact .all ih
  | any x _ ih => exact .any x ih
  | step h => exact .step (hT _ _ h)
  | obs y h => exact .obs y (hT _ _ h)
  | val h => exact .val (hT _ _ h)

theorem forces.mono (hT : ∀ l s, T l s → T' l s) (h : forces s T) : forces s T' :=
  HeadForce.mono hT h

theorem forces_all {a : A.I} {k : A.O a → Spec F A B Y} :
    forces (.br (.forall a) k) T ↔ ∀ x, forces (k x) T := by
  refine ⟨fun h x => ?_, fun h => ?_⟩
  · unfold forces at h; rw [observe_br] at h
    cases h with | all h => exact h x
  · unfold forces; rw [observe_br]; exact .all h

theorem forces_any {c : B.I} {k : B.O c → Spec F A B Y} :
    forces (.br (.exists c) k) T ↔ ∃ x, forces (k x) T := by
  refine ⟨fun h => ?_, fun ⟨x, h⟩ => ?_⟩
  · unfold forces at h; rw [observe_br] at h
    cases h with | any x h => exact ⟨x, h⟩
  · unfold forces; rw [observe_br]; exact .any x h

theorem forces_guard : forces (.guard s) T ↔ forces s T := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · unfold forces at h; rw [observe_guard] at h
    cases h with | guard h => exact h
  · unfold forces; rw [observe_guard]; exact .guard h
end Forces

/-- One round of the spec order. -/
def sr : Rel (Spec F A B Y) (Spec F A' B' Y') →o Rel (Spec F A B Y) (Spec F A' B' Y') where
  toFun R s₁ s₂ := ∀ T, forces s₁ T → forces s₂ fun l s₂' => ∃ s₁', T l s₁' ∧ R s₁' s₂'
  monotone' _ _ h _ _ H T hT := (H T hT).mono fun _ _ ⟨s₁', ht, hr⟩ => ⟨s₁', ht, h _ _ hr⟩

/-- `s₁ ⊑ s₂`: the spec `s₁` is stronger than `s₂`. -/
def sle : Rel (Spec F A B Y) (Spec F A' B' Y') := OrderHom.gfp sr

@[inherit_doc] scoped infix:50 " ⊑ " => sle

theorem sle_unfold {s₁ : Spec F A B Y} {s₂ : Spec F A' B' Y'} : s₁ ⊑ s₂ ↔ sr sle s₁ s₂ :=
  ⟨sr.map_gfp.ge s₁ s₂, b_chain (gfp_chain sr) s₁ s₂⟩

theorem sr_chain_refl {R : Rel (Spec F A B Y) (Spec F A B Y)} (hR : Chain sr R) : ∀ s, R s s :=
  refl_chain (b := sr) (fun _ _ ih _ _ hT => hT.mono fun _ s' h => ⟨s', h, ih s'⟩) R hR

@[refl] theorem sle_refl (s : Spec F A B Y) : s ⊑ s := sr_chain_refl (gfp_chain _) s

theorem sle_trans {A'' B'' : Effect.{u}} {Y'' : Type u} {s₁ : Spec F A B Y}
    {s₂ : Spec F A' B' Y'} {s₃ : Spec F A'' B'' Y''} (h₁ : s₁ ⊑ s₂) (h₂ : s₂ ⊑ s₃) :
    s₁ ⊑ s₃ := by
  revert s₁ s₃
  suffices ∀ (s₁ : Spec F A B Y) (s₃ : Spec F A'' B'' Y''),
      (∃ s₂ : Spec F A' B' Y', s₁ ⊑ s₂ ∧ s₂ ⊑ s₃) → s₁ ⊑ s₃ from
    fun s₁ s₃ h₁ h₂ => this s₁ s₃ ⟨_, h₁, h₂⟩
  coinduction R hR ih
  rintro s₁ s₃ ⟨s₂, h₁, h₂⟩ T hT
  refine (sle_unfold.1 h₂ _ (sle_unfold.1 h₁ T hT)).mono ?_
  rintro l s₃' ⟨s₂', ⟨s₁', ht, h₁'⟩, h₂'⟩
  exact ⟨s₁', ht, ih _ _ ⟨s₂', h₁', h₂'⟩⟩

/-- Specs with the same forced transitions are ordered. -/
theorem sle_of_forces {s₁ s₂ : Spec F A B Y} (h : ∀ T, forces s₁ T → forces s₂ T) : s₁ ⊑ s₂ :=
  sle_unfold.2 fun T hT => (h T hT).mono fun _ s' ht => ⟨s', ht, sle_refl s'⟩

/-- Equivalence of specs: `⊑` both ways. -/
def sequiv (s₁ s₂ : Spec F A B Y) : Prop := s₁ ⊑ s₂ ∧ s₂ ⊑ s₁

@[inherit_doc] scoped infix:50 " ≡ₛ " => sequiv

@[refl] theorem sequiv_refl (s : Spec F A B Y) : s ≡ₛ s := ⟨sle_refl s, sle_refl s⟩

@[symm] theorem sequiv_symm {s₁ s₂ : Spec F A B Y} (h : s₁ ≡ₛ s₂) : s₂ ≡ₛ s₁ := ⟨h.2, h.1⟩

theorem sequiv_trans {s₁ s₂ s₃ : Spec F A B Y} (h₁ : s₁ ≡ₛ s₂) (h₂ : s₂ ≡ₛ s₃) : s₁ ≡ₛ s₃ :=
  ⟨sle_trans h₁.1 h₂.1, sle_trans h₂.2 h₁.2⟩

theorem sequiv_of_forces {s₁ s₂ : Spec F A B Y} (h : ∀ T, forces s₁ T ↔ forces s₂ T) :
    s₁ ≡ₛ s₂ :=
  ⟨sle_of_forces fun T => (h T).1, sle_of_forces fun T => (h T).2⟩

/-! Refinement transfers along the spec order. -/
section Sound
variable {Λ : Label.{u} F → Prop} {Q : Label.{u} F → Spec F A B Y → Prop}

/-- What remains of a weak answer after its first forced transition, seen from a spec above. -/
private def Cont (Λ : Label.{u} F → Prop) (Q : Label.{u} F → Spec F A B Y → Prop)
    (l : Label.{u} F) (s : Spec F A B Y) : Prop :=
  ∀ s₂ : Spec F A' B' Y', s ⊑ s₂ →
    answer Λ (fun l s₂' => ∃ s₁', Q l s₁' ∧ s₁' ⊑ s₂') true l s₂

private def Tr (Λ : Label.{u} F → Prop) (Q : Label.{u} F → Spec F A B Y → Prop)
    (l₀ l' : Label.{u} F) (s : Spec F A B Y) : Prop :=
  (l' = .tau ∧ Cont (A' := A') (B' := B') (Y' := Y') Λ Q l₀ s) ∨
    (l' ≠ .tau ∧ l₀ = .tau ∧ Λ l' ∧ Cont (A' := A') (B' := B') (Y' := Y') Λ Q l' s)

private theorem HeadForce.answer {b l₀} {o : CTreeF F (A' ⊕ₐ B') Y' (Spec F A' B' Y')}
    (h : HeadForce (fun l' s₂ => ∃ s₁ : Spec F A B Y,
      Tr (A' := A') (B' := B') (Y' := Y') Λ Q l₀ l' s₁ ∧ s₁ ⊑ s₂) o) :
    HeadAnswer Λ (fun l s₂' => ∃ s₁', Q l s₁' ∧ s₁' ⊑ s₂') b l₀ o := by
  induction h generalizing b with
  | guard _ ih => exact .guard ih
  | all _ ih => exact .all fun x => ih x
  | any x _ ih => exact .any x ih
  | step h =>
    obtain ⟨s₁, ⟨_, hc⟩ | ⟨hne, _⟩, hs⟩ := h
    · exact .step (hc _ hs)
    · exact (hne rfl).elim
  | obs y h =>
    obtain ⟨s₁, ⟨hl, _⟩ | ⟨_, rfl, hΛ, hc⟩, hs⟩ := h
    · cases hl
    · exact .obs y hΛ (hc _ hs)
  | val h =>
    obtain ⟨s₁, ⟨hl, _⟩ | ⟨_, rfl, hΛ, hc⟩, hs⟩ := h
    · cases hl
    · rcases answer_true_iff.1 (hc _ hs) with hq | hq
      · exact .val hΛ hq
      · unfold CTree.answer at hq; rw [observe_stuck] at hq; cases hq

private theorem HeadAnswer.force {b l₀ o} (h : HeadAnswer Λ Q b l₀ o) :
    HeadForce (Tr (A' := A') (B' := B') (Y' := Y') Λ Q l₀) o ∨
      (b = true ∧ ∃ s, s.observe = o ∧ Q l₀ s) := by
  have cont {l} {s : Spec F A B Y}
      (h : HeadForce (Tr (A' := A') (B' := B') (Y' := Y') Λ Q l) s.observe ∨
        (true = true ∧ ∃ s', s'.observe = s.observe ∧ Q l s')) :
      Cont (A' := A') (B' := B') (Y' := Y') Λ Q l s := by
    intro s₂ hs
    rcases h with h | ⟨_, s', hs', hq⟩
    · exact HeadForce.answer (sle_unfold.1 hs _ h)
    · obtain rfl := observe_inj hs'
      exact .stop ⟨_, hq, hs⟩
  induction h with
  | stop hq => exact .inr ⟨rfl, _, rfl, hq⟩
  | guard _ ih => exact .inl (.guard (ih.resolve_right (by simp)))
  | all _ ih => exact .inl (.all fun x => (ih x).resolve_right (by simp))
  | any x _ ih => exact .inl (.any x (ih.resolve_right (by simp)))
  | step _ ih => exact .inl (.step (.inl ⟨rfl, cont ih⟩))
  | obs y hΛ _ ih => exact .inl (.obs y (.inr ⟨nofun, rfl, hΛ, cont ih⟩))
  | val hΛ hq => exact .inl (.val (.inr ⟨nofun, rfl, hΛ, fun s₂ hs => .stop ⟨_, hq, hs⟩⟩))

/-- A weak answer of a spec is a weak answer of every spec above it. -/
theorem answer_sle {l₀} {s₁ : Spec F A B Y} {s₂ : Spec F A' B' Y'} (hs : s₁ ⊑ s₂)
    (h : answer Λ Q true l₀ s₁) :
    answer Λ (fun l s₂' => ∃ s₁', Q l s₁' ∧ s₁' ⊑ s₂') true l₀ s₂ := by
  rcases HeadAnswer.force (A' := A') (B' := B') (Y' := Y') h with h | ⟨_, s', hs', hq⟩
  · exact HeadForce.answer (sle_unfold.1 hs _ h)
  · obtain rfl := observe_inj hs'
    exact .stop ⟨_, hq, hs⟩
end Sound

/-- A program that refines a spec refines every spec above it. -/
theorem refines_sle {L : Label.{u} E → Label.{u} F → Prop} {t : CTree E C X}
    {s₁ : Spec F A B Y} {s₂ : Spec F A' B' Y'} (h₁ : refines L t s₁) (h₂ : s₁ ⊑ s₂) :
    refines L t s₂ := by
  revert t s₂
  suffices ∀ (t : CTree E C X) (s₂ : Spec F A' B' Y'),
      (∃ s₁ : Spec F A B Y, refines L t s₁ ∧ s₁ ⊑ s₂) → refines L t s₂ from
    fun t s₂ h₁ h₂ => this t s₂ ⟨_, h₁, h₂⟩
  coinduction R hR ih
  rintro t s₂ ⟨s₁, h₁, h₂⟩ l t' ht
  refine (answer_sle h₂ (refines_unfold.1 h₁ l t' ht)).mono (fun _ h => h) ?_
  rintro l' s₂' ⟨s₁', ⟨hl, h₁'⟩, h₂'⟩
  exact ⟨hl, ih _ _ ⟨s₁', h₁', h₂'⟩⟩

end CTree
