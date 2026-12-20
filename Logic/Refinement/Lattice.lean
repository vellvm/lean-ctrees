/- SPDX-License-Identifier: MIT -/

import Logic.Refinement.Order

/-!
# Boolean combinations of specification trees

`Spec.and` is a binary universal branch and `Spec.or` a binary existential one; `Spec.top` and
`Spec.bot` are the empty ones. Up to `≡ₛ` they form a bounded distributive lattice whose order is
`⊑`. `Spec.dual` swaps the two kinds of branches and satisfies the De Morgan laws as equations.
It is not a complement: `stuck` refines every spec. Nor is it antitone for `⊑`: leaves are their
own duals, and `stuck` is below every spec.
-/

universe u
namespace CTree
open Event (Effect Subeffect)
open Coinduction

variable {E F C A B : Effect.{u}} {X Y : Type u}

/-- Conjunction: both specs must answer. -/
def Spec.and [B2 -< A] (s₁ s₂ : Spec F A B Y) : Spec F A B Y :=
  .br (.forall (Subeffect.map (E₁ := B2) (E₂ := A) ⟨⟩).1) fun y =>
    if ((Subeffect.map (E₁ := B2) (E₂ := A) ⟨⟩).2 y).down then s₁ else s₂

/-- Disjunction: one of the specs must answer. -/
def Spec.or [B2 -< B] (s₁ s₂ : Spec F A B Y) : Spec F A B Y :=
  .br (.exists (Subeffect.map (E₁ := B2) (E₂ := B) ⟨⟩).1) fun y =>
    if ((Subeffect.map (E₁ := B2) (E₂ := B) ⟨⟩).2 y).down then s₁ else s₂

/-- The spec every program refines. -/
def Spec.top [B0 -< A] : Spec F A B Y :=
  .br (.forall (Subeffect.map (E₁ := B0) (E₂ := A) ⟨⟩).1) fun y =>
    nomatch (Subeffect.map (E₁ := B0) (E₂ := A) ⟨⟩).2 y

/-- The spec with no answer. -/
def Spec.bot [B0 -< B] : Spec F A B Y :=
  .br (.exists (Subeffect.map (E₁ := B0) (E₂ := B) ⟨⟩).1) fun y =>
    nomatch (Subeffect.map (E₁ := B0) (E₂ := B) ⟨⟩).2 y

/-- The De Morgan dual: universal and existential branches are swapped. -/
def Spec.dual (s : Spec F A B Y) : Spec F B A Y :=
  .corec (fun s : Spec F A B Y => match s.observe with
    | .ret r => .ret r
    | .stuck => .stuck
    | .step t => .step t
    | .guard t => .guard t
    | .vis e k => .vis e k
    | .br (.forall a) k => .br (.exists a) k
    | .br (.exists b) k => .br (.forall b) k) s

namespace Spec
variable {T : Label.{u} F → Spec F A B Y → Prop} {s s₁ s₂ s₃ s₁' s₂' : Spec F A B Y}

section And
variable [B2 -< A] [LawfulSubeffect B2 A]

theorem forces_and : forces (s₁.and s₂) T ↔ forces s₁ T ∧ forces s₂ T := by
  rw [Spec.and, forces_all]
  refine ⟨fun h => ⟨?_, ?_⟩, fun h y => ?_⟩
  · obtain ⟨y, hy⟩ := LawfulSubeffect.map_surj (E₁ := B2) (E₂ := A) ⟨⟩ (.up true)
    simpa [hy] using h y
  · obtain ⟨y, hy⟩ := LawfulSubeffect.map_surj (E₁ := B2) (E₂ := A) ⟨⟩ (.up false)
    simpa [hy] using h y
  · split
    · exact h.1
    · exact h.2

theorem and_sle_left : s₁.and s₂ ⊑ s₁ := sle_of_forces fun _ h => (forces_and.1 h).1

theorem and_sle_right : s₁.and s₂ ⊑ s₂ := sle_of_forces fun _ h => (forces_and.1 h).2

theorem sle_and (h₁ : s ⊑ s₁) (h₂ : s ⊑ s₂) : s ⊑ s₁.and s₂ :=
  sle_unfold.2 fun T hT => forces_and.2 ⟨sle_unfold.1 h₁ T hT, sle_unfold.1 h₂ T hT⟩

theorem and_mono (h₁ : s₁ ⊑ s₁') (h₂ : s₂ ⊑ s₂') : s₁.and s₂ ⊑ s₁'.and s₂' :=
  sle_and (sle_trans and_sle_left h₁) (sle_trans and_sle_right h₂)

theorem and_comm : s₁.and s₂ ≡ₛ s₂.and s₁ :=
  sequiv_of_forces fun _ => by simp only [forces_and, _root_.and_comm]

theorem and_assoc : (s₁.and s₂).and s₃ ≡ₛ s₁.and (s₂.and s₃) :=
  sequiv_of_forces fun _ => by simp only [forces_and, _root_.and_assoc]

theorem and_idem : s.and s ≡ₛ s :=
  sequiv_of_forces fun _ => by simp only [forces_and, and_self]
end And

section Or
variable [B2 -< B] [LawfulSubeffect B2 B]

theorem forces_or : forces (s₁.or s₂) T ↔ forces s₁ T ∨ forces s₂ T := by
  rw [Spec.or, forces_any]
  refine ⟨fun ⟨y, h⟩ => ?_, fun h => ?_⟩
  · split at h
    · exact .inl h
    · exact .inr h
  · rcases h with h | h
    · obtain ⟨y, hy⟩ := LawfulSubeffect.map_surj (E₁ := B2) (E₂ := B) ⟨⟩ (.up true)
      exact ⟨y, by simpa [hy] using h⟩
    · obtain ⟨y, hy⟩ := LawfulSubeffect.map_surj (E₁ := B2) (E₂ := B) ⟨⟩ (.up false)
      exact ⟨y, by simpa [hy] using h⟩

theorem sle_or_left : s₁ ⊑ s₁.or s₂ := sle_of_forces fun _ h => forces_or.2 (.inl h)

theorem sle_or_right : s₂ ⊑ s₁.or s₂ := sle_of_forces fun _ h => forces_or.2 (.inr h)

theorem or_sle (h₁ : s₁ ⊑ s) (h₂ : s₂ ⊑ s) : s₁.or s₂ ⊑ s :=
  sle_unfold.2 fun T hT => (forces_or.1 hT).elim (sle_unfold.1 h₁ T) (sle_unfold.1 h₂ T)

theorem or_mono (h₁ : s₁ ⊑ s₁') (h₂ : s₂ ⊑ s₂') : s₁.or s₂ ⊑ s₁'.or s₂' :=
  or_sle (sle_trans h₁ sle_or_left) (sle_trans h₂ sle_or_right)

theorem or_comm : s₁.or s₂ ≡ₛ s₂.or s₁ :=
  sequiv_of_forces fun _ => by simp only [forces_or, _root_.or_comm]

theorem or_assoc : (s₁.or s₂).or s₃ ≡ₛ s₁.or (s₂.or s₃) :=
  sequiv_of_forces fun _ => by simp only [forces_or, _root_.or_assoc]

theorem or_idem : s.or s ≡ₛ s :=
  sequiv_of_forces fun _ => by simp only [forces_or, or_self]
end Or

section Distrib
variable [B2 -< A] [LawfulSubeffect B2 A] [B2 -< B] [LawfulSubeffect B2 B]

theorem and_or_distrib : s₁.and (s₂.or s₃) ≡ₛ (s₁.and s₂).or (s₁.and s₃) :=
  sequiv_of_forces fun _ => by simp only [forces_and, forces_or, and_or_left]

theorem or_and_distrib : s₁.or (s₂.and s₃) ≡ₛ (s₁.or s₂).and (s₁.or s₃) :=
  sequiv_of_forces fun _ => by simp only [forces_and, forces_or, or_and_left]

theorem and_or_absorb : s₁.and (s₁.or s₂) ≡ₛ s₁ :=
  sequiv_of_forces fun _ => by
    rw [forces_and, forces_or]; exact ⟨And.left, fun h => ⟨h, .inl h⟩⟩

theorem or_and_absorb : s₁.or (s₁.and s₂) ≡ₛ s₁ :=
  sequiv_of_forces fun _ => by
    rw [forces_or, forces_and]; exact ⟨fun h => h.elim id And.left, .inl⟩
end Distrib

section Top
variable [B0 -< A]

theorem forces_top : forces (Spec.top : Spec F A B Y) T ↔ True := by
  rw [Spec.top, forces_all]
  exact iff_true_intro fun y => nomatch (Subeffect.map (E₁ := B0) (E₂ := A) ⟨⟩).2 y

theorem sle_top : s ⊑ (Spec.top : Spec F A B Y) := sle_unfold.2 fun _ _ => forces_top.2 trivial

theorem and_top [B2 -< A] [LawfulSubeffect B2 A] : s.and Spec.top ≡ₛ s :=
  sequiv_of_forces fun _ => by simp only [forces_and, forces_top, and_true]

theorem or_top [B2 -< B] [LawfulSubeffect B2 B] : s.or Spec.top ≡ₛ Spec.top :=
  sequiv_of_forces fun _ => by simp only [forces_or, forces_top, or_true]
end Top

section Bot
variable [B0 -< B]

theorem forces_bot : forces (Spec.bot : Spec F A B Y) T ↔ False := by
  rw [Spec.bot, forces_any]
  exact iff_false_intro fun ⟨y, _⟩ => nomatch (Subeffect.map (E₁ := B0) (E₂ := B) ⟨⟩).2 y

theorem bot_sle : (Spec.bot : Spec F A B Y) ⊑ s := sle_unfold.2 fun _ h => (forces_bot.1 h).elim

theorem or_bot [B2 -< B] [LawfulSubeffect B2 B] : s.or Spec.bot ≡ₛ s :=
  sequiv_of_forces fun _ => by simp only [forces_or, forces_bot, or_false]

theorem and_bot [B2 -< A] [LawfulSubeffect B2 A] : s.and Spec.bot ≡ₛ Spec.bot :=
  sequiv_of_forces fun _ => by simp only [forces_and, forces_bot, and_false]
end Bot

/-! The De Morgan dual. -/

theorem observe_dual (s : Spec F A B Y) : (Spec.dual s).observe = match s.observe with
    | .ret r => .ret r
    | .stuck => .stuck
    | .step t => .step (Spec.dual t)
    | .guard t => .guard (Spec.dual t)
    | .vis e k => .vis e fun x => Spec.dual (k x)
    | .br (.forall a) k => .br (.exists a) fun x => Spec.dual (k x)
    | .br (.exists b) k => .br (.forall b) fun x => Spec.dual (k x) := by
  rw [Spec.dual, observe_corec]
  cases s.observe with
  | br c k => cases c <;> rfl
  | _ => rfl

theorem dual_dual (s : Spec F A B Y) : Spec.dual (Spec.dual s) = s := by
  refine bisim (fun a b => a = Spec.dual (Spec.dual b)) ?_ _ _ rfl
  rintro _ b rfl
  rw [observe_dual, observe_dual]
  cases b.observe with
  | ret r => exact .ret r
  | stuck => exact .stuck
  | step t => exact .step rfl
  | guard t => exact .guard rfl
  | vis e k => exact .vis e fun _ => rfl
  | br c k => cases c <;> exact .br _ fun _ => rfl

theorem dual_all {a : A.I} {k : A.O a → Spec F A B Y} :
    Spec.dual (.br (.forall a) k) = .br (.exists a) fun x => Spec.dual (k x) :=
  observe_inj (by rw [observe_dual, observe_br, observe_br])

theorem dual_any {c : B.I} {k : B.O c → Spec F A B Y} :
    Spec.dual (.br (.exists c) k) = .br (.forall c) fun x => Spec.dual (k x) :=
  observe_inj (by rw [observe_dual, observe_br, observe_br])

theorem dual_and [B2 -< A] : Spec.dual (s₁.and s₂) = (Spec.dual s₁).or (Spec.dual s₂) := by
  rw [Spec.and, Spec.or, dual_all]
  congr 1; funext y; split <;> rfl

theorem dual_or [B2 -< B] : Spec.dual (s₁.or s₂) = (Spec.dual s₁).and (Spec.dual s₂) := by
  rw [Spec.and, Spec.or, dual_any]
  congr 1; funext y; split <;> rfl

theorem dual_top [B0 -< A] : Spec.dual (Spec.top : Spec F A B Y) = Spec.bot := by
  rw [Spec.top, Spec.bot, dual_all]
  congr 1; funext y; exact nomatch (Subeffect.map (E₁ := B0) (E₂ := A) ⟨⟩).2 y

theorem dual_bot [B0 -< B] : Spec.dual (Spec.bot : Spec F A B Y) = Spec.top := by
  rw [Spec.top, Spec.bot, dual_any]
  congr 1; funext y; exact nomatch (Subeffect.map (E₁ := B0) (E₂ := B) ⟨⟩).2 y

end Spec

/-! Proof rules for programs. Eliminations are `refines_sle` with `Spec.and_sle_left`, … -/
section Rules
variable {L : Label.{u} E → Label.{u} F → Prop} {t : CTree E C X} {s₁ s₂ : Spec F A B Y}

theorem refines_and [B2 -< A] (hL : ∀ l l', L l .tau → L l l' → l' = .tau)
    (h₁ : refines L t s₁) (h₂ : refines L t s₂) : refines L t (s₁.and s₂) :=
  refines_all hL fun y => by split <;> assumption

theorem refines_or_left [B2 -< B] [LawfulSubeffect B2 B] (h : refines L t s₁) :
    refines L t (s₁.or s₂) := by
  obtain ⟨y, hy⟩ := LawfulSubeffect.map_surj (E₁ := B2) (E₂ := B) ⟨⟩ (.up true)
  exact refines_any y (by simpa [hy] using h)

theorem refines_or_right [B2 -< B] [LawfulSubeffect B2 B] (h : refines L t s₂) :
    refines L t (s₁.or s₂) := by
  obtain ⟨y, hy⟩ := LawfulSubeffect.map_surj (E₁ := B2) (E₂ := B) ⟨⟩ (.up false)
  exact refines_any y (by simpa [hy] using h)

theorem refines_top [B0 -< A] : refines L t (Spec.top : Spec F A B Y) :=
  refines_unfold.2 fun _ _ _ => by
    unfold answer Spec.top; rw [observe_br]
    exact .all fun y => nomatch (Subeffect.map (E₁ := B0) (E₂ := A) ⟨⟩).2 y
end Rules

end CTree
