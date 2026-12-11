/- SPDX-License-Identifier: MIT -/
import Coinduction.Tower

/-!
# Predicates and binary relations (← `rel.v`)
-/

universe u v w

namespace Coinduction

/-- Binary relations. -/
abbrev Rel (α : Type u) (β : Type v) := α → β → Prop
/-- Predicates. -/
abbrev Pred (α : Type u) := α → Prop

@[simp] theorem Pred.sInf_apply {α : Type u} {T : Set (Pred α)} {x : α} :
    sInf T x ↔ ∀ P ∈ T, P x := by simp [_root_.sInf_apply, iInf_Prop_eq]

@[simp] theorem Rel.sInf_apply {α : Type u} {β : Type v} {T : Set (Rel α β)} {x : α} {y : β} :
    sInf T x y ↔ ∀ R ∈ T, R x y := by simp [_root_.sInf_apply, iInf_apply, iInf_Prop_eq]

@[simp] theorem Rel3.sInf_apply {ι : Type w} {α : Type u} {β : Type v} {T : Set (ι → Rel α β)}
    {i : ι} {x : α} {y : β} : sInf T i x y ↔ ∀ R ∈ T, R i x y := by
  simp [_root_.sInf_apply, iInf_apply, iInf_Prop_eq]

/-- The converse of a relation, an involution. -/
def converse {α : Type u} : Rel α α →o Rel α α where
  toFun R x y := R y x
  monotone' _ _ h x y := h y x

instance {α : Type u} : Involution (converse (α := α)) := ⟨fun _ => rfl⟩

section Chain
variable {α : Type u} {b : Rel α α →o Rel α α}

theorem refl_chain (h : ∀ R, Chain b R → (∀ x, R x x) → ∀ x, b R x x) :
    ∀ R, Chain b R → ∀ x, R x x :=
  tower (fun _ hT x => Rel.sInf_apply.2 fun R hR => hT R hR x) h

theorem symm_chain (h : ∀ R, Chain b R → (∀ x y, R x y → R y x) → ∀ x y, b R x y → b R y x) :
    ∀ R, Chain b R → ∀ x y, R x y → R y x :=
  tower (fun _ hT x y hxy => Rel.sInf_apply.2 fun R hR => hT R hR x y (Rel.sInf_apply.1 hxy R hR)) h

theorem trans_chain
    (h : ∀ R, Chain b R → (∀ x y z, R x y → R y z → R x z) →
      ∀ x y z, b R x y → b R y z → b R x z) :
    ∀ R, Chain b R → ∀ x y z, R x y → R y z → R x z :=
  tower (fun _ hT x y z hxy hyz => Rel.sInf_apply.2 fun R hR =>
    hT R hR x y z (Rel.sInf_apply.1 hxy R hR) (Rel.sInf_apply.1 hyz R hR)) h

variable {s : Rel α α →o Rel α α}

/-- Elements of the chain of a symmetrical function are symmetric. -/
theorem symm_symchain (H : Symmetrical converse b s) {R : Rel α α} (hR : Chain b R) {x y : α}
    (h : R x y) : R y x := by
  rw [← invol_chain H hR]; exact h

theorem sym_biff (H : Symmetrical converse b s) {R : Rel α α} (hR : Chain b R) {x y : α} :
    b R x y ↔ s R x y ∧ s R y x := by
  rw [symmetrical_chain H hR]; rfl

/-- Play only half of a symmetric game: the lemma behind the tactic `symmetric`. -/
theorem by_symmetry [H : Symmetrical converse b s] {R : Rel α α} (hR : Chain b R)
    {P : Rel α α → Prop} (hinf : ∀ x y, P x → P y → P (x ⊓ y))
    (hsym : ∀ R', P R' → P (converse R')) (h : P (s R)) : P (b R) := by
  rw [symmetrical_chain H hR]
  exact hinf _ _ h (hsym _ h)

end Chain

end Coinduction
