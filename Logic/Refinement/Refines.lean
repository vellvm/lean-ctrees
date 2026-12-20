/- SPDX-License-Identifier: MIT -/

import CTree.Eq.WBisim

/-!
# Refinement of programs by specification trees

A specification is a choice tree whose branches are universal (`forall`, over `A`) or existential
(`exists`, over `B`).
`refines L t s` is a weak simulation of the program `t` by the spec `s` up to the label relation
`L`: the spec answers each transition of `t` through its guards and branches, every universal
branch and one existential branch (← entree-specs `refines`). Without universal branches it is
`wsim L` (`refines_iff_wsim`).
-/

universe u
namespace CTree
open Event (Effect)
open Coinduction

variable {E F C A B : Effect.{u}} {X Y : Type u}

/-- Index of a quantifier branch: `forall` branches are universal, `exists` existential. -/
inductive AltSum (α β : Type u) where
  | forall : α → AltSum α β
  | exists : β → AltSum α β

/-- Sum of a universal and an existential branch effect. Like `⊕ₑ`, with injections named by
quantifier instead of side. -/
@[implicit_reducible]
def altsum (E₁ : Effect.{u}) (E₂ : Effect.{u}) : Effect.{u} where
  I := AltSum E₁.I E₂.I
  O
  | .forall i => E₁.O i
  | .exists i => E₂.O i

@[inherit_doc] infixr:30 " ⊕ₐ " => altsum

unif_hint (E₁ E₂ : Effect.{u}) (T : Type u) (e : E₁.I)  where
  E₁.O e ≟ T ⊢ (E₁ ⊕ₐ E₂).O (.forall e) ≟ T
unif_hint (E₁ E₂ : Effect.{u}) (T : Type u) (e : E₂.I)  where
  E₂.O e ≟ T ⊢ (E₁ ⊕ₐ E₂).O (.exists e) ≟ T

/-- A specification tree over events `E`: `forall` branches over `A` are universal, `exists`
branches over `B` are existential. -/
abbrev Spec (E A B : Effect.{u}) (X : Type u) := CTree E (A ⊕ₐ B) X

/-- One weak answer of a spec node. The flag says whether the answer may stop at this node, and
the label is what the answer has emitted so far. Guards and branches are crossed without
stopping: every universal branch must answer, one existential branch must. A `step` is skipped,
a `vis` or `ret` emits a label accepted by `Λ`, and `Q` holds of the emitted label and the spec
where the answer stops. -/
inductive HeadAnswer (Λ : Label.{u} F → Prop) (Q : Label.{u} F → Spec F A B Y → Prop) :
    Bool → Label.{u} F → CTreeF F (A ⊕ₐ B) Y (Spec F A B Y) → Prop
  | stop {l s} : Q l s → HeadAnswer Λ Q true l s.observe
  | guard {b l s} : HeadAnswer Λ Q false l s.observe → HeadAnswer Λ Q b l (.guard s)
  | all {b l} {a : A.I} {k : A.O a → Spec F A B Y} :
      (∀ x, HeadAnswer Λ Q false l (k x).observe) → HeadAnswer Λ Q b l (.br (.forall a) k)
  | any {b l} {c : B.I} {k : B.O c → Spec F A B Y} (x : B.O c) :
      HeadAnswer Λ Q false l (k x).observe → HeadAnswer Λ Q b l (.br (.exists c) k)
  | step {b l s} : HeadAnswer Λ Q true l s.observe → HeadAnswer Λ Q b l (.step s)
  | obs {b} {e : F.I} {k : F.O e → Spec F A B Y} (y : F.O e) :
      Λ (.obs e y) → HeadAnswer Λ Q true (.obs e y) (k y).observe →
      HeadAnswer Λ Q b .tau (.vis e k)
  | val {b} {r : Y} : Λ (.val r) → Q (.val r) .stuck → HeadAnswer Λ Q b .tau (.ret r)

/-- `answer Λ Q b l s`: the spec `s` has a weak answer, see `HeadAnswer`. -/
def answer (Λ : Label.{u} F → Prop) (Q : Label.{u} F → Spec F A B Y → Prop) (b : Bool)
    (l : Label.{u} F) (s : Spec F A B Y) : Prop := HeadAnswer Λ Q b l s.observe

section Answer
variable {Λ Λ' : Label.{u} F → Prop} {Q Q' : Label.{u} F → Spec F A B Y → Prop} {b : Bool}
  {l : Label.{u} F} {s : Spec F A B Y}

theorem HeadAnswer.mono (hΛ : ∀ l, Λ l → Λ' l) (hQ : ∀ l s, Q l s → Q' l s) {o}
    (h : HeadAnswer Λ Q b l o) : HeadAnswer Λ' Q' b l o := by
  induction h with
  | stop h => exact .stop (hQ _ _ h)
  | guard _ ih => exact .guard ih
  | all _ ih => exact .all ih
  | any x _ ih => exact .any x ih
  | step _ ih => exact .step ih
  | obs y hl _ ih => exact .obs y (hΛ _ hl) ih
  | val hl h => exact .val (hΛ _ hl) (hQ _ _ h)

theorem answer.mono (hΛ : ∀ l, Λ l → Λ' l) (hQ : ∀ l s, Q l s → Q' l s)
    (h : answer Λ Q b l s) : answer Λ' Q' b l s := HeadAnswer.mono hΛ hQ h

theorem HeadAnswer.fresh {o} (h : HeadAnswer Λ Q false l o) : HeadAnswer Λ Q true l o := by
  cases h with
  | guard h => exact .guard h
  | all h => exact .all h
  | any x h => exact .any x h
  | step h => exact .step h
  | obs y hl h => exact .obs y hl h
  | val hl h => exact .val hl h

theorem answer.fresh (h : answer Λ Q false l s) : answer Λ Q true l s := HeadAnswer.fresh h

theorem answer_true_iff : answer Λ Q true l s ↔ Q l s ∨ answer Λ Q false l s := by
  refine ⟨fun h => ?_, fun h => h.elim (fun h => .stop h) answer.fresh⟩
  unfold answer at h ⊢
  generalize ho : s.observe = o at h
  generalize hb : true = b at h
  cases h with
  | stop h => cases observe_inj ho; exact .inl h
  | guard h => exact .inr (.guard h)
  | all h => exact .inr (.all h)
  | any x h => exact .inr (.any x h)
  | step h => exact .inr (.step h)
  | obs y hl h => exact .inr (.obs y hl h)
  | val hl h => exact .inr (.val hl h)
end Answer

/-- One round of refinement: the spec answers each transition `l` of the program with a label
related to `l` by `L`, or by stopping when `L l .tau`. -/
def rs (L : Label.{u} E → Label.{u} F → Prop) :
    Rel (CTree E C X) (Spec F A B Y) →o Rel (CTree E C X) (Spec F A B Y) where
  toFun R t s := ∀ l t', trans l t t' → answer (L l) (fun l' s' => L l l' ∧ R t' s') true .tau s
  monotone' _ _ h _ _ H l t' ht := (H l t' ht).mono (fun _ h => h) fun _ _ hq => ⟨hq.1, h _ _ hq.2⟩

/-- `refines L t s`: the program `t` satisfies the spec `s` up to the label relation `L`. -/
def refines (L : Label.{u} E → Label.{u} F → Prop) : Rel (CTree E C X) (Spec F A B Y) :=
  OrderHom.gfp (rs L)

section Rules
variable {L : Label.{u} E → Label.{u} F → Prop} {t : CTree E C X} {s : Spec F A B Y}

theorem refines_unfold : refines L t s ↔ rs L (refines L) t s :=
  ⟨(rs L).map_gfp.ge t s, b_chain (gfp_chain (rs L)) t s⟩

theorem refines_stuck : refines L (.stuck : CTree E C X) s :=
  refines_unfold.2 fun _ _ h => (trans_stuck_inv h).elim

theorem refines_guard_l (h : refines L t s) : refines L (.guard t) s :=
  refines_unfold.2 fun l t' ht => refines_unfold.1 h l t' (trans_guard_inv ht)

theorem refines_br_l {c : C.I} {k : C.O c → CTree E C X} (h : ∀ x, refines L (k x) s) :
    refines L (.br c k) s :=
  refines_unfold.2 fun l t' ht => let ⟨x, hx⟩ := trans_br_inv ht; refines_unfold.1 (h x) l t' hx

theorem refines_step_l (hL : L .tau .tau) (h : refines L t s) : refines L (.step t) s :=
  refines_unfold.2 fun l t' ht => by
    obtain ⟨rfl, rfl⟩ := trans_step_inv ht
    exact .stop ⟨hL, h⟩

theorem refines_ret {x : X} {y : Y} (hL : L (.val x) (.val y)) :
    refines L (pure x : CTree E C X) (pure y : Spec F A B Y) :=
  refines_unfold.2 fun l t' ht => by
    obtain ⟨rfl, rfl⟩ := trans_ret_inv ht
    unfold answer; rw [observe_pure]
    exact .val hL ⟨hL, refines_stuck⟩

theorem refines_vis {e : E.I} {f : F.I} {k : E.O e → CTree E C X} {k' : F.O f → Spec F A B Y}
    (h : ∀ x, ∃ y, L (.obs e x) (.obs f y) ∧ refines L (k x) (k' y)) :
    refines L (.vis e k) (.vis f k') :=
  refines_unfold.2 fun l t' ht => by
    obtain ⟨x, rfl, rfl⟩ := trans_vis_inv ht
    obtain ⟨y, hl, hr⟩ := h x
    unfold answer; rw [observe_vis]
    exact .obs y hl (.stop ⟨hl, hr⟩)

theorem refines_step_r (h : refines L t s) : refines L t (.step s) :=
  refines_unfold.2 fun l t' ht => by
    unfold answer; rw [observe_step]
    exact .step (refines_unfold.1 h l t' ht)

theorem refines_guard_r (h : refines L t s) : refines L t (.guard s) := by
  revert t s
  coinduction R hR ih
  intro t s h l t' ht
  rcases answer_true_iff.1 (refines_unfold.1 h l t' ht) with ⟨hl, h'⟩ | h'
  · exact .stop ⟨hl, ih h'⟩
  · unfold answer; rw [observe_guard]
    exact .guard (h'.mono (fun _ h => h) fun _ _ hq => ⟨hq.1, gfp_le_chain hR _ _ hq.2⟩)

/-- An existential branch of the spec is chosen by the prover. -/
theorem refines_any {c : B.I} {k : B.O c → Spec F A B Y} (x : B.O c) (h : refines L t (k x)) :
    refines L t (.br (.exists c) k) := by
  revert t
  coinduction R hR ih
  intro t h l t' ht
  rcases answer_true_iff.1 (refines_unfold.1 h l t' ht) with ⟨hl, h'⟩ | h'
  · exact .stop ⟨hl, ih h'⟩
  · unfold answer; rw [observe_br]
    exact .any x (h'.mono (fun _ h => h) fun _ _ hq => ⟨hq.1, gfp_le_chain hR _ _ hq.2⟩)

/-- A silent answer to one transition answers every later transition. -/
theorem HeadAnswer.of_tau (hL : ∀ l l', L l .tau → L l l' → l' = .tau) {l : Label.{u} E}
    {t' : CTree E C X} (hτ : L l .tau) {b l₀ o}
    (h : HeadAnswer (L l) (fun l' (s' : Spec F A B Y) => L l l' ∧ refines L t' s') b l₀ o)
    (hl₀ : l₀ = .tau) {l₂ : Label.{u} E} {t'' : CTree E C X} (ht : trans l₂ t' t'') :
    HeadAnswer (L l₂) (fun l' (s' : Spec F A B Y) => L l₂ l' ∧ refines L t'' s') b l₀ o := by
  induction h with
  | stop hq => subst hl₀; exact refines_unfold.1 hq.2 _ _ ht
  | guard _ ih => exact .guard (ih hl₀)
  | all _ ih => exact .all fun x => ih x hl₀
  | any x _ ih => exact .any x (ih hl₀)
  | step _ ih => exact .step (ih hl₀)
  | obs y hl _ _ => cases hL _ _ hτ hl
  | val hl _ => cases hL _ _ hτ hl

/-- A universal branch of the spec is refined when all its branches are. `hL` says that a
program label answered silently is only answered silently. -/
theorem refines_all (hL : ∀ l l', L l .tau → L l l' → l' = .tau) {a : A.I}
    {k : A.O a → Spec F A B Y} (h : ∀ x, refines L t (k x)) :
    refines L t (.br (.forall a) k) := by
  revert t
  coinduction R hR ih
  intro t h l t' ht
  have hx x := refines_unfold.1 (h x) l t' ht
  by_cases hin : ∀ x, answer (L l) (fun l' s' => L l l' ∧ refines L t' s') false .tau (k x)
  · unfold answer; rw [observe_br]
    exact .all fun x => (hin x).mono (fun _ h => h) fun _ _ hq => ⟨hq.1, gfp_le_chain hR _ _ hq.2⟩
  · obtain ⟨x₀, hx₀⟩ := not_forall.1 hin
    have hτ : L l .tau := ((answer_true_iff.1 (hx x₀)).resolve_right hx₀).1
    exact .stop ⟨hτ, ih fun x => refines_unfold.2 fun l₂ t'' ht₂ =>
      HeadAnswer.of_tau hL hτ (hx x) rfl ht₂⟩
end Rules

/-! Without universal branches, refinement is weak simulation. -/
section Conservative
variable [IsEmpty A.I] {Λ : Label.{u} F → Prop} {Q : Label.{u} F → Spec F A B Y → Prop}

private def WAns (Λ : Label.{u} F → Prop) (Q : Label.{u} F → Spec F A B Y → Prop)
    (l₀ : Label.{u} F) (s : Spec F A B Y) : Prop :=
  ∃ s₁, Relation.ReflTransGen (trans .tau) s s₁ ∧ (Q l₀ s₁ ∨ (l₀ = .tau ∧ ∃ l' s₂ s',
    trans l' s₁ s₂ ∧ Relation.ReflTransGen (trans .tau) s₂ s' ∧ Λ l' ∧ Q l' s'))

private def HAns (Λ : Label.{u} F → Prop) (Q : Label.{u} F → Spec F A B Y → Prop)
    (l₀ : Label.{u} F) (o : CTreeF F (A ⊕ₐ B) Y (Spec F A B Y)) : Prop :=
  ∃ l' s₂, HeadStep l' o s₂ ∧ ((l' = .tau ∧ WAns Λ Q l₀ s₂) ∨
    (l₀ = .tau ∧ Λ l' ∧ ∃ s', Relation.ReflTransGen (trans .tau) s₂ s' ∧ Q l' s'))

private theorem answer_of_trans_tau {b l₀} {s s₂ : Spec F A B Y} (ht : trans .tau s s₂)
    (h : answer Λ Q true l₀ s₂) : answer Λ Q b l₀ s := by
  unfold answer; rw [trans_iff_headStep] at ht
  generalize s.observe = o at ht
  generalize hl : (Label.tau : Label.{u} F) = l at ht
  induction ht generalizing b with
  | @br c x k l u _ ih =>
    rcases c with a | c
    · exact (IsEmpty.false a).elim
    · exact .any x (ih h hl)
  | guard _ ih => exact .guard (ih h hl)
  | step => exact .step h
  | obs => cases hl
  | val => cases hl

private theorem answer_of_taus {l₀} {s s₁ : Spec F A B Y}
    (hs : Relation.ReflTransGen (trans .tau) s s₁) (h : answer Λ Q true l₀ s₁) :
    answer Λ Q true l₀ s := by
  induction hs using Relation.ReflTransGen.head_induction_on with
  | refl => exact h
  | head ht _ ih => exact answer_of_trans_tau ht ih

private theorem answer_of_trans {b l'} {s₁ s₂ s' : Spec F A B Y} (ht : trans l' s₁ s₂)
    (hs : Relation.ReflTransGen (trans .tau) s₂ s') (hΛ : Λ l') (hQ : Q l' s') :
    answer Λ Q b .tau s₁ := by
  unfold answer; rw [trans_iff_headStep] at ht
  generalize s₁.observe = o at ht
  induction ht generalizing b with
  | @br c x k l u _ ih =>
    rcases c with a | c
    · exact (IsEmpty.false a).elim
    · exact .any x (ih hs hΛ hQ)
  | guard _ ih => exact .guard (ih hs hΛ hQ)
  | step => exact .step (answer_of_taus hs (.stop hQ))
  | obs x => exact .obs x hΛ (answer_of_taus hs (.stop hQ))
  | val =>
    rcases Relation.ReflTransGen.cases_head hs with rfl | ⟨_, h, _⟩
    · exact .val hΛ hQ
    · exact (trans_stuck_inv h).elim

omit [IsEmpty A.I] in
private theorem WAns_of_ih {l₀} {s : Spec F A B Y}
    (h : HAns Λ Q l₀ s.observe ∨ (true = true ∧ ∃ s', s'.observe = s.observe ∧ Q l₀ s')) :
    WAns Λ Q l₀ s := by
  rcases h with ⟨l', s₂, ht, ⟨rfl, s₁, hs, h⟩ | ⟨rfl, hΛ, s', hs, hQ⟩⟩ | ⟨_, s', hs, hq⟩
  · exact ⟨s₁, .head ht hs, h⟩
  · exact ⟨s, .refl, .inr ⟨rfl, l', s₂, s', ht, hs, hΛ, hQ⟩⟩
  · obtain rfl := observe_inj hs
    exact ⟨_, .refl, .inl hq⟩

private theorem HeadAnswer.hans {b l₀ o} (h : HeadAnswer Λ Q b l₀ o) :
    HAns Λ Q l₀ o ∨ (b = true ∧ ∃ s, s.observe = o ∧ Q l₀ s) := by
  induction h with
  | stop hq => exact .inr ⟨rfl, _, rfl, hq⟩
  | guard _ ih =>
    obtain ⟨l', s₂, ht, h⟩ := ih.resolve_right (by simp)
    exact .inl ⟨l', s₂, .guard ht, h⟩
  | @all b l a => exact (IsEmpty.false a).elim
  | any x _ ih =>
    obtain ⟨l', s₂, ht, h⟩ := ih.resolve_right (by simp)
    exact .inl ⟨l', s₂, .br (B := A ⊕ₐ B) (c := .exists _) x ht, h⟩
  | step _ ih => exact .inl ⟨.tau, _, .step, .inl ⟨rfl, WAns_of_ih ih⟩⟩
  | obs y hΛ _ ih =>
    obtain ⟨s₁, hs, hq | ⟨h, _⟩⟩ := WAns_of_ih ih
    · exact .inl ⟨_, _, .obs y, .inr ⟨rfl, hΛ, s₁, hs, hq⟩⟩
    · cases h
  | val hΛ hq => exact .inl ⟨_, _, .val, .inr ⟨rfl, hΛ, _, .refl, hq⟩⟩

theorem rs_iff_ws {L : Label.{u} E → Label.{u} F → Prop} {R : Rel (CTree E C X) (Spec F A B Y)}
    {t : CTree E C X} {s : Spec F A B Y} : rs L R t s ↔ ws L R t s := by
  refine forall₃_congr fun l t' _ => ⟨fun h => ?_, ?_⟩
  · obtain ⟨s₁, hs, hq | ⟨_, l', s₂, s', ht, hs', _, hl, hr⟩⟩ :=
      WAns_of_ih (h.hans.imp_right fun h => ⟨rfl, h.2⟩)
    · exact ⟨s₁, hs, .inl hq⟩
    · exact ⟨s₁, hs, .inr ⟨l', s₂, s', ht, hs', hr, hl⟩⟩
  · rintro ⟨s₁, hs, hq | ⟨l', s₂, s', ht, hs', hr, hl⟩⟩
    · exact answer_of_taus hs (.stop hq)
    · exact answer_of_taus hs (answer_of_trans ht hs' hl ⟨hl, hr⟩)

theorem refines_iff_wsim {L : Label.{u} E → Label.{u} F → Prop} {t : CTree E C X}
    {s : Spec F A B Y} : refines L t s ↔ wsim L t s := by
  have : (rs L : Rel (CTree E C X) (Spec F A B Y) →o _) = ws L :=
    OrderHom.ext _ _ (funext fun R => funext fun t => funext fun s => propext rs_iff_ws)
  rw [refines, wsim, this]
end Conservative

end CTree
