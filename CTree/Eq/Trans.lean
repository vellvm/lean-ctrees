/- SPDX-License-Identifier: MIT -/
import CTree.Eq.Equ

/-!
# The labelled transition system of choice trees

A tree is *observable* if it is a visible event, a return node, or a `step`. `trans l t u`
descends finitely through `br` and `guard` until an observable node steps:
- `ret v` steps to `stuck`, emitting `val v`;
- `vis e k` steps to any `k x`, emitting `obs e x`;
- `step t` steps to `t`, emitting `tau`.
-/

section
universe u

namespace CTree
open Event (Effect Subeffect)

/-- Labels of the LTS. `val` labels are not statically typed by the return type: typing them makes
lemmas about `bind` awkward to state. -/
inductive Label (E : Effect.{u}) : Type (u + 1)
  | tau
  | obs (e : E.I) (v : E.O e)
  | val {X : Type u} (v : X)

variable {E B : Effect.{u}} {R X Y : Type u}

inductive IsVal : Label.{u} E → Prop
  | val {X : Type u} (x : X) : IsVal (.val x)

theorem isVal_tau : ¬ IsVal (.tau : Label.{u} E) := nofun
theorem isVal_obs {e : E.I} {v : E.O e} : ¬ IsVal (.obs e v : Label.{u} E) := nofun

theorem val_eq_invT {x : X} {y : Y} (h : (Label.val x : Label.{u} E) = .val y) : X = Y := by
  cases h; rfl
theorem val_eq_inv {x y : X} (h : (Label.val x : Label.{u} E) = .val y) : x = y := by
  cases h; rfl
theorem obs_eq_inv {e₁ e₂ : E.I} {v₁ : E.O e₁} {v₂ : E.O e₂}
    (h : (Label.obs e₁ v₁ : Label.{u} E) = .obs e₂ v₂) : e₁ = e₂ ∧ HEq v₁ v₂ := by
  cases h; exact ⟨rfl, .rfl⟩

/-- A transition from a single layer (Rocq `trans_`). -/
inductive HeadStep : Label E → CTreeF E B R (CTree E B R) → CTree E B R → Prop
  | br {c : B.I} (x : B.O c) {k : B.O c → CTree E B R} {l t} :
      HeadStep l (k x).observe t → HeadStep l (.br c k) t
  | guard {t t' : CTree E B R} {l} : HeadStep l t.observe t' → HeadStep l (.guard t) t'
  | step {t : CTree E B R} : HeadStep .tau (.step t) t
  | obs {e : E.I} {k : E.O e → CTree E B R} (x : E.O e) : HeadStep (.obs e x) (.vis e k) (k x)
  | val {r : R} : HeadStep (.val r) (.ret r) .stuck

/-- Strong transitions of a tree. -/
def trans (l : Label E) (t u : CTree E B R) : Prop := HeadStep l t.observe u

theorem trans.br {c : B.I} (x : B.O c) {k : B.O c → CTree E B R} {l t}
    (h : trans l (k x) t) : trans l (.br c k) t := by
  rw [trans, observe_br]; exact .br x h

theorem trans.guard {t t' : CTree E B R} {l} (h : trans l t t') : trans l (.guard t) t' := by
  rw [trans, observe_guard]; exact .guard h

theorem trans.step {t : CTree E B R} : trans .tau (.step t) t := by
  rw [trans, observe_step]; exact .step

theorem trans.obs {e : E.I} {k : E.O e → CTree E B R} (x : E.O e) :
    trans (.obs e x) (.vis e k) (k x) := by
  rw [trans, observe_vis]; exact .obs x

theorem trans.val {r : R} : trans (.val r : Label E) (.ret r : CTree E B R) .stuck := by
  rw [trans, observe_ret]; exact .val

theorem trans_iter {I : Type u} {i : I} {s : I → CTree E B (I ⊕ X)}
    {l : Label E} {u} :
    trans l (.iter s i) u ↔ trans l (s i >>= CTree.iterK s) u := by
  rw [unfold_iter]

theorem trans_iff_headStep {t u : CTree E B R} {l : Label E} :
    trans l t u ↔ HeadStep l t.observe u := Iff.rfl

namespace HeadStep

theorem toTrans {t u : CTree E B R} {l : Label E} (h : HeadStep l t.observe u) :
    trans l t u := h

/-- Induction on the observable layers of a derivation. -/
@[elab_as_elim] theorem induct
    {motive : ∀ l o t, HeadStep (E := E) (B := B) (R := R) l o t → Prop}
    (br : ∀ {c : B.I} (x : B.O c) {k : B.O c → CTree E B R} {l t},
      (h : HeadStep l (k x).observe t) → motive l (k x).observe t h → motive l (.br c k) t (.br x h))
    (guard : ∀ {t t' : CTree E B R} {l},
      (h : HeadStep l t.observe t') → motive l t.observe t' h → motive l (.guard t) t' (.guard h))
    (step : ∀ {t}, motive .tau (.step t) t .step)
    (obs : ∀ {e : E.I} {k : E.O e → CTree E B R} (x : E.O e),
      motive (.obs e x) (.vis e k) (k x) (.obs x))
    (val : ∀ {r}, motive (.val r) (.ret r) .stuck .val)
    {l o t} (d : HeadStep l o t) : motive l o t d := by
  induction d with
  | br x h ih => exact br x h ih
  | guard h ih => exact guard h ih
  | step => exact step
  | obs x => exact obs x
  | val => exact val

end HeadStep

/-- A tree is stuck if it cannot step. -/
def isStuck (t : CTree E B R) : Prop := ∀ l u, ¬ trans l t u

/-! ## Backward reasoning for `trans` -/

section Backward
variable {l : Label E}

theorem trans_ret (x : X) : trans (.val x) (pure x : CTree E B X) .stuck := trans.val

theorem trans_vis {e : E.I} (x : E.O e) (k : E.O e → CTree E B X) :
    trans (.obs e x) (.vis e k) (k x) := trans.obs x

theorem trans_br {c : B.I} {k : B.O c → CTree E B X} {t' : CTree E B X} (x : B.O c)
    (h : trans l (k x) t') : trans l (.br c k) t' := trans.br x h

theorem trans_step (t : CTree E B X) : trans .tau (.step t) t := trans.step

theorem trans_guard {t t' : CTree E B X} (h : trans l t t') : trans l (.guard t) t' := trans.guard h

theorem trans_brS {c : B.I} (k : B.O c → CTree E B X) (x : B.O c) :
    trans .tau (.brS c k) (k x) :=
  trans_br x (trans_step _)

theorem trans_br' {B₁ : Effect.{u}} [B₁ -< B] [LawfulSubeffect B₁ B] {c : B₁.I}
    {k : B₁.O c → CTree E B X} {t' : CTree E B X} (x : B₁.O c) (h : trans l (k x) t') :
    trans l (.br' c k) t' := by
  obtain ⟨y, hy⟩ := LawfulSubeffect.map_surj (E₂ := B) c x
  exact trans_br y (by simpa [hy] using h)

theorem trans_brS' {B₁ : Effect.{u}} [B₁ -< B] [LawfulSubeffect B₁ B] {c : B₁.I}
    (k : B₁.O c → CTree E B X) (x : B₁.O c) : trans .tau (.brS' c k) (k x) :=
  trans_br' x (trans_step _)

theorem trans_vis' {E₁ : Effect.{u}} [E₁ -< E] {e : E₁.I} (k : E₁.O e → CTree E B X)
    (y : E.O (Subeffect.map e).1) :
    trans (.obs (Subeffect.map e).1 y) (.vis' e k) (k ((Subeffect.map e).2 y)) :=
  trans_vis y _

end Backward

/-! ### Bounded branching -/

section BackwardBounded
variable {l : Label E} {t t' u u' : CTree E B X}

section
variable [B2 -< B] [LawfulSubeffect B2 B]
theorem trans_brS2_l : trans .tau (CTree.brS2 t u) t := trans_brS' (B₁ := B2) _ (.up true)
theorem trans_brS2_r : trans .tau (CTree.brS2 t u) u := trans_brS' (B₁ := B2) _ (.up false)
theorem trans_br2_l (h : trans l t t') : trans l (CTree.br2 t u) t' :=
  trans_br' (B₁ := B2) (.up true) h
theorem trans_br2_r (h : trans l u u') : trans l (CTree.br2 t u) u' :=
  trans_br' (B₁ := B2) (.up false) h
end

end BackwardBounded

/-! ## Forward reasoning for `trans` -/

section Forward
variable {l : Label E} {t u : CTree E B X}

theorem trans_ret_inv {x : X} (h : trans l (pure x : CTree E B X) t) : t = .stuck ∧ l = .val x := by
  rw [trans, observe_pure] at h
  cases h; exact ⟨rfl, rfl⟩

theorem trans_vis_inv {e : E.I} {k : E.O e → CTree E B X} (h : trans l (.vis e k) u) :
    ∃ x, u = k x ∧ l = .obs e x := by
  rw [trans, observe_vis] at h
  cases h with | obs x => exact ⟨x, rfl, rfl⟩

theorem trans_br_inv {c : B.I} {k : B.O c → CTree E B X} (h : trans l (.br c k) u) :
    ∃ n, trans l (k n) u := by
  rw [trans, observe_br] at h
  cases h with | br x h => exact ⟨x, h⟩

theorem trans_guard_inv (h : trans l (.guard t) u) : trans l t u := by
  rw [trans, observe_guard] at h
  cases h with | guard h => exact h

theorem trans_step_inv (h : trans l (.step t) u) : u = t ∧ l = .tau := by
  rw [trans, observe_step] at h
  cases h; exact ⟨rfl, rfl⟩

theorem trans_brS_inv {c : B.I} {k : B.O c → CTree E B X} (h : trans l (.brS c k) u) :
    ∃ n, u = k n ∧ l = .tau :=
  let ⟨n, h⟩ := trans_br_inv h; ⟨n, trans_step_inv h⟩

theorem trans_stuck_inv (h : trans l (.stuck : CTree E B X) u) : False := by
  rw [trans, observe_stuck] at h
  cases h

theorem trans_br'_inv {B₁ : Effect.{u}} [B₁ -< B] {c : B₁.I} {k : B₁.O c → CTree E B X}
    (h : trans l (.br' c k) u) : ∃ n, trans l (k n) u :=
  let ⟨_, h⟩ := trans_br_inv h; ⟨_, h⟩

theorem trans_brS'_inv {B₁ : Effect.{u}} [B₁ -< B] {c : B₁.I} {k : B₁.O c → CTree E B X}
    (h : trans l (.brS' c k) u) : ∃ n, u = k n ∧ l = .tau :=
  let ⟨n, h⟩ := trans_br'_inv h; ⟨n, trans_step_inv h⟩

theorem trans_vis'_inv {E₁ : Effect.{u}} [E₁ -< E] {e : E₁.I} {k : E₁.O e → CTree E B X}
    (h : trans l (.vis' e k) u) :
    ∃ y, u = k ((Subeffect.map e).2 y) ∧ l = .obs (Subeffect.map e).1 y :=
  trans_vis_inv h

section Bounded
variable {t t' u : CTree E B X}

theorem trans_br2_inv [B2 -< B] (h : trans l (CTree.br2 t u) t') : trans l t t' ∨ trans l u t' := by
  obtain ⟨⟨_ | _⟩, h⟩ := trans_br'_inv h
  · exact .inr h
  · exact .inl h

theorem trans_brS2_inv [B2 -< B] (h : trans l (CTree.brS2 t u) t') :
    l = .tau ∧ (t' = t ∨ t' = u) := by
  obtain ⟨⟨_ | _⟩, rfl, rfl⟩ := trans_brS'_inv h
  · exact ⟨rfl, .inr rfl⟩
  · exact ⟨rfl, .inl rfl⟩

end Bounded

/-! Inversion rules based on the label -/

theorem HeadStep.val_inv {x : Y} {T : CTreeF E B X (CTree E B X)} {U : CTree E B X}
    (h : HeadStep (.val x) T U) : U = .stuck := by
  generalize hl : (Label.val x : Label E) = l at h
  induction h with
  | br _ _ ih => exact ih hl
  | guard _ ih => exact ih hl
  | step => cases hl
  | obs => cases hl
  | val => rfl

theorem trans_val_inv {x : Y} (h : trans (.val x) t u) : u = .stuck :=
  HeadStep.val_inv h

theorem trans_val_invT {x : Y} (h : trans (.val x) t u) : X = Y := by
  rw [trans] at h
  generalize t.observe = o at h
  generalize hl : (Label.val x : Label E) = l at h
  induction h with
  | br _ _ ih => exact ih hl
  | guard _ ih => exact ih hl
  | step => cases hl
  | obs => cases hl
  | val => exact (val_eq_invT hl).symm

end Forward

/-! ## Stuck processes -/

section Stuck
variable {l : Label E} {t u : CTree E B X}

theorem stuck_isStuck : isStuck (.stuck : CTree E B X) := fun _ _ h => trans_stuck_inv h

theorem br_empty_isStuck {c : B.I} (k : B.O c → CTree E B X) (hc : B.O c → False) :
    isStuck (.br c k) :=
  fun _ _ h => let ⟨n, _⟩ := trans_br_inv h; hc n

theorem spin_gen_isStuck (c : B.I) : isStuck (CTree.spin_gen c : CTree E B X) := by
  intro l u h
  let t : CTree E B X := .spin_gen c
  have ht : t.observe = .br c fun _ => .guard t := observe_spin_gen c
  have no {l o u} (d : HeadStep l o u) : o = t.observe ∨ o = .guard t → False := by
    induction d using HeadStep.induct with
    | br _ _ ih =>
      rintro (e | e)
      · rw [ht] at e; cases e; exact ih (.inr (observe_guard t))
      · cases e
    | guard _ ih =>
      rintro (e | e)
      · rw [ht] at e; cases e
      · cases e; exact ih (.inl rfl)
    | _ =>
      rintro (e | e)
      · rw [ht] at e; cases e
      · cases e
  exact no (trans_iff_headStep.1 h) (.inl rfl)

theorem spin_isStuck : isStuck (CTree.spin : CTree E B X) := by
  intro l u h
  rw [trans_iff_headStep] at h
  generalize he : (CTree.spin : CTree E B X).observe = o at h
  induction h using HeadStep.induct with
  | guard _ ih => rw [observe_spin] at he; cases he; exact ih rfl
  | _ => rw [observe_spin] at he; cases he

theorem spinS_not_isStuck : ¬ isStuck (CTree.spinS : CTree E B X) := fun h =>
  h .tau (.guard .spinS) (by rw [trans, observe_spinS]; exact .step)

end Stuck

/-- Equal observations give exactly the same transitions, including their target syntax. -/
theorem trans_iff_of_observe_eq {t t' v : CTree E B X} {l : Label E}
    (h : t.observe = t'.observe) : trans l t v ↔ trans l t' v := by
  rw [trans, trans, h]

section Bind
variable {l : Label E} {t : CTree E B X} {k : X → CTree E B Y} {u : CTree E B Y}

theorem trans_bind_inv (h : trans l (t >>= k) u) :
    (¬ IsVal l ∧ ∃ t', trans l t t' ∧ u = t' >>= k) ∨
      (∃ x, trans (.val x) t .stuck ∧ trans l (k x) u) := by
  simp only [trans_iff_headStep] at *
  generalize ht : (t >>= k).observe = o at h
  induction h using HeadStep.induct generalizing t with
  | @br c x g l u h ih =>
    rcases observe_bind_br_inv ht with ⟨r, hr, hk⟩ | ⟨g₀, hg, he⟩
    · rw [hr]; exact .inr ⟨r, .val, hk ▸ HeadStep.br x h⟩
    · rw [hg]
      rcases ih (t := g₀ x) (by rw [he x]) with ⟨hl, t', h₁, h₂⟩ | ⟨y, h₁, h₂⟩
      · exact .inl ⟨hl, t', .br x h₁, h₂⟩
      · exact .inr ⟨y, .br x h₁, h₂⟩
  | @guard t₁ t' l h ih =>
    rcases observe_bind_guard_inv ht with ⟨r, hr, hk⟩ | ⟨t₀, hg, rfl⟩
    · rw [hr]; exact .inr ⟨r, .val, hk ▸ HeadStep.guard h⟩
    · rw [hg]
      rcases ih (t := t₀) rfl with ⟨hl, t', h₁, h₂⟩ | ⟨y, h₁, h₂⟩
      · exact .inl ⟨hl, t', .guard h₁, h₂⟩
      · exact .inr ⟨y, .guard h₁, h₂⟩
  | step =>
    rcases observe_bind_step_inv ht with ⟨r, hr, hk⟩ | ⟨t₀, hs, rfl⟩
    · rw [hr]; exact .inr ⟨r, .val, hk ▸ HeadStep.step⟩
    · rw [hs]; exact .inl ⟨isVal_tau, t₀, .step, rfl⟩
  | obs x =>
    rcases observe_bind_vis_inv ht with ⟨r, hr, hk⟩ | ⟨g₀, hv, he⟩
    · rw [hr]; exact .inr ⟨r, .val, hk ▸ HeadStep.obs x⟩
    · rw [hv]; exact .inl ⟨isVal_obs, g₀ x, .obs x, he x⟩
  | val =>
    obtain ⟨r, hr, hk⟩ := observe_bind_ret_inv ht
    rw [hr]; exact .inr ⟨r, .val, hk ▸ HeadStep.val⟩

theorem trans_bind_inv_l (h : trans l (t >>= k) u) : ∃ l' t', trans l' t t' := by
  rcases trans_bind_inv h with ⟨_, t', h, _⟩ | ⟨x, h, _⟩
  · exact ⟨_, _, h⟩
  · exact ⟨_, _, h⟩

theorem trans_bind_l {u : CTree E B X} (hl : ¬ IsVal l) (h : trans l t u) :
    trans l (t >>= k) (u >>= k) := by
  simp only [trans_iff_headStep] at *
  rw [observe_bind]
  generalize t.observe = o at *
  induction h using HeadStep.induct with
  | br x _ ih => exact .br x (by rw [observe_bind]; exact ih hl)
  | guard _ ih => exact .guard (by rw [observe_bind]; exact ih hl)
  | step => exact .step
  | obs x => exact .obs x
  | val => exact absurd (IsVal.val _) hl

theorem trans_bind_r {x : X} (h₁ : trans (.val x) t .stuck) (h₂ : trans l (k x) u) :
    trans l (t >>= k) u := by
  simp only [trans_iff_headStep] at *
  rw [observe_bind]
  generalize t.observe = o at *
  generalize hl : (Label.val x : Label E) = lv at h₁
  generalize (CTree.stuck : CTree E B X) = s at h₁
  induction h₁ using HeadStep.induct with
  | br x _ ih => exact .br x (by rw [observe_bind]; exact ih hl)
  | guard _ ih => exact .guard (by rw [observe_bind]; exact ih hl)
  | step => cases hl
  | obs => cases hl
  | val => cases val_eq_inv hl; exact h₂

theorem isStuck_bind (h : isStuck t) : isStuck (t >>= k) := by
  intro l u hu
  rcases trans_bind_inv_l hu with ⟨l', t', ht'⟩
  exact h l' t' ht'

end Bind

/-! ## Triggers -/

section Trigger
variable {e : E.I} {k : E.O e → CTree.{u} E B Y}

theorem trans_trigger (x : E.O e) : trans (.obs e x) (CTree.trigger e >>= k) (k x) := by
  rw [bind_trigger]; exact trans_vis x k

theorem trans_trigger' (x : E.O e) (t : CTree.{u} E B Y) :
    trans (.obs e x) (CTree.trigger e >>= fun _ => t) t :=
  trans_trigger (k := fun _ => t) x

theorem trans_trigger_inv {l : Label.{u} E} {u : CTree.{u} E B Y}
    (h : trans l (CTree.trigger e >>= k) u) : ∃ x, u = k x ∧ l = .obs e x := by
  rw [bind_trigger] at h; exact trans_vis_inv h

end Trigger

end CTree
