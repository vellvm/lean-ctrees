/- SPDX-License-Identifier: MIT -/

import CTree.Eq.SBisim
import Logic.WP.EffectWP
import Mathlib.Order.FixedPoints

/-!
# Demonic weakest preconditions of choice trees

`DWP θ t Q s`: run from state `s`, the tree `t` terminates and every result satisfies `Q`, for
every answer of its events allowed by `θ` and every resolution of its choices (total
correctness). `DWLP θ t Q s`: every result of `t` satisfies `Q`; divergence is allowed (partial
correctness).

Both are read on the transitions of `t` (`trans`), so `guard` and `br` are transparent and
strongly bisimilar trees have the same preconditions (`DWP.of_sbisim`). They are fixed points of
the one-step precondition `StepWP`: `DWP` the least one, where `t` must be able to move, and `DWLP`
the greatest one. A branch merges the events of its children, so the rules for `br`, `bind` and
`iter` need conjunctive (demonic) events.
-/

universe u v w

namespace CTree
open Event (Effect)
open EffectWP (wp_mono)

variable {E C : Effect.{u}} {X Y I : Type u} {θ : EffectWP.{u, w} E}

/-- The precondition of the transitions of `t` from `s`, given the precondition `W` of their
targets: `t` can move unless `div` holds, its returns satisfy `Q`, its silent transitions lead to
`W`, and each event it can perform guarantees `W` after every transition that answers it. -/
def StepWP (div : Prop) (θ : EffectWP.{u, w} E) (Q : θ.Post X)
    (W : CTree E C X → θ.State → Prop) (t : CTree E C X) (s : θ.State) : Prop :=
  (div ∨ ∃ l u, trans l t u) ∧
    (∀ (x : X) u, trans (.val x) t u → Q x s) ∧
    (∀ u, trans .tau t u → W u s) ∧
    ∀ e, (∃ (o : E.O e) (u : CTree E C X), trans (.obs e o) t u) →
      θ.wp e (fun o s' => ∀ u, trans (.obs e o) t u → W u s') s

section StepWP
variable {div div' : Prop} {Q Q' : θ.Post X} {W W' : CTree E C X → θ.State → Prop}
  {t t' : CTree E C X} {s : θ.State}

theorem StepWP.mono [θ.Monotonic] (hd : div → div') (hQ : ∀ x s, Q x s → Q' x s)
    (hW : ∀ t s, W t s → W' t s) (h : StepWP div θ Q W t s) : StepWP div' θ Q' W' t s :=
  ⟨h.1.imp_left hd, fun x u ht => hQ _ _ (h.2.1 x u ht), fun u ht => hW _ _ (h.2.2.1 u ht),
    fun e he => wp_mono (fun _ _ h u hu => hW _ _ (h u hu)) (h.2.2.2 e he)⟩

/-- `StepWP` only depends on the transitions of the tree. -/
theorem StepWP.congr (h : ∀ l u, trans l t u ↔ trans l t' u) :
    StepWP div θ Q W t s ↔ StepWP div θ Q W t' s := by
  simp only [StepWP, h]

/-- Merge the preconditions of the sources of an event: a conjunctive event guarantees what each
source that performs it guarantees. -/
private theorem wp_union [θ.Monotonic] [θ.Conjunctive] {e : E.I} {Z : Type u} {ι : Sort v}
    {T : ι → E.O e → Z → Prop} {W : Z → θ.State → Prop} (h₀ : ∃ i o u, T i o u)
    (h : ∀ i, (∃ o u, T i o u) → θ.wp e (fun o s' => ∀ u, T i o u → W u s') s) :
    θ.wp e (fun o s' => ∀ i u, T i o u → W u s') s := by
  obtain ⟨i₀, h₀⟩ := h₀
  refine EffectWP.wp_forall i₀ fun i => ?_
  by_cases hi : ∃ o u, T i o u
  · exact h i hi
  · exact wp_mono (fun o _ _ u hu => absurd ⟨o, u, hu⟩ hi) (h i₀ h₀)

/-- A branch is safe when its children are, if its events are conjunctive. -/
theorem StepWP.br [θ.Monotonic] [θ.Conjunctive] {c : C.I} {k : C.O c → CTree E C X}
    (hc : div ∨ Nonempty (C.O c)) (h : ∀ x, StepWP div θ Q W (k x) s) :
    StepWP div θ Q W (.br c k) s := by
  refine ⟨?_, fun y u ht => ?_, fun u ht => ?_, fun e ⟨o, u, ht⟩ => ?_⟩
  · rcases hc with hd | hne
    · exact .inl hd
    · obtain ⟨x⟩ := hne
      exact (h x).1.imp_right fun ⟨l, u, ht⟩ => ⟨l, u, trans.br x ht⟩
  · obtain ⟨x, ht⟩ := trans_br_inv ht; exact (h x).2.1 y u ht
  · obtain ⟨x, ht⟩ := trans_br_inv ht; exact (h x).2.2.1 u ht
  · obtain ⟨x₀, ht⟩ := trans_br_inv ht
    refine wp_mono (fun o s' h u hu => ?_) (wp_union (T := fun x o u => trans (.obs e o) (k x) u)
      ⟨x₀, o, u, ht⟩ fun x hx => (h x).2.2.2 e hx)
    obtain ⟨x, hu⟩ := trans_br_inv hu
    exact h x u hu

/-- `StepWP` transfers along strong bisimulation. -/
theorem StepWP.of_sbisim [θ.Monotonic] (hb : sbisim Eq t t') (h : StepWP div θ Q W t s) :
    StepWP div θ Q (fun u' s => ∃ u, sbisim Eq u u' ∧ W u s) t' s := by
  obtain ⟨fwd, bwd⟩ := sbisim_unfold.1 hb
  refine ⟨h.1.imp_right ?_, ?_, ?_, ?_⟩
  · rintro ⟨l, u, ht⟩
    obtain ⟨l', u', ht', _⟩ := fwd l u ht
    exact ⟨l', u', ht'⟩
  · intro x u' ht'
    obtain ⟨_, u, ht, _, rfl⟩ := bwd _ u' ht'
    exact h.2.1 x u ht
  · intro u' ht'
    obtain ⟨_, u, ht, hu, rfl⟩ := bwd _ u' ht'
    exact ⟨u, hu, h.2.2.1 u ht⟩
  · rintro e ⟨o, u', ht'⟩
    obtain ⟨_, u, ht, _, rfl⟩ := bwd _ u' ht'
    refine wp_mono (fun o s' hW u' hu' => ?_) (h.2.2.2 e ⟨o, u, ht⟩)
    obtain ⟨_, u, hu, hb, rfl⟩ := bwd _ u' hu'
    exact ⟨u, hb, hW u hu⟩

end StepWP

/-- `StepWP` at a tree, as a monotone map on preconditions of trees. -/
def wpF (div : Prop) (θ : EffectWP.{u, w} E) [θ.Monotonic] (Q : θ.Post X) :
    (CTree E C X → θ.State → Prop) →o (CTree E C X → θ.State → Prop) where
  toFun W t s := StepWP div θ Q W t s
  monotone' _ _ hW _ _ h := h.mono id (fun _ _ => id) hW

/-- Total correctness: the least fixed point of `wpF False`. -/
def DWP (θ : EffectWP.{u, w} E) [θ.Monotonic] (t : CTree E C X) (Q : θ.Post X) : θ.Pre :=
  OrderHom.lfp (wpF False θ Q) t

/-- Partial correctness: the greatest fixed point of `wpF True`. -/
def DWLP (θ : EffectWP.{u, w} E) [θ.Monotonic] (t : CTree E C X) (Q : θ.Post X) : θ.Pre :=
  OrderHom.gfp (wpF True θ Q) t

variable [θ.Monotonic] {Q Q' Q₁ Q₂ : θ.Post X} {t t' : CTree E C X} {s : θ.State}

/-! ## Total correctness -/

namespace DWP

theorem unfold : DWP θ t Q s ↔ StepWP False θ Q (fun t s => DWP θ t Q s) t s :=
  Iff.of_eq (congrFun (congrFun (wpF False θ Q).map_lfp t) s).symm

/-- Induction on total correctness: `P` holds of every tree and state where `StepWP` holds with
`P` for the targets. -/
theorem induction {P : CTree E C X → θ.State → Prop}
    (hP : ∀ t s, StepWP False θ Q P t s → P t s) (h : DWP θ t Q s) : P t s :=
  OrderHom.lfp_le (wpF False θ Q) (a := P) hP t s h

/-- `DWP` only depends on the transitions of the tree. -/
theorem congr (h : ∀ l u, trans l t u ↔ trans l t' u) : DWP θ t Q s ↔ DWP θ t' Q s :=
  unfold.trans ((StepWP.congr h).trans unfold.symm)

theorem of_sbisim (hb : sbisim Eq t t') (h : DWP θ t Q s) : DWP θ t' Q s := by
  refine h.induction (P := fun t s => ∀ t', sbisim Eq t t' → DWP θ t' Q s)
    (fun t s h t' hb => ?_) t' hb
  exact unfold.2 ((h.of_sbisim hb).mono id (fun _ _ => id) fun _ _ ⟨u, hu, h⟩ => h _ hu)

theorem exists_trans (h : DWP θ t Q s) : ∃ l u, trans l t u := (unfold.1 h).1.resolve_left id

theorem not_of_isStuck (ht : isStuck t) : ¬ DWP θ t Q s := fun h =>
  let ⟨l, u, h⟩ := exists_trans h; ht l u h

theorem ret_iff {x : X} : DWP θ (pure x : CTree E C X) Q s ↔ Q x s := by
  refine ⟨fun h => (unfold.1 h).2.1 x _ (trans_ret x), fun h => unfold.2 ⟨.inr ⟨_, _, trans_ret x⟩,
    fun y u ht => ?_, fun u ht => ?_, fun e ⟨o, u, ht⟩ => ?_⟩⟩
  · obtain ⟨_, hl⟩ := trans_ret_inv ht; cases val_eq_inv hl; exact h
  · cases (trans_ret_inv ht).2
  · cases (trans_ret_inv ht).2

theorem step_iff : DWP θ t.step Q s ↔ DWP θ t Q s := by
  refine ⟨fun h => (unfold.1 h).2.2.1 t trans.step, fun h => unfold.2 ⟨.inr ⟨_, _, trans.step⟩,
    fun y u ht => ?_, fun u ht => ?_, fun e ⟨o, u, ht⟩ => ?_⟩⟩
  · cases (trans_step_inv ht).2
  · obtain ⟨rfl, -⟩ := trans_step_inv ht; exact h
  · cases (trans_step_inv ht).2

theorem guard_iff : DWP θ t.guard Q s ↔ DWP θ t Q s :=
  congr fun _ _ => ⟨trans_guard_inv, trans.guard⟩

theorem vis_iff [θ.ExcludedMiracle] {e : E.I} {k : E.O e → CTree E C X} :
    DWP θ (.vis e k) Q s ↔ θ.wp e (fun o s' => DWP θ (k o) Q s') s := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨l, u, ht⟩ := exists_trans h
    obtain ⟨o, -, -⟩ := trans_vis_inv ht
    exact wp_mono (fun o _ h => h _ (trans.obs o)) ((unfold.1 h).2.2.2 e ⟨o, _, trans.obs o⟩)
  · have ⟨o⟩ : Nonempty (E.O e) := Classical.byContradiction fun hn =>
      EffectWP.not_wp_false e s (wp_mono (fun o _ _ => hn ⟨o⟩) h)
    refine unfold.2 ⟨.inr ⟨_, _, trans.obs o⟩, fun y u ht => ?_, fun u ht => ?_,
      fun e' ⟨o', u, ht⟩ => ?_⟩
    · obtain ⟨_, -, hl⟩ := trans_vis_inv ht; cases hl
    · obtain ⟨_, -, hl⟩ := trans_vis_inv ht; cases hl
    · obtain ⟨_, -, hl⟩ := trans_vis_inv ht
      cases hl
      refine wp_mono (fun o _ h u hu => ?_) h
      obtain ⟨_, rfl, hl⟩ := trans_vis_inv hu
      cases hl
      exact h

theorem br [θ.Conjunctive] {c : C.I} {k : C.O c → CTree E C X} (hc : Nonempty (C.O c))
    (h : ∀ x, DWP θ (k x) Q s) : DWP θ (.br c k) Q s :=
  unfold.2 (StepWP.br (.inr hc) fun x => unfold.1 (h x))

theorem mono (h : DWP θ t Q s) (hQ : ∀ x s, Q x s → Q' x s) : DWP θ t Q' s :=
  h.induction (P := fun t s => DWP θ t Q' s) fun _ _ h => unfold.2 (h.mono id hQ fun _ _ => id)

theorem bind [θ.Conjunctive] {k : X → CTree E C Y} {Q₂ : θ.Post Y} (h : DWP θ t Q₁ s)
    (hk : ∀ x s', Q₁ x s' → DWP θ (k x) Q₂ s') : DWP θ (t >>= k) Q₂ s := by
  refine h.induction (P := fun t s => DWP θ (t >>= k) Q₂ s) fun t s h => unfold.2 ?_
  have hk' x (hx : trans (.val x) t .stuck) := unfold.1 (hk x s (h.2.1 x _ hx))
  refine ⟨.inr ?_, fun y u ht => ?_, fun u ht => ?_, fun e ⟨o, u, ht⟩ => ?_⟩
  · obtain ⟨l, u, ht⟩ := h.1.resolve_left id
    by_cases hl : IsVal l
    · cases hl with | val y =>
      obtain rfl := trans_val_invT ht
      obtain rfl := trans_val_inv ht
      obtain ⟨l', u', ht'⟩ := (hk' y ht).1.resolve_left id
      exact ⟨l', u', trans_bind_r ht ht'⟩
    · exact ⟨l, _, trans_bind_l hl ht⟩
  · rcases trans_bind_inv ht with ⟨hl, -⟩ | ⟨x, hx, ht⟩
    · exact absurd (.val y) hl
    · exact (hk' x hx).2.1 y u ht
  · rcases trans_bind_inv ht with ⟨-, t', ht', rfl⟩ | ⟨x, hx, ht⟩
    · exact h.2.2.1 t' ht'
    · exact (hk' x hx).2.2.1 u ht
  · refine wp_mono (fun o s' h u hu => ?_) (wp_union (ι := Option {x // trans (.val x) t .stuck})
      (T := fun i o u => match i with
        | none => ∃ t', trans (.obs e o) t t' ∧ u = t' >>= k
        | some x => trans (.obs e o) (k x.1) u)
      (W := fun u s => DWP θ u Q₂ s) ?_ fun i hi => ?_)
    · rcases trans_bind_inv hu with ⟨-, t', ht', rfl⟩ | ⟨x, hx, ht⟩
      · exact h none _ ⟨t', ht', rfl⟩
      · exact h (some ⟨x, hx⟩) u ht
    · rcases trans_bind_inv ht with ⟨-, t', ht', rfl⟩ | ⟨x, hx, ht⟩
      · exact ⟨none, o, _, t', ht', rfl⟩
      · exact ⟨some ⟨x, hx⟩, o, u, ht⟩
    · cases i with
      | none =>
        obtain ⟨o, -, t', ht, -⟩ := hi
        exact wp_mono (fun _ _ h u ⟨t', ht, hu⟩ => hu ▸ h t' ht) (h.2.2.2 e ⟨o, t', ht⟩)
      | some x => exact (hk' x.1 x.2).2.2.2 e hi

theorem and_iff [θ.Conjunctive] :
    DWP θ t (fun x s' => Q₁ x s' ∧ Q₂ x s') s ↔ DWP θ t Q₁ s ∧ DWP θ t Q₂ s := by
  refine ⟨fun h => ⟨h.mono fun _ _ h => h.1, h.mono fun _ _ h => h.2⟩, fun ⟨h₁, h₂⟩ => ?_⟩
  refine h₁.induction (P := fun t s => DWP θ t Q₂ s → DWP θ t _ s)
    (fun t s h h₂ => unfold.2 ?_) h₂
  have h₂ := unfold.1 h₂
  exact ⟨h.1, fun x u ht => ⟨h.2.1 x u ht, h₂.2.1 x u ht⟩, fun u ht => h.2.2.1 u ht (h₂.2.2.1 u ht),
    fun e he => wp_mono (fun _ _ h u hu => h.1 u hu (h.2 u hu))
      (EffectWP.wp_and (h.2.2.2 e he) (h₂.2.2.2 e he))⟩

/-- A totally correct tree has a result. -/
theorem exists_post [θ.ExcludedMiracle] (h : DWP θ t Q s) : ∃ x s', Q x s' := by
  refine h.induction (P := fun _ _ => ∃ x s', Q x s') fun t s h => ?_
  obtain ⟨l, u, ht⟩ := h.1.resolve_left id
  cases l with
  | tau => exact h.2.2.1 u ht
  | val y =>
    obtain rfl := trans_val_invT ht
    exact ⟨y, s, h.2.1 y u ht⟩
  | obs e o =>
    exact Classical.byContradiction fun hn => EffectWP.not_wp_false e s
      (wp_mono (fun o _ h' => let ⟨_, hu⟩ := trans_obs_all ht o; hn (h' _ hu))
        (h.2.2.2 e ⟨o, u, ht⟩))

/-- Loops: `body` keeps an invariant `inv` and decreases a well-founded variant `r` on each turn. -/
theorem iter [θ.Conjunctive] {body : I → CTree E C (I ⊕ X)} {inv : I → θ.State → Prop}
    {r : I × θ.State → I × θ.State → Prop} (hr : WellFounded r)
    (hbody : ∀ i s, inv i s →
      DWP θ (body i) (Sum.elim (fun j s' => inv j s' ∧ r (j, s') (i, s)) Q) s)
    {i : I} (hi : inv i s) : DWP θ (CTree.iter body i) Q s := by
  suffices ∀ p : I × θ.State, inv p.1 p.2 → DWP θ (CTree.iter body p.1) Q p.2 from this (i, s) hi
  intro p
  induction p using hr.induction with
  | _ p ih =>
    intro hp
    rw [unfold_iter]
    refine (hbody p.1 p.2 hp).bind fun y s' hy => ?_
    cases y with
    | inl j => exact guard_iff.2 (ih (j, s') hy.2 hy.1)
    | inr x => exact ret_iff.2 hy

end DWP

/-! ## Partial correctness -/

namespace DWLP

theorem unfold : DWLP θ t Q s ↔ StepWP True θ Q (fun t s => DWLP θ t Q s) t s :=
  Iff.of_eq (congrFun (congrFun (wpF True θ Q).map_gfp t) s).symm

/-- Coinduction: `DWLP` holds wherever an invariant `P` holds that `StepWP` preserves. -/
theorem coinduction (P : CTree E C X → θ.State → Prop)
    (hP : ∀ t s, P t s → StepWP True θ Q P t s) (h : P t s) : DWLP θ t Q s :=
  OrderHom.le_gfp (wpF True θ Q) (a := P) hP t s h

theorem congr (h : ∀ l u, trans l t u ↔ trans l t' u) : DWLP θ t Q s ↔ DWLP θ t' Q s :=
  unfold.trans ((StepWP.congr h).trans unfold.symm)

theorem of_sbisim (hb : sbisim Eq t t') (h : DWLP θ t Q s) : DWLP θ t' Q s :=
  coinduction (fun u' s => ∃ u, sbisim Eq u u' ∧ DWLP θ u Q s)
    (fun _ _ ⟨_, hb, h⟩ => (unfold.1 h).of_sbisim hb) ⟨t, hb, h⟩

theorem of_isStuck (ht : isStuck t) : DWLP θ t Q s :=
  unfold.2 ⟨.inl trivial, fun _ _ h => (ht _ _ h).elim, fun _ h => (ht _ _ h).elim,
    fun _ ⟨_, _, h⟩ => (ht _ _ h).elim⟩

theorem ret_iff {x : X} : DWLP θ (pure x : CTree E C X) Q s ↔ Q x s := by
  refine ⟨fun h => (unfold.1 h).2.1 x _ (trans_ret x), fun h => unfold.2 ⟨.inl trivial,
    fun y u ht => ?_, fun u ht => ?_, fun e ⟨o, u, ht⟩ => ?_⟩⟩
  · obtain ⟨_, hl⟩ := trans_ret_inv ht; cases val_eq_inv hl; exact h
  · cases (trans_ret_inv ht).2
  · cases (trans_ret_inv ht).2

theorem step_iff : DWLP θ t.step Q s ↔ DWLP θ t Q s := by
  refine ⟨fun h => (unfold.1 h).2.2.1 t trans.step, fun h => unfold.2 ⟨.inl trivial,
    fun y u ht => ?_, fun u ht => ?_, fun e ⟨o, u, ht⟩ => ?_⟩⟩
  · cases (trans_step_inv ht).2
  · obtain ⟨rfl, -⟩ := trans_step_inv ht; exact h
  · cases (trans_step_inv ht).2

theorem guard_iff : DWLP θ t.guard Q s ↔ DWLP θ t Q s :=
  congr fun _ _ => ⟨trans_guard_inv, trans.guard⟩

/-- `vis` with an event that has an answer: without answers, `vis e k` cannot move. -/
theorem vis_iff {e : E.I} {k : E.O e → CTree E C X} (hne : Nonempty (E.O e)) :
    DWLP θ (.vis e k) Q s ↔ θ.wp e (fun o s' => DWLP θ (k o) Q s') s := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨o⟩ := hne
    exact wp_mono (fun o _ h => h _ (trans.obs o)) ((unfold.1 h).2.2.2 e ⟨o, _, trans.obs o⟩)
  · refine unfold.2 ⟨.inl trivial, fun y u ht => ?_, fun u ht => ?_, fun e' ⟨o', u, ht⟩ => ?_⟩
    · obtain ⟨_, -, hl⟩ := trans_vis_inv ht; cases hl
    · obtain ⟨_, -, hl⟩ := trans_vis_inv ht; cases hl
    · obtain ⟨_, -, hl⟩ := trans_vis_inv ht
      cases hl
      refine wp_mono (fun o _ h u hu => ?_) h
      obtain ⟨_, rfl, hl⟩ := trans_vis_inv hu
      cases hl
      exact h

theorem br [θ.Conjunctive] {c : C.I} {k : C.O c → CTree E C X} (h : ∀ x, DWLP θ (k x) Q s) :
    DWLP θ (.br c k) Q s :=
  unfold.2 (StepWP.br (.inl trivial) fun x => unfold.1 (h x))

theorem mono (h : DWLP θ t Q s) (hQ : ∀ x s, Q x s → Q' x s) : DWLP θ t Q' s :=
  coinduction (fun t s => DWLP θ t Q s) (fun _ _ h => (unfold.1 h).mono id hQ fun _ _ => id) h

theorem bind [θ.Conjunctive] {k : X → CTree E C Y} {Q₂ : θ.Post Y} (h : DWLP θ t Q₁ s)
    (hk : ∀ x s', Q₁ x s' → DWLP θ (k x) Q₂ s') : DWLP θ (t >>= k) Q₂ s := by
  refine coinduction (fun u s => (∃ t, u = t >>= k ∧ DWLP θ t Q₁ s) ∨ DWLP θ u Q₂ s)
    (fun u s h => ?_) (.inl ⟨t, rfl, h⟩)
  rcases h with ⟨t, rfl, h⟩ | h
  · have h := unfold.1 h
    have hk' x (hx : trans (.val x) t .stuck) := unfold.1 (hk x s (h.2.1 x _ hx))
    refine ⟨.inl trivial, fun y u ht => ?_, fun u ht => ?_, fun e ⟨o, u, ht⟩ => ?_⟩
    · rcases trans_bind_inv ht with ⟨hl, -⟩ | ⟨x, hx, ht⟩
      · exact absurd (.val y) hl
      · exact (hk' x hx).2.1 y u ht
    · rcases trans_bind_inv ht with ⟨-, t', ht', rfl⟩ | ⟨x, hx, ht⟩
      · exact .inl ⟨t', rfl, h.2.2.1 t' ht'⟩
      · exact .inr ((hk' x hx).2.2.1 u ht)
    · refine wp_mono (fun o s' h u hu => ?_) (wp_union (ι := Option {x // trans (.val x) t .stuck})
        (T := fun i o u => match i with
          | none => ∃ t', trans (.obs e o) t t' ∧ u = t' >>= k
          | some x => trans (.obs e o) (k x.1) u)
        (W := fun u s => (∃ t, u = t >>= k ∧ DWLP θ t Q₁ s) ∨ DWLP θ u Q₂ s) ?_ fun i hi => ?_)
      · rcases trans_bind_inv hu with ⟨-, t', ht', rfl⟩ | ⟨x, hx, ht⟩
        · exact h none _ ⟨t', ht', rfl⟩
        · exact h (some ⟨x, hx⟩) u ht
      · rcases trans_bind_inv ht with ⟨-, t', ht', rfl⟩ | ⟨x, hx, ht⟩
        · exact ⟨none, o, _, t', ht', rfl⟩
        · exact ⟨some ⟨x, hx⟩, o, u, ht⟩
      · cases i with
        | none =>
          obtain ⟨o, -, t', ht, -⟩ := hi
          exact wp_mono (fun _ _ h u ⟨t', ht, hu⟩ => .inl ⟨t', hu, h t' ht⟩) (h.2.2.2 e ⟨o, t', ht⟩)
        | some x => exact wp_mono (fun _ _ h u hu => .inr (h u hu)) ((hk' x.1 x.2).2.2.2 e hi)
  · exact (unfold.1 h).mono id (fun _ _ => id) fun _ _ => .inr

theorem and_iff [θ.Conjunctive] :
    DWLP θ t (fun x s' => Q₁ x s' ∧ Q₂ x s') s ↔ DWLP θ t Q₁ s ∧ DWLP θ t Q₂ s := by
  refine ⟨fun h => ⟨h.mono fun _ _ h => h.1, h.mono fun _ _ h => h.2⟩, fun h => ?_⟩
  refine coinduction (fun t s => DWLP θ t Q₁ s ∧ DWLP θ t Q₂ s) (fun t s ⟨h₁, h₂⟩ => ?_) h
  have h₁ := unfold.1 h₁
  have h₂ := unfold.1 h₂
  exact ⟨.inl trivial, fun x u ht => ⟨h₁.2.1 x u ht, h₂.2.1 x u ht⟩,
    fun u ht => ⟨h₁.2.2.1 u ht, h₂.2.2.1 u ht⟩,
    fun e he => wp_mono (fun _ _ h u hu => ⟨h.1 u hu, h.2 u hu⟩)
      (EffectWP.wp_and (h₁.2.2.2 e he) (h₂.2.2.2 e he))⟩

end DWLP

/-! ### Loops for partial correctness

A transition of `t >>= iterK body` comes from `t`, from an exit value of `t`, or from the next turn
`body j` when `t` returns `inl j`; turns that return at once chain. -/

/-- How a transition of `t >>= iterK body` arises. -/
private inductive IterTrans (body : I → CTree E C (I ⊕ X)) (l : Label E) (u : CTree E C X) :
    CTree E C (I ⊕ X) → Prop
  | step {t t' : CTree E C (I ⊕ X)} : ¬ IsVal l → trans l t t' → u = t' >>= CTree.iterK body →
      IterTrans body l u t
  | exit {t : CTree E C (I ⊕ X)} {x : X} : trans (.val (.inr x : I ⊕ X)) t .stuck → l = .val x →
      IterTrans body l u t
  | next {t : CTree E C (I ⊕ X)} {j : I} : trans (.val (.inl j : I ⊕ X)) t .stuck →
      IterTrans body l u (body j) →
      IterTrans body l u t

private theorem IterTrans.lift {body : I → CTree E C (I ⊕ X)} {l : Label E} {u : CTree E C X}
    {t₁ t₂ : CTree E C (I ⊕ X)} (hl : ∀ l v, trans l t₁ v → trans l t₂ v)
    (h : IterTrans body l u t₁) : IterTrans body l u t₂ := by
  cases h with
  | step hv ht hu => exact .step hv (hl _ _ ht) hu
  | exit ht hx => exact .exit (hl _ _ ht) hx
  | next ht h => exact .next (hl _ _ ht) h

private theorem trans_iterK_inv {body : I → CTree E C (I ⊕ X)} {t : CTree E C (I ⊕ X)}
    {l : Label E} {u : CTree E C X} (h : trans l (t >>= CTree.iterK body) u) :
    IterTrans body l u t := by
  unfold trans at h
  generalize ht : (t >>= CTree.iterK body).observe = o at h
  induction h generalizing t with
  | @br c x g l u h ih =>
    rcases observe_bind_br_inv ht with ⟨r, -, hk⟩ | ⟨g₀, hg, he⟩
    · cases r <;> simp [CTree.iterK] at hk
    · exact (ih (t := g₀ x) (by rw [he x])).lift fun _ _ h => by
        unfold trans; rw [hg]; exact .br x h
  | @guard t₁ t' l h ih =>
    rcases observe_bind_guard_inv ht with ⟨r, hr, hk⟩ | ⟨t₀, hg, rfl⟩
    · cases r with
      | inl j =>
        simp only [CTree.iterK, observe_guard, CTreeF.guard.injEq] at hk
        subst hk
        exact .next (by unfold trans; rw [hr]; exact .val) (ih (observe_iter body j).symm)
      | inr x => simp [CTree.iterK] at hk
    · exact (ih (t := t₀) rfl).lift fun _ _ h => by unfold trans; rw [hg]; exact .guard h
  | step =>
    rcases observe_bind_step_inv ht with ⟨r, -, hk⟩ | ⟨t₀, hs, rfl⟩
    · cases r <;> simp [CTree.iterK] at hk
    · exact .step isVal_tau (by unfold trans; rw [hs]; exact .step) rfl
  | obs x =>
    rcases observe_bind_vis_inv ht with ⟨r, -, hk⟩ | ⟨g₀, hv, he⟩
    · cases r <;> simp [CTree.iterK] at hk
    · exact .step isVal_obs (by unfold trans; rw [hv]; exact .obs x) (he x)
  | val =>
    obtain ⟨r, hr, hk⟩ := observe_bind_ret_inv ht
    cases r with
    | inl j => simp [CTree.iterK] at hk
    | inr x =>
      simp only [CTree.iterK, observe_ret, CTreeF.ret.injEq] at hk
      subst hk
      exact .exit (by unfold trans; rw [hr]; exact .val) rfl

/-- The source of a transition of `t >>= iterK body` when each turn keeps an invariant. -/
private theorem IterTrans.source {body : I → CTree E C (I ⊕ X)} {inv : I → θ.State → Prop}
    (hbody : ∀ i s, inv i s → DWLP θ (body i) (Sum.elim inv Q) s) {l : Label E}
    {u : CTree E C X} {t : CTree E C (I ⊕ X)} (h : IterTrans body l u t)
    (hd : DWLP θ t (Sum.elim inv Q) s) :
    (∃ x, l = .val x ∧ Q x s) ∨ (¬ IsVal l ∧ ∃ t₂ t', DWLP θ t₂ (Sum.elim inv Q) s ∧
      trans l t₂ t' ∧ u = t' >>= CTree.iterK body) := by
  induction h with
  | step hv ht hu => exact .inr ⟨hv, _, _, hd, ht, hu⟩
  | exit ht hx => exact .inl ⟨_, hx, (DWLP.unfold.1 hd).2.1 _ _ ht⟩
  | next ht _ ih => exact ih (hbody _ _ ((DWLP.unfold.1 hd).2.1 _ _ ht))

/-- Loops: `body` keeps an invariant `inv`. -/
theorem DWLP.iter [θ.Conjunctive] {body : I → CTree E C (I ⊕ X)} {inv : I → θ.State → Prop}
    (hbody : ∀ i s, inv i s → DWLP θ (body i) (Sum.elim inv Q) s)
    {i : I} (hi : inv i s) : DWLP θ (CTree.iter body i) Q s := by
  refine coinduction (fun u s => ∃ t₀ : CTree E C (I ⊕ X),
      (∀ l v, trans l u v ↔ trans l (t₀ >>= CTree.iterK body) v) ∧ DWLP θ t₀ (Sum.elim inv Q) s)
    (fun u s ⟨t₀, hu, h⟩ => (StepWP.congr hu).2 ?_) ⟨body i, fun _ _ => trans_iter, hbody i s hi⟩
  refine ⟨.inl trivial, fun x v ht => ?_, fun v ht => ?_, fun e ⟨o, v, ht⟩ => ?_⟩
  · rcases (trans_iterK_inv ht).source hbody h with ⟨_, hl, hq⟩ | ⟨hv, -⟩
    · cases val_eq_inv hl; exact hq
    · exact absurd (.val x) hv
  · rcases (trans_iterK_inv ht).source hbody h with ⟨_, hl, -⟩ | ⟨-, t₂, t', h₂, ht', rfl⟩
    · cases hl
    · exact ⟨t', fun _ _ => .rfl, (DWLP.unfold.1 h₂).2.2.1 t' ht'⟩
  · refine wp_mono (fun o s' hW v hv => ?_) (wp_union
      (ι := {t₂ : CTree E C (I ⊕ X) // DWLP θ t₂ (Sum.elim inv Q) s})
      (T := fun t₂ o v => ∃ t', trans (.obs e o) t₂.1 t' ∧ v = t' >>= CTree.iterK body)
      (W := fun v s => ∃ t₀ : CTree E C (I ⊕ X),
        (∀ l w, trans l v w ↔ trans l (t₀ >>= CTree.iterK body) w) ∧
          DWLP θ t₀ (Sum.elim inv Q) s) ?_ fun t₂ ⟨o, _, t', ht', _⟩ => ?_)
    · rcases (trans_iterK_inv hv).source hbody h with ⟨_, hl, -⟩ | ⟨-, t₂, t', h₂, ht', rfl⟩
      · cases hl
      · exact hW ⟨t₂, h₂⟩ _ ⟨t', ht', rfl⟩
    · rcases (trans_iterK_inv ht).source hbody h with ⟨_, hl, -⟩ | ⟨-, t₂, t', h₂, ht', rfl⟩
      · cases hl
      · exact ⟨⟨t₂, h₂⟩, o, _, t', ht', rfl⟩
    · exact wp_mono (fun _ _ h v ⟨t', ht, hv⟩ => hv ▸ ⟨t', fun _ _ => .rfl, h t' ht⟩)
        ((DWLP.unfold.1 t₂.2).2.2.2 e ⟨o, t', ht'⟩)

/-! ## Total and partial correctness -/

theorem DWP.toDWLP (h : DWP θ t Q s) : DWLP θ t Q s :=
  h.induction (P := fun t s => DWLP θ t Q s) fun _ _ h =>
    DWLP.unfold.2 (h.mono False.elim (fun _ _ => id) fun _ _ => id)

/-- A tree that is partially correct for the unsatisfiable postcondition never terminates, so it is
not totally correct. -/
theorem not_DWP_of_DWLP_false [θ.Conjunctive] [θ.ExcludedMiracle]
    (hn : DWLP θ t (fun _ _ => False) s) : ¬ DWP θ t Q s := by
  intro h
  refine h.induction (P := fun t s => DWLP θ t (fun _ _ => False) s → False)
    (fun t s h hn => ?_) hn
  have hn := DWLP.unfold.1 hn
  obtain ⟨l, u, ht⟩ := h.1.resolve_left id
  cases l with
  | tau => exact h.2.2.1 u ht (hn.2.2.1 u ht)
  | val y =>
    obtain rfl := trans_val_invT ht
    exact hn.2.1 y u ht
  | obs e o =>
    exact EffectWP.not_wp_false e s (wp_mono
      (fun o _ h => let ⟨_, hu⟩ := trans_obs_all ht o; h.1 _ hu (h.2 _ hu))
      (EffectWP.wp_and (h.2.2.2 e ⟨o, u, ht⟩) (hn.2.2.2 e ⟨o, u, ht⟩)))

end CTree
