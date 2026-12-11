/- SPDX-License-Identifier: MIT -/
import CTree.Eq.Trans

/-!
# Head actions of a choice tree (← `Misc/Head.v`)

`CTree.head` strips silent branching and guards, returning the first observable action (`ret`,
`step`, or `vis`) as a value of `HAction`.
-/

section
universe u
namespace CTree
open Event (Effect Subeffect)

inductive HAction (E B : Effect.{u}) (X : Type u) : Type u
  | ret (r : X)
  | step (t : CTree E B X)
  | vis (e : E.I) (k : E.O e → CTree E B X)

variable {E B F C : Effect.{u}} {X : Type u}

def CTree.head [B -< C] (t : CTree E B X) : CTree F C (HAction E B X) :=
  corec (fun t => match t.observe with
    | .ret x => .ret (.ret x)
    | .stuck => .stuck
    | .step t => .ret (.step t)
    | .guard t => .guard t
    | .vis e k => .ret (.vis e k)
    | .br c k => .br (Subeffect.map c).1 fun x => k ((Subeffect.map c).2 x)) t

theorem unfold_head [B -< C] (t : CTree E B X) :
    (t.head : CTree F C (HAction E B X)) = match t.observe with
      | .ret x => pure (.ret x)
      | .stuck => .stuck
      | .step t => pure (.step t)
      | .guard t => .guard t.head
      | .vis e k => pure (.vis e k)
      | .br c k => .br' c fun x => (k x).head := by
  apply observe_inj
  rw [CTree.head, observe_corec]
  cases t.observe <;> simp [CTreeF.map, CTree.head, CTree.br']

section Trans
variable [B -< C] {t u : CTree E B X}

private theorem trans_head_forward [LawfulSubeffect B C] {l : Label E} {o : CTreeF E B X (CTree E B X)}
    {u : CTree E B X} (d : HeadStep l o u) :
    ∀ {t : CTree E B X}, t.observe = o →
      (∀ e x, l = .obs e x →
        ∃ k : E.O e → CTree E B X,
          trans (.val (HAction.vis e k)) (t.head : CTree F C (HAction E B X)) .stuck ∧ u = k x) ∧
      (l = .tau →
        trans (.val (HAction.step u)) (t.head : CTree F C (HAction E B X)) .stuck) ∧
      (∀ r : X, l = .val r →
        trans (.val (HAction.ret (E := E) (B := B) r)) (t.head : CTree F C (HAction E B X)) .stuck) := by
  induction d using HeadStep.induct with
  | br x _ ih =>
    intro t ht
    obtain ⟨hobs, htau, hret⟩ := ih rfl
    rw [unfold_head, ht]
    exact ⟨fun e y hl => let ⟨k, hk, hu⟩ := hobs e y hl; ⟨k, trans_br' x hk, hu⟩,
           fun hl => trans_br' x (htau hl),
           fun r hl => trans_br' x (hret r hl)⟩
  | guard _ ih =>
    intro t ht
    obtain ⟨hobs, htau, hret⟩ := ih rfl
    rw [unfold_head, ht]
    exact ⟨fun e y hl => let ⟨k, hk, hu⟩ := hobs e y hl; ⟨k, trans_guard hk, hu⟩,
           fun hl => trans_guard (htau hl),
           fun r hl => trans_guard (hret r hl)⟩
  | step =>
    intro t ht
    rw [unfold_head, ht]
    exact ⟨fun _ _ h => (by cases h), fun _ => trans_ret _, fun _ h => (by cases h)⟩
  | obs x =>
    intro t ht
    rw [unfold_head, ht]
    refine ⟨fun e y h => ?_, fun h => (by cases h), fun _ h => (by cases h)⟩
    cases h
    exact ⟨_, trans_ret _, rfl⟩
  | val =>
    intro t ht
    rw [unfold_head, ht]
    refine ⟨fun _ _ h => (by cases h), fun h => (by cases h), fun r h => ?_⟩
    cases val_eq_inv h
    exact trans_ret _
theorem trans_head_obs [LawfulSubeffect B C] {e : E.I} {x : E.O e} (h : trans (.obs e x) t u) :
    ∃ k : E.O e → CTree E B X,
      trans (.val (HAction.vis e k)) (t.head : CTree F C (HAction E B X)) .stuck ∧ u = k x :=
  (trans_head_forward (trans_iff_headStep.1 h) rfl).1 e x rfl

theorem trans_head_tau [LawfulSubeffect B C] (h : trans .tau t u) :
    trans (.val (HAction.step u)) (t.head : CTree F C (HAction E B X)) .stuck :=
  (trans_head_forward (trans_iff_headStep.1 h) rfl).2.1 rfl

theorem trans_head_ret [LawfulSubeffect B C] {r : X} (h : trans (.val r) t u) :
    trans (.val (HAction.ret (E := E) (B := B) r)) (t.head : CTree F C (HAction E B X)) .stuck :=
  (trans_head_forward (trans_iff_headStep.1 h) rfl).2.2 r rfl

private theorem trans_head_backward {l : Label F} {o : CTreeF F C (HAction E B X) (CTree F C (HAction E B X))}
    {z : CTree F C (HAction E B X)} (d : HeadStep l o z) :
    ∀ {t : CTree E B X}, o = (t.head : CTree F C (HAction E B X)).observe →
      IsVal l ∧
      (∀ r : X, l = .val (HAction.ret (E := E) (B := B) r) → trans (.val r) t .stuck) ∧
      (∀ t' : CTree E B X, l = .val (HAction.step t') → trans .tau t t') ∧
      (∀ (e : E.I) (k : E.O e → CTree E B X), l = .val (HAction.vis e k) →
        ∀ x : E.O e, trans (.obs e x) t (k x)) := by
  induction d using HeadStep.induct with
  | br x _ ih =>
    intro t ht
    rw [unfold_head] at ht
    generalize ho : t.observe = ot at ht
    cases ot with
    | br c k =>
      simp only [CTree.br', observe_br] at ht
      cases ht
      obtain ⟨hv, hret, hstep, hvis⟩ := ih rfl
      exact ⟨hv,
        fun r hl => by rw [trans, ho]; exact .br _ (hret r hl),
        fun t' hl => by rw [trans, ho]; exact .br _ (hstep t' hl),
        fun e ke hl y => by rw [trans, ho]; exact .br _ (hvis e ke hl y)⟩
    | ret _ | stuck | step _ | guard _ | vis _ _ => simp at ht
  | guard _ ih =>
    intro t ht
    rw [unfold_head] at ht
    generalize ho : t.observe = ot at ht
    cases ot with
    | guard t₀ =>
      simp only [observe_guard] at ht
      cases ht
      obtain ⟨hv, hret, hstep, hvis⟩ := ih rfl
      exact ⟨hv,
        fun r hl => by rw [trans, ho]; exact .guard (hret r hl),
        fun t' hl => by rw [trans, ho]; exact .guard (hstep t' hl),
        fun e ke hl y => by rw [trans, ho]; exact .guard (hvis e ke hl y)⟩
    | ret _ | stuck | step _ | vis _ _ | br _ _ => simp [CTree.br'] at ht
  | step =>
    intro t ht
    rw [unfold_head] at ht
    generalize t.observe = ot at ht
    cases ot <;> simp [CTree.br'] at ht
  | obs x =>
    intro t ht
    rw [unfold_head] at ht
    generalize t.observe = ot at ht
    cases ot <;> simp [CTree.br'] at ht
  | val =>
    intro t ht
    rw [unfold_head] at ht
    generalize ho : t.observe = ot at ht
    cases ot with
    | ret x =>
      simp only [observe_pure] at ht
      cases ht
      exact ⟨.val _,
        fun r hl => (by cases val_eq_inv hl; rw [trans, ho]; exact .val),
        fun _ hl => (by cases val_eq_inv hl),
        fun _ _ hl _ => (by cases val_eq_inv hl)⟩
    | step t₀ =>
      simp only [observe_pure] at ht
      cases ht
      exact ⟨.val _,
        fun _ hl => (by cases val_eq_inv hl),
        fun t' hl => (by cases val_eq_inv hl; rw [trans, ho]; exact .step),
        fun _ _ hl _ => (by cases val_eq_inv hl)⟩
    | vis e k =>
      simp only [observe_pure] at ht
      cases ht
      exact ⟨.val _,
        fun _ hl => (by cases val_eq_inv hl),
        fun _ hl => (by cases val_eq_inv hl),
        fun e' k' hl x => (by cases val_eq_inv hl; rw [trans, ho]; exact .obs x)⟩
    | stuck | guard _ | br _ _ => simp [CTree.br'] at ht
theorem trans_head_inv {l : Label F} {z : CTree F C (HAction E B X)}
    (h : trans l (t.head : CTree F C (HAction E B X)) z) : IsVal l :=
  (trans_head_backward (trans_iff_headStep.1 h) rfl).1

theorem trans_ARet {r : X} {z : CTree F C (HAction E B X)}
    (h : trans (.val (HAction.ret (E := E) (B := B) r)) (t.head : CTree F C (HAction E B X)) z) :
    trans (.val r) t .stuck :=
  (trans_head_backward (trans_iff_headStep.1 h) rfl).2.1 r rfl

theorem trans_ABr {t' : CTree E B X} {z : CTree F C (HAction E B X)}
    (h : trans (.val (HAction.step t')) (t.head : CTree F C (HAction E B X)) z) :
    trans .tau t t' :=
  (trans_head_backward (trans_iff_headStep.1 h) rfl).2.2.1 t' rfl

theorem trans_AVis {e : E.I} {k : E.O e → CTree E B X} {z : CTree F C (HAction E B X)}
    (h : trans (.val (HAction.vis e k)) (t.head : CTree F C (HAction E B X)) z) (x : E.O e) :
    trans (.obs e x) t (k x) :=
  (trans_head_backward (trans_iff_headStep.1 h) rfl).2.2.2 e k rfl x

end Trans

end CTree
