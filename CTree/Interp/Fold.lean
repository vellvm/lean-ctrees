/- SPDX-License-Identifier: MIT -/
import CTree.Eq.SBisim

/-! Coinductive event translation and interpretation of choice trees. -/

namespace CTree
open Event (Effect Handler Subeffect)

section Translate
open Coinduction CTree
universe u
variable {E F B : Effect.{u}} {X Y I : Type u}

/-- Renames the events of a tree along `h`, which maps each event of `E` to an event of `F` and
converts its answers back (an `E ~> F` morphism that preserves answers, as in `Subeffect.map`). -/
def translate (h : (e : E.I) → (f : F.I) × (F.O f → E.O e)) (t : CTree E B X) : CTree F B X :=
  corec (fun t => match t.observe with
    | .ret x => .ret x
    | .stuck => .stuck
    | .step t => .step t
    | .guard t => .guard t
    | .vis e k => .vis (h e).1 fun x => k ((h e).2 x)
    | .br c k => .br c k) t

variable (f : (e : E.I) → (e' : F.I) × (F.O e' → E.O e))

theorem observe_translate (t : CTree E B X) :
    (translate f t).observe = match t.observe with
      | .ret x => .ret x
      | .stuck => .stuck
      | .step t => .step (translate f t)
      | .guard t => .guard (translate f t)
      | .vis e k => .vis (f e).1 fun x => translate f (k ((f e).2 x))
      | .br c k => .br c fun x => translate f (k x) := by
  rw [translate, observe_corec]
  cases t.observe <;> rfl

@[simp] theorem translate_ret (x : X) : translate f (pure x : CTree E B X) = pure x :=
  observe_inj (by rw [observe_translate, observe_pure, observe_pure])
@[simp] theorem translate_stuck : translate f (.stuck : CTree E B X) = .stuck :=
  observe_inj (by rw [observe_translate, observe_stuck, observe_stuck])
@[simp] theorem translate_step (t : CTree E B X) : translate f t.step = (translate f t).step :=
  observe_inj (by rw [observe_translate, observe_step, observe_step])
@[simp] theorem translate_guard (t : CTree E B X) :
    translate f t.guard = (translate f t).guard :=
  observe_inj (by rw [observe_translate, observe_guard, observe_guard])
@[simp] theorem translate_vis (e : E.I) (k : E.O e → CTree E B X) :
    translate f (.vis e k) = .vis (f e).1 fun x => translate f (k ((f e).2 x)) :=
  observe_inj (by rw [observe_translate, observe_vis, observe_vis])
@[simp] theorem translate_br (c : B.I) (k : B.O c → CTree E B X) :
    translate f (.br c k) = .br c fun x => translate f (k x) :=
  observe_inj (by rw [observe_translate, observe_br, observe_br])

theorem translate_bind (t : CTree E B X) (k : X → CTree E B Y) :
    translate f (t >>= k) = (translate f t >>= fun x => translate f (k x)) := by
  refine bisim' (fun a b => ∃ t, a = translate f (t >>= k) ∧
    b = translate f t >>= fun x => translate f (k x)) ?_ _ _ ⟨t, rfl, rfl⟩
  rintro _ _ ⟨t, rfl, rfl⟩
  rw [observe_translate, observe_bind, observe_bind, observe_translate]
  cases t.observe with
  | ret x =>
    simp only [CTreeF.bind, ← observe_translate]
    exact CTreeF.Matches.refl (fun _ => .inr rfl) _
  | stuck => exact .stuck
  | step t => exact .step (.inl ⟨t, rfl, rfl⟩)
  | guard t => exact .guard (.inl ⟨t, rfl, rfl⟩)
  | vis e g => exact .vis _ fun x => .inl ⟨_, rfl, rfl⟩
  | br c g => exact .br c fun x => .inl ⟨_, rfl, rfl⟩

theorem translate_map (g : X → Y) (t : CTree E B X) :
    translate f (g <$> t) = g <$> translate f t := by
  rw [map_eq_pure_bind, map_eq_pure_bind, translate_bind]
  simp [translate_ret]

theorem translate_iter (s : I → CTree E B (I ⊕ X)) (i : I) :
    translate f (.iter s i) = .iter (fun j => translate f (s j)) i := by
  refine bisim_clo (fun a b => ∃ i, a = translate f (.iter s i) ∧
    b = .iter (fun j => translate f (s j)) i) ?_ _ _ ⟨i, rfl, rfl⟩
  rintro _ _ ⟨i, rfl, rfl⟩
  rw [unfold_iter, unfold_iter, translate_bind]
  refine .bind _ fun x => ?_
  cases x with
  | inl j => simp only [iterK, translate_guard]; exact .guard (.of ⟨j, rfl, rfl⟩)
  | inr x => simp only [iterK, ret_eq_pure, translate_ret]; exact .eq rfl

theorem translate_spin : translate f (CTree.spin : CTree E B X) = CTree.spin := by
  unfold CTree.spin
  rw [translate_iter]
  simp [ret_eq_pure]

/-- How `translate f` relabels a transition (Rocq `translate_label`; a relation because a Lean
event morphism maps answers backwards, `F.O (f e).1 → E.O e`). -/
inductive TranslateLabel : Label.{u} E → Label.{u} F → Prop
  | tau : TranslateLabel .tau .tau
  | obs (e : E.I) (y : F.O (f e).1) : TranslateLabel (.obs e ((f e).2 y)) (.obs (f e).1 y)
  | val {Y : Type u} (x : Y) : TranslateLabel (.val x) (.val x)

theorem trans_translate {l : Label.{u} E} {l' : Label.{u} F} {t t' : CTree E B X}
    (hl : TranslateLabel f l l') (h : trans l t t') :
    trans l' (translate f t) (translate f t') := by
  have go {l o t'} (d : HeadStep (E := E) (B := B) (R := X) l o t') :
      ∀ {t : CTree E B X}, t.observe = o → ∀ {l'}, TranslateLabel f l l' →
        trans l' (translate f t) (translate f t') := by
    induction d with
    | br x _ ih =>
      intro t ht l' hl
      rw [trans, observe_translate, ht]
      exact .br x (ih rfl hl)
    | guard _ ih =>
      intro t ht l' hl
      rw [trans, observe_translate, ht]
      exact .guard (ih rfl hl)
    | step =>
      intro t ht l' hl
      cases hl
      rw [trans, observe_translate, ht]
      exact .step
    | obs x =>
      intro t ht l' hl
      cases hl with | obs e y =>
        rw [trans, observe_translate, ht]
        exact .obs y
    | val =>
      intro t ht l' hl
      cases hl
      rw [trans, observe_translate, ht, translate_stuck]
      exact .val
  exact go (trans_iff_headStep.1 h) rfl hl

theorem trans_translate_inv {l' : Label.{u} F} {t : CTree E B X} {u' : CTree F B X}
    (h : trans l' (translate f t) u') :
    ∃ l t', TranslateLabel f l l' ∧ trans l t t' ∧ u' = translate f t' := by
  rw [trans_iff_headStep] at h
  suffices ∃ l t', TranslateLabel f l l' ∧ HeadStep l t.observe t' ∧ u' = translate f t' by
    obtain ⟨l, t', hl, ht, he⟩ := this
    exact ⟨l, t', hl, trans_iff_headStep.2 ht, he⟩
  generalize ht : (translate f t).observe = o at h
  induction h generalizing t <;> rw [observe_translate] at ht <;>
    cases he : t.observe <;> rw [he] at ht <;> cases ht
  case br.br ih =>
    obtain ⟨l, t', hl, ht', rfl⟩ := ih rfl
    exact ⟨l, t', hl, .br _ ht', rfl⟩
  case guard.guard ih =>
    obtain ⟨l, t', hl, ht', rfl⟩ := ih rfl
    exact ⟨l, t', hl, .guard ht', rfl⟩
  case step.step t => exact ⟨.tau, t, .tau, .step, rfl⟩
  case obs.vis e k y => exact ⟨_, _, .obs e y, .obs _, rfl⟩
  case val.ret x => exact ⟨.val x, .stuck, .val x, .val, translate_stuck f |>.symm⟩

/-- `translate` preserves strong bisimulation (Rocq instance `translate_sbisim`). -/
@[gcongr]
theorem translate_sbisim {t u : CTree E B X} (h : t ~ u) : translate f t ~ translate f u := by
  revert t u
  coinduction R _ ih
  intro t u h
  constructor
  · intro l' a' ha
    obtain ⟨l, t', hl, ht', rfl⟩ := trans_translate_inv f ha
    obtain ⟨_, u', hu', htu', rfl⟩ := (sbisim_unfold.1 h).1 l t' ht'
    exact ⟨l', _, trans_translate f hl hu', ih htu', rfl⟩
  · intro l' b' hb
    obtain ⟨l, u', hl, hu', rfl⟩ := trans_translate_inv f hb
    obtain ⟨_, t', ht', htu', rfl⟩ := (sbisim_unfold.1 h).2 l u' hu'
    exact ⟨l', _, trans_translate f hl ht', ih htu', rfl⟩

end Translate

section Interp
universe u v
variable {E B : Effect.{u}} {M : Type u → Type v} {X : Type u}

/-- Implement the events of a tree with `h`, in any monad that can iterate, branch over `B`, step
and be stuck (Rocq `interp`). The rest of the tree is the loop state: each node ends a turn, so
the loop of `M` decides how its continuation is guarded. -/
def interp [Monad M] [MonadIter M] [MonadStuck M] [MonadStep M] [MonadBr B M] (h : Handler E M)
    (t : CTree E B X) : M X :=
  MonadIter.iter (fun t : CTree E B X => match t.observe with
    | .ret r => pure (.inr r)
    | .stuck => mstuck
    | .step t => mstep >>= fun _ => pure (.inl t)
    | .guard t => pure (.inl t)
    | .vis e k => h e >>= fun x => pure (.inl (k x))
    | .br c k => mbr c >>= fun x => pure (.inl (k x))) t

end Interp

section interpLaws
universe u
open Coinduction CTree
variable {E F C D : Effect.{u}} [C -< D] {X Y I : Type u}

variable (h : Handler E (CTree F D))

theorem unfold_interp (t : CTree E C X) :
    interp h t = match t.observe with
      | .ret r => pure r
      | .stuck => .stuck
      | .step t => .step (.guard (interp h t))
      | .guard t => .guard (interp h t)
      | .vis e k => h e >>= fun x => .guard (interp h (k x))
      | .br c k => .br' c fun x => .guard (interp h (k x)) := by
  simp only [interp, MonadIter.iter]
  rw [unfold_iter]
  cases t.observe <;> simp [iterK, mstuck, mstep, mbr]

@[simp] theorem interp_ret (x : X) : interp h (pure x : CTree E C X) = pure x := by
  rw [unfold_interp, observe_pure]
@[simp] theorem interp_stuck : interp h (.stuck : CTree E C X) = .stuck := by
  rw [unfold_interp, observe_stuck]
@[simp] theorem interp_step (t : CTree E C X) :
    interp h t.step = .step (.guard (interp h t)) := by
  rw [unfold_interp, observe_step]
@[simp] theorem interp_guard (t : CTree E C X) : interp h t.guard = .guard (interp h t) := by
  rw [unfold_interp, observe_guard]
@[simp] theorem interp_vis (e : E.I) (k : E.O e → CTree E C X) :
    interp h (.vis e k) = h e >>= fun x => .guard (interp h (k x)) := by
  rw [unfold_interp, observe_vis]
@[simp] theorem interp_br' (c : C.I) (k : C.O c → CTree E C X) :
    interp h (.br c k) = .br' c fun x => .guard (interp h (k x)) := by
  rw [unfold_interp, observe_br]

theorem interp_br (c : C.I) (k : C.O c → CTree E C X) :
    interp h (.br c k) = CTree.branch' C c >>= fun x => .guard (interp h (k x)) := by
  rw [interp_br', bind_branch']

@[simp] theorem interp_trigger (e : E.I) : interp h (CTree.trigger (B := C) e) =
    h e >>= fun x => .guard (pure x) := by
  simp [CTree.trigger]

theorem interp_bind (t : CTree E C X) (k : X → CTree E C Y) :
    interp h (t >>= k) = interp h t >>= fun x => interp h (k x) := by
  refine bisim_clo (fun a b => ∃ t, a = interp h (t >>= k) ∧
    b = interp h t >>= fun x => interp h (k x)) ?_ _ _ ⟨t, rfl, rfl⟩
  rintro _ _ ⟨t, rfl, rfl⟩
  rw [unfold_interp h t, unfold_interp, observe_bind]
  cases t.observe with
  | ret x => simp only [CTreeF.bind, pure_bind, ← unfold_interp]; exact .eq rfl
  | stuck => simp only [CTreeF.bind, stuck_bind]; exact .eq rfl
  | step t =>
    simp only [CTreeF.bind, step_bind, guard_bind]
    exact .step (.guard (.of ⟨t, rfl, rfl⟩))
  | guard t => simp only [CTreeF.bind, guard_bind]; exact .guard (.of ⟨t, rfl, rfl⟩)
  | vis e g =>
    simp only [CTreeF.bind, bind_assoc, guard_bind]
    exact .bind _ fun x => .guard (.of ⟨_, rfl, rfl⟩)
  | br c g =>
    simp only [CTreeF.bind, br'_bind, guard_bind]
    exact .br fun x => .guard (.of ⟨_, rfl, rfl⟩)

theorem interp_map (f : X → Y) (t : CTree E C X) :
    interp h (f <$> t) = f <$> interp h t := by
  rw [map_eq_pure_bind, map_eq_pure_bind, interp_bind]
  simp [interp_ret]

theorem interp_iter (s : I → CTree E C (I ⊕ X)) (i : I) :
    interp h (.iter s i) = .iter (fun j => interp h (s j)) i := by
  refine bisim_clo (fun a b => ∃ i, a = interp h (.iter s i) ∧
    b = .iter (fun j => interp h (s j)) i) ?_ _ _ ⟨i, rfl, rfl⟩
  rintro _ _ ⟨i, rfl, rfl⟩
  rw [unfold_iter, unfold_iter, interp_bind]
  refine .bind _ fun x => ?_
  cases x with
  | inl j => simp only [iterK, interp_guard]; exact .guard (.of ⟨j, rfl, rfl⟩)
  | inr x => simp only [iterK, ret_eq_pure, interp_ret]; exact .eq rfl

theorem observe_interp (t : CTree E C X) :
    (interp h t).observe = match t.observe with
      | .ret r => .ret r
      | .stuck => .stuck
      | .step q => .step (.guard (interp h q))
      | .guard q => .guard (interp h q)
      | .vis e k => (h e >>= fun x => .guard (interp h (k x))).observe
      | .br c k => .br (Subeffect.map c).1 fun x => .guard (interp h (k ((Subeffect.map c).2 x))) := by
  rw [unfold_interp]
  cases t.observe <;> simp [CTree.br']

end interpLaws

section interp_stateLaws
universe u
open Coinduction CTree
variable {E F C D : Effect.{u}} [C -< D] {S : Type u} {X Y I : Type u}

/-- Interpret events in state: `interp` in the monad `StateT S (CTree F D)`, whose loop threads the
latest state through each back edge. -/
def interp_state (h : Handler E (StateT S (CTree F D))) (t : CTree E C X) :
    StateT S (CTree F D) X :=
  interp h t

variable (h : Handler E (StateT S (CTree F D)))

theorem unfold_interp_state (t : CTree E C X) (s : S) :
    interp_state h t s = match t.observe with
      | .ret r => pure (r, s)
      | .stuck => .stuck
      | .step t => .step (.guard (interp_state h t s))
      | .guard t => .guard (interp_state h t s)
      | .vis e k => h e s >>= fun a => .guard (interp_state h (k a.1) a.2)
      | .br c k => .br' c fun x => .guard (interp_state h (k x) s) := by
  have hb {α β : Type u} (x : StateT S (CTree F D) α) (f : α → StateT S (CTree F D) β) (s : S) :
      (x >>= f) s = x s >>= fun p => f p.1 p.2 := rfl
  have hp {α : Type u} (a : α) (s : S) : (pure a : StateT S (CTree F D) α) s = pure (a, s) := rfl
  simp only [interp_state, interp, MonadIter.iter]
  rw [unfold_iter]
  cases t.observe <;> simp [iterK, mstuck, mstep, mbr, hb, hp]

@[simp] theorem interp_state_ret (r : X) (s : S) :
    interp_state h (pure r : CTree E C X) s = pure (r, s) := by
  rw [unfold_interp_state, observe_pure]

@[simp] theorem interp_state_stuck (s : S) :
    interp_state h (.stuck : CTree E C X) s = .stuck := by
  rw [unfold_interp_state, observe_stuck]

@[simp] theorem interp_state_step (t : CTree E C X) (s : S) :
    interp_state h (.step t) s = .step (.guard (interp_state h t s)) := by
  rw [unfold_interp_state, observe_step]

@[simp] theorem interp_state_guard (t : CTree E C X) (s : S) :
    interp_state h (.guard t) s = .guard (interp_state h t s) := by
  rw [unfold_interp_state, observe_guard]

@[simp] theorem interp_state_vis (e : E.I) (k : E.O e → CTree E C X) (s : S) :
    interp_state h (.vis e k) s = h e s >>= fun xs => .guard (interp_state h (k xs.1) xs.2) := by
  rw [unfold_interp_state, observe_vis]

@[simp] theorem interp_state_br (c : C.I) (k : C.O c → CTree E C X) (s : S) :
    interp_state h (.br c k) s =
      CTree.branch' C c >>= fun x => .guard (interp_state h (k x) s) := by
  rw [unfold_interp_state, observe_br, bind_branch']

@[simp] theorem interp_state_trigger (e : E.I) (s : S) :
    interp_state h (CTree.trigger e : CTree E C (E.O e)) s =
      h e s >>= fun xs => .guard (pure xs) := by
  simp [CTree.trigger]

theorem interp_state_bind (t : CTree E C X) (k : X → CTree E C Y) (s : S) :
    interp_state h (t >>= k) s = interp_state h t s >>= fun xs => interp_state h (k xs.1) xs.2 := by
  refine bisim_clo (fun a b => ∃ t s, a = interp_state h (t >>= k) s ∧
    b = interp_state h t s >>= fun xs => interp_state h (k xs.1) xs.2) ?_ _ _ ⟨t, s, rfl, rfl⟩
  rintro _ _ ⟨t, s, rfl, rfl⟩
  rw [unfold_interp_state h t s, unfold_interp_state, observe_bind]
  cases t.observe with
  | ret x =>
    simp only [CTreeF.bind, pure_bind, ← unfold_interp_state]
    exact .eq rfl
  | stuck =>
    simp only [CTreeF.bind, stuck_bind]
    exact .eq rfl
  | step t =>
    simp only [CTreeF.bind, step_bind, guard_bind]
    exact .step (.guard (.of ⟨t, s, rfl, rfl⟩))
  | guard t =>
    simp only [CTreeF.bind, guard_bind]
    exact .guard (.of ⟨t, s, rfl, rfl⟩)
  | vis e g =>
    simp only [CTreeF.bind, bind_assoc, guard_bind]
    exact .bind _ fun a => .guard (.of ⟨g a.1, a.2, rfl, rfl⟩)
  | br c g =>
    simp only [CTreeF.bind, br'_bind, guard_bind]
    exact .br fun x => .guard (.of ⟨_, s, rfl, rfl⟩)

theorem interp_state_map (f : X → Y) (t : CTree E C X) (s : S) :
    interp_state h (f <$> t) s = (fun p => (f p.1, p.2)) <$> interp_state h t s := by
  rw [map_eq_pure_bind, map_eq_pure_bind, interp_state_bind]
  simp [interp_state_ret]

theorem interp_state_iter (st : I → CTree E C (I ⊕ X)) (i : I) (s : S) :
    interp_state h (.iter st i) s = .iter (fun p =>
      (fun q => Sum.elim (fun j => .inl (j, q.2)) (fun r => .inr (r, q.2)) q.1) <$>
        interp_state h (st p.1) p.2) (i, s) := by
  refine bisim_clo (fun a b => ∃ i s, a = interp_state h (.iter st i) s ∧ b = .iter (fun p =>
      (fun q => Sum.elim (fun j => .inl (j, q.2)) (fun r => .inr (r, q.2)) q.1) <$>
        interp_state h (st p.1) p.2) (i, s)) ?_ _ _ ⟨i, s, rfl, rfl⟩
  rintro _ _ ⟨i, s, rfl, rfl⟩
  rw [unfold_iter st i, unfold_iter, interp_state_bind, bind_map_left]
  refine .bind _ fun ⟨z, s'⟩ => ?_
  cases z with
  | inl j =>
    simp only [iterK, interp_state_guard, Sum.elim_inl]
    exact .guard (.of ⟨j, s', rfl, rfl⟩)
  | inr x =>
    simp only [iterK, ret_eq_pure, interp_state_ret, Sum.elim_inr]
    exact .eq rfl

theorem interp_state_unfold_iter (st : I → CTree E C (I ⊕ X)) (i : I) (s : S) :
    interp_state h (.iter st i) s = interp_state h (st i) s >>= fun
      | (.inl j, s') => .guard (interp_state h (.iter st j) s')
      | (.inr x, s') => pure (x, s') := by
  rw [unfold_iter st i, interp_state_bind]
  congr 1; funext ⟨z, s'⟩; cases z <;> simp [iterK]

theorem observe_interp_state (t : CTree E C X) (s : S) :
    (interp_state h t s).observe = match t.observe with
      | .ret r => .ret (r, s)
      | .stuck => .stuck
      | .step t => .step (.guard (interp_state h t s))
      | .guard t => .guard (interp_state h t s)
      | .vis e k => (h e s >>= fun xs => .guard (interp_state h (k xs.1) xs.2)).observe
      | .br c k => .br (Subeffect.map (E₂ := D) c).1 fun x =>
          .guard (interp_state h (k ((Subeffect.map (E₂ := D) c).2 x)) s) := by
  rw [unfold_interp_state]
  cases t.observe <;> simp [CTree.br']

end interp_stateLaws
end CTree
