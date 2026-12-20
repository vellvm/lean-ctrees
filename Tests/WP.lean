/- SPDX-License-Identifier: MIT -/

import Logic

namespace Test.WP
open CTree
open Event (Effect)

/-! A state of one natural number, with failure. -/

inductive StI | get | put (n : Nat) | fail

@[implicit_reducible] def StE : Effect.{0} :=
  ⟨StI, fun | .get => Nat | .put _ => Unit | .fail => Unit⟩

def stWP : EffectWP.{0, 0} StE where
  State := Nat
  wp e C s := match e, C with
    | .get, C => C s s
    | .put n, C => C () n
    | .fail, _ => False

instance : stWP.Monotonic where
  wp_mono := by
    intro e C C' h s
    cases e with
    | get => exact h _ _
    | put n => exact h _ _
    | fail => exact id

instance : stWP.Conjunctive where
  wp_conj := by
    intro e s D ⟨C₀, hC₀⟩ h
    cases e with
    | get => exact fun C hC => h C hC
    | put n => exact fun C hC => h C hC
    | fail => exact h C₀ hC₀

instance : stWP.ExcludedMiracle where
  not_wp_false e _ := by cases e <;> exact id

variable {C : Effect.{0}}

def get : CTree StE C Nat := .vis StI.get pure
def put (n : Nat) : CTree StE C Unit := .vis (StI.put n) pure
def fail : CTree StE C Unit := .vis StI.fail pure

def incr : CTree StE C Nat := do
  let v ← get
  put (v + 1)
  pure v

theorem incr_spec (s : Nat) :
    DWP stWP (incr : CTree StE C Nat) (fun v s' => v = s ∧ s' = s + 1) s := by
  simp only [incr, get, put, vis_bind, pure_bind]
  exact DWP.vis_iff.2 (DWP.vis_iff.2 (DWP.ret_iff.2 ⟨rfl, rfl⟩))

/-- Soundness on a run: whatever `incr` returns from state `s`, it returns `s` in state `s + 1`. -/
example (s : Nat) {t' : CTree StE C Nat} {s' : Nat}
    (hr : Relation.ReflTransGen (RunStep stWP) (incr, s) (t', s')) {x : Nat} {u}
    (ht : trans (.val x) t' u) : x = s ∧ s' = s + 1 :=
  ((incr_spec s).sound.2 t' s' hr).2.1 x u ht

/-! Program branches are demonic. -/

def flip : CTree StE B2 Nat := .br (⟨⟩ : B2.I) fun b => pure (if b.down then 0 else 1)

example (s : Nat) : DWP stWP flip (fun v s' => (v = 0 ∨ v = 1) ∧ s' = s) s :=
  DWP.br ⟨.up true⟩ fun b => DWP.ret_iff.2 ⟨by split <;> simp, rfl⟩

example (s : Nat) : ¬ DWP stWP flip (fun v _ => v = 0) s := fun h => by
  have := DWP.trans_val h (trans_br (.up false) (trans_ret _))
  simp at this

/-! Failure is neither totally nor partially correct. -/

example (s : Nat) (Q : stWP.Post Unit) : ¬ DWP stWP (fail : CTree StE C Unit) Q s :=
  fun h => DWP.vis_iff.1 h

example (s : Nat) (Q : stWP.Post Unit) : ¬ DWLP stWP (fail : CTree StE C Unit) Q s :=
  fun h => (DWLP.vis_iff ⟨()⟩).1 h

/-! Loops: silent and productive divergence are partially but not totally correct. -/

example (s : Nat) (Q : stWP.Post Nat) : ¬ DWP stWP (.spin : CTree StE C Nat) Q s :=
  DWP.not_of_isStuck spin_isStuck

example (s : Nat) (Q : stWP.Post Nat) : DWLP stWP (.spin : CTree StE C Nat) Q s :=
  DWLP.of_isStuck spin_isStuck

/-- Write `0` forever. -/
def zeros : CTree StE C Unit := .forever (fun _ => put 0) ()

theorem observe_zeros : (zeros : CTree StE C Unit).observe = .vis (StI.put 0) fun _ => .guard zeros := by
  conv_lhs => rw [zeros, unfold_forever]
  simp only [put, vis_bind, pure_bind, observe_vis]
  rfl

theorem trans_zeros {l : Label StE} {u : CTree StE C Unit} (h : trans l zeros u) :
    l = .obs (StI.put 0) () ∧ u = .guard zeros := by
  rw [CTree.trans, observe_zeros] at h
  cases h
  exact ⟨rfl, rfl⟩

theorem zeros_partial (s : Nat) : DWLP stWP (zeros : CTree StE C Unit) (fun _ _ => False) s := by
  refine DWLP.coinduction (fun t _ => ∀ l u, trans l t u ↔ trans l zeros u)
    (fun t s ht => (StepWP.congr ht).2 ?_) fun _ _ => .rfl
  refine ⟨.inl trivial, fun x u h => ?_, fun u h => ?_, fun e ⟨o, u, h⟩ => ?_⟩
  · obtain ⟨hl, -⟩ := trans_zeros h; cases hl
  · obtain ⟨hl, -⟩ := trans_zeros h; cases hl
  · obtain ⟨hl, -⟩ := trans_zeros h
    cases hl
    exact fun u hu => by
      obtain ⟨-, rfl⟩ := trans_zeros hu
      exact fun _ _ => ⟨trans_guard_inv, trans.guard⟩

example (s : Nat) (Q : stWP.Post Unit) : ¬ DWP stWP (zeros : CTree StE C Unit) Q s :=
  not_DWP_of_DWLP_false (zeros_partial s)

/-! A loop with a variant: decrement the state to zero. -/

def countdown : CTree StE C Unit :=
  .iter (fun (_ : Unit) => get >>= fun n =>
    if n = 0 then pure (.inr ()) else put (n - 1) >>= fun _ => pure (.inl ())) ()

example (s : Nat) :
    DWP stWP (countdown : CTree StE C Unit) (fun _ s' => s' = (0 : Nat)) s := by
  refine DWP.iter (inv := fun _ _ => True)
    (r := InvImage (fun a b : Nat => a < b) fun p : Unit × stWP.State => p.2)
    (InvImage.wf _ wellFounded_lt) (fun _ (n : Nat) _ => ?_) trivial
  simp only [get, put, vis_bind, pure_bind]
  refine DWP.vis_iff.2 ?_
  show DWP stWP (if n = 0 then _ else _) _ n
  split
  · exact DWP.ret_iff.2 ‹n = 0›
  · exact DWP.vis_iff.2 (DWP.ret_iff.2 ⟨trivial, show n - 1 < n by omega⟩)

/-! A branch that deadlocks never moves, so it is not observed: `retOrStuck` has the transitions of
`pure 1`, and its total correctness follows from its runs. -/

def retOrStuck : CTree StE B2 Nat := .br (⟨⟩ : B2.I) fun b => if b.down then pure 1 else .stuck

theorem trans_retOrStuck {l : Label StE} {u : CTree StE B2 Nat} (h : trans l retOrStuck u) :
    l = .val (1 : Nat) ∧ u = .stuck := by
  obtain ⟨b, h⟩ := trans_br_inv h
  by_cases hb : b.down
  · simp only [hb, ite_true] at h; exact ⟨(trans_ret_inv h).2, (trans_ret_inv h).1⟩
  · simp only [hb, Bool.false_eq_true, ite_false] at h; exact (trans_stuck_inv h).elim

example (s : Nat) : DWP stWP retOrStuck (fun x _ => x = 1) s := by
  have noStep {d} : ¬ RunStep stWP (retOrStuck, s) d := fun h => by
    cases h with
    | tau ht => obtain ⟨hl, -⟩ := trans_retOrStuck ht; cases hl
    | obs ht _ => obtain ⟨hl, -⟩ := trans_retOrStuck ht; cases hl
  refine DWP.complete (.intro _ fun _ h => (noStep h).elim) fun t' s' hr => ?_
  rcases Relation.ReflTransGen.cases_head hr with h | ⟨_, h, _⟩
  · cases h
    refine ⟨.inl ⟨1, _, trans_br (.up true) (by simp only [ite_true]; exact trans_ret 1)⟩,
      fun x u ht => val_eq_inv (trans_retOrStuck ht).1, fun e o u ht => ?_⟩
    obtain ⟨hl, -⟩ := trans_retOrStuck ht
    cases hl
  · exact (noStep h).elim

end Test.WP
