import Coinduction

/-! Tests for the coinduction tactics (← `tests.v`). -/

set_option warn.sorry false

namespace Tests.Coinduction
open _root_.Coinduction

section
variable (b c s : Rel Nat Nat →o Rel Nat Nat)

example : gfp b 5 6 := by
  coinduction R hR H
  guard_hyp hR : Chain b R
  guard_hyp H : R 5 6
  guard_target = b R 5 6
  exact sorry

example : ∀ n m (_ : n = m), gfp b (n + n) (m + m) := by
  coinduction R hR H
  guard_hyp H : ∀ n m (_ : n = m), R (n + n) (m + m)
  guard_target = ∀ n m (_ : n = m), b R (n + n) (m + m)
  exact sorry

/-- Several fixpoints: no statement of the form `∀ xs, gfp b args`. -/
example : gfp b 5 6 ∧ gfp c 7 8 := by
  fail_if_success coinduction R hR H
  exact sorry

example : gfp b 5 6 := by
  coinduction R hR H
  suffices h : R 4 5 from sorry
  accumulate H'
  guard_hyp hR : Chain b R
  guard_hyp H : R 5 6
  guard_hyp H' : R 4 5
  guard_target = b R 4 5
  suffices h : ∀ x, R x 1 from sorry
  accumulate H''
  guard_hyp H : R 5 6
  guard_hyp H' : R 4 5
  guard_hyp H'' : ∀ x, R x 1
  guard_target = ∀ x, b R x 1
  exact sorry

/-- No hypothesis about the candidate. -/
example : gfp b 5 6 := by
  coinduction R hR H
  clear H
  suffices h : R 4 5 from sorry
  accumulate H'
  guard_hyp H' : R 4 5
  guard_target = b R 4 5
  exact sorry

/-- A hypothesis that is not a statement about the candidate. -/
example : gfp b 5 6 := by
  coinduction R hR H
  have hn : ¬ R 0 0 := sorry
  fail_if_success accumulate H'
  exact sorry

local notation "b'" => s ⊓ converse.comp (s.comp converse)

example : ∀ n m, gfp b' (n + m) (m + n) := by
  coinduction R hR H
  symmetric
  guard_target = ∀ n m, s R (n + m) (m + n)
  exact sorry

example : ∀ n m, gfp b' (n + m) (m + m) := by
  coinduction R hR H
  fail_if_success symmetric
  exact sorry

example : ∀ n m, gfp b' (n + m) (m + n) := by
  coinduction R hR H
  symmetric using (intro R' H' n m; exact H' m n)
  exact sorry

/-- `b` is not symmetrical. -/
example : ∀ n m, gfp b (n + m) (m + n) := by
  coinduction R hR H
  fail_if_success symmetric
  exact sorry

example (x : Nat) (h : b (gfp b) x x) : gfp b x x := by
  step
  exact h

example : gfp b 1 2 := by
  coinduction R hR H
  suffices h : R 4 5 from sorry
  step
  guard_target = b R 4 5
  exact sorry

end

/-! Heterogeneous relations, predicates, and ternary relations. -/
section
variable (p : Rel Nat Bool →o Rel Nat Bool) (q : Pred Nat →o Pred Nat)
  (t : (Nat → Bool → Nat → Prop) →o (Nat → Bool → Nat → Prop))

example : gfp p 4 true := by
  coinduction R hR H
  suffices h : ∀ c, R 3 c from sorry
  accumulate H'
  guard_hyp H : R 4 true
  guard_hyp H' : ∀ c, R 3 c
  guard_target = ∀ c, p R 3 c
  exact sorry

example : ∀ x, gfp q x := by
  coinduction R hR H
  guard_target = ∀ x, q R x
  exact sorry

example : ∀ x, gfp t x true x := by
  coinduction R hR H
  guard_target = ∀ x, t R x true x
  exact sorry

end

/-! Knaster–Tarski, and its agreement with Mathlib. -/
section
variable {X : Type} [CompleteLattice X] (f : X →o X)

example : f (gfp f) = gfp f := gfp_fp
example (x : X) (h : x ≤ f x) : x ≤ gfp f := le_gfp h
example : gfp f = OrderHom.gfp f := gfp_eq_orderHom_gfp f
example : IsGreatest (Function.fixedPoints f) (gfp f) := isGreatest_gfp f
example : ((⊤ : Function.fixedPoints f) : X) = gfp f := top_fixedPoints f

end

end Tests.Coinduction
