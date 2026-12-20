/- SPDX-License-Identifier: MIT -/

import Tests.WP

namespace Test.WP
open CTree
open Event (Effect)

variable {C : Effect.{0}}

/-! A precondition is a spec: a correct program refines it. -/

example (s : Nat) : refines Eq (incr : CTree StE C Nat)
    (Spec.ofWP stWP (fun v s' => v = s ∧ s' = s + 1) s) :=
  (incr_spec s).refines_ofWP

/-! The spec rejects a wrong result and a failing event. -/

example (s : Nat) : ¬ refines Eq flip (Spec.ofWP stWP (fun v _ => v = 0) s) := fun h => by
  have := DWLP.trans_val (DWLP.of_refines_ofWP h) (trans_br (.up false) (trans_ret _))
  simp at this

example (s : Nat) (Q : stWP.Post Unit) :
    ¬ refines Eq (fail : CTree StE C Unit) (Spec.ofWP stWP Q s) :=
  fun h => (DWLP.vis_iff ⟨()⟩).1 (DWLP.of_refines_ofWP h)

/-! Refinement is partial correctness: a diverging program refines every such spec. -/

example (s : Nat) (Q : stWP.Post Nat) :
    refines Eq (.spin : CTree StE C Nat) (Spec.ofWP stWP Q s) ∧
      ¬ DWP stWP (.spin : CTree StE C Nat) Q s :=
  ⟨(DWLP.of_isStuck spin_isStuck).refines_ofWP, DWP.not_of_isStuck spin_isStuck⟩

end Test.WP
