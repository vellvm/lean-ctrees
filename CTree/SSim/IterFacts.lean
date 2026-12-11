/- SPDX-License-Identifier: MIT -/

import CTree.Eq.SBisim

/-! # Strong bisimulation of iterations (← `Eq/IterFacts.v`) -/

section
universe u

namespace CTree
open Event (Effect)
open Coinduction

variable {E C : Effect.{u}} {I X : Type u} {s s' : I → CTree.{u} E C (I ⊕ X)}

/-- Match a transition through the finite sequence of silent loop turns that precedes it. -/
private theorem iter_match {R : Rel (CTree E C X) (CTree E C X)} (h : ∀ i, s i ~ s' i)
    (done : R .stuck .stuck) (next : ∀ a b, a ~ b → R (a >>= CTree.iterK s) (b >>= CTree.iterK s'))
    {i : I} {l : Label.{u} E} {v} (ht : trans l (.iter s i) v) :
    ∃ w, trans l (.iter s' i) w ∧ R v w := by
  let Sim (a b : CTree E C (I ⊕ X)) :=
    ∀ l t, HeadStep l a.observe t → ∃ w, trans l b w ∧ t ~ w
  have body (j : I) : Sim (s j) (s' j) := by
    intro l t ht
    obtain ⟨_, w, hw, htw, rfl⟩ := (sbisim_unfold.1 (h j)).1 _ _ ht.toTrans
    exact ⟨w, hw, htw⟩
  have go {l o v} (d : HeadStep l o v) : ∀ a b, (a >>= CTree.iterK s).observe = o → Sim a b →
      ∃ w, trans l (b >>= CTree.iterK s') w ∧ R v w := by
    induction d using HeadStep.induct with
    | br x _ ih =>
      intro a b ho hab
      rcases observe_bind_br_inv ho with ⟨z, _, hz⟩ | ⟨k, hk, he⟩
      · cases z <;> simp only [CTree.iterK, observe_guard, observe_ret] at hz <;> cases hz
      · exact ih (k x) b (by rw [he x]) fun l t ht ↦ hab l t (by rw [hk]; exact .br x ht)
    | guard _ ih =>
      intro a b ho hab
      rcases observe_bind_guard_inv ho with ⟨j | r, hj, he⟩ | ⟨t, ht, rfl⟩
      · simp only [CTree.iterK, observe_guard] at he
        cases he
        obtain ⟨w, hw, hr⟩ := ih (s j) (s' j) (observe_iter s j).symm (body j)
        obtain ⟨b', hb, _⟩ := hab _ _ (by rw [hj]; exact .val)
        cases trans_val_inv hb
        exact ⟨w, trans_bind_r hb (.guard (trans_iter.2 hw)), hr⟩
      · simp only [CTree.iterK, observe_ret] at he; cases he
      · exact ih t b rfl fun l u hu ↦ hab l u (by rw [ht]; exact .guard hu)
    | step =>
      intro a b ho hab
      rcases observe_bind_step_inv ho with ⟨z, _, hz⟩ | ⟨t, ht, rfl⟩
      · cases z <;> simp only [CTree.iterK, observe_guard, observe_ret] at hz <;> cases hz
      · obtain ⟨w, hw, hr⟩ := hab _ _ (by rw [ht]; exact .step)
        exact ⟨_, trans_bind_l isVal_tau hw, next _ _ hr⟩
    | obs x =>
      intro a b ho hab
      rcases observe_bind_vis_inv ho with ⟨z, _, hz⟩ | ⟨k, hk, he⟩
      · cases z <;> simp only [CTree.iterK, observe_guard, observe_ret] at hz <;> cases hz
      · obtain ⟨w, hw, hr⟩ := hab _ _ (by rw [hk]; exact .obs x)
        rw [he x]
        exact ⟨_, trans_bind_l isVal_obs hw, next _ _ hr⟩
    | val =>
      intro a b ho hab
      obtain ⟨j | r, hj, he⟩ := observe_bind_ret_inv ho
      · simp only [CTree.iterK, observe_guard] at he; cases he
      · simp only [CTree.iterK, observe_ret] at he; cases he
        obtain ⟨b', hb, _⟩ := hab _ _ (by rw [hj]; exact .val)
        cases trans_val_inv hb
        exact ⟨_, trans_bind_r hb .val, done⟩
  obtain ⟨w, hw, hr⟩ := go (trans_iff_headStep.1 (trans_iter.1 ht)) _ _ rfl (body i)
  exact ⟨w, trans_iter.2 hw, hr⟩

/-- Replacing each loop body by a strongly bisimilar tree preserves the iteration. -/
@[gcongr]
theorem sbisim_eq_iter (h : ∀ i, s i ~ s' i) (i : I) : CTree.iter s i ~ CTree.iter s' i := by
  revert i
  coinduction R hR ih
  intro i
  have reflR := sb_chain_refl (fun _ ↦ rfl) hR
  have next (a b : CTree E C (I ⊕ X)) (hab : a ~ b) :
      R (a >>= CTree.iterK s) (b >>= CTree.iterK s') := by
    apply sb_chain_bind_eq hR hab
    intro z
    cases z with
    | inl j => exact sbisim_clos_sb hR _ _ _ _ (sb_guard _) (ih j) (sbisim_symm (sb_guard _))
    | inr r => exact reflR _
  constructor
  · intro l v hv
    obtain ⟨w, hw, hr⟩ := iter_match h (reflR _) next hv
    exact ⟨l, w, hw, hr, rfl⟩
  · intro l w hw
    obtain ⟨v, hv, hr⟩ := iter_match (R := flip R) (fun j ↦ sbisim_symm (h j)) (reflR _)
      (fun a b hab ↦ next b a (sbisim_symm hab)) hw
    exact ⟨l, v, hv, hr, rfl⟩

end CTree
