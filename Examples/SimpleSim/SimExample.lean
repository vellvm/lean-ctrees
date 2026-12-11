/- SPDX-License-Identifier: MIT -/

import CTree.SSim.SSim

/-! Simulating alternating output with a nondeterministic printer (← SimpleSim/SimExample.v). -/

section
namespace Examples.SimpleSim
open Event CTree Coinduction

@[implicit_reducible] def PrintE : Effect.{0} := ⟨Bool, fun _ ↦ PUnit⟩
abbrev T := CTree.{0} PrintE B2 PEmpty

def t : T := .iter (fun _ ↦ .vis true fun _ ↦ .vis false fun _ ↦ pure (.inl ())) ()
def u : T := .iter (fun _ ↦ .br' (B₁ := B2) ⟨⟩ fun b ↦ .vis b.down fun _ ↦ pure (.inl ())) ()
def u' : T := .iter (fun _ ↦
  CTree.br2 (CTree.trigger true) (CTree.trigger false) >>= fun _ ↦ pure (.inl ())) ()

theorem unfold_t : t ~ .vis true fun _ ↦ .vis false fun _ ↦ t := by
  apply sbisim_trans sbisim_iter_unfold
  rw [vis_bind]
  apply sb_vis; intro _
  rw [vis_bind]
  apply sb_vis; intro _
  rw [pure_bind']
  exact sb_guard t

theorem unfold_u : u ~ .br' (B₁ := B2) ⟨⟩ fun b ↦ .vis b.down fun _ ↦ u := by
  apply sbisim_trans sbisim_iter_unfold
  rw [br'_bind]
  apply sb_br'
  intro b
  rw [vis_bind]
  apply sb_vis; intro _
  rw [pure_bind']
  exact sb_guard u

theorem unfold_u' : u' ~ CTree.br2 (CTree.trigger true) (CTree.trigger false) >>= fun _ ↦
    .guard u' := by
  apply sbisim_trans sbisim_iter_unfold
  rw [bind_assoc]
  simp only [pure_bind', CTree.iterK]
  exact sbisim_refl _

theorem sim_t_u : t ≲ u := by
  coinduction R hR ih
  apply sbisim_clos_ss (.step hR) _ _ _ _ unfold_t _ (sbisim_symm unfold_u)
  apply step_ss_br_r _ (ULift.up true)
  apply step_ss_vis_id
  intro _
  refine ⟨?_, rfl⟩
  apply sbisim_clos_ss hR _ _ _ _ (sbisim_refl _) _ (sbisim_symm unfold_u)
  step
  apply step_ss_br_r _ (ULift.up false)
  exact step_ss_vis_id _ _ _ fun _ ↦ ⟨ih, rfl⟩

theorem bisim_u_u' : u ~ u' := by
  coinduction R hR ih
  apply sbisim_clos_sb (.step hR) _ _ _ _ unfold_u _ (sbisim_symm unfold_u')
  simp only [CTree.br2, CTree.br', Subeffect.map, br_bind]
  apply step_sb_br_id_gen
  rintro ⟨b⟩
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_trigger] <;>
    apply step_sb_vis_id_gen <;> intro x <;>
    exact ⟨sbisim_clos_sb hR _ _ _ _ (sbisim_refl _) ih (sbisim_symm (sb_guard u')), rfl⟩

end Examples.SimpleSim
