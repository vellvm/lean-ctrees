/- SPDX-License-Identifier: MIT -/

import CTree.SSim.SBisimAlt
import CTree.SSim.IterFacts

/-! Alternative bisimulation can step through a silent branch (← AltBisim/BisimExample.v). -/

section
namespace Examples.AltBisim
open Event CTree Coinduction

@[implicit_reducible] def PrintE : Effect.{0} := ⟨Bool, fun _ ↦ PUnit⟩
abbrev T := CTree.{0} PrintE B2 PEmpty

def t : T := .iter (fun _ ↦
  CTree.br2 (pure (.inl ())) (CTree.trigger true >>= fun _ ↦ pure (.inl ()))) ()
def u : T := .iter (fun _ ↦
  CTree.br2 (CTree.trigger true >>= fun _ ↦ pure (.inl ())) (pure (.inl ()))) ()

theorem unfold_t : t ~ CTree.br2 t (CTree.trigger true >>= fun _ ↦ t) := by
  apply sbisim_trans sbisim_iter_unfold
  rw [CTree.br2, CTree.br', br_bind]
  apply sb_br_id
  rintro ⟨b⟩
  cases b
  · dsimp only [Subeffect.map]
    conv_lhs => arg 1; simp only [Bool.false_eq_true, ↓reduceIte, bind_trigger]
    conv_rhs => simp only [Bool.false_eq_true, ↓reduceIte, bind_trigger]
    rw [vis_bind]
    apply sb_vis; intro _
    rw [pure_bind']
    exact sb_guard t
  · dsimp only [Subeffect.map]
    conv_lhs => arg 1; simp only [↓reduceIte]
    conv_rhs => simp only [↓reduceIte]
    rw [pure_bind']
    exact sb_guard t

theorem unfold_u : u ~ CTree.br2 (CTree.trigger true >>= fun _ ↦ u) u := by
  apply sbisim_trans sbisim_iter_unfold
  rw [CTree.br2, CTree.br', br_bind]
  apply sb_br_id
  rintro ⟨b⟩
  cases b
  · dsimp only [Subeffect.map]
    conv_lhs => arg 1; simp only [Bool.false_eq_true, ↓reduceIte]
    conv_rhs => simp only [Bool.false_eq_true, ↓reduceIte]
    rw [pure_bind']
    exact sb_guard u
  · dsimp only [Subeffect.map]
    conv_lhs => arg 1; simp only [↓reduceIte, bind_trigger]
    conv_rhs => simp only [↓reduceIte, bind_trigger]
    rw [vis_bind]
    apply sb_vis; intro _
    rw [pure_bind']
    exact sb_guard u

theorem bisim_t_u : t ~ u := by
  apply sbisim_sbisim'.2
  unfold sbisim'
  coinduction R hR ih
  intro side
  have ht : t.observe = .br () fun b : ULift Bool ↦
      if b.down then .guard t else .vis true fun _ ↦ .guard t := by
    rw [t, observe_iter]
    simp only [CTree.br2, CTree.br', Subeffect.map, br_bind, bind_trigger, observe_br]
    congr 1; funext ⟨b⟩; cases b <;> simp [CTree.iterK]
  have hu : u.observe = .br () fun b : ULift Bool ↦
      if b.down then .vis true fun _ ↦ .guard u else .guard u := by
    rw [u, observe_iter]
    simp only [CTree.br2, CTree.br', Subeffect.map, br_bind, bind_trigger, observe_br]
    congr 1; funext ⟨b⟩; cases b <;> simp [CTree.iterK]
  apply step_sb'_br ht hu
  · rintro ⟨b⟩
    refine ⟨⟨!b⟩, ?_⟩
    cases b
    · step
      apply step_sb'_vis_id
      refine fun _ ↦ ⟨fun s ↦ ?_, rfl⟩
      step
      exact step_sb'_guard s (ih s)
    · step
      exact step_sb'_guard side (ih side)
  · rintro ⟨b⟩
    refine ⟨⟨!b⟩, ?_⟩
    cases b
    · step
      exact step_sb'_guard side (ih side)
    · step
      apply step_sb'_vis_id
      refine fun _ ↦ ⟨fun s ↦ ?_, rfl⟩
      step
      exact step_sb'_guard s (ih s)

theorem bisim_t'_u'_simple : t ~ u := sbisim_eq_iter (fun _ ↦ br2_commut _ _) ()

end Examples.AltBisim
