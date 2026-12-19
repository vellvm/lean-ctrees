/- SPDX-License-Identifier: MIT -/

import CTree.SSim.SSim

/-! Weak simulation and bisimulation up to a label relation (← Eq/WBisim.v).

There is no weak transition relation: silent moves are `Relation.ReflTransGen (trans .tau)`, the
strong transition relation closed under `tau` steps. -/

universe u
namespace CTree
open Event (Effect)
open Coinduction
variable {E F C D : Effect.{u}} {X Y : Type u}

/-- One round of weak simulation. `u` answers a transition `l` of `t` after silent moves: by
stopping, when `L l .tau`, or by one transition `l'` with `L l l'` and further silent moves. -/
def ws (L : Label.{u} E → Label.{u} F → Prop) :
    Rel (CTree E C X) (CTree F D Y) →o Rel (CTree E C X) (CTree F D Y) where
  toFun R t u := ∀ l t', trans l t t' → ∃ u₁, Relation.ReflTransGen (trans .tau) u u₁ ∧
    ((L l .tau ∧ R t' u₁) ∨
      ∃ l' u₂ u', trans l' u₁ u₂ ∧ Relation.ReflTransGen (trans .tau) u₂ u' ∧ R t' u' ∧ L l l')
  monotone' _ _ h _ _ H l t' ht := by
    obtain ⟨u₁, h₁, h₂ | ⟨l', u₂, u', h₂, h₃, h₄, h₅⟩⟩ := H l t' ht
    · exact ⟨u₁, h₁, .inl ⟨h₂.1, h _ _ h₂.2⟩⟩
    · exact ⟨u₁, h₁, .inr ⟨l', u₂, u', h₂, h₃, h _ _ h₄, h₅⟩⟩

/-- One round of weak bisimulation: `ws` in both directions. -/
def wb (L : Label.{u} E → Label.{u} F → Prop) :
    Rel (CTree E C X) (CTree F D Y) →o Rel (CTree E C X) (CTree F D Y) where
  toFun R t u := ws L R t u ∧ ws (flip L) (flip R) u t
  monotone' _ _ h t u H := ⟨(ws L).mono h t u H.1, (ws (flip L)).mono (fun a b => h b a) u t H.2⟩

def wsim (L : Label.{u} E → Label.{u} F → Prop) : Rel (CTree E C X) (CTree F D Y) :=
  OrderHom.gfp (ws L)

def wbisim (L : Label.{u} E → Label.{u} F → Prop) : Rel (CTree E C X) (CTree F D Y) :=
  OrderHom.gfp (wb L)

variable {L : Label.{u} E → Label.{u} F → Prop} {R : Rel (CTree E C X) (CTree F D Y)}
  {t : CTree E C X} {u : CTree F D Y}

theorem wsim_unfold : wsim L t u ↔ ws L (wsim L) t u :=
  ⟨(ws L).map_gfp.ge t u, b_chain (gfp_chain (ws L)) t u⟩

theorem wbisim_unfold : wbisim L t u ↔ wb L (wbisim L) t u :=
  ⟨(wb L).map_gfp.ge t u, b_chain (gfp_chain (wb L)) t u⟩

theorem ss_le_ws (h : ss L R t u) : ws L R t u := fun l t' ht =>
  let ⟨l', u', hu, hr, hl⟩ := h l t' ht
  ⟨u, .refl, .inr ⟨l', u', u', hu, .refl, hr, hl⟩⟩

theorem ssim_le_wsim (h : ssim L t u) : wsim L t u := by
  revert t u
  coinduction R hR ih
  intro t u h
  exact ss_le_ws ((ss L).mono (fun _ _ h => ih h) _ _ (ssim_unfold.1 h))

theorem sbisim_le_wbisim (h : sbisim L t u) : wbisim L t u := by
  revert t u
  coinduction R hR ih
  intro t u h
  obtain ⟨h₁, h₂⟩ := sbisim_unfold.1 h
  exact ⟨ss_le_ws ((ss L).mono (fun _ _ h => ih h) _ _ h₁),
    ss_le_ws ((ss (flip L)).mono (fun _ _ h => ih h) _ _ h₂)⟩

end CTree
