/- SPDX-License-Identifier: MIT -/
import Examples.CCS.Syntax
import CTree.Misc.Head
import CTree.Interp.Fold

/-! Parallel composition and replication on coinductive residuals (← CCS/Denotation.v). -/

section
namespace Examples.CCS
open Event CTree Coinduction

@[implicit_reducible] def ActionE : Effect.{0} := ⟨action, fun _ ↦ Unit⟩
abbrev ccsC : Effect.{0} := B2
abbrev ccs := CTree.{0} ActionE ccsC PEmpty

def comm (a : action) : Label.{0} ActionE := .obs a ()
def nil : ccs := .stuck
def «prefix» (a : action) (P : ccs) : ccs := .vis a fun _ ↦ P
def plus (P Q : ccs) : ccs := .br2 P Q
def h_new (c : chan) : Handler ActionE (CTree.{0} ActionE ccsC) := fun a ↦
  match a with
  | .Send c' | .Rcv c' => if c = c' then .stuck else CTree.trigger a
def new (c : chan) (P : ccs) : ccs := interp (h_new c) P

/-- One turn of `para`: the residuals of both components are the loop state. -/
def paraBody (s : ccs × ccs) : CTree ActionE ccsC ((ccs × ccs) ⊕ PEmpty) :=
  CTree.br2
    (s.1.head >>= fun
      | .ret r => nomatch r
      | .step p' => .step (pure (.inl (p', s.2)))
      | .vis a kp => CTree.br2 (.vis a fun _ => pure (.inl (kp (), s.2)))
          (s.2.head >>= fun
            | .vis b kq => if are_opposite a b then .step (pure (.inl (kp (), kq ()))) else .stuck
            | _ => .stuck))
    (s.2.head >>= fun
      | .ret r => nomatch r
      | .step q' => .step (pure (.inl (s.1, q')))
      | .vis b kq => .vis b fun _ => pure (.inl (s.1, kq ())))

def para (P Q : ccs) : ccs := .iter paraBody (P, Q)

namespace CCSNotationsSem
scoped infixl:65 " ∥ " => para
end CCSNotationsSem

open scoped CCSNotationsSem

/-- One turn of `parabang P Q`: the residual of the left component is the loop state. -/
def parabangBody (Q : ccs) (p : ccs) : CTree ActionE ccsC (ccs ⊕ PEmpty) :=
  CTree.br2
    (p.head >>= fun
      | .ret r => nomatch r
      | .step p' => .step (pure (.inl p'))
      | .vis a kp => CTree.br2 (.vis a fun _ => pure (.inl (kp ())))
          (Q.head >>= fun
            | .vis b kq =>
              if are_opposite a b then .step (pure (.inl (para (kp ()) (kq ())))) else .stuck
            | _ => .stuck))
    (Q.head >>= fun
      | .ret r => nomatch r
      | .step q' => .step (pure (.inl (para p q')))
      | .vis a kq => CTree.br2 (.vis a fun _ => pure (.inl (para p (kq ()))))
          (Q.head >>= fun
            | .vis b kq' =>
              if are_opposite a b then .step (pure (.inl (para p (para (kq ()) (kq' ()))))) else .stuck
            | _ => .stuck))

def parabang (P Q : ccs) : ccs := .iter (parabangBody Q) P
def bang (P : ccs) : ccs := parabang P P

private abbrev OnlyReturns {X : Type} (t : CTree.{0} ActionE ccsC X) :=
  ∀ ⦃l u⦄, trans l t u → IsVal l

private theorem trans_read {X Y : Type} {t : CTree.{0} ActionE ccsC X}
    {k : X → CTree.{0} ActionE ccsC Y} (ht : OnlyReturns t) {l r} :
    trans l (t >>= k) r ↔ ∃ x, trans (.val x) t .stuck ∧ trans l (k x) r := by
  constructor
  · intro h
    rcases trans_bind_inv h with ⟨hl, _, h, _⟩ | h
    · exact (hl (ht h)).elim
    · exact h
  · rintro ⟨x, hx, hr⟩
    exact trans_bind_r hx hr

private theorem onlyReturns_head (p : ccs) :
    OnlyReturns (p.head : CTree ActionE ccsC (HAction ActionE ccsC PEmpty)) :=
  fun _ _ h ↦ trans_head_inv h

private theorem br2_bind {X Y : Type} (s t : CTree ActionE ccsC X)
    (k : X → CTree ActionE ccsC Y) :
    CTree.br2 s t >>= k = CTree.br2 (s >>= k) (t >>= k) := by
  simp only [CTree.br2, br'_bind]
  congr 1; funext ⟨b⟩; cases b <;> rfl

private theorem trans_ccs_cases {p p' : ccs} {l : Label ActionE} (h : trans l p p') :
    l = .tau ∨ ∃ a, l = comm a := by
  cases l with
  | tau => exact .inl rfl
  | obs a x => cases x; exact .inr ⟨a, rfl⟩
  | @val Y y => cases trans_val_invT h; exact nomatch y

theorem trans_para_iff {p q r : ccs} {l : Label ActionE} :
    trans l (p ∥ q) r ↔
      (∃ p', trans l p p' ∧ r = .guard (p' ∥ q)) ∨
      (∃ q', trans l q q' ∧ r = .guard (p ∥ q')) ∨
      (∃ a b p' q', l = .tau ∧ trans (comm a) p p' ∧ trans (comm b) q q' ∧
        are_opposite a b ∧ r = .guard (p' ∥ q')) := by
  rw [para, trans_iter, paraBody, br2_bind, trans_br2_iff, CTree.bind_assoc, CTree.bind_assoc,
    trans_read (onlyReturns_head p), trans_read (onlyReturns_head q)]
  constructor
  · rintro (⟨act, hact, hr⟩ | ⟨act, hact, hr⟩)
    · cases act with
      | ret x => exact nomatch x
      | step p' =>
        simp only [step_bind, pure_bind', CTree.iterK] at hr
        obtain ⟨rfl, rfl⟩ := trans_step_inv hr
        exact .inl ⟨p', trans_ABr hact, rfl⟩
      | vis a kp =>
        rw [br2_bind, trans_br2_iff] at hr
        rcases hr with hr | hr
        · simp only [vis_bind, pure_bind', CTree.iterK] at hr
          obtain ⟨⟨⟩, rfl, rfl⟩ := trans_vis_inv hr
          exact .inl ⟨kp (), trans_AVis hact (), rfl⟩
        · rw [CTree.bind_assoc, trans_read (onlyReturns_head q)] at hr
          obtain ⟨actq, hactq, hr⟩ := hr
          cases actq with
          | vis b kq =>
            by_cases hop : are_opposite a b = true
            · simp only [hop, ↓reduceIte, step_bind, pure_bind', CTree.iterK] at hr
              obtain ⟨rfl, rfl⟩ := trans_step_inv hr
              exact .inr (.inr ⟨a, b, kp (), kq (), rfl, trans_AVis hact (),
                trans_AVis hactq (), hop, rfl⟩)
            · simp [hop] at hr
              exact (trans_stuck_inv hr).elim
          | ret x => exact nomatch x
          | step _ => rw [stuck_bind] at hr; exact (trans_stuck_inv hr).elim
    · cases act with
      | ret x => exact nomatch x
      | step q' =>
        simp only [step_bind, pure_bind', CTree.iterK] at hr
        obtain ⟨rfl, rfl⟩ := trans_step_inv hr
        exact .inr (.inl ⟨q', trans_ABr hact, rfl⟩)
      | vis b kq =>
        simp only [vis_bind, pure_bind', CTree.iterK] at hr
        obtain ⟨⟨⟩, rfl, rfl⟩ := trans_vis_inv hr
        exact .inr (.inl ⟨kq (), trans_AVis hact (), rfl⟩)
  · rintro (⟨p', hp, rfl⟩ | ⟨q', hq, rfl⟩ | ⟨a, b, p', q', rfl, hp, hq, hop, rfl⟩)
    · rcases trans_ccs_cases hp with rfl | ⟨a, rfl⟩
      · refine .inl ⟨.step p', trans_head_tau hp, ?_⟩
        simp only [step_bind, pure_bind', CTree.iterK]; exact trans.step
      · obtain ⟨kp, hkp, rfl⟩ := trans_head_obs (F := ActionE) (C := ccsC) hp
        refine .inl ⟨.vis a kp, hkp, ?_⟩
        rw [br2_bind, trans_br2_iff]
        left
        simp only [vis_bind, pure_bind', CTree.iterK]; exact trans.obs (E := ActionE) (e := a) ()
    · rcases trans_ccs_cases hq with rfl | ⟨b, rfl⟩
      · refine .inr ⟨.step q', trans_head_tau hq, ?_⟩
        simp only [step_bind, pure_bind', CTree.iterK]; exact trans.step
      · obtain ⟨kq, hkq, rfl⟩ := trans_head_obs (F := ActionE) (C := ccsC) hq
        refine .inr ⟨.vis b kq, hkq, ?_⟩
        simp only [vis_bind, pure_bind', CTree.iterK]; exact trans.obs (E := ActionE) (e := b) ()
    · obtain ⟨kp, hkp, rfl⟩ := trans_head_obs (F := ActionE) (C := ccsC) hp
      obtain ⟨kq, hkq, rfl⟩ := trans_head_obs (F := ActionE) (C := ccsC) hq
      refine .inl ⟨.vis a kp, hkp, ?_⟩
      rw [br2_bind, trans_br2_iff]
      right
      rw [CTree.bind_assoc, trans_read (onlyReturns_head q)]
      refine ⟨.vis b kq, hkq, ?_⟩
      simp only [hop, ↓reduceIte, step_bind, pure_bind', CTree.iterK]
      exact trans.step

theorem trans_parabang_iff {p q r : ccs} {l : Label ActionE} :
    trans l (parabang p q) r ↔
      (∃ p', trans l p p' ∧ r = .guard (parabang p' q)) ∨
      (∃ q', trans l q q' ∧ r = .guard (parabang (p ∥ q') q)) ∨
      (∃ a b p' q', l = .tau ∧ trans (comm a) p p' ∧ trans (comm b) q q' ∧
        are_opposite a b ∧ r = .guard (parabang (p' ∥ q') q)) ∨
      (∃ a b q' q'', l = .tau ∧ trans (comm a) q q' ∧ trans (comm b) q q'' ∧
        are_opposite a b ∧ r = .guard (parabang (p ∥ (q' ∥ q'')) q)) := by
  rw [parabang, trans_iter, parabangBody, br2_bind, trans_br2_iff, CTree.bind_assoc, CTree.bind_assoc,
    trans_read (onlyReturns_head p), trans_read (onlyReturns_head q)]
  constructor
  · rintro (⟨act, hact, hr⟩ | ⟨act, hact, hr⟩)
    · cases act with
      | ret x => exact nomatch x
      | step p' =>
        simp only [step_bind, pure_bind', CTree.iterK] at hr
        obtain ⟨rfl, rfl⟩ := trans_step_inv hr
        exact .inl ⟨p', trans_ABr hact, rfl⟩
      | vis a kp =>
        rw [br2_bind, trans_br2_iff] at hr
        rcases hr with hr | hr
        · simp only [vis_bind, pure_bind', CTree.iterK] at hr
          obtain ⟨⟨⟩, rfl, rfl⟩ := trans_vis_inv hr
          exact .inl ⟨kp (), trans_AVis hact (), rfl⟩
        · rw [CTree.bind_assoc, trans_read (onlyReturns_head q)] at hr
          obtain ⟨actq, hactq, hr⟩ := hr
          cases actq with
          | vis b kq =>
            by_cases hop : are_opposite a b = true
            · simp only [hop, ↓reduceIte, step_bind, pure_bind', CTree.iterK] at hr
              obtain ⟨rfl, rfl⟩ := trans_step_inv hr
              exact .inr (.inr (.inl ⟨a, b, kp (), kq (), rfl, trans_AVis hact (),
                trans_AVis hactq (), hop, rfl⟩))
            · simp [hop] at hr
              exact (trans_stuck_inv hr).elim
          | ret x => exact nomatch x
          | step _ => rw [stuck_bind] at hr; exact (trans_stuck_inv hr).elim
    · cases act with
      | ret x => exact nomatch x
      | step q' =>
        simp only [step_bind, pure_bind', CTree.iterK] at hr
        obtain ⟨rfl, rfl⟩ := trans_step_inv hr
        exact .inr (.inl ⟨q', trans_ABr hact, rfl⟩)
      | vis a kq =>
        rw [br2_bind, trans_br2_iff] at hr
        rcases hr with hr | hr
        · simp only [vis_bind, pure_bind', CTree.iterK] at hr
          obtain ⟨⟨⟩, rfl, rfl⟩ := trans_vis_inv hr
          exact .inr (.inl ⟨kq (), trans_AVis hact (), rfl⟩)
        · rw [CTree.bind_assoc, trans_read (onlyReturns_head q)] at hr
          obtain ⟨actq', hactq', hr⟩ := hr
          cases actq' with
          | vis b kq' =>
            by_cases hop : are_opposite a b = true
            · simp only [hop, ↓reduceIte, step_bind, pure_bind', CTree.iterK] at hr
              obtain ⟨rfl, rfl⟩ := trans_step_inv hr
              exact .inr (.inr (.inr ⟨a, b, kq (), kq' (), rfl, trans_AVis hact (),
                trans_AVis hactq' (), hop, rfl⟩))
            · simp [hop] at hr
              exact (trans_stuck_inv hr).elim
          | ret x => exact nomatch x
          | step _ => rw [stuck_bind] at hr; exact (trans_stuck_inv hr).elim
  · rintro (⟨p', hp, rfl⟩ | ⟨q', hq, rfl⟩ | ⟨a, b, p', q', rfl, hp, hq, hop, rfl⟩ |
      ⟨a, b, q', q'', rfl, hq, hq', hop, rfl⟩)
    · rcases trans_ccs_cases hp with rfl | ⟨a, rfl⟩
      · refine .inl ⟨.step p', trans_head_tau hp, ?_⟩
        simp only [step_bind, pure_bind', CTree.iterK]; exact trans.step
      · obtain ⟨kp, hkp, rfl⟩ := trans_head_obs (F := ActionE) (C := ccsC) hp
        refine .inl ⟨.vis a kp, hkp, ?_⟩
        rw [br2_bind, trans_br2_iff]
        left
        simp only [vis_bind, pure_bind', CTree.iterK]; exact trans.obs (E := ActionE) (e := a) ()
    · rcases trans_ccs_cases hq with rfl | ⟨a, rfl⟩
      · refine .inr ⟨.step q', trans_head_tau hq, ?_⟩
        simp only [step_bind, pure_bind', CTree.iterK]; exact trans.step
      · obtain ⟨kq, hkq, rfl⟩ := trans_head_obs (F := ActionE) (C := ccsC) hq
        refine .inr ⟨.vis a kq, hkq, ?_⟩
        rw [br2_bind, trans_br2_iff]
        left
        simp only [vis_bind, pure_bind', CTree.iterK]; exact trans.obs (E := ActionE) (e := a) ()
    · obtain ⟨kp, hkp, rfl⟩ := trans_head_obs (F := ActionE) (C := ccsC) hp
      obtain ⟨kq, hkq, rfl⟩ := trans_head_obs (F := ActionE) (C := ccsC) hq
      refine .inl ⟨.vis a kp, hkp, ?_⟩
      rw [br2_bind, trans_br2_iff]
      right
      rw [CTree.bind_assoc, trans_read (onlyReturns_head q)]
      refine ⟨.vis b kq, hkq, ?_⟩
      simp only [hop, ↓reduceIte, step_bind, pure_bind', CTree.iterK]
      exact trans.step
    · obtain ⟨kq, hkq, rfl⟩ := trans_head_obs (F := ActionE) (C := ccsC) hq
      obtain ⟨kq', hkq', rfl⟩ := trans_head_obs (F := ActionE) (C := ccsC) hq'
      refine .inr ⟨.vis a kq, hkq, ?_⟩
      rw [br2_bind, trans_br2_iff]
      right
      rw [CTree.bind_assoc, trans_read (onlyReturns_head q)]
      refine ⟨.vis b kq', hkq', ?_⟩
      simp only [hop, ↓reduceIte, step_bind, pure_bind', CTree.iterK]
      exact trans.step

end Examples.CCS
