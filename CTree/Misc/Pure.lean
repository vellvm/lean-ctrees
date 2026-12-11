/- SPDX-License-Identifier: MIT -/
import CTree.Eq.Trans

/-! Simple handlers and deterministic silent returns (← Misc/Pure.v, Eq/Epsilon.v). -/

section
universe u
namespace CTree
open Event (Effect Subeffect)
variable {E B : Effect.{u}} {X : Type u}

inductive epsilon_det_ret : CTree.{u} E B X → X → Prop
  | ret {t r} : t.observe = .ret r → epsilon_det_ret t r
  | guard {t t' r} : t.observe = .guard t' → epsilon_det_ret t' r → epsilon_det_ret t r

def is_simple (t : CTree.{u} E B X) : Prop :=
  (∀ l t', trans l t t' → IsVal l) ∨ (∀ l t', trans l t t' → ∃ r, epsilon_det_ret t' r)

theorem is_simple_ret (r : X) : is_simple (pure r : CTree.{u} E B X) := by
  left; intro l _ ht
  obtain ⟨rfl, rfl⟩ := trans_ret_inv ht
  exact .val r

theorem is_simple_trigger (e : E.I) : is_simple (CTree.trigger (B := B) e) := by
  right; intro l _ ht
  obtain ⟨x, rfl, rfl⟩ := trans_vis_inv ht
  exact ⟨x, .ret (observe_pure x)⟩

theorem is_simple_trigger' (E₁ : Effect.{u}) [E₁ -< E] (e : E₁.I) :
    is_simple (CTree.trigger' (E := E) (B := B) E₁ e) := by
  right; intro l _ ht
  obtain ⟨x, rfl, rfl⟩ := trans_vis_inv ht
  exact ⟨_, .ret (observe_pure _)⟩

section Bounded
variable {Y : Type u}

/-- A transition with fuel for silent prefixes. Each branch or guard consumes one unit. -/
inductive HeadStep.Within : Nat → Label.{u} E → CTreeF E B X (CTree E B X) → CTree E B X → Prop
  | br {c : B.I} (x : B.O c) {k : B.O c → CTree E B X} {n l r} :
      Within n l (k x).observe r → Within (n+1) l (.br c k) r
  | guard {a : CTree E B X} {n l r} : Within n l a.observe r → Within (n+1) l (.guard a) r
  | step {n a} : Within (n+1) .tau (.step a) a
  | obs {n} {e : E.I} {k : E.O e → CTree E B X} (x : E.O e) :
      Within (n+1) (.obs e x) (.vis e k) (k x)
  | val {n x} : Within (n+1) (.val x) (.ret x) .stuck

abbrev transWithin (n : Nat) (l : Label.{u} E) (t r : CTree E B X) :=
  HeadStep.Within n l t.observe r

theorem trans_iff_exists_within {l : Label.{u} E} {t r : CTree E B X} :
    trans l t r ↔ ∃ n, transWithin n l t r := by
  rw [trans_iff_headStep]
  unfold transWithin
  generalize t.observe = o
  constructor
  · intro h
    induction h using HeadStep.induct with
    | br x _ ih => obtain ⟨_, h⟩ := ih; exact ⟨_, .br x h⟩
    | guard _ ih => obtain ⟨_, h⟩ := ih; exact ⟨_, .guard h⟩
    | step => exact ⟨1, .step⟩
    | obs x => exact ⟨1, .obs x⟩
    | val => exact ⟨1, .val⟩
  · rintro ⟨n, h⟩
    induction h with
    | br x _ ih => exact .br x ih
    | guard _ ih => exact .guard ih
    | step => exact .step
    | obs x => exact .obs x
    | val => exact .val

/-- If the handler returns silently, the continuation has strictly less fuel. -/
theorem transWithin_bind_guard_inv {n} {l : Label.{u} E} {t : CTree E B X}
    {k : X → CTree E B Y} {r} (h : transWithin n l (t >>= fun x ↦ .guard (k x)) r) :
    (¬ IsVal l ∧ ∃ q, trans l t q ∧ r = q >>= fun x ↦ .guard (k x)) ∨
      ∃ x m, m < n ∧ trans (.val x) t .stuck ∧ transWithin m l (k x) r := by
  unfold transWithin at h
  generalize ho : (t >>= fun x ↦ CTree.guard (k x)).observe = o at h
  induction h generalizing t with
  | br x _ ih =>
    rcases observe_bind_br_inv ho with ⟨_, _, he⟩ | ⟨g, hg, he⟩
    · rw [observe_guard] at he; cases he
    · rcases ih (t := g x) (by rw [he x]) with ⟨hl, q, hq, hr⟩ | ⟨z, m, hm, hz, hr⟩
      · exact .inl ⟨hl, q, by rw [trans, hg]; exact .br x hq, hr⟩
      · exact .inr ⟨z, m, Nat.lt_succ_of_lt hm, by rw [trans, hg]; exact .br x hz, hr⟩
  | guard h ih =>
    rcases observe_bind_guard_inv ho with ⟨z, hz, he⟩ | ⟨a, ha, rfl⟩
    · rw [observe_guard] at he; cases he
      exact .inr ⟨z, _, Nat.lt_succ_self _, by rw [trans, hz]; exact .val, h⟩
    · rcases ih (t := a) rfl with ⟨hl, q, hq, hr⟩ | ⟨z, m, hm, hz, hr⟩
      · exact .inl ⟨hl, q, by rw [trans, ha]; exact .guard hq, hr⟩
      · exact .inr ⟨z, m, Nat.lt_succ_of_lt hm, by rw [trans, ha]; exact .guard hz, hr⟩
  | step =>
    rcases observe_bind_step_inv ho with ⟨_, _, he⟩ | ⟨a, ha, rfl⟩
    · rw [observe_guard] at he; cases he
    · exact .inl ⟨isVal_tau, a, by rw [trans, ha]; exact .step, rfl⟩
  | obs x =>
    rcases observe_bind_vis_inv ho with ⟨_, _, he⟩ | ⟨g, hg, he⟩
    · rw [observe_guard] at he; cases he
    · exact .inl ⟨isVal_obs, g x, by rw [trans, hg]; exact .obs x, he x⟩
  | val => obtain ⟨_, _, he⟩ := observe_bind_ret_inv ho; rw [observe_guard] at he; cases he

end Bounded

end CTree
