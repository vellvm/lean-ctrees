/- SPDX-License-Identifier: MIT -/
import CTree.Interp.Fold
import CTree.Misc.Pure

/-! State operations for tree interpreters. `StateT` returns `(value, state)`. -/

section
namespace CTree
open Event (Effect Handler Subeffect)

variable {E C : Effect.{u}} {S : Type u}

section StateMonadOperations
variable {M : Type u → Type v}

instance [Functor M] [MonadIter M] : MonadIter (StateT S M) where
  iter body init s := MonadIter.iter (fun (i, s) =>
    (fun (r, s') => Sum.map (·, s') (·, s') r) <$> body i s) (init, s)

variable [Monad M]

instance [MonadBr C M] : MonadBr C (StateT S M) := ⟨fun c s => do let x ← mbr c; pure (x, s)⟩
instance [MonadTrigger E M] : MonadTrigger E (StateT S M) :=
  ⟨fun e s => do let x ← mtrigger e; pure (x, s)⟩
instance [MonadStuck M] : MonadStuck (StateT S M) := ⟨fun _ => mstuck⟩
instance [MonadStep M] : MonadStep (StateT S M) := ⟨fun s => do let _ ← mstep; pure (⟨⟩, s)⟩

end StateMonadOperations

section StateE
variable (S : Type u)

/-- Operations of the state effect (Rocq `stateE`'s constructors `Get`, `Put`). -/
inductive StateOp
  | get
  | put (s : S)

/-- The state effect: `get` answers the state, `put s` answers `⟨⟩`. -/
def stateE : Effect.{u} := ⟨StateOp S, fun | .get => S | .put _ => PUnit⟩

variable {S}

/-- Read the state. -/
def get [stateE S -< E] : CTree.{u} E C S := CTree.trigger' (stateE S) StateOp.get

/-- Overwrite the state. -/
def put [stateE S -< E] (s : S) : CTree.{u} E C PUnit := CTree.trigger' (stateE S) (StateOp.put s)

/-- The standard handler of the state effect. -/
def h_state : Handler (stateE S) (StateT S (CTree.{u} E C))
  | .get => fun s => pure (s, s)
  | .put s' => fun _ => pure (⟨⟩, s')

/-- Re-emit an event, leaving the state unchanged. -/
def pure_state (e : E.I) : StateT S (CTree.{u} E C) (E.O e) := fun s =>
  CTree.trigger e >>= fun x => pure (x, s)

end StateE

end CTree
end

namespace CTree
open Event (Effect Handler Subeffect)

section Congruence
open Coinduction
universe u
variable {E F C D : Effect.{u}} [C -< D] [law : LawfulSubeffect C D]
  {X Y : Type u} {S : Type u} {A : E.I → Type u}

-- A stateless interpreter is the case in which the state is `PUnit`.
private def interpLayer (run : CTree.{u} E C X → S → CTree.{u} F D Y)
    (h : (e : E.I) → S → CTree.{u} F D (A e)) (dec : ∀ e, A e → E.O e × S)
    (enc : X → S → Y) (s : S) :
    CTreeF E C X (CTree E C X) → CTreeF F D Y (CTree F D Y)
  | .ret r => .ret (enc r s)
  | .stuck => .stuck
  | .step q => .step (.guard (run q s))
  | .guard q => .guard (run q s)
  | .vis e k => (h e s >>= fun a => .guard (run (k (dec e a).1) (dec e a).2)).observe
  | .br c k => .br (Subeffect.map (E₂ := D) c).1 fun x =>
      .guard (run (k ((Subeffect.map (E₂ := D) c).2 x)) s)

variable {run : CTree.{u} E C X → S → CTree.{u} F D Y}
  {h : (e : E.I) → S → CTree.{u} F D (A e)} {dec : ∀ e, A e → E.O e × S}
  {enc : X → S → Y}
  (observe_run : ∀ t s, (run t s).observe = interpLayer run h dec enc s t.observe)

private inductive Direct : Label.{u} E → CTreeF E C X (CTree E C X) → CTree E C X → Prop
  | ret (x : X) : Direct (.val x) (.ret x) .stuck
  | step (t : CTree E C X) : Direct .tau (.step t) t
  | obs (e : E.I) (k : E.O e → CTree E C X) (x : E.O e) : Direct (.obs e x) (.vis e k) (k x)

include observe_run law

/-- Follow the silent prefix of a source transition in the interpreter. -/
private theorem interp_reach {l t r} (ht : trans (E := E) (B := C) (R := X) l t r) (s : S) :
    ∃ o, Direct l o r ∧ ∀ l' z, HeadStep l' (interpLayer run h dec enc s o) z →
      trans l' (run t s) z := by
  have go {l o r} (d : HeadStep (E := E) (B := C) (R := X) l o r) :
      ∃ p, Direct l p r ∧ ∀ l' z, HeadStep l' (interpLayer run h dec enc s p) z →
        HeadStep l' (interpLayer run h dec enc s o) z := by
    induction d using HeadStep.induct with
    | @br c x k _ _ _ ih =>
      obtain ⟨p, hp, lift⟩ := ih
      obtain ⟨y, hy⟩ := LawfulSubeffect.map_surj (E₂ := D) c x
      refine ⟨p, hp, fun l' z hz => .br y ?_⟩
      rw [observe_guard]
      refine .guard ?_
      rw [hy, observe_run]
      exact lift l' z hz
    | guard _ ih =>
      obtain ⟨p, hp, lift⟩ := ih
      refine ⟨p, hp, fun l' z hz => .guard ?_⟩
      rw [observe_run]
      exact lift l' z hz
    | step => exact ⟨_, .step _, fun _ _ hz => hz⟩
    | obs x => exact ⟨_, .obs _ _ x, fun _ _ hz => hz⟩
    | val => exact ⟨_, .ret _, fun _ _ hz => hz⟩
  obtain ⟨p, hp, lift⟩ := go (trans_iff_headStep.1 ht)
  exact ⟨p, hp, fun l' z hz => trans_iff_headStep.2 (observe_run t s ▸ lift l' z hz)⟩

private theorem interp_val {x : X} {t r} (ht : trans (.val x) t r) (s : S) :
    trans (.val (enc x s)) (run t s) .stuck := by
  obtain ⟨_, hp, lift⟩ := interp_reach observe_run ht s
  cases hp with | ret => exact lift _ _ .val

private theorem interp_tau {t r} (ht : trans .tau t r) (s : S) :
    trans .tau (run t s) (.guard (run r s)) := by
  obtain ⟨_, hp, lift⟩ := interp_reach observe_run ht s
  cases hp with | step => exact lift _ _ .step

private theorem interp_obs {e : E.I} {x : E.O e} {t r} (ht : trans (.obs e x) t r) (s : S) :
    ∃ k : E.O e → CTree E C X, r = k x ∧ ∀ l' z,
      trans l' (h e s >>= fun a => .guard (run (k (dec e a).1) (dec e a).2)) z →
        trans l' (run t s) z := by
  obtain ⟨_, hp, lift⟩ := interp_reach observe_run ht s
  cases hp with | obs _ k _ => exact ⟨k, rfl, fun _ _ hz => lift _ _ (trans_iff_headStep.1 hz)⟩

omit observe_run law in
private theorem det_bind_guard {V : Type u} {q : CTree.{u} F D V} {a : V}
    (hq : epsilon_det_ret q a) (k : V → CTree.{u} F D Y) :
    q >>= (fun x => .guard (k x)) ~ k a := by
  have hr : q ~ (pure a : CTree F D V) := by
    induction hq with
    | ret he => exact sbisim_of_observe_eq (he.trans (observe_pure _).symm)
    | guard he _ ih =>
      exact sbisim_trans (sbisim_of_observe_eq (he.trans (observe_guard _).symm))
        (sbisim_trans (sb_guard _) ih)
  grw [hr]
  rw [pure_bind']
  exact sb_guard (k a)

/-- Match one output transition, descending in fuel whenever an input event is handled silently. -/
private theorem interp_match (hh : ∀ e s, is_simple (h e s))
    {R : Rel (CTree.{u} F D Y) (CTree F D Y)} (done : R .stuck .stuck)
    (next : ∀ (a b : CTree E C X) s z w, a ~ b → z ~ run a s → w ~ run b s → R z w)
    {t u s l z n} (sim : ss Eq (sbisim Eq) t u) (hz : transWithin n l (run t s) z) :
    ∃ w, trans l (run u s) w ∧ R z w := by
  induction n using Nat.strong_induction_on generalizing t u s l z with
  | ind n ih =>
    unfold transWithin at hz
    rw [observe_run] at hz
    cases he : t.observe <;> rw [he] at hz
    case ret x =>
      cases hz
      obtain ⟨_, b, hb, _, rfl⟩ := sim _ _ (by rw [trans, he]; exact .val)
      exact ⟨_, interp_val observe_run hb s, done⟩
    case stuck => cases hz
    case step a =>
      cases hz
      obtain ⟨_, b, hb, hab, rfl⟩ := sim _ _ (by rw [trans, he]; exact .step)
      exact ⟨_, interp_tau observe_run hb s, next a b s _ _ hab (sb_guard _) (sb_guard _)⟩
    case guard a =>
      cases hz with
      | guard ha =>
        refine ih _ (Nat.lt_succ_self _) (t := a) (u := u) ?_ ha
        exact fun l' r hr => sim l' r (by rw [trans, he]; exact .guard hr)
    case br c k =>
      cases hz with
      | br y hy =>
        rw [observe_guard] at hy
        cases hy with
        | guard ha =>
          refine ih _ (by omega) (t := k ((Subeffect.map (E₂ := D) c).2 y)) (u := u) ?_ ha
          exact fun l' r hr => sim l' r (by rw [trans, he]; exact .br _ hr)
    case vis e k =>
      let cont (k : E.O e → CTree E C X) (a : A e) := run (k (dec e a).1) (dec e a).2
      change transWithin n l (h e s >>= fun a => .guard (cont k a)) z at hz
      have matchObs (a : A e) := sim (.obs e (dec e a).1) _
        (by rw [trans, he]; exact .obs (dec e a).1)
      rcases transWithin_bind_guard_inv hz with ⟨hl, q, hq, rfl⟩ | ⟨a, m, hm, ha, hz⟩
      · rcases hh e s with hv | hr
        · exact False.elim (hl (hv _ _ hq))
        obtain ⟨a, hret⟩ := hr _ _ hq
        obtain ⟨_, b, hb, hab, rfl⟩ := matchObs a
        obtain ⟨k', rfl, lift⟩ := interp_obs observe_run hb s
        exact ⟨_, lift _ _ (trans_bind_l hl hq), next _ _ (dec e a).2 _ _ hab
          (det_bind_guard hret (cont k)) (det_bind_guard hret (cont k'))⟩
      · obtain ⟨_, b, hb, hab, rfl⟩ := matchObs a
        obtain ⟨k', rfl, lift⟩ := interp_obs observe_run hb s
        obtain ⟨w, hw, hr⟩ := ih m hm (sbisim_unfold.1 hab).1 hz
        exact ⟨w, lift _ _ (trans_bind_r ha (.guard hw)), hr⟩

private theorem interp_congr (hh : ∀ e s, is_simple (h e s)) :
    ∀ t u, t ~ u → ∀ s, run t s ~ run u s := by
  coinduction R hR ih
  intro t u htu s
  have forward {a b : CTree E C X} (hab : a ~ b) {l z} (hz : trans l (run a s) z) :
      ∃ w, trans l (run b s) w ∧ R z w := by
    obtain ⟨n, hz⟩ := trans_iff_exists_within.1 hz
    exact interp_match observe_run hh (sb_chain_refl (fun _ => rfl) hR _)
      (fun a b s z w hab hz hw => sbisim_clos_sb hR z _ _ w hz (ih a b hab s) (sbisim_symm hw))
      (sbisim_unfold.1 hab).1 hz
  constructor
  · intro l z hz
    obtain ⟨w, hw, hzw⟩ := forward htu hz
    exact ⟨l, w, hw, hzw, rfl⟩
  · intro l w hw
    obtain ⟨z, hz, hwz⟩ := forward (sbisim_symm htu) hw
    exact ⟨l, z, hz, sb_chain_symm (fun _ _ h => h.symm) hR _ _ hwz, rfl⟩

omit observe_run

@[gcongr]
theorem interp_sbisim_eq {h : Handler E (CTree.{u} F D)} (hh : ∀ e, is_simple (h e))
    {X : Type u} {t u : CTree.{u} E C X} (htu : t ~ u) : interp h t ~ interp h u :=
  interp_congr (run := fun t (_ : PUnit.{u+1}) => interp h t) (h := fun e _ => h e)
    (dec := fun _ a => (a, ⟨⟩)) (enc := fun x _ => x)
    (fun t _ => observe_interp h t) (fun e _ => hh e) t u htu ⟨⟩

@[gcongr]
theorem interp_state_sbisim_eq {h : Handler E (StateT S (CTree.{u} F D))}
    (hh : ∀ e s, is_simple (h e s)) {X : Type u} {t u : CTree.{u} E C X}
    (htu : t ~ u) (s : S) : interp_state h t s ~ interp_state h u s :=
  interp_congr (dec := fun _ => id) (enc := Prod.mk) (observe_interp_state h) hh t u htu s

end Congruence
end CTree
