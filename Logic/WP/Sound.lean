/- SPDX-License-Identifier: MIT -/

import Logic.WP.DWP

/-!
# Soundness and completeness of the weakest preconditions

`RunStep θ` runs a tree with a state: a silent transition keeps the state, and an event
transition takes an answer and a new state that `θ` permits (`EffectWP.Permitted`).

For conjunctive events without miracles, `DWP θ t Q s` holds iff every run from `(t, s)` is finite
and every reachable tree and state
- can return or step,
- returns only values satisfying `Q`,
- can only perform enabled events (`θ.wp e ⊤ s`)
(`DWP.iff_runs`). `DWLP θ t Q s` holds iff the last two points hold (`DWLP.iff_runs`). Soundness
holds without conjunctivity, except for the first point.
-/

universe u w

namespace CTree
open Event (Effect)
open EffectWP (wp_mono)

variable {E C : Effect.{u}} {X : Type u} {θ : EffectWP.{u, w} E}

/-- One step of a run of a tree under `θ`. -/
inductive RunStep (θ : EffectWP.{u, w} E) : CTree E C X × θ.State → CTree E C X × θ.State → Prop
  | tau {t t' s} : trans .tau t t' → RunStep θ (t, s) (t', s)
  | obs {t t' s s'} {e : E.I} {o : E.O e} : trans (.obs e o) t t' → θ.Permitted e s o s' →
      RunStep θ (t, s) (t', s')

variable [θ.Monotonic] {Q : θ.Post X} {t t' u : CTree E C X} {s s' : θ.State}

namespace DWP

theorem runStep {c d : CTree E C X × θ.State} (h : DWP θ c.1 Q c.2) (hs : RunStep θ c d) :
    DWP θ d.1 Q d.2 := by
  cases hs with
  | tau ht => exact (unfold.1 h).2.2.1 _ ht
  | obs ht hp => exact hp _ ((unfold.1 h).2.2.2 _ ⟨_, _, ht⟩) _ ht

theorem reach {d} (h : DWP θ t Q s) (hr : Relation.ReflTransGen (RunStep θ) (t, s) d) :
    DWP θ d.1 Q d.2 := by
  induction hr with
  | refl => exact h
  | tail _ hs ih => exact runStep ih hs

theorem trans_val {x : X} (h : DWP θ t Q s) (ht : trans (.val x) t u) : Q x s :=
  (unfold.1 h).2.1 x u ht

theorem enabled {e : E.I} {o : E.O e} (h : DWP θ t Q s) (ht : trans (.obs e o) t u) :
    θ.wp e (fun _ _ => True) s :=
  wp_mono (fun _ _ _ => trivial) ((unfold.1 h).2.2.2 e ⟨o, u, ht⟩)

/-- A totally correct tree can return or step. -/
theorem progress [θ.Conjunctive] [θ.ExcludedMiracle] (h : DWP θ t Q s) :
    (∃ (x : X) (u : CTree E C X), trans (.val x) t u) ∨ ∃ d, RunStep θ (t, s) d := by
  obtain ⟨l, u, ht⟩ := exists_trans h
  cases l with
  | tau => exact .inr ⟨(u, s), .tau ht⟩
  | val y =>
    obtain rfl := trans_val_invT ht
    exact .inl ⟨y, u, ht⟩
  | obs e o =>
    obtain ⟨o', s', hp⟩ := EffectWP.exists_permitted ((unfold.1 h).2.2.2 e ⟨o, u, ht⟩)
    obtain ⟨u', ht'⟩ := trans_obs_all ht o'
    exact .inr ⟨(u', s'), .obs ht' hp⟩

/-- A totally correct tree has no infinite run. -/
theorem acc (h : DWP θ t Q s) : Acc (fun d c => RunStep θ c d) (t, s) := by
  refine h.induction (P := fun t s => Acc (fun d c => RunStep θ c d) (t, s)) fun t s h => ?_
  refine .intro _ fun d hd => ?_
  cases hd with
  | tau ht => exact h.2.2.1 _ ht
  | obs ht hp => exact hp _ (h.2.2.2 _ ⟨_, _, ht⟩) _ ht

/-- Soundness of total correctness: every run is finite, and every reachable tree can return or
step, returns only values satisfying `Q`, and can only perform enabled events. -/
theorem sound [θ.Conjunctive] [θ.ExcludedMiracle] (h : DWP θ t Q s) :
    Acc (fun d c => RunStep θ c d) (t, s) ∧
      ∀ t' s', Relation.ReflTransGen (RunStep θ) (t, s) (t', s') →
        ((∃ (x : X) (u : CTree E C X), trans (.val x) t' u) ∨ ∃ d, RunStep θ (t', s') d) ∧
          (∀ (x : X) u, trans (.val x) t' u → Q x s') ∧
          ∀ e (o : E.O e) u, trans (.obs e o) t' u → θ.wp e (fun _ _ => True) s' :=
  ⟨h.acc, fun _ _ hr =>
    ⟨(h.reach hr).progress, fun _ _ => (h.reach hr).trans_val, fun _ _ _ => (h.reach hr).enabled⟩⟩

/-- Completeness of total correctness for conjunctive events: a tree whose runs are finite, and
whose reachable trees can return or step, return only values satisfying `Q` and only perform
enabled events, is totally correct. -/
theorem complete [θ.Conjunctive] (hacc : Acc (fun d c => RunStep θ c d) (t, s))
    (h : ∀ t' s', Relation.ReflTransGen (RunStep θ) (t, s) (t', s') →
      ((∃ (x : X) (u : CTree E C X), trans (.val x) t' u) ∨ ∃ d, RunStep θ (t', s') d) ∧
        (∀ (x : X) u, trans (.val x) t' u → Q x s') ∧
        ∀ e (o : E.O e) u, trans (.obs e o) t' u → θ.wp e (fun _ _ => True) s') :
    DWP θ t Q s := by
  suffices ∀ c, Acc (fun d c => RunStep θ c d) c →
      (∀ t' s', Relation.ReflTransGen (RunStep θ) c (t', s') →
        ((∃ (x : X) (u : CTree E C X), trans (.val x) t' u) ∨ ∃ d, RunStep θ (t', s') d) ∧
          (∀ (x : X) u, trans (.val x) t' u → Q x s') ∧
          ∀ e (o : E.O e) u, trans (.obs e o) t' u → θ.wp e (fun _ _ => True) s') →
      DWP θ c.1 Q c.2 from this _ hacc h
  intro c hc
  induction hc with
  | intro c _ ih =>
    intro h
    obtain ⟨hlive, hval, hen⟩ := h c.1 c.2 .refl
    have next d (hd : RunStep θ c d) : DWP θ d.1 Q d.2 :=
      ih d hd fun t' s' hr => h t' s' (.head hd hr)
    refine unfold.2 ⟨.inr ?_, hval, fun u ht => next (u, c.2) (.tau ht), fun e ⟨o, u, ht⟩ =>
      wp_mono (fun o s' hp u hu => next (u, s') (.obs hu hp))
        (EffectWP.wp_permitted (hen e o u ht))⟩
    rcases hlive with ⟨x, u, ht⟩ | ⟨d, hd⟩
    · exact ⟨_, _, ht⟩
    · cases hd with
      | tau ht => exact ⟨_, _, ht⟩
      | obs ht _ => exact ⟨_, _, ht⟩

/-- Total correctness, for conjunctive events without miracles, is exactly: every run is finite,
and every reachable tree can return or step, returns only values satisfying `Q`, and can only
perform enabled events. -/
theorem iff_runs [θ.Conjunctive] [θ.ExcludedMiracle] :
    DWP θ t Q s ↔ Acc (fun d c => RunStep θ c d) (t, s) ∧
      ∀ t' s', Relation.ReflTransGen (RunStep θ) (t, s) (t', s') →
        ((∃ (x : X) (u : CTree E C X), trans (.val x) t' u) ∨ ∃ d, RunStep θ (t', s') d) ∧
          (∀ (x : X) u, trans (.val x) t' u → Q x s') ∧
          ∀ e (o : E.O e) u, trans (.obs e o) t' u → θ.wp e (fun _ _ => True) s' :=
  ⟨sound, fun ⟨hacc, h⟩ => complete hacc h⟩

end DWP

namespace DWLP

theorem runStep {c d : CTree E C X × θ.State} (h : DWLP θ c.1 Q c.2) (hs : RunStep θ c d) :
    DWLP θ d.1 Q d.2 := by
  cases hs with
  | tau ht => exact (unfold.1 h).2.2.1 _ ht
  | obs ht hp => exact hp _ ((unfold.1 h).2.2.2 _ ⟨_, _, ht⟩) _ ht

theorem reach {d} (h : DWLP θ t Q s) (hr : Relation.ReflTransGen (RunStep θ) (t, s) d) :
    DWLP θ d.1 Q d.2 := by
  induction hr with
  | refl => exact h
  | tail _ hs ih => exact runStep ih hs

theorem trans_val {x : X} (h : DWLP θ t Q s) (ht : trans (.val x) t u) : Q x s :=
  (unfold.1 h).2.1 x u ht

theorem enabled {e : E.I} {o : E.O e} (h : DWLP θ t Q s) (ht : trans (.obs e o) t u) :
    θ.wp e (fun _ _ => True) s :=
  wp_mono (fun _ _ _ => trivial) ((unfold.1 h).2.2.2 e ⟨o, u, ht⟩)

/-- Soundness of partial correctness: every reachable tree returns only values satisfying `Q`
and can only perform enabled events. -/
theorem sound (h : DWLP θ t Q s) (hr : Relation.ReflTransGen (RunStep θ) (t, s) (t', s')) :
    (∀ (x : X) u, trans (.val x) t' u → Q x s') ∧
      ∀ e (o : E.O e) u, trans (.obs e o) t' u → θ.wp e (fun _ _ => True) s' :=
  ⟨fun _ _ => (h.reach hr).trans_val, fun _ _ _ => (h.reach hr).enabled⟩

/-- Completeness of partial correctness for conjunctive events: a tree whose reachable trees
return only values satisfying `Q` and only perform enabled events is partially correct. -/
theorem complete [θ.Conjunctive]
    (h : ∀ t' s', Relation.ReflTransGen (RunStep θ) (t, s) (t', s') →
      (∀ (x : X) u, trans (.val x) t' u → Q x s') ∧
        ∀ e (o : E.O e) u, trans (.obs e o) t' u → θ.wp e (fun _ _ => True) s') :
    DWLP θ t Q s := by
  refine coinduction (fun t s => ∀ t' s', Relation.ReflTransGen (RunStep θ) (t, s) (t', s') →
    (∀ (x : X) u, trans (.val x) t' u → Q x s') ∧
      ∀ e (o : E.O e) u, trans (.obs e o) t' u → θ.wp e (fun _ _ => True) s')
    (fun t s h => ?_) h
  obtain ⟨hval, hen⟩ := h t s .refl
  exact ⟨.inl trivial, hval, fun u ht t' s' hr => h t' s' (.head (.tau ht) hr),
    fun e ⟨o, u, ht⟩ => wp_mono (fun o s' hp u hu t'' s'' hr => h t'' s'' (.head (.obs hu hp) hr))
      (EffectWP.wp_permitted (hen e o u ht))⟩

/-- Partial correctness, for conjunctive events, is exactly: every reachable tree returns only
values satisfying `Q` and can only perform enabled events. -/
theorem iff_runs [θ.Conjunctive] :
    DWLP θ t Q s ↔ ∀ t' s', Relation.ReflTransGen (RunStep θ) (t, s) (t', s') →
      (∀ (x : X) u, trans (.val x) t' u → Q x s') ∧
        ∀ e (o : E.O e) u, trans (.obs e o) t' u → θ.wp e (fun _ _ => True) s' :=
  ⟨fun h _ _ hr => h.sound hr, complete⟩

end DWLP

end CTree
