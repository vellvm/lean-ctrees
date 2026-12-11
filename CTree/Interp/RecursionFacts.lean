/- SPDX-License-Identifier: MIT -/
import CTree.Interp.Recursion
import CTree.Interp.FoldStateT

/-!
# Properties of `mrec` and `rec`

`mrec` and `rec` are special cases of interpretation: `mrec_as_interp` and `rec_as_interp` run a
body under the handler `mrecursive`, which answers a call with `mrec` and re-emits every other
event (← `Interp/RecursionFacts.v`).

A guard is not a transition. The proofs therefore follow a transition through its silent prefix
by induction on its fuel (`transWithin`).
-/

section
universe u
namespace CTree
open Event (Effect Handler)
open CTree Coinduction

variable {D E B : Effect.{u}} (ctx : Handler D (CTree.{u} (D ⊕ₑ E) B)) {T U : Type u}

/-- One layer of `interp_mrec` (Rocq `unfold_interp_mrec`, with `_interp_mrec` inlined). -/
theorem observe_interp_mrec (t : CTree.{u} (D ⊕ₑ E) B T) :
    (interp_mrec ctx t).observe = match t.observe with
      | .ret r => .ret r
      | .stuck => .stuck
      | .step q => .step (.guard (interp_mrec ctx q))
      | .guard q => .guard (interp_mrec ctx q)
      | .vis (.inl d) k => .guard (interp_mrec ctx (ctx d >>= k))
      | .vis (.inr e) k => .vis e fun x ↦ .guard (interp_mrec ctx (k x))
      | .br c k => .br c fun x ↦ .guard (interp_mrec ctx (k x)) := by
  rw [interp_mrec, observe_iter, observe_bind, interp_mrec_match]
  cases t.observe with
  | vis e k => cases e <;> simp [CTreeF.bind, iterK, interp_mrec]
  | _ => simp [CTreeF.bind, iterK, interp_mrec]

/-- `interp_mrec` commutes with `bind`. Both sides expose the same constructors, layer by layer. -/
theorem interp_mrec_bind (t : CTree.{u} (D ⊕ₑ E) B U) (k : U → CTree.{u} (D ⊕ₑ E) B T) :
    interp_mrec ctx (t >>= k) ~ interp_mrec ctx t >>= fun x ↦ interp_mrec ctx (k x) := by
  let S (a b : CTree.{u} E B T) := a = b ∨
    ∃ (U : Type u) (t : CTree.{u} (D ⊕ₑ E) B U) (k : U → CTree.{u} (D ⊕ₑ E) B T),
      a.observe = (interp_mrec ctx (t >>= k)).observe ∧
      b.observe = (interp_mrec ctx t >>= fun x ↦ interp_mrec ctx (k x)).observe
  have same (o : CTreeF E B T (CTree.{u} E B T)) : CTreeF.Matches S o o :=
    CTreeF.Matches.refl (fun _ => .inl rfl) o
  refine sbisim_of_matching_heads S ?_ _ _ (.inr ⟨U, t, k, rfl, rfl⟩)
  rintro a b (rfl | ⟨U, t, k, ha, hb⟩)
  · exact same _
  rw [ha, hb, observe_bind, observe_interp_mrec, observe_interp_mrec, observe_bind]
  cases t.observe with
  | ret r =>
    simp only [CTreeF.bind]
    rw [← observe_interp_mrec]
    exact same _
  | stuck => exact .stuck
  | step q =>
    refine .step (.inr ⟨U, .guard q, k, ?_, ?_⟩)
    · rw [observe_guard, guard_bind, observe_interp_mrec, observe_guard]
    · simp only [observe_bind, observe_interp_mrec, observe_guard]
  | guard q => exact .guard (.inr ⟨U, q, k, rfl, rfl⟩)
  | vis e h =>
    cases e with
    | inl d => exact .guard (.inr ⟨_, ctx d >>= h, k, by rw [bind_assoc], rfl⟩)
    | inr e =>
      refine .vis e fun x ↦ .inr ⟨U, .guard (h x), k, ?_, ?_⟩
      · rw [observe_guard, guard_bind, observe_interp_mrec, observe_guard]
      · simp only [observe_bind, observe_interp_mrec, observe_guard]
  | br c h =>
    refine .br c fun x ↦ .inr ⟨U, .guard (h x), k, ?_, ?_⟩
    · rw [observe_guard, guard_bind, observe_interp_mrec, observe_guard]
    · simp only [observe_bind, observe_interp_mrec, observe_guard]
/-- The handler under which `interp` agrees with `interp_mrec`: a call runs `mrec ctx`, any other
event is re-emitted. -/
def mrecursive : Handler (D ⊕ₑ E) (CTree.{u} E B) :=
  Event.h_sum (mrec ctx) fun e ↦ .trigger e

/-- Rocq's `interp (mrecursive ctx) t`. -/
local notation "ℑ" t:max => interp (mrecursive ctx) t

/-- Interpreting one event is handling it with `mrecursive` (Rocq proves only `≲`). -/
theorem interp_mrec_trigger (a : (D ⊕ₑ E).I) :
    interp_mrec ctx (.trigger a) ~ mrecursive ctx a := by
  cases a with
  | inl d =>
    have h1 : interp_mrec ctx (.trigger (E := D ⊕ₑ E) (.inl d)) =
        .guard (interp_mrec ctx (ctx d >>= pure)) :=
      observe_inj (by rw [observe_interp_mrec, CTree.trigger, observe_vis, observe_guard])
    calc interp_mrec ctx (.trigger (E := D ⊕ₑ E) (.inl d))
        = .guard (interp_mrec ctx (ctx d >>= pure)) := h1
      _ ~ interp_mrec ctx (ctx d >>= pure) := sb_guard _
      _ = mrec ctx d := by rw [bind_pure]; rfl
  | inr e =>
    have h1 : interp_mrec ctx (.trigger (E := D ⊕ₑ E) (.inr e)) =
        .vis e fun x ↦ .guard (interp_mrec ctx (pure x)) :=
      observe_inj (by rw [observe_interp_mrec, CTree.trigger, observe_vis, observe_vis])
    calc interp_mrec ctx (.trigger (E := D ⊕ₑ E) (.inr e))
        = .vis e fun x ↦ .guard (interp_mrec ctx (pure x)) := h1
      _ ~ mrecursive ctx (.inr e) := sb_vis e fun x ↦
          sbisim_trans (sb_guard _) (sbisim_of_observe_eq (by rw [observe_interp_mrec, observe_pure, observe_pure]))

private theorem observe_interp_mrecursive (t : CTree.{u} (D ⊕ₑ E) B T) :
    (ℑ t).observe = match t.observe with
      | .ret r => .ret r
      | .stuck => .stuck
      | .step q => .step (.guard (ℑ q))
      | .guard q => .guard (ℑ q)
      | .vis a k => (mrecursive ctx a >>= fun x ↦ .guard (ℑ (k x))).observe
      | .br c k => .br c fun x ↦ .guard (ℑ (k x)) := by
  rw [observe_interp]
  cases t.observe <;> rfl

/-- A transition of `interp_mrec ctx (t >>= k)` belongs to `t`, or to `k` once `t` has returned,
and then needs no more fuel. -/
private theorem interp_mrec_bind_inv {n : Nat} {l : Label.{u} E}
    {t : CTree.{u} (D ⊕ₑ E) B U} {k : U → CTree.{u} (D ⊕ₑ E) B T}
    {z : CTree.{u} E B T}
    (h : transWithin n l (interp_mrec ctx (t >>= k)) z) :
    (¬ IsVal l ∧ ∃ q, trans l (interp_mrec ctx t) (.guard (interp_mrec ctx q)) ∧
        z = .guard (interp_mrec ctx (q >>= k))) ∨
      ∃ x m, m ≤ n ∧ trans (.val x) (interp_mrec ctx t) .stuck ∧
        transWithin m l (interp_mrec ctx (k x)) z := by
  induction n using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    have toK {l' w} (hw : HeadStep l' (interp_mrec ctx t).observe w) :
        trans l' (interp_mrec ctx t) w := trans_iff_headStep.2 hw
    unfold transWithin at h
    rw [observe_interp_mrec, observe_bind] at h
    rw [observe_interp_mrec] at toK
    cases he : t.observe <;> rw [he] at h toK
    case ret r =>
      exact .inr ⟨r, n, le_rfl, toK .val, by rw [transWithin, observe_interp_mrec]; exact h⟩
    case stuck => cases h
    case step q => cases h; exact .inl ⟨isVal_tau, q, toK .step, rfl⟩
    case guard q =>
      cases h with | guard hq =>
      rcases ih _ (Nat.lt_succ_self _) hq with ⟨hl, q', hq', rfl⟩ | ⟨x, m, hm, hx, hq'⟩
      · exact .inl ⟨hl, q', toK (.guard (trans_iff_headStep.1 hq')), rfl⟩
      · exact .inr ⟨x, m, by omega, toK (.guard (trans_iff_headStep.1 hx)), hq'⟩
    case br b g =>
      cases h with | br y hy =>
      rw [observe_guard] at hy
      cases hy with | guard hq =>
      rcases ih _ (by omega) hq with ⟨hl, q', hq', rfl⟩ | ⟨x, m, hm, hx, hq'⟩
      · exact .inl ⟨hl, q', toK (.br y (by rw [observe_guard]; exact .guard (trans_iff_headStep.1 hq'))), rfl⟩
      · exact .inr ⟨x, m, by omega, toK (.br y (by rw [observe_guard]; exact .guard (trans_iff_headStep.1 hx))), hq'⟩
    case vis a g =>
      cases a with
      | inr e => cases h; exact .inl ⟨isVal_obs, g _, toK (.obs _), rfl⟩
      | inl d =>
        cases h with | guard hq =>
        rw [← bind_assoc] at hq
        rcases ih _ (Nat.lt_succ_self _) hq with ⟨hl, q', hq', rfl⟩ | ⟨x, m, hm, hx, hq'⟩
        · exact .inl ⟨hl, q', toK (.guard (trans_iff_headStep.1 hq')), rfl⟩
        · exact .inr ⟨x, m, by omega, toK (.guard (trans_iff_headStep.1 hx)), hq'⟩

/-- `interp_mrec` is interpretation by `mrecursive`. The two sides guard a call at different
points (on entry, on return), so each direction follows one transition by its fuel. -/
theorem interp_mrec_as_interp (c : CTree.{u} (D ⊕ₑ E) B T) : interp_mrec ctx c ~ ℑ c := by
  revert c
  coinduction R hR ih
  intro c
  have done : R .stuck .stuck := sb_chain_refl (fun _ ↦ rfl) hR _
  have guards (q : CTree.{u} (D ⊕ₑ E) B T) : R (.guard (interp_mrec ctx q)) (.guard (ℑ q)) :=
    sbisim_clos_sb hR _ _ _ _ (sb_guard _) (ih q) (sbisim_symm (sb_guard _))
  have conts {V : Type u} (q : CTree.{u} E B V)
      (k : V → CTree.{u} (D ⊕ₑ E) B T) :
      R (q >>= fun x ↦ interp_mrec ctx (k x)) (q >>= fun x ↦ .guard (ℑ (k x))) :=
    sb_chain_bind_eq hR (sbisim_refl q) fun x ↦
      sbisim_clos_sb hR _ _ _ _ (sbisim_refl _) (ih _) (sbisim_symm (sb_guard _))
  have fwd (n : Nat) : ∀ (c : CTree.{u} (D ⊕ₑ E) B T) l z,
      transWithin n l (interp_mrec ctx c) z → ∃ w, trans l (ℑ c) w ∧ R z w := by
    induction n using Nat.strong_induction_on with
    | ind n ih' =>
      intro c l z hz
      have toJ {w} (hw : HeadStep l (ℑ c).observe w) : trans l (ℑ c) w := trans_iff_headStep.2 hw
      unfold transWithin at hz
      rw [observe_interp_mrec] at hz
      rw [observe_interp_mrecursive] at toJ
      cases he : c.observe <;> rw [he] at hz toJ
      case ret r => cases hz; exact ⟨_, toJ .val, done⟩
      case stuck => cases hz
      case step q => cases hz; exact ⟨_, toJ .step, guards q⟩
      case guard q =>
        cases hz with | guard hq =>
        obtain ⟨w, hw, hr⟩ := ih' _ (Nat.lt_succ_self _) q _ _ hq
        exact ⟨w, toJ (.guard (trans_iff_headStep.1 hw)), hr⟩
      case br b k =>
        cases hz with | br y hy =>
        rw [observe_guard] at hy
        cases hy with | guard hq =>
        obtain ⟨w, hw, hr⟩ := ih' _ (by omega) (k y) _ _ hq
        exact ⟨w, toJ (.br y (by rw [observe_guard]; exact .guard (trans_iff_headStep.1 hw))), hr⟩
      case vis a k =>
        cases a with
        | inr e =>
          cases hz
          have hv : (mrecursive ctx (.inr e) >>= fun x ↦ .guard (ℑ (k x))).observe =
              .vis e fun x ↦ .guard (ℑ (k x)) := by
            simp only [mrecursive, Event.h_sum, bind_trigger, observe_vis]
          exact ⟨_, toJ (by dsimp only; rw [hv]; exact .obs _), guards _⟩
        | inl d =>
          cases hz with | guard hq =>
          rcases interp_mrec_bind_inv ctx hq with ⟨hl, q, hq', rfl⟩ | ⟨x, m, hm, hx, hq'⟩
          · exact ⟨_, toJ (trans_iff_headStep.1 (trans_bind_l hl hq')),
              sbisim_clos_sb hR _ _ _ _ (sbisim_trans (sb_guard _) (interp_mrec_bind ctx q k))
                (conts _ k) (guard_bind _ _ ▸ sbisim_symm (sb_guard _))⟩
          · obtain ⟨w, hw, hr⟩ := ih' m (by omega) (k x) _ _ hq'
            exact ⟨w, toJ (trans_iff_headStep.1 (trans_bind_r hx (.guard hw))), hr⟩
  have bwd (n : Nat) : ∀ (c : CTree.{u} (D ⊕ₑ E) B T) l z,
      transWithin n l (ℑ c) z → ∃ w, trans l (interp_mrec ctx c) w ∧ R w z := by
    induction n using Nat.strong_induction_on with
    | ind n ih' =>
      intro c l z hz
      have toK {w} (hw : HeadStep l (interp_mrec ctx c).observe w) :
          trans l (interp_mrec ctx c) w := trans_iff_headStep.2 hw
      unfold transWithin at hz
      rw [observe_interp_mrecursive] at hz
      rw [observe_interp_mrec] at toK
      cases he : c.observe <;> rw [he] at hz toK
      case ret r => cases hz; exact ⟨_, toK .val, done⟩
      case stuck => cases hz
      case step q => cases hz; exact ⟨_, toK .step, guards q⟩
      case guard q =>
        cases hz with | guard hq =>
        obtain ⟨w, hw, hr⟩ := ih' _ (Nat.lt_succ_self _) q _ _ hq
        exact ⟨w, toK (.guard (trans_iff_headStep.1 hw)), hr⟩
      case br b k =>
        cases hz with | br y hy =>
        rw [observe_guard] at hy
        cases hy with | guard hq =>
        obtain ⟨w, hw, hr⟩ := ih' _ (by omega) (k y) _ _ hq
        exact ⟨w, toK (.br y (by rw [observe_guard]; exact .guard (trans_iff_headStep.1 hw))), hr⟩
      case vis a k =>
        cases a with
        | inr e =>
          simp only [mrecursive, Event.h_sum, bind_trigger, observe_vis] at hz
          cases hz; exact ⟨_, toK (.obs _), guards _⟩
        | inl d =>
          have split := (sbisim_unfold.1 (interp_mrec_bind ctx (ctx d) k)).2
          rcases transWithin_bind_guard_inv hz with ⟨hl, q, hq, rfl⟩ | ⟨x, m, hm, hx, hq⟩
          · obtain ⟨_, w, hw, hwq, rfl⟩ := split _ _ (trans_bind_l hl hq)
            exact ⟨w, toK (.guard (trans_iff_headStep.1 hw)),
              sbisim_clos_sb hR _ _ _ _ hwq (conts q k) (sbisim_refl _)⟩
          · obtain ⟨w, hw, hr⟩ := ih' m hm (k x) _ _ hq
            obtain ⟨_, w', hw', hww, rfl⟩ := split _ _ (trans_bind_r hx hw)
            exact ⟨w', toK (.guard (trans_iff_headStep.1 hw')),
              sbisim_clos_sb hR _ _ _ _ hww hr (sbisim_refl _)⟩
  constructor
  · intro l z hz
    obtain ⟨n, hn⟩ := trans_iff_exists_within.1 hz
    obtain ⟨w, hw, hr⟩ := fwd n c l z hn
    exact ⟨l, w, hw, hr, rfl⟩
  · intro l z hz
    obtain ⟨n, hn⟩ := trans_iff_exists_within.1 hz
    obtain ⟨w, hw, hr⟩ := bwd n c l z hn
    exact ⟨l, w, hw, hr, rfl⟩

/-- Unfolding a mutually recursive definition is interpreting its body. -/
theorem mrec_as_interp (d : D.I) : mrec ctx d ~ ℑ (ctx d) := interp_mrec_as_interp ctx (ctx d)

/-- Interpreting a call runs `mrec`. -/
theorem interp_mrecursive (d : D.I) : ℑ (trigger_inl1 (E := E) (B := B) d) ~ mrec ctx d := by
  rw [trigger_inl1, interp_trigger]
  change (mrec ctx d >>= fun x ↦ .guard (pure x)) ~ _
  grw [sb_guard]
  rw [bind_pure]

/-- `interp_mrec` preserves `~` when every call is simple, as `interp` does for simple handlers.
Rocq's `Proper_interp_mrec` omits the hypothesis and is admitted; it fails for a call without
answers whose body steps. -/
@[gcongr]
theorem interp_mrec_sbisim_eq (hh : ∀ d, is_simple (mrec ctx d))
    {t u : CTree.{u} (D ⊕ₑ E) B T} (h : t ~ u) : interp_mrec ctx t ~ interp_mrec ctx u := by
  have simple (a : (D ⊕ₑ E).I) : is_simple (mrecursive ctx a) := by
    cases a with
    | inl d => exact hh d
    | inr e => exact is_simple_trigger e
  calc interp_mrec ctx t ~ ℑ t := interp_mrec_as_interp ctx t
    _ ~ ℑ u := interp_sbisim_eq simple h
    _ ~ interp_mrec ctx u := sbisim_symm (interp_mrec_as_interp ctx u)

section Rec
variable {X Y : Type u} (body : X → CTree.{u} (callE X Y ⊕ₑ E) B Y)

/-- Rocq's `recursive body` is `mrecursive body`: `calling` is the identity here. -/
theorem rec_as_interp (x : X) :
    rec body x ~ interp (mrecursive body) (body x) :=
  mrec_as_interp (D := callE X Y) body x

/-- Interpreting the recursive call runs `rec`. -/
theorem interp_recursive_call (x : X) :
    interp (mrecursive body) (call (E := E) (B := B) x) ~ rec body x :=
  interp_mrecursive (D := callE X Y) body x

end Rec

end CTree
