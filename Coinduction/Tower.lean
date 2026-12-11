import Mathlib.Order.FixedPoints

/-!
# Coinduction via the final chain and tower induction

A restatement of `tower.v` from Damien Pous's Rocq library `coinduction` over Mathlib's
`CompleteLattice` and `X →o X`. The greatest fixpoint `gfp b` is the infimum of the final chain
of `b`; `gfp_fp` and `le_gfp` are the Knaster–Tarski theorem, and `gfp_eq_orderHom_gfp` identifies
`gfp` with Mathlib's `OrderHom.gfp`.
-/

universe u v

namespace Coinduction

variable {X : Type u} [CompleteLattice X]

/-! ## Inf-closed predicates -/

/-- Predicates closed under arbitrary infima. -/
def InfClosed (P : X → Prop) : Prop := ∀ T : Set X, (∀ x ∈ T, P x) → P (sInf T)

theorem infClosed_and {P Q : X → Prop} (hP : InfClosed P) (hQ : InfClosed Q) :
    InfClosed fun x => P x ∧ Q x :=
  fun T h => ⟨hP T fun x hx => (h x hx).1, hQ T fun x hx => (h x hx).2⟩

theorem infClosed_forall {A : Sort v} {P : A → X → Prop} (h : ∀ a, InfClosed (P a)) :
    InfClosed fun x => ∀ a, P a x :=
  fun T hT a => h a T fun x hx => hT x hx a

/-- `P` only has to be upward closed. -/
theorem infClosed_imp {P Q : X → Prop} (hP : ∀ x y, x ≤ y → P x → P y) (hQ : InfClosed Q) :
    InfClosed fun x => P x → Q x :=
  fun T hT h => hQ T fun x hx => hT x hx (hP _ _ (sInf_le hx) h)

theorem infClosed_le (f : X →o X) : InfClosed fun x => f x ≤ x :=
  fun _ hT => le_sInf fun x hx => le_trans (f.mono (sInf_le hx)) (hT x hx)

/-! ## The final chain -/

/-- The final chain: all (transfinite) iterations of `b` from the top element. -/
inductive Chain (b : X →o X) : X → Prop
  | step {x} : Chain b x → Chain b (b x)
  | inf {T : Set X} : (∀ x ∈ T, Chain b x) → Chain b (sInf T)

/-- The greatest fixpoint of `b`: the least element of its final chain. -/
def gfp (b : X →o X) : X := sInf {x | Chain b x}

variable {b : X →o X}

/-- Tower induction: an inf-closed predicate preserved by `b` holds on the whole chain. -/
theorem tower {P : X → Prop} (hinf : InfClosed P) (hb : ∀ x, Chain b x → P x → P (b x)) :
    ∀ x, Chain b x → P x := by
  intro x hx
  induction hx with
  | step hx ih => exact hb _ hx ih
  | inf _ ih => exact hinf _ ih

variable (b) in
theorem gfp_chain : Chain b (gfp b) := .inf fun _ h => h

theorem gfp_prop {P : X → Prop} (h : ∀ x, Chain b x → P x) : P (gfp b) := h _ (gfp_chain b)

/-- `gfp b` is below every element of the chain. -/
theorem gfp_le_chain {x : X} (hx : Chain b x) : gfp b ≤ x := sInf_le hx

/-- Elements of the chain are pre-fixpoints of `b`. -/
theorem b_chain {x : X} (hx : Chain b x) : b x ≤ x :=
  tower (infClosed_le b) (fun _ _ h => b.mono h) x hx

theorem gfp_pfp : gfp b ≤ b (gfp b) := sInf_le (Chain.step (gfp_chain b))

theorem pfp_gfp : b (gfp b) ≤ gfp b := b_chain (gfp_chain b)

/-- Knaster–Tarski: `gfp b` is a fixpoint. -/
theorem gfp_fp : b (gfp b) = gfp b := le_antisymm pfp_gfp gfp_pfp

/-- Knaster–Tarski: `gfp b` is the greatest post-fixpoint. -/
theorem le_gfp {x : X} (h : x ≤ b x) : x ≤ gfp b :=
  gfp_prop (P := (x ≤ ·)) <| tower (fun _ => le_sInf) fun _ _ hy => h.trans (b.mono hy)

theorem gfp_mono {b c : X →o X} (h : ∀ x, b x ≤ c x) : gfp b ≤ gfp c :=
  le_gfp (gfp_pfp.trans (h _))

/-- Relativised tower induction (parametrised coinduction): `Q` is the knowledge accumulated so
far, which only has to be upward closed. -/
theorem ptower {Q P : X → Prop} (hQ : ∀ x y, x ≤ y → Q x → Q y) (hP : InfClosed P)
    (h : ∀ x, Chain b x → Q x → P x → P (b x)) : ∀ x, Chain b x → Q x → P x :=
  tower (infClosed_imp hQ hP) fun x hx ih hq =>
    have hq' := hQ _ _ (b_chain hx) hq
    h x hx hq' (ih hq')

/-- Compatible functions are below the identity on the chain. -/
theorem compat_chain (f : X →o X) (hf : ∀ x, f (b x) ≤ b (f x)) :
    ∀ x, Chain b x → f x ≤ x :=
  tower (infClosed_le f) fun x _ h => le_trans (hf x) (b.mono h)

theorem gfp_bchain {x : X} (hx : Chain b x) : gfp b ≤ b x := gfp_le_chain (Chain.step hx)

/-! ## Agreement with Mathlib's Knaster–Tarski fixed point -/

theorem gfp_eq_orderHom_gfp (b : X →o X) : gfp b = OrderHom.gfp b :=
  le_antisymm (b.le_gfp gfp_pfp) (le_gfp b.isFixedPt_gfp.ge)

theorem isGreatest_gfp (b : X →o X) : IsGreatest (Function.fixedPoints b) (gfp b) :=
  gfp_eq_orderHom_gfp b ▸ b.isGreatest_gfp

/-- `gfp b` is the top element of Mathlib's complete lattice of fixed points of `b`. -/
theorem top_fixedPoints (b : X →o X) : ((⊤ : Function.fixedPoints b) : X) = gfp b := by
  rw [gfp_eq_orderHom_gfp]; rfl

/-! ## Symmetry arguments -/

class Involution (i : X →o X) : Prop where
  invol : ∀ x, i (i x) = x

/-- `b` is the symmetrisation of `s` along the involution `i`. -/
class Symmetrical (i b : X →o X) (s : outParam (X →o X)) : Prop where
  symmetrical : ∀ x, b x = s x ⊓ i (s (i x))

section Symmetry
variable {i s : X →o X} [Involution i]

/-- `i` is compatible. -/
theorem invol_compat (H : Symmetrical i b s) (x : X) : i (b x) ≤ b (i x) := by
  rw [H.symmetrical, H.symmetrical, Involution.invol]
  exact le_inf ((i.mono inf_le_right).trans (Involution.invol _).le) (i.mono inf_le_left)

/-- `i` fixes every element of the chain. -/
theorem invol_chain (H : Symmetrical i b s) {x : X} (hx : Chain b x) : i x = x :=
  have h := compat_chain i (invol_compat H) x hx
  le_antisymm h (by have := i.mono h; rwa [Involution.invol] at this)

theorem symmetrical_chain (H : Symmetrical i b s) {x : X} (hx : Chain b x) :
    b x = s x ⊓ i (s x) := by
  rw [H.symmetrical, invol_chain H hx]

/-- The default symmetrical function: both halves of the game are given by `s`. -/
instance (i s : X →o X) : Symmetrical i (s ⊓ i.comp (s.comp i)) s := ⟨fun _ => rfl⟩

/-- Reasoning by symmetry on plain post-fixpoints. -/
theorem symmetric_pfp (H : Symmetrical i b s) {x : X} (hi : i x ≤ x) (hs : x ≤ s x) :
    x ≤ b x := by
  rw [H.symmetrical]
  have hx : x ≤ i x := by have := i.mono hi; rwa [Involution.invol] at this
  exact le_inf hs (hx.trans (i.mono (hs.trans (s.mono hx))))

end Symmetry

end Coinduction
