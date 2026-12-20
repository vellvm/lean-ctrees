/- SPDX-License-Identifier: MIT -/

import Event.Effect

/-!
# Weakest preconditions of events

An `EffectWP E` gives each event of `E` a predicate transformer over a state: `θ.wp e C s` holds
when performing `e` in state `s` is guaranteed to answer with some `o` and a new state `s'` such
that `C o s'`. The healthiness classes are Dijkstra's: monotonicity, conjunctivity (over non-empty
families) and the law of the excluded miracle.
-/

universe u v w

namespace CTree
open Event (Effect)

/-- The weakest preconditions of the events of `E`, over the state `State`. -/
structure EffectWP (E : Effect.{u}) where
  State : Type w
  wp : (e : E.I) → (E.O e → State → Prop) → State → Prop

namespace EffectWP
variable {E : Effect.{u}}

abbrev Pre (θ : EffectWP.{u, w} E) : Type w := θ.State → Prop

abbrev Post (θ : EffectWP.{u, w} E) (X : Type u) : Type (max u w) := X → θ.State → Prop

/-- The precondition of every event is monotone in its postcondition. -/
class Monotonic (θ : EffectWP.{u, w} E) : Prop where
  wp_mono {e : E.I} {C C' : E.O e → θ.State → Prop} (h : ∀ o s', C o s' → C' o s') {s : θ.State} :
    θ.wp e C s → θ.wp e C' s

/-- The precondition of every event distributes over non-empty conjunctions of postconditions:
events are demonic. -/
class Conjunctive (θ : EffectWP.{u, w} E) : Prop where
  wp_conj {e : E.I} {s : θ.State} (D : (E.O e → θ.State → Prop) → Prop) :
    (∃ C, D C) → (∀ C, D C → θ.wp e C s) → θ.wp e (fun o s' => ∀ C, D C → C o s') s

/-- No event guarantees the unsatisfiable postcondition. -/
class ExcludedMiracle (θ : EffectWP.{u, w} E) : Prop where
  not_wp_false (e : E.I) (s : θ.State) : ¬ θ.wp e (fun _ _ => False) s

export Monotonic (wp_mono)
export Conjunctive (wp_conj)
export ExcludedMiracle (not_wp_false)

variable {θ : EffectWP.{u, w} E} {e : E.I} {s : θ.State}

theorem wp_and [θ.Monotonic] [θ.Conjunctive] {C₁ C₂ : E.O e → θ.State → Prop}
    (h₁ : θ.wp e C₁ s) (h₂ : θ.wp e C₂ s) : θ.wp e (fun o s' => C₁ o s' ∧ C₂ o s') s :=
  wp_mono (fun _ _ h => ⟨h C₁ (.inl rfl), h C₂ (.inr rfl)⟩)
    (wp_conj (fun C => C = C₁ ∨ C = C₂) ⟨C₁, .inl rfl⟩ fun _ h => h.elim (· ▸ h₁) (· ▸ h₂))

theorem wp_forall [θ.Monotonic] [θ.Conjunctive] {ι : Sort v} {C : ι → E.O e → θ.State → Prop}
    (i₀ : ι) (h : ∀ i, θ.wp e (C i) s) : θ.wp e (fun o s' => ∀ i, C i o s') s :=
  wp_mono (fun _ _ h i => h _ ⟨i, rfl⟩)
    (wp_conj (fun C' => ∃ i, C' = C i) ⟨_, i₀, rfl⟩ fun _ ⟨i, hi⟩ => hi ▸ h i)

/-- The answers `θ` permits to `e` in state `s`: those allowed by every postcondition it
guarantees. -/
def Permitted (θ : EffectWP.{u, w} E) (e : E.I) (s : θ.State) (o : E.O e) (s' : θ.State) : Prop :=
  ∀ C, θ.wp e C s → C o s'

/-- A demonic event guarantees to answer within its permitted answers. -/
theorem wp_permitted [θ.Conjunctive] {C : E.O e → θ.State → Prop} (h : θ.wp e C s) :
    θ.wp e (θ.Permitted e s) s :=
  wp_conj (fun C => θ.wp e C s) ⟨C, h⟩ fun _ => id

/-- An event that can be performed has a permitted answer. -/
theorem exists_permitted [θ.Monotonic] [θ.Conjunctive] [θ.ExcludedMiracle]
    {C : E.O e → θ.State → Prop} (h : θ.wp e C s) : ∃ o s', θ.Permitted e s o s' :=
  Classical.byContradiction fun hn =>
    not_wp_false e s (wp_mono (fun o s' hp => hn ⟨o, s', hp⟩) (wp_permitted h))

end EffectWP

end CTree
