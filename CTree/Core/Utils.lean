/- SPDX-License-Identifier: MIT -/

import Event.Handler

/-!
# Utilities

Monad classes for the effects a `CTree` can be interpreted into, and their `StateT` instances
(← `Core/Utils.v`, `Interp/FoldStateT.v`).
-/

namespace CTree
open Event (Effect Handler)

/-- Iterate from `init`: `inl` starts another turn and `inr` returns the result. -/
class MonadIter (M : Type u → Type v) where
  iter {I R : Type u} (body : I → M (I ⊕ R)) (init : I) : M R

/-- Monads that can trigger the events of `E`. -/
class MonadTrigger (E : Effect.{u}) (M : Type u → Type v) where
  mtrigger : Handler E M

/-- Monads that can branch over the indices of `B`. -/
class MonadBr (B : Effect.{u}) (M : Type u → Type v) where
  mbr : (c : B.I) → M (B.O c)

/-- Monads with an observable internal step. -/
class MonadStep (M : Type u → Type v) where
  mstep : M PUnit

/-- Monads with a stuck (deadlocked) computation. -/
class MonadStuck (M : Type u → Type v) where
  mstuck : {X : Type u} → M X

export MonadTrigger (mtrigger)
export MonadBr (mbr)
export MonadStep (mstep)
export MonadStuck (mstuck)

/-! ## `StateT` instances -/

section StateT
variable {E C : Effect.{u}} {S : Type u} {M : Type u → Type v}

/-- A loop of `StateT S M` is a loop of `M` whose state also carries the latest `S`. -/
instance [Functor M] [MonadIter M] : MonadIter (StateT S M) where
  iter body init s := MonadIter.iter (fun (i, s) =>
    (fun (r, s') => Sum.map (·, s') (·, s') r) <$> body i s) (init, s)

variable [Monad M]

instance [MonadBr C M] : MonadBr C (StateT S M) := ⟨fun c s => do let x ← mbr c; pure (x, s)⟩
instance [MonadTrigger E M] : MonadTrigger E (StateT S M) :=
  ⟨fun e s => do let x ← mtrigger e; pure (x, s)⟩
instance [MonadStuck M] : MonadStuck (StateT S M) := ⟨fun _ => mstuck⟩
instance [MonadStep M] : MonadStep (StateT S M) := ⟨fun s => do let _ ← mstep; pure (⟨⟩, s)⟩

end StateT

end CTree
