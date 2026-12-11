/- SPDX-License-Identifier: MIT -/
import CTree.Core.Definitions

/-!
# General recursion

`mrec ctx d` runs the body `ctx d` and answers each recursive call `vis (inl d') k` by running
`ctx d' >>= k`. Calls need not be tail calls and the bodies need not terminate
(← `Interp/Recursion.v`).
-/

section
universe u
namespace CTree
open Event (Effect Handler)

variable {D E B : Effect.{u}}

/-- One turn of `interp_mrec`: expose a layer of `t`. A recursive call restarts the loop on the
callee's body followed by the caller's continuation, without emitting a label. -/
def interp_mrec_match (ctx : Handler D (CTree.{u} (D ⊕ₑ E) B)) {T : Type u}
    (t : CTree.{u} (D ⊕ₑ E) B T) :
    CTree.{u} E B (CTree.{u} (D ⊕ₑ E) B T ⊕ T) :=
  match t.observe with
  | .ret r => .ret (.inr r)
  | .stuck => .stuck
  | .step t => .step (.ret (.inl t))
  | .guard t => .ret (.inl t)
  | .vis (.inl d) k => .ret (.inl (ctx d >>= k))
  | .vis (.inr e) k => .vis e fun x => .ret (.inl (k x))
  | .br c k => .br c fun x => .ret (.inl (k x))

/-- Interpret a tree in the context of a mutually recursive definition `ctx`. -/
def interp_mrec (ctx : Handler D (CTree.{u} (D ⊕ₑ E) B)) {T : Type u}
    (t : CTree.{u} (D ⊕ₑ E) B T) : CTree.{u} E B T :=
  .iter (interp_mrec_match ctx) t

/-- Unfold a mutually recursive definition into separate trees, resolving the mutual
references. -/
def mrec (ctx : Handler D (CTree.{u} (D ⊕ₑ E) B)) (d : D.I) :
    CTree.{u} E B (D.O d) :=
  interp_mrec ctx (ctx d)

/-- Make a recursive call in the handler argument of `mrec`. -/
def trigger_inl1 (d : D.I) : CTree.{u} (D ⊕ₑ E) B (D.O d) :=
  CTree.trigger (E := D ⊕ₑ E) (.inl d)

/-- The interface of one recursive function from `X` to `Y`. Rocq's `Call a` is `a` itself, so
`unCall`, `calling` and `calling'` are identities and have no Lean counterpart. -/
@[implicit_reducible] def callE (X Y : Type u) : Effect.{u} := ⟨X, fun _ => Y⟩

/-- Interpret a single recursive definition. -/
def rec {X Y : Type u} (body : X → CTree.{u} (callE X Y ⊕ₑ E) B Y) (a : X) :
    CTree.{u} E B Y :=
  mrec (D := callE X Y) body a

/-- The recursive call in the body given to `rec`. -/
def call {X Y : Type u} (x : X) : CTree.{u} (callE X Y ⊕ₑ E) B Y :=
  CTree.trigger (E := callE X Y ⊕ₑ E) (.inl x)

end CTree
