/- SPDX-License-Identifier: MIT -/

import CTree.Eq.Trans

/-! Visible constructors reached through finite silent prefixes (← Eq/Visible.v). -/

section
universe u
namespace CTree
open Event (Effect)
variable {E C : Effect.{u}} {X : Type u}

inductive visible : CTree.{u} E C X → CTree.{u} E C X → Prop
  | br {t c k} (x : C.O c) {u} : t.observe = .br c k → visible (k x) u → visible t u
  | guard {t t' u} : t.observe = .guard t' → visible t' u → visible t u
  | step {t t'} : t.observe = .step t' → visible t (.step t')
  | vis {t e k} : t.observe = .vis e k → visible t (.vis e k)
  | ret {t r} : t.observe = .ret r → visible t (.ret r)

end CTree
