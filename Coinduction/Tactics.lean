/- SPDX-License-Identifier: MIT -/
import Coinduction.Rel
import Lean.Elab.Tactic

/-!
# Tactics for coinductive predicates and relations (← `tactics.v`)

* `coinduction R hR CIH` starts a proof by (enhanced) coinduction;
* `accumulate H` adds the current goal to the candidate (parametrised coinduction);
* `symmetric` plays only half of a symmetric game;
* `step` unfolds the goal once.

The statements they handle have the form `∀ xs, R args`.
-/

namespace Coinduction
open Lean Meta Elab Tactic

/-- Closes `InfClosed fun R => ∀ xs, R args`. -/
macro "coinduction_infClosed" : tactic => `(tactic|
  (intro T hT; intros; simp only [sInf_apply, iInf_apply, iInf_Prop_eq];
   intro S; apply hT S.1 S.2 <;> assumption))

/-- Unfold the head of `e` until it is `OrderHom.gfp b args`; returns `OrderHom.gfp b`, that is
`DFunLike.coe (@OrderHom.gfp X inst) b`, and `args`. -/
private partial def gfpApp? (e : Expr) : MetaM (Option (Expr × Array Expr)) := do
  let e ← whnfCore e
  let args := e.getAppArgs
  if e.isAppOf ``DFunLike.coe && args.size ≥ 6 && args[4]!.isAppOfArity ``OrderHom.gfp 2 then
    return some (mkAppN e.getAppFn (args.extract 0 6), args.extract 6 args.size)
  match ← unfoldDefinition? e with
  | some e => gfpApp? e
  | none => return none

/-- `(X, inst, b)` for the first component `OrderHom.gfp b` of a result of `gfpApp?`. -/
private def gfpParts (gb : Expr) : Expr × Expr × Expr :=
  ((gb.getArg! 4).getArg! 0, (gb.getArg! 4).getArg! 1, gb.getArg! 5)

/-- The last hypothesis `hR : Chain b R` on a local variable `R`: `(X, inst, b, R, hR)`. -/
private def findChain (tac : String) : MetaM (Expr × Expr × Expr × Expr × Expr) := do
  let some r ← (← getLCtx).findDeclRevM? fun d => do
      if d.isImplementationDetail then return none
      let t ← whnfR (← instantiateMVars d.type)
      unless t.isAppOfArity ``Chain 4 && t.appArg!.isFVar do return none
      let #[X, inst, b, R] := t.getAppArgs | return none
      return some (X, inst, b, R, d.toExpr)
    | throwError "{tac}: could not find the coinductive candidate (a hypothesis `Chain b R`)"
  return r

private def runSide (g : MVarId) (tac : Syntax) (msg : MessageData) : TacticM Unit := do
  let gs ← try evalTacticAt tac g catch _ => throwError msg
  unless gs.isEmpty do throwError msg

private def binderName : TSyntax ``binderIdent → Name
  | `(binderIdent| $i:ident) => i.getId
  | _ => `_

/-- `∀ R, Chain b R → hyps R → P (b R)` -/
private def stepGoal (X inst b : Expr) (hyps : Array Expr) (P : Expr) : MetaM Expr :=
  withLocalDeclD `R X fun R => do
    let chain ← mkAppOptM ``Chain #[X, inst, b, R]
    let bR ← mkAppM ``DFunLike.coe #[b, R]
    let body ← hyps.foldrM (fun h acc => mkArrow (h.beta #[R]) acc) (P.beta #[bR])
    mkForallFVars #[R] (← mkArrow chain body)

/-- `coinduction R hR CIH` on a goal `∀ xs, OrderHom.gfp b args` (the head may be a definition
unfolding to `OrderHom.gfp b`) introduces a chain element `R` with `hR : Chain b R` and the
coinduction hypothesis `CIH : ∀ xs, R args`, and leaves `∀ xs, b R args`. Proved by `tower` with
the predicate `fun R => ∀ xs, R args`, so `CIH` may be used under any `b`-step taken with chain
lemmas. -/
syntax (name := coinductionTac) &"coinduction" ppSpace binderIdent ppSpace binderIdent ppSpace
  binderIdent : tactic

elab_rules : tactic
  | `(tactic| coinduction $R $hR $cih) => do
    let g ← getMainGoal
    g.withContext do
    -- `have`/`let` leave an mdata annotation that `forallTelescope` does not see through
    let ty := (← instantiateMVars (← g.getType)).consumeMData
    let (P, gb) ← forallTelescope ty fun xs body => do
      let some (gb, as) ← gfpApp? body
        | throwError "coinduction: the goal is not of the form `∀ xs, OrderHom.gfp b args`"
      if xs.any (gb.containsFVar ·.fvarId!) then
        throwError "coinduction: `{gb}` depends on a quantified variable; introduce it first"
      let P ← withLocalDeclD `R (gfpParts gb).1 fun R => do
        mkLambdaFVars #[R] (← mkForallFVars xs (mkAppN R as))
      return (P, gb)
    let (X, inst, b) := gfpParts gb
    let hinf ← mkFreshExprSyntheticOpaqueMVar (← mkAppOptM ``InfClosed #[X, inst, P])
    let h ← mkFreshExprSyntheticOpaqueMVar (← stepGoal X inst b #[P] P) (← g.getTag)
    let pf ← mkAppOptM ``gfp_prop #[X, inst, b, P, ← mkAppOptM ``tower #[X, inst, b, P, hinf, h]]
    unless ← isDefEq (← inferType pf) ty do
      throwError "coinduction: could not match the goal with `{P} ({gb})`"
    g.assign pf
    runSide hinf.mvarId! (← `(tactic| coinduction_infClosed))
      "coinduction: could not show that the goal is closed under infima"
    let (_, g) ← h.mvarId!.introN 3 [binderName R, binderName hR, binderName cih]
    replaceMainGoal [g]

/-- `accumulate H` on a goal `∀ xs, R args`, with `hR : Chain b R` and hypotheses `Hᵢ : ∀ ys, R argsᵢ`
in the context, adds the goal to the candidate: it replaces `R` by a new chain element under the
same name, keeps `hR` and every `Hᵢ` for it, adds `H : ∀ xs, R args`, and leaves `∀ xs, b R args`.
Proved by `ptower`. Every hypothesis that mentions `R` has to be of the form `∀ ys, R args`. -/
syntax (name := accumulateTac) &"accumulate" ppSpace binderIdent : tactic

elab_rules : tactic
  | `(tactic| accumulate $H) => do
    let g ← getMainGoal
    g.withContext do
    let (X, inst, b, R, hR) ← findChain "accumulate"
    let ty := (← instantiateMVars (← g.getType)).consumeMData
    -- `fun xs => hle args (h xs) : ∀ xs, y args` for `h : t`, where `t` is `∀ xs, x args`
    let monoOf (t x hle h : Expr) (what : MessageData) : MetaM Expr :=
      forallTelescope t.consumeMData fun xs body => do
        unless body.getAppFn == x do
          throwError "accumulate: {what} is not of the form `∀ xs, {R} args`"
        mkLambdaFVars xs (mkApp (mkAppN hle body.getAppArgs) (mkAppN h xs))
    discard <| monoOf ty R R R "the goal"
    -- the hypotheses about `R`
    let hyps ← (← getLCtx).foldlM (init := #[]) fun acc d => do
      if d.isImplementationDetail || d.fvarId == R.fvarId! || d.fvarId == hR.fvarId! then
        return acc
      let t ← instantiateMVars d.type
      if t.containsFVar R.fvarId! then return acc.push (d, t) else return acc
    let n := hyps.size
    let Q ← mkLambdaFVars #[R] <| (List.range n).foldr (init := mkConst ``True) fun i acc =>
      if i + 1 == n then hyps[i]!.2 else mkAnd hyps[i]!.2 acc
    let P ← mkLambdaFVars #[R] ty
    let hQ ← withLocalDeclD `x X fun x => withLocalDeclD `y X fun y => do
      let le ← mkAppM ``LE.le #[x, y]
      withLocalDeclD `hle le fun hle => withLocalDeclD `hq (Q.beta #[x]) fun hq => do
        let rec mono (i : Nat) (hq : Expr) : MetaM Expr := do
          if i ≥ n then return mkConst ``True.intro
          let (d, t) := hyps[i]!
          let what := m!"hypothesis `{d.userName}`"
          if i + 1 == n then monoOf (t.replaceFVar R x) x hle hq what
          else
            let hd ← monoOf (t.replaceFVar R x) x hle (← mkAppM ``And.left #[hq]) what
            mkAppM ``And.intro #[hd, ← mono (i + 1) (← mkAppM ``And.right #[hq])]
        mkLambdaFVars #[x, y, hle, hq] (← mono 0 hq)
    let hP ← mkFreshExprSyntheticOpaqueMVar (← mkAppOptM ``InfClosed #[X, inst, P])
    let h ← mkFreshExprSyntheticOpaqueMVar (← stepGoal X inst b #[Q, P] P) (← g.getTag)
    let hq ← (List.range n).foldrM (init := mkConst ``True.intro) fun i acc =>
      if i + 1 == n then pure hyps[i]!.1.toExpr else mkAppM ``And.intro #[hyps[i]!.1.toExpr, acc]
    let pf := mkAppN (← mkAppOptM ``ptower #[X, inst, b, Q, P, hQ, hP, h]) #[R, hR, hq]
    unless ← isDefEq (← inferType pf) ty do throwError "accumulate: could not generalize the goal"
    g.assign pf
    runSide hP.mvarId! (← `(tactic| coinduction_infClosed))
      "accumulate: could not show that the goal is closed under infima"
    -- forget the old candidate, and introduce the new one under the same names
    let g ← h.mvarId!.tryClearMany (#[R.fvarId!, hR.fvarId!] ++ hyps.map (·.1.fvarId))
    let (_, g) ← g.introN 2 [← R.fvarId!.getUserName, ← hR.fvarId!.getUserName]
    let mut g := g
    for i in [0:n] do
      let name := hyps[i]!.1.userName
      if i + 1 == n then
        g := (← g.intro name).2
      else
        let (hq, g') ← g.intro1
        let #[s] ← g'.cases hq | throwError "accumulate: internal error"
        let (_, g'') ← s.mvarId.revert #[s.fields[1]!.fvarId!]
        g ← g''.rename s.fields[0]!.fvarId! name
    if n == 0 then
      let (t, g') ← g.intro1
      g ← g'.clear t
    g := (← g.intro (binderName H)).2
    replaceMainGoal [g]

/-- `symmetric` on a goal `∀ xs, b R u v`, with `hR : Chain b R` and an instance
`Symmetrical converse b s`, leaves `∀ xs, s R u v`. The requirement that the goal is symmetric,
`∀ R', (∀ xs, R' u v) → ∀ xs, R' v u`, has to be closed by `tac` in `symmetric using tac`; the
default is `intro _ H; intros; apply H <;> assumption`. -/
syntax (name := symmetricTac) &"symmetric" (" using " tacticSeq)? : tactic

elab_rules : tactic
  | `(tactic| symmetric $[using $tac]?) => do
    let g ← getMainGoal
    g.withContext do
    let (_, _, b, R, hR) ← findChain "symmetric"
    let ty := (← instantiateMVars (← g.getType)).consumeMData
    let bR ← mkAppM ``DFunLike.coe #[b, R]
    let RT ← inferType R
    let k := bR.getAppNumArgs
    let P ← forallTelescope ty fun xs body => do
      let args := body.getAppArgs
      unless args.size == k + 2 && mkAppN body.getAppFn (args.extract 0 k) == bR do
        throwError "symmetric: the goal is not of the form `∀ xs, {bR} u v`"
      withLocalDeclD `R RT fun R' => do
        mkLambdaFVars #[R'] (← mkForallFVars xs (mkApp2 R' args[k]! args[k+1]!))
    -- by_symmetry : {α} {b s} [H] {R} (hR) {P} (hinf) (hsym) (h) : P (b R)
    let lem ← mkConstWithFreshMVarLevels ``by_symmetry
    let (args, bis, resTy) ← forallMetaTelescopeReducing (← inferType lem)
    unless (← isDefEq args[1]! b) && (← isDefEq args[4]! R) && (← isDefEq args[5]! hR) &&
        (← isDefEq args[6]! P) && (← isDefEq resTy ty) do
      throwError "symmetric: the goal is not of the form `∀ xs, {bR} u v` for a binary relation"
    try synthAppInstances (Name.mkSimple "symmetric") g args bis false false
    catch _ => throwError "symmetric: no instance `Symmetrical converse {b} _`"
    g.assign (mkAppN lem args)
    let (hinf, hsym, h) := (args[7]!.mvarId!, args[8]!.mvarId!, args[9]!.mvarId!)
    runSide hinf (← `(tactic| (intro x y hx hy; intros; exact ⟨hx .., hy ..⟩)))
      "symmetric: internal error (meets)"
    -- state the requirement on a plain relation: `∀ R', (∀ xs, R' u v) → ∀ xs, R' v u`
    let t ← withLocalDeclD `R RT fun R' => do
      let flip ← forallTelescope (P.beta #[R']) fun xs body =>
        mkForallFVars xs (mkApp2 R' body.appArg! body.appFn!.appArg!)
      mkForallFVars #[R'] (← mkArrow (P.beta #[R']) flip)
    let hsym ← hsym.replaceTargetDefEq t
    let tac ← match tac with
      | some t => pure t.raw
      | none => `(tactic| (intro _ H; intros; apply H <;> assumption))
    runSide hsym tac "symmetric: could not get symmetry automatically; try `symmetric using tac`"
    let h ← h.replaceTargetDefEq (← Core.betaReduce (← instantiateMVars (← h.getType)))
    h.setKind .syntheticOpaque
    h.setTag (← g.getTag)
    replaceMainGoal [h]

/-- `step` unfolds the goal one step: `OrderHom.gfp b args` becomes `b (OrderHom.gfp b) args`, and
`R args` becomes `b R args` when a hypothesis `Chain b R` is in context (the head may be a
definition unfolding to either form). -/
syntax (name := stepTac) &"step" : tactic

elab_rules : tactic
  | `(tactic| step) => do
    let g ← getMainGoal
    g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let (X, inst, b, x, hx, as) ← match ← gfpApp? ty with
      | some (gb, as) =>
        let (X, inst, b) := gfpParts gb
        pure (X, inst, b, gb, ← mkAppOptM ``gfp_chain #[X, inst, b], as)
      | none =>
        let e ← whnfR ty
        let R := e.getAppFn
        unless R.isFVar do
          throwError "step: the goal is neither `OrderHom.gfp b args` nor `R args`"
        let some (X, inst, b, hx) ← (← getLCtx).findDeclRevM? fun d => do
            if d.isImplementationDetail then return none
            let t ← whnfR (← instantiateMVars d.type)
            unless t.isAppOfArity ``Chain 4 && t.appArg! == R do return none
            let #[X, inst, b, _] := t.getAppArgs | return none
            return some (X, inst, b, d.toExpr)
          | throwError "step: no hypothesis `Chain _ {R}` in context"
        pure (X, inst, b, R, hx, e.getAppArgs)
    let next ← mkFreshExprSyntheticOpaqueMVar
      (mkAppN (← mkAppM ``DFunLike.coe #[b, x]) as) (← g.getTag)
    let pf := mkAppN (← mkAppOptM ``b_chain #[X, inst, b, x, hx]) (as.push next)
    unless ← isDefEq (← inferType pf) ty do throwError "step: could not unfold the goal"
    g.assign pf
    replaceMainGoal [next.mvarId!]

end Coinduction
