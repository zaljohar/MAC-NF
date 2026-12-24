import PAProof.World
import Lean

/-! A syntax-directed prover for the closure rules. It produces ordinary
proof terms, checked by the kernel like all others. -/

namespace PAProof
open Lean Meta Elab Tactic

/-- Closure theorems for defined operations, keyed by the operation. -/
initialize pdfExt : SimplePersistentEnvExtension (Name × Name) (Array (Name × Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun a => a.foldl (· ++ ·) #[] }

/-- The body of `Dp fun x => b` or `Df fun x => b`. -/
def splitGoal (t : Expr) : MetaM (Option (Bool × Expr)) := do
  let t ← instantiateMVars t
  let t := t.cleanupAnnotations
  let isP := t.isAppOf ``Dp
  unless isP || t.isAppOf ``Df do return none
  let f ← Core.betaReduce t.appArg!
  let f ← if f.isLambda then pure f else Core.betaReduce (← etaExpand f)
  return some (isP, f)

initialize registerBuiltinAttribute {
  name := `pdf
  descr := "closure rule for internal predicates and functions"
  applicationTime := .afterTypeChecking
  add := fun n _ _ => do
    let t := (← getConstInfo n).type
    let k ← MetaM.run' <| forallTelescope t fun _ c => do
      let some (_, f) ← splitGoal c | throwError "not a closure rule"
      lambdaBoundedTelescope f 1 fun _ b => do
        let some k := b.getAppFn.constName? | throwError "no head symbol"
        return k
    modifyEnv fun e => pdfExt.addEntry e (k, n) }

def tryAll (g : MVarId) (ts : List Expr) : MetaM (Option (List MVarId)) := do
  for t in ts do
    let s ← saveState
    try
      return some (← g.apply t)
    catch _ => s.restore
  return none

def dfStep (extra : Array Expr) (g : MVarId) : MetaM (List MVarId) := g.withContext do
  if ← g.assumptionCore then return []
  let ty ← instantiateMVars (← g.getType)
  let some (isP, f) ← splitGoal ty | throwError "df: not a closure goal{indentExpr ty}"
  let ty' := mkApp ty.cleanupAnnotations.appFn! f
  let g ← g.change ty' false
  g.withContext do
  if ← g.assumptionCore then return []
  let c := mkConst
  let (ts, hd) ← lambdaBoundedTelescope f 1 fun xs b => do
    let x := xs[0]!
    let b := b.consumeMData
    let hd := b.getAppFn
    if !b.containsFVar x.fvarId! then return ([c (if isP then ``Dp.const else ``Df.const)], hd)
    if b == x then return ([c ``Df.id'], hd)
    if b.isForall then
      if !b.bindingBody!.hasLooseBVars && (← isProp b.bindingDomain!) then return ([c ``Dp.imp], hd)
      return ([c ``Dp.all], hd)
    if let .proj ``Prod i _ := b then return ([c (if i == 0 then ``Df.fst else ``Df.snd)], hd)
    let r : List Name := match hd.constName? with
      | some ``And => [``Dp.and] | some ``Or => [``Dp.or] | some ``Not => [``Dp.not]
      | some ``Iff => [``Dp.iff] | some ``Exists => [``Dp.ex] | some ``Eq => [``Dp.eq]
      | some ``Ne => [``Dp.not]
      | some ``LE.le => [``Dp.le] | some ``LT.lt => [``Dp.lt]
      | some ``HAdd.hAdd => [``Df.add] | some ``HMul.hMul => [``Df.mul] | some ``PAProof.pr => [``Df.pr']
      | some ``Prod.mk => [``Df.pair]
      | some ``Prod.fst => [``Df.fst] | some ``Prod.snd => [``Df.snd] | some ``ite => [``Df.ite]
      | _ => []
    let env ← getEnv
    let r := r ++ match hd.constName? with
      | some n => ((pdfExt.getState env).filter (·.1 == n)).toList.map (·.2)
      | none => []
    return (← r.mapM (fun n => mkConstWithFreshMVarLevels n), hd)
  -- supplied and local facts about the head
  let mut us : List Expr := []
  let locals := (← getLCtx).foldl (init := #[]) fun a d => if d.isImplementationDetail then a else a.push d.toExpr
  for h in extra ++ locals do
    if let some (isP', k) ← (do try splitGoal (← inferType h) catch _ => pure none) then
      if isP' == isP then
        let ok ← lambdaBoundedTelescope k 1 fun _ b => return b.getAppFn == hd
        if ok then
          for n in (if isP then [``Dp.comp1, ``Dp.comp2, ``Dp.comp3]
              else [``Df.comp1, ``Df.comp2, ``Df.comp3]) do
            let s ← saveState
            try us := us ++ [← mkAppM n #[h]]
            catch _ => s.restore
  if let some gs ← tryAll g (us ++ ts) then return gs
  throwError "df: no rule for{indentExpr (← g.getType)}"

partial def dfLoop (extra : Array Expr) (g : MVarId) : MetaM Unit := do
  for g in ← dfStep extra g do
    unless ← g.isAssigned do dfLoop extra g

/-- Prove that a predicate or function is internal. -/
elab "pdf" : tactic => liftMetaTactic fun g => do dfLoop #[] g; return []

/-- The same, with further facts supplied. -/
elab "pdf" "[" ts:term,* "]" : tactic => do
  let ex ← withMainContext do
    ts.getElems.mapM fun t => do instantiateMVars (← Term.elabTermAndSynthesize t none)
  liftMetaTactic fun g => do dfLoop ex g; return []

end PAProof
