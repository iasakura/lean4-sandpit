import Lean

open Lean Lean.Expr Lean.Meta

#check Lean.Expr.mvarId!

#eval show MetaM Unit from do
  -- `Nat` 型の新しいメタ変数を2つ作成する。
  let mvar1 ← mkFreshExprMVar (Expr.const ``Nat []) (userName := `mvar1)
  let mvar2 ← mkFreshExprMVar (Expr.const ``Nat []) (userName := `mvar2)
  -- `Nat → Nat` 型の新しいメタ変数を2つ作成する。`mkArrow` 関数は関数型を作ります。
  let mvar3 ← mkFreshExprMVar (← mkArrow (.const ``Nat []) (.const ``Nat []))
    (userName := `mvar3)

  -- 各メタ変数を表示する補助関数を定義。
  let printMVars : MetaM Unit := do
    IO.println s!"  meta1: {← instantiateMVars mvar1}"
    IO.println s!"  meta2: {← instantiateMVars mvar2}"
    IO.println s!"  meta3: {← instantiateMVars mvar3}"

  IO.println "Initially, all metavariables are unassigned:"
  printMVars

  -- `mvar1 : Nat := ?mvar3 ?mvar2` を割当。
  mvar1.mvarId!.assign (.app mvar3 mvar2)
  IO.println "After assigning mvar1:"
  printMVars

  -- `mvar2 : Nat := 0` を割当。
  mvar2.mvarId!.assign (.const ``Nat.zero [])
  IO.println "After assigning mvar2:"
  printMVars

  -- `mvar3 : Nat → Nat := Nat.succ` を割当。
  mvar3.mvarId!.assign (.const ``Nat.succ [])
  IO.println "After assigning mvar3:"
  printMVars

-- Initially, all metavariables are unassigned:
--   meta1: ?_uniq.1
--   meta2: ?_uniq.2
--   meta3: ?_uniq.3
-- After assigning mvar1:
--   meta1: ?_uniq.3 ?_uniq.2
--   meta2: ?_uniq.2
--   meta3: ?_uniq.3
-- After assigning mvar2:
--   meta1: ?_uniq.3 Nat.zero
--   meta2: Nat.zero
--   meta3: ?_uniq.3
-- After assigning mvar3:
--   meta1: Nat.succ Nat.zero
--   meta2: Nat.zero
--   meta3: Nat.succ

open Lean.Elab.Term in
def whnf' (e : TermElabM Syntax) : TermElabM Format := do
  let e ← elabTermAndSynthesize (← e) none
  ppExpr (← whnf e)

def somePropExpr : MetaM Expr := do
  let funcType ← mkArrow (.const ``Nat []) (.const ``Nat [])
  withLocalDecl `f BinderInfo.default funcType fun f => do
    let feqn ← withLocalDecl `n BinderInfo.default (.const ``Nat []) fun n => do
      let lhs := .app f n
      let rhs := .app f (← mkAppM ``Nat.succ #[n])
      let eqn ← mkEq lhs rhs
      mkForallFVars #[n] eqn
    mkLambdaFVars #[f] feqn

elab "someProp" : term => somePropExpr

#check someProp

theorem someProp_const : someProp f → f x = f 0 := by
  intro h
  induction x with
  | zero => rfl
  | succ x ih =>
    rw [<-h]; assumption

def myApply (goal : MVarId) (e : Expr) : MetaM (List MVarId) := do
  -- ゴールが未割当かどうかチェックする。
  goal.checkNotAssigned `myApply
  -- このゴールのローカルコンテキストで操作を行う。
  goal.withContext do
    -- ゴールのターゲットの型を取得。
    let target ← goal.getType
    -- 与えられた式の型を取得。
    let type ← inferType e
    -- `type` が `∀ (x₁ : T₁) ... (xₙ : Tₙ), U` の形式を持つ場合、
    -- `xᵢ` に対応する新しいメタ変数を導入し、この結論 `U` を取得する。
    -- （もし `type` がこの形式でない場合、`args` は空で `conclusion = type`　となる。）
    let (args, _, conclusion) ← forallMetaTelescopeReducing type
    -- この結論がこのターゲットを単一化する場合：
    if ← isDefEq target conclusion then
      -- ゴールに `e x₁ ... xₙ` を割り当てる。ここで `xᵢ` は `args` の中の新鮮なメタ変数。
      goal.assign (mkAppN e args)
      -- `isDefEq` は `args` の中のいくつかのメタ変数を割り当てるかもしれないため、
      -- その結果残った新しいゴールを報告する。
      let newGoals ← args.filterMapM λ mvar => do
        let mvarId := mvar.mvarId!
        if ! (← mvarId.isAssigned) && ! (← mvarId.isDelayedAssigned) then
          return some mvarId
        else
          return none
      return newGoals.toList
    -- この結論がターゲットを単一化しない場合、例外を投げる。
    else
      throwTacticEx `myApply goal m!"{e} is not applicable to goal with target {target}"

-- 1.
def q1 : MetaM Unit := do
  let n <- mkFreshExprMVar (some $ .const ``Nat [])
  let n := n.mvarId!
  let val := mkNatLit 3
  if
    (<-isDefEq (<-n.getType) (.const ``Nat [])) &&
    (<-getLCtx).isEmpty
  then
    n.assign val
  else
    panic "oh my gosh"
  return ()

#eval q1

-- 2.
def q2 : MetaM Expr := instantiateMVars (Lean.mkAppN (Expr.const `Nat.add []) #[mkNatLit 1, mkNatLit 2])

#eval do IO.println (<-q2)

-- It would output the same expression we gave it - there were no metavariables to instantiate.
#eval show MetaM Unit from do
  let instantiatedExpr ← instantiateMVars (Expr.lam `x (Expr.const `Nat []) (Expr.bvar 0) BinderInfo.default)
  IO.println instantiatedExpr -- fun (x : Nat) => x

-- 3.
#eval show MetaM Unit from do
  let oneExpr := Expr.app (Expr.const `Nat.succ []) (Expr.const ``Nat.zero [])
  let twoExpr := Expr.app (Expr.const `Nat.succ []) oneExpr

  -- Create `mvar1` with type `Nat`
  let mvar1 ← mkFreshExprMVar (some $ .const ``Nat []) (userName := `mvar1)
  -- Create `mvar2` with type `Nat`
  let mvar2 ← mkFreshExprMVar (some $ .const ``Nat []) (userName := `mvar2)
  -- Create `mvar3` with type `Nat`
  let mvar3 ← mkFreshExprMVar (some $ .const ``Nat []) (userName := `mvar3)

  -- Assign `mvar1` to `2 + ?mvar2 + ?mvar3`
  mvar1.mvarId!.assign (mkAppN (.const ``Nat.add []) #[
    twoExpr,
    (mkAppN (.const ``Nat.add []) #[
      mvar2,
      mvar3
    ])
  ])

  -- Assign `mvar3` to `1`
  mvar3.mvarId!.assign oneExpr

  -- Instantiate `mvar1`, which should result in expression `2 + ?mvar2 + 1`
  let e <- instantiateExprMVars mvar1

  IO.println e

-- q4.
elab "explore" : tactic => do
  let mvarId : MVarId ← Lean.Elab.Tactic.getMainGoal
  let metavarDecl : MetavarDecl ← mvarId.getDecl

  IO.println "Our metavariable"
  IO.println s!"{metavarDecl.userName} : {metavarDecl.type}"

  IO.println "All of its local declarations"
  for x in metavarDecl.lctx do
    IO.println $ x.userName
    IO.println $ x.type

theorem red (hA : 1 = 1) (hB : 2 = 2) : 2 = 2 := by
  explore
  sorry

-- q5.
elab "solve" : tactic => do
  let goalId <- Lean.Elab.Tactic.getMainGoal
  let metavarDecl <- goalId.getDecl

  for decl in metavarDecl.lctx do
    if !decl.isImplementationDetail && (<-isDefEq decl.type metavarDecl.type) then
      goalId.assign decl.toExpr
      break

theorem red' (hA : 1 = 1) (hB : 2 = 2) : 2 = 2 := by
  explore
  solve

-- q6

#eval show MetaM Unit from do
  let b := const ``Bool []
  let a := mkLambda `x default b (bvar 0)
  IO.println $ <-reduce a

  let a' <- withLocalDecl `x BinderInfo.default b λ x => do
    mkLambdaFVars #[x] x
  IO.println $ <-reduce a'

  let b := mkApp a' (mkAppN (.const ``Bool.or []) #[
    mkAppN (.const ``Bool.and []) #[
      (.const ``Bool.true []),
      (.const ``Bool.false [])
    ],
    (.const ``Bool.true [])
  ])
  IO.println $ <-reduce b

  let c := mkAppN (.const ``Nat.add []) #[(mkNatLit 800), (mkNatLit 2)]
  IO.println $ <-reduce c

-- q7
#eval show MetaM Unit from do
  let x <- isDefEq (Expr.lit (Lean.Literal.natVal 1)) (Expr.app (Expr.const ``Nat.succ []) (Expr.const ``Nat.zero []))
  IO.println x

-- q8
def checkMVarAssignment (x y : Expr) : MetaM (List (Name × Expr)) := do
  let mut mvars <- getMVars x
  mvars := mvars.append (<-getMVars y)
  let b <- isDefEq x y
  if b then
    logInfo "can unify"
    let mut res := []
    for mv in mvars do
      if let some x  := <-getExprMVarAssignment? mv then
        res := (mv.name, x) :: res
    return res
  else
    logError "cannot unify"
    return []

#eval show MetaM Unit from do
  let nat := .const ``Nat []
  let natArrNat <- mkArrow nat nat
  let binds <- checkMVarAssignment (mkNatLit 5) $
    mkAppN
      (mkLambda `x default nat (mkNatLit 5))
      #[
        mkAppN
          (mkLambda `y default natArrNat (.bvar 0))
          #[
            (mkLambda `z default nat (.bvar 0))
          ]
      ]
  IO.println binds

#eval show MetaM Unit from do
  let binds <- checkMVarAssignment
    (mkAppN (.const ``Nat.add []) #[
      mkNatLit 2,
      mkNatLit 1
    ])
    (mkAppN (.const ``Nat.add []) #[
      mkNatLit 2,
      mkNatLit 1
    ])
  IO.println binds

#eval show MetaM Unit from do
  let x <- mkFreshExprMVar (some $ .const ``String []) (userName := `x)
  let binds <- checkMVarAssignment x (mkNatLit 2)
  IO.println binds

#eval show MetaM Unit from do
  let a <- mkFreshExprMVar none (userName := `a)
  let b <- mkFreshExprMVar none (userName := `b)
  let binds <- checkMVarAssignment
    (mkAppN (.const ``Nat.add []) #[a, (.const ``Int [])])
    (mkAppN (.const ``Nat.add []) #[mkStrLit "hi", b])
  IO.println binds

#eval show MetaM Unit from do
  let a <- mkFreshExprMVar (some $ .const ``Nat []) (userName := `a)
  let binds <- checkMVarAssignment (mkAppN (.const ``Nat.add []) #[mkNatLit 2, a]) (mkNatLit 2)
  IO.println binds

#eval show MetaM Unit from do
  let a <- mkFreshExprMVar (some $ .const ``Nat [])
  let binds <- checkMVarAssignment
    (mkAppN (.const ``Nat.add []) #[(mkNatLit 2), a])
    (mkAppN (.const ``Nat.add []) #[(mkNatLit 2), mkNatLit 1])
  IO.println binds
