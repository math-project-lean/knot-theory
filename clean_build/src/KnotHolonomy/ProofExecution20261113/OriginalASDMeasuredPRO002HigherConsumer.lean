import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredSourceRegularCaller

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002HigherConsumer

universe u v

open OriginalASDMeasuredSourceRegularCaller

theorem measured_full_contract_with_same_agy21_consumer
    (hLow : LowOnMeasuredFrame.{u,v}) : HighOnMeasuredFrame.{u,v} := by
  intro K disk ν omega S hFrame A hGeom hFlat isR hR hWeights
    hν zEnd ηEnd EndK EndH EndT σEnd shiftEnd hEnd P
    μ g E D J φ m XT YT lowX lowY a ha aHigher haHigher X Xm Ym
    iNGX iIPX iCX iNGXm iIPXm iCXm iNGYm iIPYm iCYm F N H Y J0 J2
    D0 Kbody Kinput move b Zlin Hzm HΩm hKbody hKinput hcBody hcInput ifin
    wmin wmax moveBound matrixBound hwmin hwmax hwminBound hwmaxBound hBoundPos hSummable
    hMoveMeas hBMeas hMap hMoveBody signedR tailNorm hsignedR hTailLim hTailEstimate hphi
    endRegion r hOpen hSignedR hDisjoint hEndRegion hRValue
    SX₁ TY₁ SXm TYm IX IY IXm IYm value sourceIndex targetFrame hSX₁ hTY₁ hSXm hTYm
    hValueInjective hValue hTarget body restrictX₁ restrictY₁ hHigherSteps hHigherMem hHigherComp
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let nextGoal ← goal.withContext do
      let h ← Lean.Meta.getLocalDeclFromUserName `hLow
      let mut args : Array Lean.Expr := #[]
      for decl in (← Lean.getLCtx) do
        if h.index < decl.index && !(decl.isLet (allowNondep := true)) then
          args := args.push decl.toExpr
      Lean.Meta.forallTelescopeReducing (← Lean.Meta.inferType h.toExpr) fun xs _ => do
        unless xs.size == args.size do
          Lean.throwError "Low/Higher telescope count differs: {xs.size} versus {args.size}"
      let val := Lean.mkAppN h.toExpr args
      let (_, nextGoal) ← goal.note `hData val
      pure nextGoal
    Lean.Elab.Tactic.replaceMainGoal [nextGoal]
  run_tac do
    let names : Array Lean.Name := #[`T, `freeze, `hT, `hSmooth, `hBounds, `hOff, `hNear, `hFar, `P₀, `Pa, `Pam, `hP₀, `hPa, `hPam, `core, `corem, `hcore, `hcorem, `hCoreIff, `hCoremIff, `Dfreeze, `Omega, `hDiff, `hOmega, `hSum, `hQDiff, `hCCompact, `Tmh, `hTmh, `q, `V, `χ, `hV, `hCover, `hChi, `hSquare, `hBodySupp, `hEndSupp, `hFarChi, `νloc, `hνloc, `hMP, `XL, `YL, `gxl, `gyl, `sxl, `syl, `coreL, `Pi, `sIn, `sOut, `tIn, `tOut, `Ai, `Bi, `readL, `readN, `Kcut, `Jg, `Jh, `Dg, `Dh, `hcoreL, `hKcut, `hJg, `hJh, `hsIn, `hsOut, `htIn, `htOut, `hsInOut, `htInOut, `hLeftCore, `hRightCore, `hJCompact, `hComm, `hSourceSum, `hTargetSum, `hBodyDefect, `hEndModel, `hEndInverse, `hDL, `hDR, `hDLcompact, `hDRcompact, `hQFred, `Xw, `Yw, `gxw, `gyw, `sxw, `syw, `SX, `TY, `readSource, `readTarget, `hReadSource, `hReadTarget, `hDLw, `hDRw, `hDLwcompact, `hDRwcompact, `hQwFred, `hIndex, `iX, `iY, `hiXValue, `hiYValue, `hiX, `hiY, `hd, `hc, `hlift]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `hData).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"pro002_tail_{i}"
        let h := Lean.mkFVar cursor
        let ty ← Lean.Meta.whnf (← Lean.Meta.inferType h)
        if ty.isAppOfArity ``Exists 2 then
          let a := ty.getAppArgs[0]!
          let p := ty.getAppArgs[1]!
          let u ← Lean.Meta.getLevel a
          let val := Lean.mkAppN (Lean.mkConst ``Classical.choose [u]) #[a, p, h]
          let (xid, g1) ← (← goal.define name a val).intro1P
          g1.withContext do
            let tail := (Lean.mkApp p (Lean.mkFVar xid)).headBeta
            let spec := Lean.mkAppN (Lean.mkConst ``Classical.choose_spec [u]) #[a, p, h]
            let (hid, g2) ← g1.note tailName spec (some tail)
            pure (g2, hid)
        else if ty.isAppOfArity ``And 2 then
          let a := ty.getAppArgs[0]!
          let b := ty.getAppArgs[1]!
          let left := Lean.mkAppN (Lean.mkConst ``And.left) #[a, b, h]
          let right := Lean.mkAppN (Lean.mkConst ``And.right) #[a, b, h]
          let (_, g1) ← goal.note name left (some a)
          let (hid, g2) ← g1.note tailName right (some b)
          pure (g2, hid)
        else
          unless name == `hlift do
            Lean.throwError "Unexpected original output shape at {name}: {ty}"
          let (hid, g1) ← goal.note name h (some ty)
          pure (g1, hid)
      goal := nextGoal
      cursor := nextCursor
    Lean.Elab.Tactic.replaceMainGoal [goal]

  refine ⟨T, freeze, hT, hSmooth, hBounds, hOff, hNear, hFar, P₀, Pa,
    Pam, hP₀, hPa, hPam, core, corem, hcore, hcorem, hCoreIff, hCoremIff,
    Dfreeze, Omega, hDiff, hOmega, hSum, hQDiff, hCCompact, Tmh, hTmh, q,
    V, χ, hV, hCover, hChi, hSquare, hBodySupp, hEndSupp, hFarChi, νloc,
    hνloc, hMP, XL, YL, gxl, gyl, sxl, syl, coreL, Pi,
    sIn, sOut, tIn, tOut, Ai, Bi, readL, readN, Kcut, Jg,
    Jh, Dg, Dh, hcoreL, hKcut, hJg, hJh, hsIn, hsOut, htIn,
    htOut, hsInOut, htInOut, hLeftCore, hRightCore, hJCompact, hComm, hSourceSum, hTargetSum, hBodyDefect,
    hEndModel, hEndInverse, hDL, hDR, hDLcompact, hDRcompact, hQFred, Xw, Yw, gxw,
    gyw, sxw, syw, SX, TY, readSource, readTarget, hReadSource, hReadTarget, hDLw,
    hDRw, hDLwcompact, hDRwcompact, hQwFred, hIndex, iX, iY, hiXValue, hiYValue, hiX,
    hiY, hd, hc, hlift, ?_⟩
  exact OriginalASDHigherFredholmPhysicalCokernel.original_compatible_low_and_higher_asd_graphs_have_exact_range_and_fredholm_index
    X Y Xm Ym (Pa + Zlin.comp value + ∑' j : ℕ, Omega j) (Pam + Tmh)
    iX iY hQFred hiX hiY hd hc hlift

#print axioms measured_full_contract_with_same_agy21_consumer

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002HigherConsumer
