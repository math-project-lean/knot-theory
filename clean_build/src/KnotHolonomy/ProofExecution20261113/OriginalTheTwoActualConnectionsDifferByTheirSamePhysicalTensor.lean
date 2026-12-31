import KnotHolonomy.ProofExecution20261113.OriginalTheActualSplitAxisIsParallelForTheVerySameDiagonalConnection

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 23000000
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Bundle

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTwoActualConnectionsDifferByTheirSamePhysicalTensor

universe u

theorem the_two_actual_connections_differ_by_their_same_physical_tensor :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let μ : Measure P := S.measure
    let E := S.bundle
    let g := S.metricData.metric
    let m := S.order
    let _φ := S.weight
    let Dref := S.nativeAdjoint
    let Aref := S.reference
    let ad := ASDAdjoint.AdjointModel
    let basis := ASDDomains.coefficientBasis
    let Adj := ASDAdjoint.Fiber E
    let _Read := fun (q : P) => CFCMetricReadout.originalTensorReadout (p := 0) (V := Adj) ad g q basis
    let Tan := TangentSpace (𝓡 4) (M := P)
    let TanMap := Model 4 →L[ℝ] Model 4
    let fixedTan := fun a q : P =>
      ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q)
    (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
    let AdjMap := ad →L[ℝ] ad
    (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
      (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt ad Adj a).symmL ℝ q))) →
    (∀ side : Bool,
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.IsFlat (S.boundary side) ∧
      ∀ p v, ∃ t : ℝ, (S.boundary side).val p v = t • BoundaryModel.generator) →
    S.EndWeightConditions (fun _ => True) →
    ∀ (a : S.Solution) (U : ASDConfiguration.SmoothSU2Connection E)
      (n : ASDSectors.IntegerClass disk)
      (L : ASDSectors.LineSector.{u} disk G (fun p => -n p))
      (e : ASDSectors.SplitBundleIso G L.toFramedLine E),
    let pr := fun (q : Completion.Ambient disk) (w : E.AmbientFiber q) =>
      e.val q (((e.val q).symm w).1, 0)
    (∀ q : S.normalReduction.neighborhood, ∀ w : E.AmbientFiber q.val,
      pr q.val w = S.normalReduction.projection q w) →
    (∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
      ∀ (q : P) (v : Tan q),
        U.val.val (fun p => pr p.val (s p)) q v = pr q.val (U.val.val s q v)) →
    ∀ b : ASDAdjoint.CovariantTensor E 1,
    ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ Aref Dref m a.val b →
    U.val.val = ASDAdjoint.addToConnection E Aref.val.val b →
    let par := fun (r : ASDAdjoint.CovariantTensor E 0)
        (B : ASDConfiguration.SmoothSU2Connection E) =>
      let R := fun (s : ASDAdjoint.OriginalSection E) (p : P) =>
        ASDAdjoint.AdjointFiber.toEnd _ (r p 0) (s p)
      ∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
        ASDAdjoint.SmoothOriginalSection E (R s) ∧
        ∀ (q : P) (d : Tan q),
          B.val.val (R s) q d =
            ASDAdjoint.AdjointFiber.toEnd _ (r q 0) (B.val.val s q d)
    ∀ (A : ASDConfiguration.SmoothSU2Connection E) (aa : ASDAdjoint.CovariantTensor E 1),
    A.val.val = ASDAdjoint.addToConnection E Aref.val.val aa →
    let diff : ASDAdjoint.CovariantTensor E 1 := fun q => aa q - b q
    A.val.val = ASDAdjoint.addToConnection E U.val.val diff ∧
    (∀ q, (S.weight q)⁻¹ • diff q = (S.weight q)⁻¹ • aa q - (S.weight q)⁻¹ • b q) ∧
    ∃ J : ASDAdjoint.CovariantTensor E 0,
      (∀ (q : P) (w : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (J q 0) w =
        Complex.I • ((2 : ℂ) • (show E.Fiber q from pr q.val w) - w)) ∧
      CovariantSobolev.SmoothTensor ad J ∧ ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 J ∧
      (∀ q, ‖J q 0‖ = 1) ∧
      (∀ (q : P), q.val ∉ originalCompletionCompactBody disk 3 →
        ∀ v : Tan q, Dref.val (fun p => J p 0) q v = 0) ∧
      (∀ (q : P) (v : Tan q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (Dref.val (fun p => J p 0) q v) s =
        ASDAdjoint.AdjointFiber.toEnd _ (J q 0) (ASDAdjoint.AdjointFiber.toEnd _ (b q ![v]) s) -
        ASDAdjoint.AdjointFiber.toEnd _ (b q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s)) ∧
      par J U ∧
      (∀ (q : P) (v : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (J q 0)
        (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) v) = -v) ∧
      (∀ (q : P) (v : Tan q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (Dref.val (fun p => J p 0) q v) s +
        ASDAdjoint.AdjointFiber.toEnd _ (aa q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s) -
        ASDAdjoint.AdjointFiber.toEnd _ (J q 0) (ASDAdjoint.AdjointFiber.toEnd _ (aa q ![v]) s) =
        ASDAdjoint.AdjointFiber.toEnd _ (diff q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s) -
        ASDAdjoint.AdjointFiber.toEnd _ (J q 0) (ASDAdjoint.AdjointFiber.toEnd _ (diff q ![v]) s)) := by
  classical
  intro K disk ν omega S hGeom G P μ E g m _φ Dref Aref ad basis Adj _Read Tan TanMap
    fixedTan hTan AdjMap hAdj hAb hWeight a U n L e pr hN hpar b hrep hA par A aa haa diff
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P
  obtain ⟨J,hJ,hSm,hOrb,hUnit,hEnd,hD,hParallel,hSquare⟩ :=
    OriginalTheActualSplitAxisIsParallelForTheVerySameDiagonalConnection.the_actual_split_axis_is_parallel_for_the_very_same_diagonal_connection
      S hGeom hTan hAdj hAb hWeight a U n L e hN hpar b hrep hA
  have hdiff (q : P) (v : Fin 1 → Tan q) (w : E.Fiber q) :
      ASDAdjoint.AdjointFiber.toEnd _ (diff q v) w =
      ASDAdjoint.AdjointFiber.toEnd _ (aa q v) w -
      ASDAdjoint.AdjointFiber.toEnd _ (b q v) w := by
    rfl
  refine ⟨?_,?_,J,hJ,hSm,hOrb,hUnit,hEnd,hD,hParallel,hSquare,?_⟩
  · rw [haa,hA]
    apply CovariantDerivative.ext
    funext s q
    apply ContinuousLinearMap.ext
    intro v
    rw [ASDAdjoint.addToConnection_apply, ASDAdjoint.addToConnection_apply,
      ASDAdjoint.addToConnection_apply, hdiff]
    abel
  · intro q
    exact smul_sub (S.weight q)⁻¹ (aa q) (b q)
  · intro q v s
    rw [hD,hdiff,hdiff,map_sub]
    abel

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let μ : Measure P := S.measure
    let E := S.bundle
    let g := S.metricData.metric
    let m := S.order
    let _φ := S.weight
    let Dref := S.nativeAdjoint
    let Aref := S.reference
    let ad := ASDAdjoint.AdjointModel
    let basis := ASDDomains.coefficientBasis
    let Adj := ASDAdjoint.Fiber E
    let _Read := fun (q : P) => CFCMetricReadout.originalTensorReadout (p := 0) (V := Adj) ad g q basis
    let Tan := TangentSpace (𝓡 4) (M := P)
    let TanMap := Model 4 →L[ℝ] Model 4
    let fixedTan := fun a q : P =>
      ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q)
    (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
    let AdjMap := ad →L[ℝ] ad
    (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
      (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt ad Adj a).symmL ℝ q))) →
    (∀ side : Bool,
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.IsFlat (S.boundary side) ∧
      ∀ p v, ∃ t : ℝ, (S.boundary side).val p v = t • BoundaryModel.generator) →
    S.EndWeightConditions (fun _ => True) →
    ∀ (a : S.Solution) (U : ASDConfiguration.SmoothSU2Connection E)
      (n : ASDSectors.IntegerClass disk)
      (L : ASDSectors.LineSector.{u} disk G (fun p => -n p))
      (e : ASDSectors.SplitBundleIso G L.toFramedLine E),
    let pr := fun (q : Completion.Ambient disk) (w : E.AmbientFiber q) =>
      e.val q (((e.val q).symm w).1, 0)
    (∀ q : S.normalReduction.neighborhood, ∀ w : E.AmbientFiber q.val,
      pr q.val w = S.normalReduction.projection q w) →
    (∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
      ∀ (q : P) (v : Tan q),
        U.val.val (fun p => pr p.val (s p)) q v = pr q.val (U.val.val s q v)) →
    ∀ b : ASDAdjoint.CovariantTensor E 1,
    ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ Aref Dref m a.val b →
    U.val.val = ASDAdjoint.addToConnection E Aref.val.val b →
    let par := fun (r : ASDAdjoint.CovariantTensor E 0)
        (B : ASDConfiguration.SmoothSU2Connection E) =>
      let R := fun (s : ASDAdjoint.OriginalSection E) (p : P) =>
        ASDAdjoint.AdjointFiber.toEnd _ (r p 0) (s p)
      ∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
        ASDAdjoint.SmoothOriginalSection E (R s) ∧
        ∀ (q : P) (d : Tan q),
          B.val.val (R s) q d =
            ASDAdjoint.AdjointFiber.toEnd _ (r q 0) (B.val.val s q d)
    ∀ (A : ASDConfiguration.SmoothSU2Connection E) (aa : ASDAdjoint.CovariantTensor E 1),
    A.val.val = ASDAdjoint.addToConnection E Aref.val.val aa →
    let diff : ASDAdjoint.CovariantTensor E 1 := fun q => aa q - b q
    A.val.val = ASDAdjoint.addToConnection E U.val.val diff ∧
    (∀ q, (S.weight q)⁻¹ • diff q = (S.weight q)⁻¹ • aa q - (S.weight q)⁻¹ • b q) ∧
    ∃ J : ASDAdjoint.CovariantTensor E 0,
      (∀ (q : P) (w : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (J q 0) w =
        Complex.I • ((2 : ℂ) • (show E.Fiber q from pr q.val w) - w)) ∧
      CovariantSobolev.SmoothTensor ad J ∧ ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 J ∧
      (∀ q, ‖J q 0‖ = 1) ∧
      (∀ (q : P), q.val ∉ originalCompletionCompactBody disk 3 →
        ∀ v : Tan q, Dref.val (fun p => J p 0) q v = 0) ∧
      (∀ (q : P) (v : Tan q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (Dref.val (fun p => J p 0) q v) s =
        ASDAdjoint.AdjointFiber.toEnd _ (J q 0) (ASDAdjoint.AdjointFiber.toEnd _ (b q ![v]) s) -
        ASDAdjoint.AdjointFiber.toEnd _ (b q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s)) ∧
      par J U ∧
      (∀ (q : P) (v : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (J q 0)
        (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) v) = -v) ∧
      (∀ (q : P) (v : Tan q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (Dref.val (fun p => J p 0) q v) s +
        ASDAdjoint.AdjointFiber.toEnd _ (aa q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s) -
        ASDAdjoint.AdjointFiber.toEnd _ (J q 0) (ASDAdjoint.AdjointFiber.toEnd _ (aa q ![v]) s) =
        ASDAdjoint.AdjointFiber.toEnd _ (diff q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s) -
        ASDAdjoint.AdjointFiber.toEnd _ (J q 0) (ASDAdjoint.AdjointFiber.toEnd _ (diff q ![v]) s)) := the_two_actual_connections_differ_by_their_same_physical_tensor.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheTwoActualConnectionsDifferByTheirSamePhysicalTensor
