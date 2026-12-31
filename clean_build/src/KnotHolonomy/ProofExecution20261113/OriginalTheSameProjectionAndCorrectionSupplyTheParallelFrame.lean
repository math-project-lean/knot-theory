import KnotHolonomy.ProofExecution20261113.OriginalTheChosenRealAxisBackgroundForcesNativeParallelism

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameProjectionAndCorrectionSupplyTheParallelFrame

universe u

theorem the_same_projection_and_correction_supply_the_parallel_frame :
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
    ∀ p₀ : ∀ q : Completion.Ambient disk, E.AmbientFiber q → E.AmbientFiber q,
    (∀ q (x : E.AmbientFiber q), pr q x = p₀ q x) →
    (∀ q : S.normalReduction.neighborhood, ∀ w : E.AmbientFiber q.val,
      p₀ q.val w = S.normalReduction.projection q w) →
    (∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
      ∀ (q : P) (v : Tan q),
        U.val.val (fun p => p₀ p.val (s p)) q v = p₀ q.val (U.val.val s q v)) →
    ∀ b : ASDAdjoint.CovariantTensor E 1,
    ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ Aref Dref m a.val b →
    U.val.val = ASDAdjoint.addToConnection E Aref.val.val b →
    ∀ (j : ∀ q : P, ASDAdjoint.Fiber E q) (α : ∀ q : P, Tan q →L[ℝ] ℝ),
    (∀ (q : P) (w : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (j q) w =
        Complex.I • ((2 : ℂ) • (show E.Fiber q from p₀ q.val w) - w)) →
    (∀ q (X : Tan q), b q ![X] = α q X • j q) →
    ∃ J : ASDAdjoint.CovariantTensor E 0,
      (∀ q, J q 0 = j q) ∧
      (∀ (q : P) (w : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (J q 0) w =
        Complex.I • ((2 : ℂ) • (show E.Fiber q from p₀ q.val w) - w)) ∧
      CovariantSobolev.SmoothTensor ad J ∧ ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 J ∧
      (∀ q, ‖J q 0‖ = 1) ∧
      (∀ q (v : Tan q), Dref.val (fun p => J p 0) q v = 0) ∧
      (∀ q (v : Fin 1 → Tan q), b q v = α q (v 0) • J q 0) ∧
      (∀ (q : P) (v : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (J q 0)
        (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) v) = -v) ∧
      (∀ᵐ q ∂μ, ∀ v : Tan q, Dref.val (fun p => J p 0) q v = 0) ∧
      (∀ᵐ q ∂μ, ‖J q 0‖ = 1) ∧
      ∀ J' : ASDAdjoint.CovariantTensor E 0,
        (∀ (q : P) (w : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (J' q 0) w =
          Complex.I • ((2 : ℂ) • (show E.Fiber q from p₀ q.val w) - w)) → J = J' := by
  classical
  intro K disk ν omega S hGeom G P μ E g m _φ Dref Aref ad basis Adj _Read Tan TanMap
    fixedTan hTan AdjMap hAdj hAb hWeight a U n L e pr p₀ hpr hN hpar b hrep hA
    j α hj hb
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
  have hp : p₀ = pr := by
    funext q x
    exact (hpr q x).symm
  subst p₀
  obtain ⟨J, heq, hact, hsm, horb, hunit, hD, haxis, hsq⟩ :=
    OriginalTheChosenRealAxisBackgroundForcesNativeParallelism.the_chosen_real_axis_background_forces_native_parallelism.{u}
      S hGeom hTan hAdj hAb hWeight a U n L e hN hpar b hrep hA j α hj hb
  refine ⟨J, heq, hact, hsm, horb, hunit, hD, haxis, hsq,
    Filter.Eventually.of_forall hD, Filter.Eventually.of_forall hunit, ?_⟩
  intro J' hact'
  funext q
  apply ContinuousMultilinearMap.ext
  intro v
  have hv : v = 0 := Subsingleton.elim _ _
  rw [hv]
  apply Subtype.ext
  change ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (J q 0) =
    ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (J' q 0)
  exact ContinuousLinearMap.ext (fun w => (hact q w).trans (hact' q w).symm)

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
    ∀ p₀ : ∀ q : Completion.Ambient disk, E.AmbientFiber q → E.AmbientFiber q,
    (∀ q (x : E.AmbientFiber q), pr q x = p₀ q x) →
    (∀ q : S.normalReduction.neighborhood, ∀ w : E.AmbientFiber q.val,
      p₀ q.val w = S.normalReduction.projection q w) →
    (∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
      ∀ (q : P) (v : Tan q),
        U.val.val (fun p => p₀ p.val (s p)) q v = p₀ q.val (U.val.val s q v)) →
    ∀ b : ASDAdjoint.CovariantTensor E 1,
    ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ Aref Dref m a.val b →
    U.val.val = ASDAdjoint.addToConnection E Aref.val.val b →
    ∀ (j : ∀ q : P, ASDAdjoint.Fiber E q) (α : ∀ q : P, Tan q →L[ℝ] ℝ),
    (∀ (q : P) (w : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (j q) w =
        Complex.I • ((2 : ℂ) • (show E.Fiber q from p₀ q.val w) - w)) →
    (∀ q (X : Tan q), b q ![X] = α q X • j q) →
    ∃ J : ASDAdjoint.CovariantTensor E 0,
      (∀ q, J q 0 = j q) ∧
      (∀ (q : P) (w : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (J q 0) w =
        Complex.I • ((2 : ℂ) • (show E.Fiber q from p₀ q.val w) - w)) ∧
      CovariantSobolev.SmoothTensor ad J ∧ ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 J ∧
      (∀ q, ‖J q 0‖ = 1) ∧
      (∀ q (v : Tan q), Dref.val (fun p => J p 0) q v = 0) ∧
      (∀ q (v : Fin 1 → Tan q), b q v = α q (v 0) • J q 0) ∧
      (∀ (q : P) (v : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (J q 0)
        (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) v) = -v) ∧
      (∀ᵐ q ∂μ, ∀ v : Tan q, Dref.val (fun p => J p 0) q v = 0) ∧
      (∀ᵐ q ∂μ, ‖J q 0‖ = 1) ∧
      ∀ J' : ASDAdjoint.CovariantTensor E 0,
        (∀ (q : P) (w : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (J' q 0) w =
          Complex.I • ((2 : ℂ) • (show E.Fiber q from p₀ q.val w) - w)) → J = J' := the_same_projection_and_correction_supply_the_parallel_frame.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameProjectionAndCorrectionSupplyTheParallelFrame
