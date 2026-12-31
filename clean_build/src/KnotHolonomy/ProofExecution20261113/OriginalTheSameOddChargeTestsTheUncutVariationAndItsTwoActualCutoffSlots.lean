import KnotHolonomy.ProofExecution20261113.OriginalTheOddPartOfTheCompactCartanChargeHasZeroIntegral

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 45000000
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Bundle
open KnotHolonomy.Dots.Development.GaugeGeometry
open PhysicalTangentMetric.PhysicalTangent
open Module
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
open KnotHolonomy.ProofExecution20261113.OriginalNativeRelativeCurvatureHasItsGlobalCompactTestStokes
open private originalFiberSmooth from KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open private coefficient_readout from KnotHolonomy.ProofExecution20261113.OriginalASDCoulombCodifferentialPreservedByTheActualStabilizer
open private cutoffStep from KnotHolonomy.ProofExecution20261113.OriginalCompactCartanCorrectionHasItsActualStokesIdentity
open private curvature_unique from KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
open KnotHolonomy.ProofExecution20261113.OriginalTheOddPartOfTheCompactCartanChargeHasZeroIntegral

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameOddChargeTestsTheUncutVariationAndItsTwoActualCutoffSlots

universe u

theorem the_same_odd_charge_tests_the_uncut_variation_and_its_two_actual_cutoff_slots :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), 0 < ν → S.GeometryConditions →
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
    let ad := ASDAdjoint.AdjointModel
    let Tan := TangentSpace (𝓡 4) (M := P)
    ∀ (U : ASDConfiguration.SmoothSU2Connection E) (J : ASDAdjoint.CovariantTensor E 0),
    (∀ q : P, Module.finrank ℂ (E.Fiber q) = 2 ∧
       ¬ ∃ z : ℂ, ∀ w : E.Fiber q, ASDAdjoint.AdjointFiber.toEnd _ (J q 0) w = z • w) →
    let Comm := fun (T : ASDAdjoint.CovariantTensor E 1) (q : P) =>
      ∀ (v : Tan q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (J q 0) (ASDAdjoint.AdjointFiber.toEnd _ (T q ![v]) s) =
        ASDAdjoint.AdjointFiber.toEnd _ (T q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s)
    ∀ v : ASDAdjoint.CovariantTensor E 1, CovariantSobolev.SmoothTensor ad v → (∀ q, Comm v q) →
    ∀ (F F₁ : ASDClosedGraph.TwoForm E),
      ASDClosedGraph.CurvatureRepresents E U.val.val F →
      ASDClosedGraph.CurvatureRepresents E (ASDAdjoint.addToConnection E U.val.val v) F₁ →
      let D := F₁ - F
      let plus := ASDClosedGraph.selfDualPart E g
      let read := readOriginalFullCurvature S
      ∀ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ → HasCompactSupport χ →
      ∃ Dχ : ASDClosedGraph.TwoForm E,
        (∀ (q : P) (X Z : Tan q), Dχ q ![X,Z] = χ q • D q ![X,Z] +
          (mvfderiv (𝓡 4) χ q X • v q ![Z] - mvfderiv (𝓡 4) χ q Z • v q ![X])) ∧
        (let b := fun q => ⟪read F q, read Dχ q⟫_ℝ -
          2 * ⟪read (plus F) q, read (plus Dχ) q⟫_ℝ
         Integrable b μ ∧ (∫ q, b q ∂μ) = 0) ∧
        (plus F = 0 →
          Integrable (fun q => ⟪read F q, read Dχ q⟫_ℝ) μ ∧
          (∫ q, ⟪read F q, read Dχ q⟫_ℝ ∂μ) = 0) := by
  intro K disk ν omega S hν hGeom G P μ E g ad Tan U jAxis hJ Comm v hv hc F F₁ hF hF₁ D plus read χ hχ hK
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
  let _ := originalFiberSmooth E
  let J := S.adjoint
  obtain ⟨Ap, Am, C₀, Cp, Cm, hAp, _, hC₀, hCp, _, _, _, _, _, hi, hz⟩ :=
    @the_odd_part_of_the_compact_cartan_charge_has_zero_integral
      K disk ν omega S hν hGeom U jAxis hJ v hv hc χ hχ hK
  have heq := curvature_unique E U.val.val C₀ F hC₀ hF
  subst C₀
  let Dχ := Cp - F
  refine ⟨Dχ, ?_, ⟨hi, hz⟩, ?_⟩
  · intro q X Z
    rw [hAp] at hCp
    exact cutoffStep S U jAxis hJ v hv hc χ hχ F F₁ Cp hF hF₁ hCp q X Z
  intro hzero
  let V := ASDAdjoint.Fiber E
  let Two := ASDClosedGraph.TwoForm E
  let b := ASDDomains.coefficientBasis
  let R := fun q : P => CFCMetricReadout.originalTensorReadout (V := V) (p := 2) ad g q b
  have hread (W : Two) (q : P) :
      read W q = R q (W q).toContinuousMultilinearMap :=
    coefficient_readout E J g (fun p => (W p).toContinuousMultilinearMap) q
  have hr (q : P) : read (plus F) q = 0 := by
    rw [hzero, hread]
    exact map_zero (R q)
  let odd := fun q => ⟪read F q, read Dχ q⟫_ℝ -
    2 * ⟪read (plus F) q, read (plus Dχ) q⟫_ℝ
  have he : (fun q => ⟪read F q, read Dχ q⟫_ℝ) = odd := by
    funext q
    unfold odd
    rw [hr, inner_zero_left, mul_zero, sub_zero]
  have hodd : Integrable odd μ ∧ (∫ q, odd q ∂μ) = 0 := ⟨hi, hz⟩
  rw [← he] at hodd
  exact hodd

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), 0 < ν → S.GeometryConditions →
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
    let ad := ASDAdjoint.AdjointModel
    let Tan := TangentSpace (𝓡 4) (M := P)
    ∀ (U : ASDConfiguration.SmoothSU2Connection E) (J : ASDAdjoint.CovariantTensor E 0),
    (∀ q : P, Module.finrank ℂ (E.Fiber q) = 2 ∧
       ¬ ∃ z : ℂ, ∀ w : E.Fiber q, ASDAdjoint.AdjointFiber.toEnd _ (J q 0) w = z • w) →
    let Comm := fun (T : ASDAdjoint.CovariantTensor E 1) (q : P) =>
      ∀ (v : Tan q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (J q 0) (ASDAdjoint.AdjointFiber.toEnd _ (T q ![v]) s) =
        ASDAdjoint.AdjointFiber.toEnd _ (T q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s)
    ∀ v : ASDAdjoint.CovariantTensor E 1, CovariantSobolev.SmoothTensor ad v → (∀ q, Comm v q) →
    ∀ (F F₁ : ASDClosedGraph.TwoForm E),
      ASDClosedGraph.CurvatureRepresents E U.val.val F →
      ASDClosedGraph.CurvatureRepresents E (ASDAdjoint.addToConnection E U.val.val v) F₁ →
      let D := F₁ - F
      let plus := ASDClosedGraph.selfDualPart E g
      let read := readOriginalFullCurvature S
      ∀ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ → HasCompactSupport χ →
      ∃ Dχ : ASDClosedGraph.TwoForm E,
        (∀ (q : P) (X Z : Tan q), Dχ q ![X,Z] = χ q • D q ![X,Z] +
          (mvfderiv (𝓡 4) χ q X • v q ![Z] - mvfderiv (𝓡 4) χ q Z • v q ![X])) ∧
        (let b := fun q => ⟪read F q, read Dχ q⟫_ℝ -
          2 * ⟪read (plus F) q, read (plus Dχ) q⟫_ℝ
         Integrable b μ ∧ (∫ q, b q ∂μ) = 0) ∧
        (plus F = 0 →
          Integrable (fun q => ⟪read F q, read Dχ q⟫_ℝ) μ ∧
          (∫ q, ⟪read F q, read Dχ q⟫_ℝ ∂μ) = 0) := the_same_odd_charge_tests_the_uncut_variation_and_its_two_actual_cutoff_slots.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameOddChargeTestsTheUncutVariationAndItsTwoActualCutoffSlots
