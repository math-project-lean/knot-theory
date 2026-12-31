import KnotHolonomy.ProofExecution20261113.OriginalOneChargeServesAllContinuousPhysicalEnergyReads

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
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open KnotHolonomy.Dots.Development
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalOneChargeServesAllContinuousPhysicalEnergyReads
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open OriginalASDSelectedSourceUsesItsActualFrames

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameNativeChargeAndTheUnitDualSupplyAllThreeEnergyInputs

universe u

theorem the_same_native_charge_and_the_unit_dual_supply_all_three_energy_inputs :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), 0 < ν → S.GeometryConditions →
    Measured S → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    ActualSourceFrameReads S →
    let W := S.completion
    let P := ASDGeometry.Complement W
    letI := W.ambientCharts
    letI := W.ambientManifold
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
    let Two := ASDClosedGraph.TwoForm E
    let read := readOriginalFullCurvature S
    let plus := ASDClosedGraph.selfDualPart E g
    let TanMap := Model 4 →L[ℝ] Model 4
    let fixedTan := fun a q : P =>
      ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q)
    (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) ∧
    (∀ j : ASDAdjoint.CovariantTensor E 0, (∀ q, ‖j q 0‖ = 1) →
      let Z₀ := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0
      let Read := fun q : P =>
        CFCMetricReadout.originalTensorReadout (p := 0) (V := ASDAdjoint.Fiber E)
          ad g q ASDDomains.coefficientBasis
      ∀ y : Lp Z₀ 2 μ, (∀ᵐ q ∂μ, y q = S.weight q • Read q (j q)) →
      Integrable (fun q => S.weight q ^ 2) μ) ∧
    ∃ κ : ℝ,
      (∀ x : S.Configuration, nativeKappa S x κ ∧
        (∀ v, nativeKappa S x v → v = κ) ∧
        ∀ F : Two, sameNativeWeakCurvature S x F →
          Integrable (fun q => ‖read F q‖ ^ 2) μ ∧
          Integrable (fun q => ‖read (plus F) q‖ ^ 2) μ ∧
          (∫ q, ‖read F q‖ ^ 2 ∂μ) / 2 =
            4 * Real.pi ^ 2 * κ + 2 * ((∫ q, ‖read (plus F) q‖ ^ 2 ∂μ) / 2)) ∧
      ∀ (x x' : S.Configuration) (F Z : Two),
        sameNativeWeakCurvature S x F → sameNativeWeakCurvature S x' Z →
        plus F = 0 → plus Z = 0 →
        (∫ q, ‖read F q‖ ^ 2 ∂μ) = (∫ q, ‖read Z q‖ ^ 2 ∂μ) := by
  intro K disk ν omega S hν hG hM hN hFlat hFrames W P μ E g ad Tan Two read plus
    TanMap fixedTan
  let _ := W.ambientCharts
  let _ := W.ambientManifold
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
  refine ⟨fun a => (hFrames a).2.2.2, ?_, ?_⟩
  · intro j hunit Z₀ Read y hy
    have hread (q : P) : ‖Read q (j q)‖ ^ 2 = ‖j q 0‖ ^ 2 := by
      let e₀ := CFCMetricReadout.originalMetricONB g q
      refine (CFCMetricReadout.originalTensorReadout_norm_sq
        (V := ASDAdjoint.Fiber E) ad g q ASDDomains.coefficientBasis e₀ (j q)).trans ?_
      let _ : Unique (Fin 0 → Fin 4) :=
        ⟨⟨fun i => Fin.elim0 i⟩, fun _ => Subsingleton.elim _ _⟩
      rw [Fintype.sum_unique]
      exact congrArg (fun v : Fin 0 → Tan q => ‖j q v‖ ^ 2) (Subsingleton.elim _ _)
    refine (Lp.memLp y).norm.integrable_sq.congr ?_
    filter_upwards [hy] with q hq
    change ‖y q‖ ^ 2 = S.weight q ^ 2
    rw [hq, norm_smul, mul_pow, hread q, hunit q, one_pow, mul_one, Real.norm_eq_abs, sq_abs]
  obtain ⟨raw, proj, _, _, _, hBoth, κ, hκ⟩ :=
    the_same_actual_charge_serves_every_continuous_physical_energy_read
      S hν hG hM hN hFlat hFrames
  have henergy : ∀ x : S.Configuration, nativeKappa S x κ ∧
        (∀ v, nativeKappa S x v → v = κ) ∧
        ∀ F : Two, sameNativeWeakCurvature S x F →
          Integrable (fun q => ‖read F q‖ ^ 2) μ ∧
          Integrable (fun q => ‖read (plus F) q‖ ^ 2) μ ∧
          (∫ q, ‖read F q‖ ^ 2 ∂μ) / 2 =
            4 * Real.pi ^ 2 * κ + 2 * ((∫ q, ‖read (plus F) q‖ ^ 2 ∂μ) / 2) := by
    intro x
    obtain ⟨hk, hu, he⟩ := hκ x
    refine ⟨hk, hu, ?_⟩
    intro F hF
    obtain ⟨hf, hp⟩ := hBoth x F hF
    refine ⟨(MemLp.ae_eq hf (Lp.memLp (raw x))).norm.integrable_sq,
      (MemLp.ae_eq hp (Lp.memLp (proj x))).norm.integrable_sq, ?_⟩
    rw [read_integral_sq (raw x) (read F) hf,
      read_integral_sq (proj x) (read (plus F)) hp]
    exact he
  refine ⟨κ, henergy, ?_⟩
  intro x x' F Z hF hZ hplusF hplusZ
  have h₁ := ((henergy x).2.2 F hF).2.2
  have h₂ := ((henergy x').2.2 Z hZ).2.2
  have heq : plus F = plus Z := hplusF.trans hplusZ.symm
  rw [heq] at h₁
  exact (div_left_inj' (by norm_num : (2 : ℝ) ≠ 0)).mp (h₁.trans h₂.symm)

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), 0 < ν → S.GeometryConditions →
    Measured S → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    ActualSourceFrameReads S →
    let W := S.completion
    let P := ASDGeometry.Complement W
    letI := W.ambientCharts
    letI := W.ambientManifold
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
    let Two := ASDClosedGraph.TwoForm E
    let read := readOriginalFullCurvature S
    let plus := ASDClosedGraph.selfDualPart E g
    let TanMap := Model 4 →L[ℝ] Model 4
    let fixedTan := fun a q : P =>
      ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q)
    (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) ∧
    (∀ j : ASDAdjoint.CovariantTensor E 0, (∀ q, ‖j q 0‖ = 1) →
      let Z₀ := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0
      let Read := fun q : P =>
        CFCMetricReadout.originalTensorReadout (p := 0) (V := ASDAdjoint.Fiber E)
          ad g q ASDDomains.coefficientBasis
      ∀ y : Lp Z₀ 2 μ, (∀ᵐ q ∂μ, y q = S.weight q • Read q (j q)) →
      Integrable (fun q => S.weight q ^ 2) μ) ∧
    ∃ κ : ℝ,
      (∀ x : S.Configuration, nativeKappa S x κ ∧
        (∀ v, nativeKappa S x v → v = κ) ∧
        ∀ F : Two, sameNativeWeakCurvature S x F →
          Integrable (fun q => ‖read F q‖ ^ 2) μ ∧
          Integrable (fun q => ‖read (plus F) q‖ ^ 2) μ ∧
          (∫ q, ‖read F q‖ ^ 2 ∂μ) / 2 =
            4 * Real.pi ^ 2 * κ + 2 * ((∫ q, ‖read (plus F) q‖ ^ 2 ∂μ) / 2)) ∧
      ∀ (x x' : S.Configuration) (F Z : Two),
        sameNativeWeakCurvature S x F → sameNativeWeakCurvature S x' Z →
        plus F = 0 → plus Z = 0 →
        (∫ q, ‖read F q‖ ^ 2 ∂μ) = (∫ q, ‖read Z q‖ ^ 2 ∂μ) := the_same_native_charge_and_the_unit_dual_supply_all_three_energy_inputs.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameNativeChargeAndTheUnitDualSupplyAllThreeEnergyInputs
