import KnotHolonomy.ProofExecution20261113.OriginalTwoSignedChargesOnDifferentAxesCancelInTheSameCompactTest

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
open private originalFiberSmooth from KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open private coefficient_readout from KnotHolonomy.ProofExecution20261113.OriginalASDCoulombCodifferentialPreservedByTheActualStabilizer
open KnotHolonomy.ProofExecution20261113.OriginalTwoSignedChargesOnDifferentAxesCancelInTheSameCompactTest
open private originalTensorReadout_bijective from KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration

namespace KnotHolonomy.ProofExecution20261113.OriginalTheThirdTestAndEqualChargeForceEqualityOnOneActualAxis

universe u

-- Integrate only the two square norms and the two given pairings.
-- This argument needs no independent measurability of the moving axes.
private theorem equal_energy_after_two_tests {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ : Measure X) (f g z r u : X → H)
    (hn : ∀ q, ‖f q‖ = ‖g q‖)
    (hr : ∀ q, r q = g q - (z q + u q))
    (hi : Integrable (fun q => ⟪r q,z q⟫_ℝ) μ)
    (h0 : (∫ q, ⟪r q,z q⟫_ℝ ∂μ) = 0)
    (hu : Integrable (fun q => ⟪u q,z q⟫_ℝ) μ)
    (hu0 : (∫ q, ⟪u q,z q⟫_ℝ ∂μ) = 0)
    (hf : Integrable (fun q => ‖f q‖ ^ 2) μ)
    (hz : Integrable (fun q => ‖z q‖ ^ 2) μ)
    (he : (∫ q, ‖f q‖ ^ 2 ∂μ) = (∫ q, ‖z q‖ ^ 2 ∂μ)) :
    (∫ q, ‖g q - z q‖ ^ 2 ∂μ) = 0 ∧ g =ᵐ[μ] z := by
  have hid : (fun q => ‖g q - z q‖ ^ 2) = fun q =>
      (‖f q‖ ^ 2 - ‖z q‖ ^ 2) - 2 * (⟪r q,z q⟫_ℝ + ⟪u q,z q⟫_ℝ) := by
    funext q
    rw [hr,hn,inner_sub_left,inner_add_left,real_inner_self_eq_norm_sq,norm_sub_sq_real]
    ring
  have hd : Integrable (fun q => ‖g q - z q‖ ^ 2) μ := by
    rw [hid]
    exact (hf.sub hz).sub ((hi.add hu).const_mul 2)
  have hd0 : (∫ q, ‖g q - z q‖ ^ 2 ∂μ) = 0 := by
    have hdiff : Integrable (fun q => ‖f q‖ ^ 2 - ‖z q‖ ^ 2) μ := hf.sub hz
    have hsum : Integrable (fun q => ⟪r q,z q⟫_ℝ + ⟪u q,z q⟫_ℝ) μ := hi.add hu
    have htwice : Integrable (fun q => 2 * (⟪r q,z q⟫_ℝ + ⟪u q,z q⟫_ℝ)) μ :=
      hsum.const_mul 2
    rw [hid, integral_sub hdiff htwice]
    rw [integral_sub hf hz, integral_const_mul, integral_add hi hu, he, h0, hu0]
    ring
  refine ⟨hd0, ?_⟩
  have ha := (integral_eq_zero_iff_of_nonneg (fun q => sq_nonneg ‖g q - z q‖) hd).mp hd0
  filter_upwards [ha] with q hq
  change ‖g q - z q‖ ^ 2 = 0 at hq
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hq))

theorem the_third_test_and_equal_charge_force_equality_on_one_actual_axis :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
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
    let Tan := TangentSpace (𝓡 4) (M := P)
    let Two := ASDClosedGraph.TwoForm E
    let read := readOriginalFullCurvature S
    let plus := ASDClosedGraph.selfDualPart E g
    ∀ (F G C Z D T : Two) (n j : ASDAdjoint.CovariantTensor E 0),
    (∀ q, ‖n q 0‖ = 1 ∧ ‖j q 0‖ = 1) →
    plus F = 0 → plus Z = 0 →
    (∀ q (v : Fin 2 → Tan q), ∃ a b : ℝ,
      F q v = a • n q 0 ∧ G q v = a • j q 0 ∧
      D q v = b • n q 0 ∧ T q v = b • j q 0) →
    (∀ q, C q = G q ∨ T q = Z q) →
    let b := fun (A B : Two) (q : P) =>
      ⟪read A q, read B q⟫_ℝ - 2 * ⟪read (plus A) q, read (plus B) q⟫_ℝ
    Integrable (b F D) μ → (∫ q, b F D q ∂μ) = 0 →
    Integrable (b C T) μ → (∫ q, b C T q ∂μ) = 0 →
    ∀ U : Two, C = Z + U →
    Integrable (fun q => ⟪read U q, read Z q⟫_ℝ) μ →
    (∫ q, ⟪read U q, read Z q⟫_ℝ ∂μ) = 0 →
    Integrable (fun q => ‖read F q‖ ^ 2) μ →
    Integrable (fun q => ‖read Z q‖ ^ 2) μ →
    (∫ q, ‖read F q‖ ^ 2 ∂μ) = (∫ q, ‖read Z q‖ ^ 2 ∂μ) →
    plus G = 0 ∧ (∫ q, ‖read G q - read Z q‖ ^ 2 ∂μ) = 0 ∧
    read G =ᵐ[μ] read Z ∧ ∀ᵐ q ∂μ, G q = Z q ∧ ‖read F q‖ = ‖read Z q‖ := by
  intro K disk ν omega S W P μ E g Tan Two read plus F G C Z D T n j hunit hF hZ hslots hcover b
    hi h0 hc hc0 U hC hu hu0 hf hz he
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
  let _ := originalFiberSmooth E
  let _ : MeasurableSpace P := borel P
  let J := S.adjoint
  let ad := ASDAdjoint.AdjointModel
  let V := ASDAdjoint.Fiber E
  let basis := ASDDomains.coefficientBasis
  let R := fun q : P => CFCMetricReadout.originalTensorReadout (V := V) (p := 2) ad g q basis
  have hread (F : Two) (q : P) :
      read F q = R q (F q).toContinuousMultilinearMap :=
    coefficient_readout E J g (fun p => (F p).toContinuousMultilinearMap) q
  have hadd (q : P) (A B : Two) : read (A+B) q = read A q + read B q := by
    rw [hread,hread,hread]
    exact map_add (R q) (A q).toContinuousMultilinearMap (B q).toContinuousMultilinearMap
  have hsub (q : P) (A B : Two) : read (A-B) q = read A q - read B q := by
    rw [hread,hread,hread]
    exact map_sub (R q) (A q).toContinuousMultilinearMap (B q).toContinuousMultilinearMap
  obtain ⟨hG,hpoint,htest⟩ :=
    two_signed_charges_on_different_axes_cancel_in_the_same_compact_test
      S F G C Z D T n j hunit hF hZ hslots hcover
  obtain ⟨hr,hr0⟩ := htest hi h0 hc hc0
  have hrem (q : P) : read (G-C) q = read G q - (read Z q + read U q) := by
    rw [hsub,hC,hadd]
  obtain ⟨hd0,ha⟩ :=
    equal_energy_after_two_tests μ (read F) (read G) (read Z) (read (G-C)) (read U)
      (fun q => (hpoint q).1) hrem hr hr0 hu hu0 hf hz he
  refine ⟨hG,hd0,ha,?_⟩
  filter_upwards [ha] with q hq
  refine ⟨?_, (hpoint q).1.trans (congrArg norm hq)⟩
  change read G q = read Z q at hq
  rw [hread,hread] at hq
  have ht : (G q).toContinuousMultilinearMap = (Z q).toContinuousMultilinearMap :=
    (originalTensorReadout_bijective E J g q 2).1 hq
  apply ContinuousAlternatingMap.ext
  intro v
  change (G q).toContinuousMultilinearMap v = (Z q).toContinuousMultilinearMap v
  rw [ht]

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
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
    let Tan := TangentSpace (𝓡 4) (M := P)
    let Two := ASDClosedGraph.TwoForm E
    let read := readOriginalFullCurvature S
    let plus := ASDClosedGraph.selfDualPart E g
    ∀ (F G C Z D T : Two) (n j : ASDAdjoint.CovariantTensor E 0),
    (∀ q, ‖n q 0‖ = 1 ∧ ‖j q 0‖ = 1) →
    plus F = 0 → plus Z = 0 →
    (∀ q (v : Fin 2 → Tan q), ∃ a b : ℝ,
      F q v = a • n q 0 ∧ G q v = a • j q 0 ∧
      D q v = b • n q 0 ∧ T q v = b • j q 0) →
    (∀ q, C q = G q ∨ T q = Z q) →
    let b := fun (A B : Two) (q : P) =>
      ⟪read A q, read B q⟫_ℝ - 2 * ⟪read (plus A) q, read (plus B) q⟫_ℝ
    Integrable (b F D) μ → (∫ q, b F D q ∂μ) = 0 →
    Integrable (b C T) μ → (∫ q, b C T q ∂μ) = 0 →
    ∀ U : Two, C = Z + U →
    Integrable (fun q => ⟪read U q, read Z q⟫_ℝ) μ →
    (∫ q, ⟪read U q, read Z q⟫_ℝ ∂μ) = 0 →
    Integrable (fun q => ‖read F q‖ ^ 2) μ →
    Integrable (fun q => ‖read Z q‖ ^ 2) μ →
    (∫ q, ‖read F q‖ ^ 2 ∂μ) = (∫ q, ‖read Z q‖ ^ 2 ∂μ) →
    plus G = 0 ∧ (∫ q, ‖read G q - read Z q‖ ^ 2 ∂μ) = 0 ∧
    read G =ᵐ[μ] read Z ∧ ∀ᵐ q ∂μ, G q = Z q ∧ ‖read F q‖ = ‖read Z q‖ := the_third_test_and_equal_charge_force_equality_on_one_actual_axis.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheThirdTestAndEqualChargeForceEqualityOnOneActualAxis
