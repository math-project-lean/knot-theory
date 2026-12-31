import KnotHolonomy.ProofExecution20261113.OriginalCompactCartanCorrectionHasItsActualStokesIdentity
import KnotHolonomy.ProofExecution20261113.OriginalNativeRelativeCurvatureHasItsGlobalCompactTestStokes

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
open private pointwise_original_signed_split from KnotHolonomy.ProofExecution20261113.OriginalPerturbedBodyHasItsSignedFiniteEnergy
open private smooth_kappa_agrees from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCurvatureHasItsActualKappaAndEnergy
open KnotHolonomy.ProofExecution20261113.OriginalCompactCartanCorrectionHasItsActualStokesIdentity

namespace KnotHolonomy.ProofExecution20261113.OriginalTheOddPartOfTheCompactCartanChargeHasZeroIntegral

universe u

-- Polarize the two quadratic readings separately. The second has weight -2.
private theorem odd_norm_pair {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) :
    ‖x + y‖ ^ 2 - ‖x - y‖ ^ 2 = 4 * ⟪x, y⟫_ℝ := by
  rw [norm_add_sq_real, norm_sub_sq_real]
  ring

-- The base density cancels before any integration. Only the two relative
-- densities will be used in the integral on the noncompact complement.
private theorem odd_charge_scalar
    (p m pp pm x y k : ℝ)
    (h : p - m = 4 * x)
    (hp : pp - pm = 4 * y) :
    x - 2 * y =
      2 * Real.pi ^ 2 *
        (((p - 2 * pp) / (8 * Real.pi ^ 2) - k) -
         ((m - 2 * pm) / (8 * Real.pi ^ 2) - k)) := by
  have hn := Real.pi_pos.ne'
  field_simp
  linarith only [h, hp]

private theorem actual_pointwise_odd_charge :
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
    let E := S.bundle
    let g := S.metricData.metric
    let plus := ASDClosedGraph.selfDualPart E g
    let read := readOriginalFullCurvature S
    ∀ (U Ap Am : ASDConfiguration.SmoothSU2Connection E)
      (C₀ Cp Cm : ASDClosedGraph.TwoForm E),
      ASDClosedGraph.CurvatureRepresents E Ap.val.val Cp →
      ASDClosedGraph.CurvatureRepresents E Am.val.val Cm →
      let D := Cp - C₀
      Cm = C₀ - D →
      ∀ q, ⟪read C₀ q, read D q⟫_ℝ -
          2 * ⟪read (plus C₀) q, read (plus D) q⟫_ℝ =
        2 * Real.pi ^ 2 * (nativeSignedCurvatureDifference S Ap U q -
          nativeSignedCurvatureDifference S Am U q) := by
  intro K disk ν omega S hν hGeom G P E g plus read U Ap Am C₀ Cp Cm hCp hCm D hsym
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
  let _ := originalFiberSmooth E
  let J := S.adjoint
  let ad := ASDAdjoint.AdjointModel
  let V := ASDAdjoint.Fiber E
  let Two := ASDClosedGraph.TwoForm E
  let b := ASDDomains.coefficientBasis
  let R := fun q : P => CFCMetricReadout.originalTensorReadout (V := V) (p := 2) ad g q b
  have hread (F : Two) (q : P) :
      read F q = R q (F q).toContinuousMultilinearMap :=
    coefficient_readout E J g (fun p => (F p).toContinuousMultilinearMap) q
  have hadd (q : P) (A B : Two) : read (A+B) q = read A q + read B q := by
    rw [hread,hread,hread]
    exact map_add (R q) (A q).toContinuousMultilinearMap (B q).toContinuousMultilinearMap
  have hsub (q : P) (A B : Two) : read (A-B) q = read A q - read B q := by
    rw [hread,hread,hread]
    exact map_sub (R q) (A q).toContinuousMultilinearMap (B q).toContinuousMultilinearMap
  have hsd (A B : Two) : plus (A+B) = plus A + plus B := by
    funext q
    have hh : ASDGeometry.hodgeAt G g q (A q + B q) =
        ASDGeometry.hodgeAt G g q (A q) + ASDGeometry.hodgeAt G g q (B q) := by
      apply ContinuousAlternatingMap.ext
      intro w
      simp only [ASDGeometry.hodgeAt, ASDGeometry.raisedCoefficient, ContinuousAlternatingMap.sum_apply,
        ContinuousAlternatingMap.smulRight_apply, ContinuousAlternatingMap.add_apply, smul_add,
        Finset.sum_add_distrib]
    change (1/2 : ℝ) • ((A q + B q) + ASDGeometry.hodgeAt G g q (A q + B q)) = _
    rw [hh,add_add_add_comm,smul_add]
    rfl
  have hps : Cp = C₀ + D := by unfold D; abel
  have hsm : plus Cm = plus C₀ - plus D := by
    apply eq_sub_iff_add_eq.mpr
    rw [← hsd, hsym, sub_add_cancel]
  have hfull (q : P) :
      ‖read Cp q‖ ^ 2 - ‖read Cm q‖ ^ 2 =
        4 * ⟪read C₀ q, read D q⟫_ℝ := by
    rw [hps, hsym, hadd q C₀ D, hsub q C₀ D]
    exact odd_norm_pair _ _
  have hprojected (q : P) :
      ‖read (plus Cp) q‖ ^ 2 - ‖read (plus Cm) q‖ ^ 2 =
        4 * ⟪read (plus C₀) q, read (plus D) q⟫_ℝ := by
    rw [hsm, hps, hsd, hadd, hsub]
    exact odd_norm_pair _ _
  intro q
  have k (A : ASDConfiguration.SmoothSU2Connection E) (F : Two)
      (hF : ASDClosedGraph.CurvatureRepresents E A.val.val F) :
      ASDConfiguration.kappaDensity E g A q =
      (‖read F q‖ ^ 2 - 2 * ‖read (plus F) q‖ ^ 2) / (8 * Real.pi ^ 2) :=
    (smooth_kappa_agrees E g A F hF q).symm.trans (pointwise_original_signed_split S hν hGeom F q)
  unfold nativeSignedCurvatureDifference
  rw [k Ap Cp hCp, k Am Cm hCm]
  exact odd_charge_scalar _ _ _ _ _ _ _ (hfull q) (hprojected q)

private theorem integrate_relative_difference {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (p m b : X → ℝ)
    (hp : Integrable p μ) (hm : Integrable m μ)
    (hp0 : (∫ q, p q ∂μ) = 0)
    (hm0 : (∫ q, m q ∂μ) = 0)
    (hb : ∀ q, b q = 2 * Real.pi ^ 2 * (p q - m q)) :
    Integrable b μ ∧ (∫ q, b q ∂μ) = 0 := by
  have he : b = fun q => 2 * Real.pi ^ 2 * (p q - m q) := funext hb
  rw [he]
  refine ⟨(hp.sub hm).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub hp hm, hp0, hm0, sub_zero, mul_zero]

theorem the_odd_part_of_the_compact_cartan_charge_has_zero_integral :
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
    ∀ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ → HasCompactSupport χ →
    let Vχ : ASDAdjoint.CovariantTensor E 1 := fun q => χ q • v q
    let plus := ASDClosedGraph.selfDualPart E g
    let read := readOriginalFullCurvature S
    ∃ (Ap Am : ASDConfiguration.SmoothSU2Connection E) (C₀ Cp Cm : ASDClosedGraph.TwoForm E),
      Ap.val.val = ASDAdjoint.addToConnection E U.val.val Vχ ∧
      Am.val.val = ASDAdjoint.addToConnection E U.val.val (-Vχ) ∧
      ASDClosedGraph.CurvatureRepresents E U.val.val C₀ ∧
      ASDClosedGraph.CurvatureRepresents E Ap.val.val Cp ∧
      ASDClosedGraph.CurvatureRepresents E Am.val.val Cm ∧
      let D := Cp - C₀
      Cm = C₀ - D ∧
      nativeConnectionsAgreeOutside S Ap U (tsupport χ) ∧
      nativeConnectionsAgreeOutside S Am U (tsupport χ) ∧
      let b := fun q => ⟪read C₀ q, read D q⟫_ℝ -
        2 * ⟪read (plus C₀) q, read (plus D) q⟫_ℝ
      (∀ q, b q = 2 * Real.pi ^ 2 * (nativeSignedCurvatureDifference S Ap U q -
        nativeSignedCurvatureDifference S Am U q)) ∧
      Integrable b μ ∧ (∫ q, b q ∂μ) = 0 := by
  intro K disk ν omega S hν hGeom G P μ E g ad Tan U jAxis hJ Comm v hv hc χ hχ hK Vχ plus read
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
  obtain ⟨Ap, Am, C₀, Cp, Cm, hAp, hAm, hC₀, hCp, hCm, hsym, hap, ham, _⟩ :=
    @the_actual_compact_cartan_correction_has_its_exact_symmetric_stokes_identity
      K disk ν omega S hν hGeom U jAxis hJ v hv hc χ hχ hK
  refine ⟨Ap, Am, C₀, Cp, Cm, hAp, hAm, hC₀, hCp, hCm, ?_⟩
  intro D
  refine ⟨hsym, hap, ham, ?_⟩
  intro b
  have hb : ∀ q, b q = 2 * Real.pi ^ 2 *
      (nativeSignedCurvatureDifference S Ap U q -
       nativeSignedCurvatureDifference S Am U q) :=
    actual_pointwise_odd_charge S hν hGeom U Ap Am C₀ Cp Cm hCp hCm hsym
  have hplus := (the_same_original_native_curvature_pair_has_its_global_compact_test_stokes
    S hGeom Ap U Cp C₀ hCp hC₀).2 (tsupport χ) hK hap
  have hminus := (the_same_original_native_curvature_pair_has_its_global_compact_test_stokes
    S hGeom Am U Cm C₀ hCm hC₀).2 (tsupport χ) hK ham
  exact ⟨hb, integrate_relative_difference μ
    (nativeSignedCurvatureDifference S Ap U)
    (nativeSignedCurvatureDifference S Am U) b
    hplus.2.1 hminus.2.1 hplus.2.2 hminus.2.2 hb⟩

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
    ∀ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ → HasCompactSupport χ →
    let Vχ : ASDAdjoint.CovariantTensor E 1 := fun q => χ q • v q
    let plus := ASDClosedGraph.selfDualPart E g
    let read := readOriginalFullCurvature S
    ∃ (Ap Am : ASDConfiguration.SmoothSU2Connection E) (C₀ Cp Cm : ASDClosedGraph.TwoForm E),
      Ap.val.val = ASDAdjoint.addToConnection E U.val.val Vχ ∧
      Am.val.val = ASDAdjoint.addToConnection E U.val.val (-Vχ) ∧
      ASDClosedGraph.CurvatureRepresents E U.val.val C₀ ∧
      ASDClosedGraph.CurvatureRepresents E Ap.val.val Cp ∧
      ASDClosedGraph.CurvatureRepresents E Am.val.val Cm ∧
      let D := Cp - C₀
      Cm = C₀ - D ∧
      nativeConnectionsAgreeOutside S Ap U (tsupport χ) ∧
      nativeConnectionsAgreeOutside S Am U (tsupport χ) ∧
      let b := fun q => ⟪read C₀ q, read D q⟫_ℝ -
        2 * ⟪read (plus C₀) q, read (plus D) q⟫_ℝ
      (∀ q, b q = 2 * Real.pi ^ 2 * (nativeSignedCurvatureDifference S Ap U q -
        nativeSignedCurvatureDifference S Am U q)) ∧
      Integrable b μ ∧ (∫ q, b q ∂μ) = 0 := the_odd_part_of_the_compact_cartan_charge_has_zero_integral.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheOddPartOfTheCompactCartanChargeHasZeroIntegral
