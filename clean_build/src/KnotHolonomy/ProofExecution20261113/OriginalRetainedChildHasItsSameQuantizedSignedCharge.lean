import KnotHolonomy.ProofExecution20261113.OriginalInvertedBubbleHasItsActualQuantizedSignedCharge
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalSpherePullbackHasItsActualNonabelianCurvature
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalLogNeckHasItsActualGoodSpherePeriodsAndCaps
import KnotHolonomy.ProofExecution20261113.OriginalThresholdChildHasItsSameInvertedPhysicalExterior
import KnotHolonomy.ProofExecution20261113.OriginalInvertedBubbleHasItsActualVanishingOuterChernPeriod
import KnotHolonomy.ProofExecution20261113.OriginalGoodNativeSpheresSupplyTheirActualThreeDimensionalCurvature

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal NNReal ContDiff BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 700000

namespace KnotHolonomy.ProofExecution20261113.OriginalRetainedChildHasItsSameQuantizedSignedCharge

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField)
open OriginalCountableThresholdChildHasItsActualPositiveNativeChart (B2904Index B2904K)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit (NativeCoulombLimit)
open OriginalThresholdChildHasItsSameInvertedPhysicalExterior
open OriginalThresholdChildHasItsActualGlobalPhysicalFrame (B2924SameGlobalClassicalFrame)
open OriginalInvertedBubbleHasItsActualVanishingOuterChernPeriod
  (OriginalGlobalRows actualInvertedPotential actualInvertedCurvature actualInvertedMatrix actualInvertedEnergy)
open OriginalGoodNativeSpheresSupplyTheirActualThreeDimensionalCurvature (originalF trace3)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau (nativeObservedEnergyDensity)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (metricTwoSquare coordinateTwoSquare)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (derivativeRow)
open OriginalWeakPolarFramesCarryTheirActualNativeCurvature (nativeMatrixCurvature)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (curvatureRow matrixRead the_original_adjoint_rows_read_the_same_unitary_matrix)
open OriginalNativeMatrixConnectionsReadTheirActualAdjointRows
  (the_actual_native_adjoint_matrix_read_has_its_same_linear_lift)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond complementaryPair)
open S4StereographicTransitionPositive (transition jacobian)
open private colorRead from
  KnotHolonomy.ProofExecution20261113.OriginalCountableAffineCoulombAtlasBuildsItsActualNativeConnection
open private nativeDerivativeRow smoothToOperator operatorOfEntries entriesOfElementwise
  elementwise_derivative_eq_native from
  KnotHolonomy.ProofExecution20261113.OriginalInfinityPullbackKeepsItsActualClassicalCurvature
open private read_inverted_potential from
  KnotHolonomy.ProofExecution20261113.OriginalInvertedBubbleHasItsActualVanishingOuterChernPeriod
open private identity_pair_inner_sum from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms

def B2932InvertedNativeJet (Av : Fin 4 → E4 → V) (i j : Fin 4) (x : E4) : V :=
  fderiv ℝ (actualInvertedPotential Av j) x (S4StereographicMetric.basis i)

def B2932FlatObservedDensity (Av : Fin 4 → E4 → V) (x : E4) : ℝ :=
  nativeObservedEnergyDensity (fun _ => 1) (actualInvertedPotential Av) (B2932InvertedNativeJet Av) x


theorem the_same_global_elementwise_rows_supply_their_actual_operator_normalization :
∀ (Av : Fin 4 → E4 → V) (Fglobal : E4 → Fin 4 → Fin 4 → V),
  let Am := fun k x => matrixRead (Av k x)
  let Fm := nativeMatrixCurvature Am (fun j k => derivativeRow (Am k) j)
  (∀ k, ContDiff ℝ ∞ (Av k)) →
  (∀ y, (∀ k l, matrixRead (Fglobal y k l) = Fm k l y ∧ Fglobal y k l = -Fglobal y l k) ∧
    ∀ q : Fin 6, Fglobal y (pairFirst q) (pairSecond q) +
      Fglobal y (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) →
  OriginalGlobalRows Av Fglobal := by
  intro Av Fglobal Am Fm hA hF
  refine ⟨hA,?_⟩
  intro y
  have hD (j k : Fin 4) : nativeDerivativeRow (Am k) j y = derivativeRow (Am k) j y := by
    have hM : ContDiffOn ℝ ∞ (Am k) (univ : Set E4) :=
      (colorRead.contDiff.comp (hA k)).contDiffOn
    exact (elementwise_derivative_eq_native isOpen_univ (smoothToOperator hM) (mem_univ y) j).symm
  change (∀ k l, matrixRead (Fglobal y k l) =
      nativeMatrixCurvature Am (fun j k => nativeDerivativeRow (Am k) j) k l y ∧
      Fglobal y k l = -Fglobal y l k) ∧ _
  simpa only [Fm, nativeMatrixCurvature, hD] using hF y


private theorem same_flat_native_energy_is_its_coordinate_square
    (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V) (x : E4) :
    nativeObservedEnergyDensity (fun _ => 1) A J x = coordinateTwoSquare (originalF A J x) := by
  let F := originalF A J x
  have hId : metricTwoSquare 1 F = coordinateTwoSquare F := by
    unfold metricTwoSquare coordinateTwoSquare
    simp_rw [identity_pair_inner_sum]
  have hF : 0 ≤ coordinateTwoSquare F := by
    unfold coordinateTwoSquare
    positivity
  change Real.sqrt ((1 : Matrix (Fin 4) (Fin 4) ℝ).det) *
    Real.sqrt (metricTwoSquare ((1 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹) F) ^ 2 = _
  rw [Matrix.det_one, Real.sqrt_one, one_mul,
    show ((1 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹) = 1 by simp, hId, Real.sq_sqrt hF]

private theorem actual_inverted_adjoint_derivative_matrix_read
    (Av : Fin 4 → E4 → V)
    (hA : ∀ j, ContDiffOn ℝ ∞ (actualInvertedPotential Av j) B2929Pstar)
    (x : E4) (hx : x ≠ 0) (i j : Fin 4) :
    derivativeRow (actualInvertedMatrix Av j) i x = matrixRead (B2932InvertedNativeJet Av i j x) := by
  have h : DifferentiableAt ℝ (actualInvertedPotential Av j) x :=
    ((hA j).differentiableOn (by simp) x hx).differentiableAt (isOpen_ne.mem_nhds hx)
  have hd := colorRead.hasFDerivAt.comp x h.hasFDerivAt
  exact congrArg (fun D : E4 →L[ℝ] Matrix2 => D (S4StereographicMetric.basis i)) hd.fderiv

private theorem same_inverted_native_curvature_read (Av : Fin 4 → E4 → V)
    (hA : ∀ j, ContDiffOn ℝ ∞ (actualInvertedPotential Av j) B2929Pstar)
    (x : E4) (hx : x ≠ 0) (i j : Fin 4) :
    matrixRead (originalF (actualInvertedPotential Av) (B2932InvertedNativeJet Av) x i j) =
    nativeMatrixCurvature (actualInvertedMatrix Av)
      (fun k l => derivativeRow (actualInvertedMatrix Av l) k) i j x := by
  have hR := the_original_adjoint_rows_read_the_same_unitary_matrix
  unfold originalF curvatureRow nativeMatrixCurvature
  rw [hR.2.2.1, hR.2.1, hR.2.2.2.1,
    ← actual_inverted_adjoint_derivative_matrix_read Av hA x hx i j,
    ← actual_inverted_adjoint_derivative_matrix_read Av hA x hx j i] <;> rfl


theorem the_fixed_inverted_child_has_its_actual_native_jet_and_flat_density :
∀ {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
  (z : B2904Index → E4) (L : B2904Index → NativeCoulombLimit B2904K m)
  (H : B2904Index × B2904Index → E4 → Matrix2)
  (Gu : B2904Index → E4 → SU2) (Av : Fin 4 → E4 → V)
  (Fglobal : E4 → Fin 4 → Fin 4 → V) (indexAt : E4 → B2904Index)
  (μ : Measure E4) (cap : ℝ),
  B2929ActualFixedInvertedFrame b z L H Gu Av Fglobal indexAt μ cap →
  (∀ j, ContDiffOn ℝ ∞ (actualInvertedPotential Av j) B2929Pstar) ∧
  (∀ x : E4, x ≠ 0 → ∀ i j, originalF (actualInvertedPotential Av) (B2932InvertedNativeJet Av) x i j =
    actualInvertedCurvature Fglobal i j x) ∧
  (∀ x : E4, x ≠ 0 → B2932FlatObservedDensity Av x =
    B2929InverseEnergy (fun y => coordinateTwoSquare (Fglobal y)) x) := by
  intro m b z L H Gu Av Fglobal indexAt μ cap h
  rcases h with ⟨_,hDomain,_,_,hB,hF,_,_,_⟩
  let AI := B2929InversePotential (B2929AtlasPotential b z L Av) none
  have hEqual : actualInvertedMatrix Av = AI :=
    funext fun k => funext fun x => read_inverted_potential Av k x
  have hSmooth (k : Fin 4) : ContDiffOn ℝ ∞ (actualInvertedMatrix Av k) B2929Pstar := by
    rw [hEqual, ← hDomain]
    exact hB none k
  obtain ⟨Lift⟩ := the_actual_native_adjoint_matrix_read_has_its_same_linear_lift
  have hV (k : Fin 4) : ContDiffOn ℝ ∞ (actualInvertedPotential Av k) B2929Pstar := by
    have hS := (((Lift.lift.comp operatorOfEntries).comp entriesOfElementwise).contDiff).comp_contDiffOn
      (hSmooth k)
    refine hS.congr (fun x _ => ?_)
    change actualInvertedPotential Av k x = Lift.lift (actualInvertedMatrix Av k x)
    rw [actualInvertedMatrix, ← Lift.read_exact, Lift.lift_read]
  have hRead (x : E4) (hx : x ≠ 0) (i j : Fin 4) :
      originalF (actualInvertedPotential Av) (B2932InvertedNativeJet Av) x i j =
      actualInvertedCurvature Fglobal i j x := by
    have hMem : x ∈ B2929InverseDomain z none := by
      rw [hDomain]
      exact hx
    have hw := ((hF none x hMem).1 i j).1
    change matrixRead (actualInvertedCurvature Fglobal i j x) =
      nativeMatrixCurvature AI (fun k l => derivativeRow (AI l) k) i j x at hw
    apply the_original_adjoint_rows_read_the_same_unitary_matrix.1
    exact (same_inverted_native_curvature_read Av hV x hx i j).trans (by
      rw [hEqual]
      exact hw.symm)
  refine ⟨hV,hRead,?_⟩
  intro x hx
  have hMem : x ∈ B2929InverseDomain z none := by
    rw [hDomain]
    exact hx
  have E := (hF none x hMem).2.2
  have hFx : originalF (actualInvertedPotential Av) (B2932InvertedNativeJet Av) x =
      fun i j => actualInvertedCurvature Fglobal i j x :=
    funext fun i => funext fun j => hRead x hx i j
  unfold B2932FlatObservedDensity
  rw [same_flat_native_energy_is_its_coordinate_square, hFx]
  exact E


open KnotHolonomy.Unknotting.KnotType (S3)
open KnotHolonomy.Dots.Development.SphereIntegration (sphereSurfaceMeasure)
open OriginalGoodNativeSpheresSupplyTheirActualThreeDimensionalCurvature
  (the_same_good_native_spheres_supply_their_actual_three_dimensional_curvature)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)

/-- Exactly the original local B2740/B2842 Borel dictionary on the native adjoint
fiber. It is scoped to this module and is not a new topology or an input premise. -/
scoped instance nativeAdjointMeasuredBorel : MeasurableSpace V := borel V
scoped instance nativeAdjointBorelExact : BorelSpace V := ⟨rfl⟩
open scoped KnotHolonomy.ProofExecution20261113.OriginalRetainedChildHasItsSameQuantizedSignedCharge

def B2932NativeLogBand (a : ℝ) : Set E4 :=
  {x | ‖x‖ ∈ Ioo (Real.exp a) (Real.exp (a + 1))}

open private original_curvature_rows_and_raw_density_are_continuous_on_same_smooth_collar from
  KnotHolonomy.ProofExecution20261113.OriginalPhysicalLogNeckHasItsActualGoodSpherePeriodsAndCaps

set_option maxHeartbeats 100000 in
private theorem actual_borel_at_the_only_missing_point {T : Type*} [TopologicalSpace T]
    [MeasurableSpace T] [BorelSpace T] {f : E4 → T}
    (hf : ContinuousOn f B2929Pstar) : Measurable f := by
  classical
  have hO : IsOpen B2929Pstar := isOpen_ne
  have hP := hf.measurable_piecewise
    (continuousOn_const : ContinuousOn (fun _ : E4 => f 0) (B2929Pstarᶜ)) hO.measurableSet
  have hEq : B2929Pstar.piecewise f (fun _ => f 0) = f := by
    funext x
    by_cases hx : x = 0 <;> simp [Set.piecewise,B2929Pstar,hx]
  exact hEq ▸ hP

set_option maxHeartbeats 120000 in
theorem the_actual_inverted_native_rows_make_the_same_flat_density_Borel :
∀ (Av : Fin 4 → E4 → V),
    (∀ j, ContDiffOn ℝ ∞ (actualInvertedPotential Av j) B2929Pstar) →
    (∀ i j, Measurable (fun x => originalF (actualInvertedPotential Av) (B2932InvertedNativeJet Av) x i j)) ∧
    Measurable (fun x => ENNReal.ofReal (B2932FlatObservedDensity Av x)) := by
  intro Av hA
  let g : MetricField := fun _ => 1
  have hO : IsOpen B2929Pstar := isOpen_ne
  have hg (i j : Fin 4) : ContinuousOn (fun x : E4 => g x i j) (univ : Set E4) := continuousOn_const
  have hp (x : E4) (_ : x ∈ (univ : Set E4)) : (g x).PosDef := Matrix.PosDef.one
  have hBoth := original_curvature_rows_and_raw_density_are_continuous_on_same_smooth_collar
    univ g B2929Pstar (actualInvertedPotential Av) hg hp hO hA
  have hSub : B2929Pstar ⊆ (univ : Set E4) ∩ B2929Pstar := fun x hx => ⟨mem_univ x,hx⟩
  refine ⟨fun i j => actual_borel_at_the_only_missing_point ((hBoth.1 i j).mono hSub),?_⟩
  have hm : Measurable (B2932FlatObservedDensity Av) :=
    actual_borel_at_the_only_missing_point (hBoth.2.mono hSub)
  exact ENNReal.measurable_ofReal.comp hm


set_option maxHeartbeats 180000 in
theorem the_actual_fixed_inverted_rows_have_one_native_good_band_selector :
∀ (Av : Fin 4 → E4 → V),
    (∀ j, ContDiffOn ℝ ∞ (actualInvertedPotential Av j) B2929Pstar) →
    ∃ r0 : ℝ, 0 < r0 ∧
      ∀ (a : ℝ) (d : ℝ≥0), Real.exp (a + 1) ≤ r0 →
        (∫⁻ x in B2932NativeLogBand a, ENNReal.ofReal (B2932FlatObservedDensity Av x)) ≤ (d : ℝ≥0∞) →
        ∃ t : ℝ, a < t ∧ t < a + 1 ∧
          (∫⁻ p : S3, ENNReal.ofReal
            (trace3 0 (actualInvertedPotential Av) (B2932InvertedNativeJet Av) (Real.exp t) p)
              ∂sphereSurfaceMeasure) ≤ (576 : ℝ≥0∞) * (d : ℝ≥0∞) := by
  intro Av hA
  let A := actualInvertedPotential Av
  let J := B2932InvertedNativeJet Av
  let g : MetricField := fun _ => 1
  obtain ⟨hF,hm⟩ := the_actual_inverted_native_rows_make_the_same_flat_density_Borel Av hA
  have hg (i j : Fin 4) : ContDiff ℝ ∞ (fun x : E4 => g x i j) := contDiff_const
  have hp (x : E4) (_ : x ∈ Metric.closedBall (0 : E4) 1) : (g x).PosDef := Matrix.PosDef.one
  obtain ⟨_,_,_,_,r0,hr0,_,hGood⟩ :=
    the_same_good_native_spheres_supply_their_actual_three_dimensional_curvature 0 g A J hg hp rfl hF hm
  refine ⟨r0,hr0,?_⟩
  intro a d hR hMass
  have hR' : Real.exp (a + ((1 : ℕ) : ℝ)) ≤ r0 := by simpa only [Nat.cast_one] using hR
  have hBand : ∀ j : Fin 1,
      (∫⁻ x in {x : E4 | ‖x - 0‖ ∈ Ioo (Real.exp (a + (j.val : ℝ)))
          (Real.exp (a + (j.val : ℝ) + 1))}, ENNReal.ofReal (B2932FlatObservedDensity Av x)) ≤
        (d : ℝ≥0∞) := by
    intro j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    simpa only [Fin.val_zero,Nat.cast_zero,add_zero,sub_zero,B2932NativeLogBand] using hMass
  obtain ⟨t,ht,_,hSelected,_⟩ := hGood a 1 d hR' hBand
  have ht0 : t 0 ∈ Ioo a (a + 1) := by simpa only [Fin.val_zero,Nat.cast_zero,add_zero] using ht 0
  exact ⟨t 0,ht0.1,ht0.2,(hSelected 0).2.2.2⟩



open OriginalPhysicalSpherePullbackHasItsActualNonabelianCurvature
  (actualNativePulledOneForm the_same_physical_sphere_pullback_has_its_actual_nonabelian_curvature_and_energy_rhs)
open OriginalSmallCurvatureOnTheFixedNativeRoundSphereHasItsTwoLocalGauges (actualRoundCurvatureMass)
open OriginalPhysicalLogNeckHasItsActualGoodSpherePeriodsAndCaps (SameGoodSphereHasItsWeakActualPeriod)
open OriginalSameSmoothNativeSphereCarriesItsActualDegreePeriod (ambientConnNativeRead)
open private actual_B2827_has_the_same_weak_gauge_on_each_chosen_physical_sphere from
  KnotHolonomy.ProofExecution20261113.OriginalPhysicalLogNeckHasItsActualGoodSpherePeriodsAndCaps

private theorem positive_native_radius_sphere_stays_off_the_fixed_inversion_center
    (r : ℝ) (hr : 0 < r) (p : S3) :
    (0 : E4) + r • (p : E4) ∈ B2929Pstar := by
  change (0 : E4) + r • (p : E4) ≠ 0
  have hNorm : ‖(p : E4)‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using p.property
  have hz : (p : E4) ≠ 0 := by intro e; rw [e,norm_zero] at hNorm; norm_num at hNorm
  simpa only [zero_add] using smul_ne_zero hr.ne' hz

set_option maxHeartbeats 150000 in
private theorem exact_native_inverted_round_mass_reads_chosen_trace
    (Av : Fin 4 → E4 → V)
    (hA : ∀ j, ContDiffOn ℝ ∞ (actualInvertedPotential Av j) B2929Pstar)
    (r : ℝ) (hr : 0 < r) :
    actualRoundCurvatureMass (actualNativePulledOneForm 0 r (actualInvertedPotential Av)) =
      ∫⁻ p : S3, ENNReal.ofReal (trace3 0 (actualInvertedPotential Av) (B2932InvertedNativeJet Av) r p)
        ∂sphereSurfaceMeasure := by
  obtain ⟨_,_,_,_,hPull⟩ :=
    the_same_physical_sphere_pullback_has_its_actual_nonabelian_curvature_and_energy_rhs
  have hO : IsOpen B2929Pstar := isOpen_ne
  have hSphere := positive_native_radius_sphere_stays_off_the_fixed_inversion_center r hr
  have hpull := hPull 0 r B2929Pstar (actualInvertedPotential Av) (B2932InvertedNativeJet Av)
    hr hO hSphere hA (fun _ _ _ => rfl)
  simp only [actualRoundCurvatureMass,hpull.2.2.1]

set_option maxHeartbeats 200000 in
theorem the_fixed_inverted_child_has_its_actual_small_log_spheres_and_signed_weak_periods :
∀ {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
  (z : B2904Index → E4) (L : B2904Index → NativeCoulombLimit B2904K m)
  (H : B2904Index × B2904Index → E4 → Matrix2)
  (Gu : B2904Index → E4 → SU2) (Av : Fin 4 → E4 → V)
  (Fglobal : E4 → Fin 4 → Fin 4 → V) (indexAt : E4 → B2904Index)
  (μ : Measure E4) (cap : ℝ),
  B2929ActualFixedInvertedFrame b z L H Gu Av Fglobal indexAt μ cap →
  ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ (upper : ℝ) (d : ℝ≥0), 0 < upper → 0 < d → 576 * (d : ℝ) ≤ ε ^ 2 →
      ∃ a t : ℝ, ∃ k : ℤ,
        a < t ∧ t < a + 1 ∧ Real.exp (a + 1) < upper ∧
        (∫⁻ x in B2932NativeLogBand a, ENNReal.ofReal (B2932FlatObservedDensity Av x)) ≤ (d : ℝ≥0∞) ∧
        actualRoundCurvatureMass (actualNativePulledOneForm (0 : E4) (Real.exp t) (actualInvertedPotential Av)) ≤
          ENNReal.ofReal (576 * (d : ℝ)) ∧
        SameGoodSphereHasItsWeakActualPeriod 0 (Real.exp t) (actualInvertedPotential Av) k (d : ℝ) C ∧
        |ambientConnNativeRead 0 (Real.exp t) (actualInvertedMatrix Av) - (k : ℝ)| ≤ C * (576 * (d : ℝ)) := by
  intro m b z L H Gu Av Fglobal indexAt μ cap h
  let A := actualInvertedPotential Av
  let J := B2932InvertedNativeJet Av
  let E := B2929InverseEnergy (fun y => coordinateTwoSquare (Fglobal y))
  obtain ⟨hA,_,hDensity⟩ :=
    the_fixed_inverted_child_has_its_actual_native_jet_and_flat_density b z L H Gu Av Fglobal indexAt μ cap h
  have hO : IsOpen B2929Pstar := isOpen_ne
  rcases h with ⟨_,_,_,_,_,_,_,_,hAction,_,hTiny,_⟩
  obtain ⟨r0,hr0,hGood⟩ := the_actual_fixed_inverted_rows_have_one_native_good_band_selector Av hA
  obtain ⟨ε,C,hε,hC,hGauge⟩ := actual_B2827_has_the_same_weak_gauge_on_each_chosen_physical_sphere
  refine ⟨ε,C,hε,hC,?_⟩
  intro upper d hu hd hde
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  obtain ⟨σ,hσ,hSmall⟩ := hTiny (d : ℝ) hd'
  let outerRadius := min (σ / 2) (min (r0 / 2) (upper / 2))
  have hω : 0 < outerRadius := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hωσ : outerRadius < σ := (min_le_left _ _).trans_lt (by linarith only [hσ])
  have hωr : outerRadius < r0 := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith only [hr0])
  have hωu : outerRadius < upper := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith only [hu])
  let a := Real.log outerRadius - 1
  have hUpper : Real.exp (a + 1) = outerRadius := by
    dsimp [a]
    rw [sub_add_cancel,Real.exp_log hω]
  let Q := B2932NativeLogBand a
  have hOpenQ : IsOpen Q := by
    change IsOpen ({x : E4 | Real.exp a < ‖x‖} ∩ {x : E4 | ‖x‖ < Real.exp (a + 1)})
    exact (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hQ : MeasurableSet Q := hOpenQ.measurableSet
  have hSub : Q ⊆ B2929PuncturedBall σ := by
    intro x hx
    change ‖x‖ ∈ Ioo (Real.exp a) (Real.exp (a + 1)) at hx
    refine ⟨?_,hx.2.trans (hUpper.trans_lt hωσ)⟩
    intro e
    exact (ne_of_gt ((Real.exp_pos a).trans hx.1)) (by simp [e])
  have hInt : IntegrableOn E Q (volume : Measure E4) :=
    (hAction Q hQ (fun _ hx => (hSub hx).1)).1
  have hNon : ∀ᵐ x ∂((volume : Measure E4).restrict Q), 0 ≤ E x := by
    filter_upwards with x
    unfold E B2929InverseEnergy coordinateTwoSquare
    positivity
  have hdensity : (fun x => ENNReal.ofReal (B2932FlatObservedDensity Av x)) =ᵐ[(volume : Measure E4).restrict Q] (fun x => ENNReal.ofReal (E x)) := by
    apply (ae_restrict_iff' hQ).2
    filter_upwards with x hx
    exact congrArg ENNReal.ofReal (hDensity x (hSub hx).1)
  have hMass : (∫⁻ x in Q, ENNReal.ofReal (B2932FlatObservedDensity Av x)) ≤ (d : ℝ≥0∞) := by
    rw [lintegral_congr_ae hdensity, ← ofReal_integral_eq_lintegral_ofReal hInt hNon]
    simpa using ENNReal.ofReal_le_ofReal (hSmall Q hQ hSub).2.le
  have hR : Real.exp (a + 1) ≤ r0 := by rw [hUpper]; exact hωr.le
  obtain ⟨t,ht0,ht1,hTrace⟩ := hGood a d hR hMass
  let r := Real.exp t
  have hr : 0 < r := Real.exp_pos _
  have hSphere := positive_native_radius_sphere_stays_off_the_fixed_inversion_center r hr
  have hRMass : actualRoundCurvatureMass (actualNativePulledOneForm 0 r A) ≤ ENNReal.ofReal (576 * (d : ℝ)) := by
    rw [exact_native_inverted_round_mass_reads_chosen_trace Av hA r hr,ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 576)]
    have h576 : ENNReal.ofReal (576 : ℝ) = (576 : ℝ≥0∞) := by norm_num
    rw [h576]
    simpa only [ENNReal.ofReal_coe_nnreal] using hTrace
  obtain ⟨k,hActual,hErr⟩ := hGauge 0 r B2929Pstar A J (d : ℝ) hr hO hSphere hA
    (fun _ _ _ => rfl) hd'.le hde hRMass
  exact ⟨a,t,k,ht0,ht1,hUpper.trans_lt hωu,hMass,hRMass,hActual,hErr⟩


open OriginalSameSmoothLogNeckHasItsActualConstantIntegerPeriod (sameLogRead)
open private actual_fixed_profile_normalization_and_charge_formula exterior_integrals_to_zero_volume
  eventual_integer_constant_of_real_limit reciprocal_actual_log_cuts_tends_to_infinity actualExterior
  actualPuncturedBall from
  KnotHolonomy.ProofExecution20261113.OriginalInvertedBubbleHasItsActualQuantizedSignedCharge

/-- Native outward Chern periods of that fixed inverted connection. The positive
action is the original child's μ, not a new limit or a different shrinking child. -/
def B2932SameInvertedQuantizedCharge (Av : Fin 4 → E4 → V)
    (Fglobal : E4 → Fin 4 → Fin 4 → V) (μ : Measure E4) (cap : ℝ) : Prop :=
  ∃ (C : ℝ) (ρ η : ℕ → ℝ) (κ : ℕ → ℤ) (k : ℤ),
  0 < C ∧ Tendsto ρ atTop (𝓝 0) ∧ Tendsto η atTop (𝓝 0) ∧
  (∀ n : ℕ, 0 < ρ n ∧ 0 < η n ∧
    actualRoundCurvatureMass (actualNativePulledOneForm 0 (ρ n) (actualInvertedPotential Av)) ≤
      ENNReal.ofReal (576 * η n) ∧
    SameGoodSphereHasItsWeakActualPeriod 0 (ρ n) (actualInvertedPotential Av) (κ n) (η n) C ∧
    |ambientConnNativeRead 0 (ρ n) (actualInvertedMatrix Av) - (κ n : ℝ)| ≤ C * (576 * η n)) ∧
  (∀ᶠ n in atTop, κ n = k) ∧
  (∀ n : ℕ, ∃ a t : ℝ, a < t ∧ t < a + 1 ∧ ρ n = Real.exp t ∧
    Real.exp (a + 1) < ((n : ℝ) + 1)⁻¹ ∧
    (∫⁻ x in B2932NativeLogBand a, ENNReal.ofReal (B2932FlatObservedDensity Av x)) ≤
      ENNReal.ofReal (η n)) ∧
  (∀ s : ℝ, sameLogRead 0 (actualInvertedMatrix Av) s - (k : ℝ) =
    (∫ x in B2929PuncturedBall (Real.exp s),
      B2929InverseEnergy (fun y => coordinateTwoSquare (Fglobal y)) x) / (4 * Real.pi^2)) ∧
  (μ Set.univ).toReal / (4 * Real.pi ^ 2) = -(k : ℝ) ∧ k < 0 ∧
  4 * Real.pi ^ 2 ≤ (μ Set.univ).toReal ∧ (μ Set.univ).toReal ≤ cap


set_option maxHeartbeats 260000 in
theorem the_same_fixed_inverted_child_has_its_stable_native_degree_and_quantized_positive_action :
∀ {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
  (z : B2904Index → E4) (L : B2904Index → NativeCoulombLimit B2904K m)
  (H : B2904Index × B2904Index → E4 → Matrix2)
  (Gu : B2904Index → E4 → SU2) (Av : Fin 4 → E4 → V)
  (Fglobal : E4 → Fin 4 → Fin 4 → V) (indexAt : E4 → B2904Index)
  (μ : Measure E4) (cap : ℝ),
  B2929ActualFixedInvertedFrame b z L H Gu Av Fglobal indexAt μ cap →
  let Am := fun k x => matrixRead (Av k x)
  let Fm := nativeMatrixCurvature Am (fun j k => derivativeRow (Am k) j)
  (∀ k, ContDiff ℝ ∞ (Av k)) →
  (∀ y, (∀ k l, matrixRead (Fglobal y k l) = Fm k l y ∧ Fglobal y k l = -Fglobal y l k) ∧
    ∀ q : Fin 6, Fglobal y (pairFirst q) (pairSecond q) +
      Fglobal y (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) →
  Integrable (fun y => coordinateTwoSquare (Fglobal y)) (volume : Measure E4) →
  B2932SameInvertedQuantizedCharge Av Fglobal μ cap := by
  intro m b z L H Gu Av Fglobal indexAt μ cap h Am Fm hAv hGlobal hInt
  obtain ⟨ε,C,hε,hC,hNext⟩ :=
    the_fixed_inverted_child_has_its_actual_small_log_spheres_and_signed_weak_periods
      b z L H Gu Av Fglobal indexAt μ cap h
  let seq : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hUp : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro x
    filter_upwards [Filter.tendsto_atTop.1 (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop) x] with n hn
    exact hn.trans (le_add_of_nonneg_right zero_le_one)
  have hseq : Tendsto seq atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hUp
  have hseq0 (n : ℕ) : 0 < seq n := by dsimp [seq]; positivity
  let d (n : ℕ) : ℝ≥0 :=
    ⟨min (ε ^ 2 / 1152) (seq n), le_of_lt (lt_min (by positivity) (hseq0 n))⟩
  have hd (n : ℕ) : (0 : ℝ) < (d n : ℝ) := lt_min (by positivity) (hseq0 n)
  have hd' (n : ℕ) : 0 < d n := by exact_mod_cast hd n
  have hdSeq (n : ℕ) : (d n : ℝ) ≤ seq n := min_le_right _ _
  have hdε (n : ℕ) : 576 * (d n : ℝ) ≤ ε ^ 2 := by
    have hde : (d n : ℝ) ≤ ε ^ 2 / 1152 := min_le_left _ _
    linarith only [hde,sq_nonneg ε]
  choose a t κ ha ht hUpper hBand hMass hSphere hNear using
    fun n => hNext (seq n) (d n) (hseq0 n) (hd' n) (hdε n)
  let ρ (n : ℕ) : ℝ := Real.exp (t n)
  have hρ (n : ℕ) : 0 < ρ n := Real.exp_pos _
  have hρSeq (n : ℕ) : ρ n ≤ seq n :=
    ((Real.exp_lt_exp.mpr (ht n)).trans (hUpper n)).le
  have hAt0 : Tendsto ρ atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro q hq
    filter_upwards [hseq.eventually (Iio_mem_nhds hq)] with n hn
    rw [Real.dist_eq,sub_zero,abs_of_pos (hρ n)]
    exact (hρSeq n).trans_lt hn
  have hd0 : Tendsto (fun n => (d n : ℝ)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro q hq
    filter_upwards [hseq.eventually (Iio_mem_nhds hq)] with n hn
    rw [Real.dist_eq,sub_zero,abs_of_pos (hd n)]
    exact (hdSeq n).trans_lt hn
  let EI := B2929InverseEnergy (fun y => coordinateTwoSquare (Fglobal y))
  let e := fun y => coordinateTwoSquare (Fglobal y)
  let total : ℝ := ∫ y, e y
  let D : ℝ := 4 * Real.pi ^ 2
  have hD : 0 < D := by dsimp [D]; positivity
  have hOrig := the_same_global_elementwise_rows_supply_their_actual_operator_normalization Av Fglobal hAv hGlobal
  rcases h with ⟨_,hDom,_,_,_,hF,_,_,_,hExterior,_,_,hTotal,hMu,hPos,hCap⟩
  have hAct (x : E4) (hx : x ≠ 0) : actualInvertedEnergy Fglobal x = EI x := by
    have hMem : x ∈ B2929InverseDomain z none := by rw [hDom]; exact hx
    exact (hF none x hMem).2.2
  have hPunctured (s : ℝ) : MeasurableSet (B2929PuncturedBall (Real.exp s)) := by
    have hP : IsOpen B2929Pstar := isOpen_ne
    have hU : IsOpen {x : E4 | ‖x‖ < Real.exp s} := isOpen_lt continuous_norm continuous_const
    exact (hP.inter hU).measurableSet
  let band (s : ℝ) : ℝ := ∫ x in B2929PuncturedBall (Real.exp s), EI x
  have hFlux (s : ℝ) : sameLogRead 0 (actualInvertedMatrix Av) s = (band s - total) / D := by
    have hm : (∫ x in actualPuncturedBall s, actualInvertedEnergy Fglobal x) = band s := by
      change (∫ x in B2929PuncturedBall (Real.exp s), actualInvertedEnergy Fglobal x) =
        ∫ x in B2929PuncturedBall (Real.exp s), EI x
      exact setIntegral_congr_fun (hPunctured s) fun x hx => hAct x hx.1
    simpa only [hm] using
      (actual_fixed_profile_normalization_and_charge_formula Av Fglobal e hOrig (fun _ => rfl) hInt s)
  have hInvR : Tendsto (fun n => (ρ n)⁻¹) atTop atTop :=
    (reciprocal_actual_log_cuts_tends_to_infinity hAt0 (Filter.Eventually.of_forall hρ)).congr'
      (Filter.Eventually.of_forall fun n => by rw [Real.exp_log (hρ n)])
  have hBandReal (n : ℕ) :
      band (t n) = ∫ x in actualExterior ((ρ n)⁻¹), e x := by
    have he := (hExterior ((ρ n)⁻¹) (inv_pos.mpr (hρ n))).2
    simpa only [inv_inv,band,ρ,actualExterior,B2929OriginalExterior] using he
  have hBand0 : Tendsto (fun n => band (t n)) atTop (𝓝 0) :=
    (exterior_integrals_to_zero_volume hInvR hInt).congr'
      (Filter.Eventually.of_forall fun n => (hBandReal n).symm)
  let CS (n : ℕ) := ambientConnNativeRead 0 (ρ n) (actualInvertedMatrix Av)
  have hCS : Tendsto CS atTop (𝓝 (-total / D)) := by
    have hh := (hBand0.sub_const total).div_const D
    have heq : (fun n => (band (t n) - total) / D) =ᶠ[atTop] CS := by
      exact Filter.Eventually.of_forall fun n =>
        (hFlux (t n)).symm.trans (by simp only [sameLogRead,CS,ρ])
    simpa only [zero_sub] using hh.congr' heq
  have hErr0 : Tendsto (fun n => CS n - (κ n : ℝ)) atTop (𝓝 0) := by
    have hScaled : Tendsto (fun n => C * (576 * (d n : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (hd0.const_mul (576 : ℝ)).const_mul C
    apply Metric.tendsto_nhds.2
    intro q hq
    filter_upwards [hScaled.eventually (Iio_mem_nhds hq)] with n hn
    rw [Real.dist_eq,sub_zero]
    exact (hNear n).trans_lt hn
  have hκ : Tendsto (fun n => (κ n : ℝ)) atTop (𝓝 (-total / D)) := by
    have he : (fun n => CS n - (CS n - (κ n : ℝ))) =ᶠ[atTop] (fun n => (κ n : ℝ)) :=
      Filter.Eventually.of_forall fun _ => by ring
    simpa only [sub_zero] using (hCS.sub hErr0).congr' he
  obtain ⟨k,hk,hStable⟩ := eventual_integer_constant_of_real_limit hκ
  have hTotalMu : total = (μ Set.univ).toReal := hTotal.symm.trans hMu
  have hTotal0 : 0 < total := calc
    0 < (∫ x in B2929Pstar, EI x) := hPos
    _ = total := hTotal
  have hTotalCap : total ≤ cap := calc
    total = (∫ x in B2929Pstar, EI x) := hTotal.symm
    _ ≤ cap := hCap
  have hq : total / D = -(k : ℝ) := by rw [hk,neg_div,neg_neg]
  have hkR : (k : ℝ) < 0 := by rw [hk,neg_div]; exact neg_neg_of_pos (div_pos hTotal0 hD)
  have hkZ : k < 0 := by exact_mod_cast hkR
  have hOne : (1 : ℤ) ≤ -k := by omega
  have hOneR : (1 : ℝ) ≤ -(k : ℝ) := by exact_mod_cast hOne
  have hGap : D ≤ total := by
    have hn : 1 ≤ total / D := hq.symm ▸ hOneR
    simpa only [one_mul] using (le_div_iff₀ hD).mp hn
  refine ⟨C,ρ,fun n => (d n : ℝ),κ,k,hC,hAt0,hd0,?_,hStable,?_,?_,?_,hkZ,?_,?_⟩
  · intro n
    exact ⟨hρ n,hd n,hMass n,hSphere n,hNear n⟩
  · intro n
    refine ⟨a n,t n,ha n,ht n,rfl,hUpper n,?_⟩
    simpa using hBand n
  · intro s
    rw [hFlux s,sub_div,hq]
    ring
  · rw [← hTotalMu]
    exact hq
  · rw [← hTotalMu]
    exact hGap
  · rw [← hTotalMu]
    exact hTotalCap


open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet)
open OriginalCountableThresholdChildHasItsActualPositiveNativeChart (B2904O B2904P B2904LimitMass)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit (NativeCoulombLimitOf)
open OriginalThresholdChildHasItsActualNativeOverlap (B2907OriginalChildChartData B2907AbsoluteStage B2907Overlap)
open OriginalThresholdChildHasItsActualCovariantCurvatureOverlap
  (B2909CurvatureDescent B2909SameNativeRelativeCurvatureLimit)
open OriginalObservedBubbleAtlasHasItsSamePositiveNativeLimit (actualCommonLimitCurvature)
open OriginalThresholdChildHasOneFinitePositivePhysicalEnergyMeasure
  (B2916ProtectedBaseSet B2916ActualLimitChartMeasure B2916OriginalRescaledPhysicalMeasure)
open OriginalThresholdChildHasItsActualGlobalPhysicalFrame
  (B2924PhysicalDomain B2924PhysicalPotential B2924PhysicalCurvature B2924PhysicalTransition B2924PhysicalEnergyDensity)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd)

def B2932SameRetainedChildSignedQuantization
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) {X : Submodule ℝ (Jet 2)}
    (δ E Q C₃ C₆ Csec M cap : ℝ) (U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (e : ℕ → E4 → ℝ) (row : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ)
    (d : B2907OriginalChildChartData b X δ E Q C₃ C₆ Csec M U g A J e row y ρ)
    (absolute : ℕ → ℕ) (startC : B2904Index → ℕ)
    (G : B2904Index → NativeCoulombLimit B2904K m) (anchor : B2904Index) : Prop :=
  ∃ (r : ℕ → ℕ) (L : B2904Index → NativeCoulombLimit B2904K m)
    (H : B2904Index × B2904Index → E4 → Matrix2)
    (DH : B2904Index × B2904Index → Fin 4 → E4 → Matrix2) (μ : Measure E4),
  StrictMono r ∧
  (∀ i, (L i).value = (G i).value ∧ (L i).jet = (G i).jet) ∧
  (∀ i n, d.N i ≤ absolute (r (startC i+n))) ∧
  (∀ i, NativeCoulombLimitOf B2904O B2904P b
    (fun n => B2907AbsoluteStage d.N absolute d.stage i (r (startC i+n))) (L i)) ∧
  (∀ i x, actualCommonLimitCurvature b (L i) x = actualCommonLimitCurvature b (G i) x) ∧
  (∀ i j k x, x ∈ B2907Overlap d.z i j → derivativeRow (H (i,j)) k x = DH (i,j) k x) ∧
  B2909CurvatureDescent b d.z G H ∧
  μ Set.univ ≤ ENNReal.ofReal cap ∧ μ Set.univ < ⊤ ∧
  μ (B2916ProtectedBaseSet (d.z anchor)) = ENNReal.ofReal (B2904LimitMass b (G anchor)) ∧
  0 < μ (B2916ProtectedBaseSet (d.z anchor)) ∧
  (∀ i, μ.restrict (B2916ProtectedBaseSet (d.z i)) =
    (B2916ActualLimitChartMeasure b (d.z i) (G i)).restrict (B2916ProtectedBaseSet (d.z i))) ∧
  (∀ i D, MeasurableSet D → D ⊆ B2916ProtectedBaseSet (d.z i) →
    Tendsto (fun n => B2916OriginalRescaledPhysicalMeasure e row y ρ (absolute (r n)) D)
      atTop (𝓝 (μ D))) ∧
  ∃ (indexAt : E4 → B2904Index) (Gu : B2904Index → E4 → SU2)
    (Av : Fin 4 → E4 → V) (Fglobal : E4 → Fin 4 → Fin 4 → V),
  let Uphys := B2924PhysicalDomain d.z
  let B := B2924PhysicalPotential b d.z L
  let F := B2924PhysicalCurvature b d.z L
  let Am := fun k x => matrixRead (Av k x)
  let Fm := nativeMatrixCurvature Am (fun j k => derivativeRow (Am k) j)
  let fE := fun p => coordinateTwoSquare (Fglobal p)
  (∀ p, p ∈ Uphys (indexAt p)) ∧ Gu (indexAt 0) 0 = 1 ∧
  (∀ i, ContDiffOn ℝ ∞ (fun p => (Gu i p : Matrix2)) (Uphys i)) ∧
  (∀ i j p, p ∈ Uphys i → p ∈ Uphys j →
    (Gu i p : Matrix2) = B2924PhysicalTransition d.z H i j p * (Gu j p : Matrix2)) ∧
  (∀ k, ContDiff ℝ ∞ (Av k)) ∧
  (∀ i p, p ∈ Uphys i → ∀ k,
    Am k p = (↑((Gu i p)⁻¹ : SU2) : Matrix2) *
      (B i k p * (Gu i p : Matrix2) + derivativeRow (fun q => (Gu i q : Matrix2)) k p)) ∧
  (∀ i p, p ∈ Uphys i → ∀ k l, Fglobal p k l = actualAd ((Gu i p)⁻¹) (F i p k l)) ∧
  (∀ p, (∀ k l, matrixRead (Fglobal p k l) = Fm k l p ∧ Fglobal p k l = -Fglobal p l k) ∧
    ∀ q : Fin 6, Fglobal p (pairFirst q) (pairSecond q) +
      Fglobal p (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) ∧
  (∀ i p, p ∈ Uphys i → fE p = B2924PhysicalEnergyDensity b d.z L i p) ∧
  Continuous fE ∧ Integrable fE (volume : Measure E4) ∧
  μ = (volume : Measure E4).withDensity (fun p => ENNReal.ofReal (fE p)) ∧
  (∫ p, fE p) = (μ Set.univ).toReal ∧
  0 < (∫ p, fE p) ∧ (∫ p, fE p) ≤ cap ∧
  (∃ p ∈ Uphys anchor, ∃ k l, Fm k l p ≠ 0) ∧
  B2929ActualFixedInvertedFrame b d.z L H Gu Av Fglobal indexAt μ cap ∧
  B2932SameInvertedQuantizedCharge Av Fglobal μ cap

set_option maxHeartbeats 200000 in
theorem the_exact_retained_native_child_has_its_same_quantized_signed_charge :
∀ {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) {X : Submodule ℝ (Jet 2)}
    (δ E Q C₃ C₆ Csec M cap : ℝ) (U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (e : ℕ → E4 → ℝ) (row : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ)
    (d : B2907OriginalChildChartData b X δ E Q C₃ C₆ Csec M U g A J e row y ρ)
    (absolute : ℕ → ℕ) (startC : B2904Index → ℕ)
    (G : B2904Index → NativeCoulombLimit B2904K m) (anchor : B2904Index),
  B2909SameNativeRelativeCurvatureLimit b d.z d.N absolute d.stage startC G →
  0 < B2904LimitMass b (G anchor) →
  (∀ n, 0 < ρ n) → (∀ n, Integrable (e (row n)) (volume : Measure E4)) →
  (∀ n p, 0 ≤ e (row n) p) → (∀ n, (∫ p, e (row n) p) ≤ cap) →
  B2932SameRetainedChildSignedQuantization b δ E Q C₃ C₆ Csec M cap U g A J e row y ρ
    d absolute startC G anchor := by
  intro m b X δ E Q C₃ C₆ Csec M cap U g A J e row y ρ d absolute startC G anchor
    hNative hPositive hρ hI hNN hCap
  obtain ⟨r,L,H,DH,μ,hr,hLG,hN,hL,hFweak,hDH,hDesc,hMassCap,hFinite,
    hAnchor,hAnchorPos,hRestrict,hTest,idx,Gu,Av,Fg,hAt,hAt0,hGu,hGlued,hAv,hAm,hF,hASD,
    hGlue,hEcont,hEint,hMeasure,hIntegral,hPos,hBound,hNonflat,hInv⟩ :=
    the_exact_retained_native_child_has_its_same_oriented_inverted_exterior
      b δ E Q C₃ C₆ Csec M cap U g A J e row y ρ d absolute startC G anchor
      hNative hPositive hρ hI hNN hCap
  have hQ :=
    the_same_fixed_inverted_child_has_its_stable_native_degree_and_quantized_positive_action
      b d.z L H Gu Av Fg idx μ cap hInv hAv hASD hEint
  exact ⟨r,L,H,DH,μ,hr,hLG,hN,hL,hFweak,hDH,hDesc,hMassCap,hFinite,
    hAnchor,hAnchorPos,hRestrict,hTest,idx,Gu,Av,Fg,hAt,hAt0,hGu,hGlued,hAv,hAm,hF,hASD,
    hGlue,hEcont,hEint,hMeasure,hIntegral,hPos,hBound,hNonflat,hInv,hQ⟩


theorem the_same_negative_degree_is_read_on_two_distinct_later_native_spheres :
∀ (Av : Fin 4 → E4 → V) (Fglobal : E4 → Fin 4 → Fin 4 → V) (μ : Measure E4) (cap : ℝ),
  B2932SameInvertedQuantizedCharge Av Fglobal μ cap →
  ∀ upper : ℝ, 0 < upper →
  ∃ r₀ r₁ η₀ η₁ C : ℝ, ∃ k : ℤ,
    0 < r₁ ∧ r₁ < r₀ ∧ r₀ < upper ∧
    0 < η₀ ∧ 0 < η₁ ∧ 0 < C ∧ k < 0 ∧
    (μ Set.univ).toReal / (4 * Real.pi ^ 2) = -(k : ℝ) ∧
    SameGoodSphereHasItsWeakActualPeriod 0 r₀ (actualInvertedPotential Av) k η₀ C ∧
    SameGoodSphereHasItsWeakActualPeriod 0 r₁ (actualInvertedPotential Av) k η₁ C ∧
    actualRoundCurvatureMass (actualNativePulledOneForm 0 r₀ (actualInvertedPotential Av)) ≤ ENNReal.ofReal (576 * η₀) ∧
    actualRoundCurvatureMass (actualNativePulledOneForm 0 r₁ (actualInvertedPotential Av)) ≤ ENNReal.ofReal (576 * η₁) := by
  intro Av Fglobal μ cap h upper hu
  obtain ⟨C,ρ,η,κ,k,hC,hρ,hη,hEach,hStable,_,_,hCharge,hNegative,_,_⟩ := h
  have hex (u : ℝ) (hu' : 0 < u) (N : ℕ) :
      ∃ n : ℕ, N ≤ n ∧ ρ n < u ∧ κ n = k := by
    have h : ∀ᶠ n in atTop, N ≤ n ∧ ρ n < u ∧ κ n = k :=
      (eventually_ge_atTop N).and ((hρ.eventually (Iio_mem_nhds hu')).and hStable)
    exact h.exists
  obtain ⟨n₀,_,hupper,hDeg₀⟩ := hex upper hu 0
  obtain ⟨rpos₀,ηpos₀,hm₀,hg₀,_⟩ := hEach n₀
  obtain ⟨n₁,_,hlt,hDeg₁⟩ := hex (ρ n₀) rpos₀ (n₀ + 1)
  obtain ⟨rpos₁,ηpos₁,hm₁,hg₁,_⟩ := hEach n₁
  exact ⟨ρ n₀,ρ n₁,η n₀,η n₁,C,k,rpos₁,hlt,hupper,ηpos₀,ηpos₁,hC,hNegative,hCharge,
    hDeg₀ ▸ hg₀,hDeg₁ ▸ hg₁,hm₀,hm₁⟩


example :
∀ (Av : Fin 4 → E4 → V) (Fglobal : E4 → Fin 4 → Fin 4 → V),
  let Am := fun k x => matrixRead (Av k x)
  let Fm := nativeMatrixCurvature Am (fun j k => derivativeRow (Am k) j)
  (∀ k, ContDiff ℝ ∞ (Av k)) →
  (∀ y, (∀ k l, matrixRead (Fglobal y k l) = Fm k l y ∧ Fglobal y k l = -Fglobal y l k) ∧
    ∀ q : Fin 6, Fglobal y (pairFirst q) (pairSecond q) +
      Fglobal y (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) →
  OriginalGlobalRows Av Fglobal := @the_same_global_elementwise_rows_supply_their_actual_operator_normalization

#print axioms the_same_global_elementwise_rows_supply_their_actual_operator_normalization

example :
∀ {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
  (z : B2904Index → E4) (L : B2904Index → NativeCoulombLimit B2904K m)
  (H : B2904Index × B2904Index → E4 → Matrix2)
  (Gu : B2904Index → E4 → SU2) (Av : Fin 4 → E4 → V)
  (Fglobal : E4 → Fin 4 → Fin 4 → V) (indexAt : E4 → B2904Index)
  (μ : Measure E4) (cap : ℝ),
  B2929ActualFixedInvertedFrame b z L H Gu Av Fglobal indexAt μ cap →
  (∀ j, ContDiffOn ℝ ∞ (actualInvertedPotential Av j) B2929Pstar) ∧
  (∀ x : E4, x ≠ 0 → ∀ i j, originalF (actualInvertedPotential Av) (B2932InvertedNativeJet Av) x i j =
    actualInvertedCurvature Fglobal i j x) ∧
  (∀ x : E4, x ≠ 0 → B2932FlatObservedDensity Av x =
    B2929InverseEnergy (fun y => coordinateTwoSquare (Fglobal y)) x) := @the_fixed_inverted_child_has_its_actual_native_jet_and_flat_density

#print axioms the_fixed_inverted_child_has_its_actual_native_jet_and_flat_density

example :
∀ (Av : Fin 4 → E4 → V),
    (∀ j, ContDiffOn ℝ ∞ (actualInvertedPotential Av j) B2929Pstar) →
    (∀ i j, Measurable (fun x => originalF (actualInvertedPotential Av) (B2932InvertedNativeJet Av) x i j)) ∧
    Measurable (fun x => ENNReal.ofReal (B2932FlatObservedDensity Av x)) := @the_actual_inverted_native_rows_make_the_same_flat_density_Borel

#print axioms the_actual_inverted_native_rows_make_the_same_flat_density_Borel

example :
∀ (Av : Fin 4 → E4 → V),
    (∀ j, ContDiffOn ℝ ∞ (actualInvertedPotential Av j) B2929Pstar) →
    ∃ r0 : ℝ, 0 < r0 ∧
      ∀ (a : ℝ) (d : ℝ≥0), Real.exp (a + 1) ≤ r0 →
        (∫⁻ x in B2932NativeLogBand a, ENNReal.ofReal (B2932FlatObservedDensity Av x)) ≤ (d : ℝ≥0∞) →
        ∃ t : ℝ, a < t ∧ t < a + 1 ∧
          (∫⁻ p : S3, ENNReal.ofReal
            (trace3 0 (actualInvertedPotential Av) (B2932InvertedNativeJet Av) (Real.exp t) p)
              ∂sphereSurfaceMeasure) ≤ (576 : ℝ≥0∞) * (d : ℝ≥0∞) := @the_actual_fixed_inverted_rows_have_one_native_good_band_selector

#print axioms the_actual_fixed_inverted_rows_have_one_native_good_band_selector

example :
∀ {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
  (z : B2904Index → E4) (L : B2904Index → NativeCoulombLimit B2904K m)
  (H : B2904Index × B2904Index → E4 → Matrix2)
  (Gu : B2904Index → E4 → SU2) (Av : Fin 4 → E4 → V)
  (Fglobal : E4 → Fin 4 → Fin 4 → V) (indexAt : E4 → B2904Index)
  (μ : Measure E4) (cap : ℝ),
  B2929ActualFixedInvertedFrame b z L H Gu Av Fglobal indexAt μ cap →
  ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ (upper : ℝ) (d : ℝ≥0), 0 < upper → 0 < d → 576 * (d : ℝ) ≤ ε ^ 2 →
      ∃ a t : ℝ, ∃ k : ℤ,
        a < t ∧ t < a + 1 ∧ Real.exp (a + 1) < upper ∧
        (∫⁻ x in B2932NativeLogBand a, ENNReal.ofReal (B2932FlatObservedDensity Av x)) ≤ (d : ℝ≥0∞) ∧
        actualRoundCurvatureMass (actualNativePulledOneForm (0 : E4) (Real.exp t) (actualInvertedPotential Av)) ≤
          ENNReal.ofReal (576 * (d : ℝ)) ∧
        SameGoodSphereHasItsWeakActualPeriod 0 (Real.exp t) (actualInvertedPotential Av) k (d : ℝ) C ∧
        |ambientConnNativeRead 0 (Real.exp t) (actualInvertedMatrix Av) - (k : ℝ)| ≤ C * (576 * (d : ℝ)) := @the_fixed_inverted_child_has_its_actual_small_log_spheres_and_signed_weak_periods

#print axioms the_fixed_inverted_child_has_its_actual_small_log_spheres_and_signed_weak_periods

example :
∀ {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
  (z : B2904Index → E4) (L : B2904Index → NativeCoulombLimit B2904K m)
  (H : B2904Index × B2904Index → E4 → Matrix2)
  (Gu : B2904Index → E4 → SU2) (Av : Fin 4 → E4 → V)
  (Fglobal : E4 → Fin 4 → Fin 4 → V) (indexAt : E4 → B2904Index)
  (μ : Measure E4) (cap : ℝ),
  B2929ActualFixedInvertedFrame b z L H Gu Av Fglobal indexAt μ cap →
  let Am := fun k x => matrixRead (Av k x)
  let Fm := nativeMatrixCurvature Am (fun j k => derivativeRow (Am k) j)
  (∀ k, ContDiff ℝ ∞ (Av k)) →
  (∀ y, (∀ k l, matrixRead (Fglobal y k l) = Fm k l y ∧ Fglobal y k l = -Fglobal y l k) ∧
    ∀ q : Fin 6, Fglobal y (pairFirst q) (pairSecond q) +
      Fglobal y (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) →
  Integrable (fun y => coordinateTwoSquare (Fglobal y)) (volume : Measure E4) →
  B2932SameInvertedQuantizedCharge Av Fglobal μ cap := @the_same_fixed_inverted_child_has_its_stable_native_degree_and_quantized_positive_action

#print axioms the_same_fixed_inverted_child_has_its_stable_native_degree_and_quantized_positive_action

example :
∀ {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) {X : Submodule ℝ (Jet 2)}
    (δ E Q C₃ C₆ Csec M cap : ℝ) (U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (e : ℕ → E4 → ℝ) (row : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ)
    (d : B2907OriginalChildChartData b X δ E Q C₃ C₆ Csec M U g A J e row y ρ)
    (absolute : ℕ → ℕ) (startC : B2904Index → ℕ)
    (G : B2904Index → NativeCoulombLimit B2904K m) (anchor : B2904Index),
  B2909SameNativeRelativeCurvatureLimit b d.z d.N absolute d.stage startC G →
  0 < B2904LimitMass b (G anchor) →
  (∀ n, 0 < ρ n) → (∀ n, Integrable (e (row n)) (volume : Measure E4)) →
  (∀ n p, 0 ≤ e (row n) p) → (∀ n, (∫ p, e (row n) p) ≤ cap) →
  B2932SameRetainedChildSignedQuantization b δ E Q C₃ C₆ Csec M cap U g A J e row y ρ
    d absolute startC G anchor := @the_exact_retained_native_child_has_its_same_quantized_signed_charge

#print axioms the_exact_retained_native_child_has_its_same_quantized_signed_charge

example :
∀ (Av : Fin 4 → E4 → V) (Fglobal : E4 → Fin 4 → Fin 4 → V) (μ : Measure E4) (cap : ℝ),
  B2932SameInvertedQuantizedCharge Av Fglobal μ cap →
  ∀ upper : ℝ, 0 < upper →
  ∃ r₀ r₁ η₀ η₁ C : ℝ, ∃ k : ℤ,
    0 < r₁ ∧ r₁ < r₀ ∧ r₀ < upper ∧
    0 < η₀ ∧ 0 < η₁ ∧ 0 < C ∧ k < 0 ∧
    (μ Set.univ).toReal / (4 * Real.pi ^ 2) = -(k : ℝ) ∧
    SameGoodSphereHasItsWeakActualPeriod 0 r₀ (actualInvertedPotential Av) k η₀ C ∧
    SameGoodSphereHasItsWeakActualPeriod 0 r₁ (actualInvertedPotential Av) k η₁ C ∧
    actualRoundCurvatureMass (actualNativePulledOneForm 0 r₀ (actualInvertedPotential Av)) ≤ ENNReal.ofReal (576 * η₀) ∧
    actualRoundCurvatureMass (actualNativePulledOneForm 0 r₁ (actualInvertedPotential Av)) ≤ ENNReal.ofReal (576 * η₁) := @the_same_negative_degree_is_read_on_two_distinct_later_native_spheres

#print axioms the_same_negative_degree_is_read_on_two_distinct_later_native_spheres

end KnotHolonomy.ProofExecution20261113.OriginalRetainedChildHasItsSameQuantizedSignedCharge
