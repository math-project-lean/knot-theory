import KnotHolonomy.ProofExecution20261113.OriginalTargetHighPhysicalZeroJetCarriesItsActualBoundaryRieszGradient
import KnotHolonomy.ProofExecution20261113.B2828NativeSU2SelfTraceControlsPhysicalEntryNorm
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomHasItsActualPhysicalMixedL2Hessian
import KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedHolonomyAtomHasItsActualBanachDerivative
import KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomsAndFinitePerturbationsAreBanachSmooth
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryDiskTransportHasItsActualBanachSmoothness
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyCatalogueHasItsActualBanachSmoothness

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1600000
open Set
open Filter
open Function
open MeasureTheory
open Bundle
open Manifold
open Matrix
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport
open FixedConeBridge
open HolonomyPerturbation
open ManifoldConnections
open SingularAnalysis
open SingularAnalysis.FixedCone
open SU2HilbertTrace
open SU2OneForm
open SphereIntegration
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open BoundaryOrbifoldSobolev
open CobordismPerturbations
open FloerCriticalContracts
open FloerGeometricContracts
open KnotHolonomy.ProofExecution20261113.OriginalDenseBoundaryCatalogueRealizesItsNativeAffinePerturbedFunctional
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactAtomsHaveTheirNativeSobolevCoefficientTrace
open KnotHolonomy.ProofExecution20261113.B2825ActualDiskDirectionMassPhysicalL2
open KnotHolonomy.ProofExecution20261113.B2828NativeSU2SelfTraceControlsPhysicalEntryNorm
open scoped _root_.Topology Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise ENNReal NNReal InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomHasItsActualSmoothPhysicalHilbertGradient
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open private coreField_memL2 physicalZeroJet_core nativeMatrixConnection native_tracePairing from
  KnotHolonomy.ProofExecution20261113.OriginalBoundarySmoothGradientAgreesWithItsActualHilbertGradient

/-- The original high core's own matrix test magnitude is physical L² without any compact-support premise.
The estimate uses the same literal zero jet and native signed self pairing. -/
theorem the_actual_high_core_matrix_magnitude_is_L2_and_bounded_by_its_physical_zero_jet :
  ∀ (s : TargetSetup) (b : NativeCore s),
    let K := s.x.representative
    let ν := s.degree
    let μ := patchedConeMeasure K (ν : ℝ)
    let W := nativeLinearVariation b.val
    let Z := physicalZeroJet K ν s.exponent s.degree_ne_zero
      (targetReference s.x) s.order (nativeJ s b)
    MemLp (physicalOriginalTestMagnitude ν W) 2 μ ∧
      eLpNorm (physicalOriginalTestMagnitude ν W) 2 μ ≤ ENNReal.ofReal ‖Z‖ := by
  intro s b K ν μ W Z
  let a := physicalOriginalTestMagnitude ν W
  have hν : 0 < (ν : ℝ) := by exact_mod_cast s.degree_pos
  have hSqC : Continuous (testNormSquare ν W) := by
    unfold testNormSquare
    exact continuous_finsetSum _ fun i _ =>
      (((W.2.2.continuous).comp (patchedConeFrame_contMDiff K hν.ne' 1 i).continuous).norm.pow 2)
  have haC : Continuous a := Real.continuous_sqrt.comp hSqC
  have ha0 (x : Complement K) : 0 ≤ a x := Real.sqrt_nonneg _
  have hs0 (x : Complement K) : 0 ≤ testNormSquare ν W x := by
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSq (x : Complement K) : (a x)^2 = testNormSquare ν W x :=
    Real.sq_sqrt (hs0 x)
  have hMat : nativeMatrixConnection b.val = W := Subtype.ext rfl
  have hb (x : Complement K) (u : TangentSpace (𝓡 3) x) :
      matrixOneForm b.val x u = W.val x u := rfl
  have hPoint (x : Complement K) :
      extendedInner K (ν : ℝ) 1 x (nativePerturbationField K b.val x)
        (nativePerturbationField K b.val x) = tracePairingDensity ν W W x := by
    exact (native_tracePairing s.degree_ne_zero b.val b.val W hb x).trans
      (congrArg (fun V : FloerPerturbations.SmoothConnection K => tracePairingDensity ν V W x) hMat)
  have hNative := native_pairing_integrable K s.degree_ne_zero 1 _ _
    (coreField_memL2 b) (coreField_memL2 b)
  have hTr : Integrable (tracePairingDensity ν W W) μ :=
    hNative.congr (Filter.Eventually.of_forall hPoint)
  have hDom (x : Complement K) : testNormSquare ν W x ≤ tracePairingDensity ν W W x :=
    the_actual_physical_self_trace_pairing_dominates_its_same_native_test_square K ν W x
  have hSqI : Integrable (testNormSquare ν W) μ := by
    apply hTr.mono' hSqC.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (hs0 x)]
      exact hDom x
  have ha : MemLp a 2 μ := by
    apply (memLp_two_iff_integrable_sq haC.aestronglyMeasurable).mpr
    exact hSqI.congr (Filter.Eventually.of_forall fun x => (hSq x).symm)
  have hZ : ‖Z‖^2 = ∫ x, tracePairingDensity ν W W x ∂μ := by
    change ‖physicalZeroJet K ν s.exponent s.degree_ne_zero
      (targetReference s.x) s.order (nativeJ s b)‖^2 = _
    rw [← real_inner_self_eq_norm_sq, physicalZeroJet_core, toH_inner K s.degree_ne_zero]
    exact integral_congr_ae (Filter.Eventually.of_forall hPoint)
  have hPow : eLpNorm a 2 μ ^ (2:ℝ) = ∫⁻ x, ‖a x‖ₑ ^ (2:ℝ) ∂μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) ha.aestronglyMeasurable,
      ← ENNReal.rpow_mul]
    norm_num <;> rfl
  have hIntegral : (∫ x, (a x)^2 ∂μ) = (∫⁻ x, ‖a x‖ₑ ^ (2:ℝ) ∂μ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => sq_nonneg (a x))
      (ha.aestronglyMeasurable.pow 2)]
    congr 1
    apply lintegral_congr
    intro x
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, ENNReal.rpow_natCast]
    simp only [pow_two,Real.enorm_eq_ofReal (ha0 x),ENNReal.ofReal_mul (ha0 x)]
  rw [← hPow, ← ENNReal.toReal_rpow, Real.rpow_two, show (fun x => (a x)^2) =
    testNormSquare ν W from funext hSq] at hIntegral
  have hReal : (eLpNorm a 2 μ).toReal ≤ ‖Z‖ := by
    apply (sq_le_sq₀ ENNReal.toReal_nonneg (norm_nonneg _)).1
    rw [← hIntegral, hZ]
    exact integral_mono hSqI hTr hDom
  refine ⟨ha,?_⟩
  change eLpNorm a 2 μ ≤ ENNReal.ofReal ‖Z‖
  rw [← ENNReal.ofReal_toReal ha.eLpNorm_ne_top]
  exact ENNReal.ofReal_le_ofReal hReal

end KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomHasItsActualSmoothPhysicalHilbertGradient

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomHasItsActualSmoothPhysicalHilbertGradient
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.ProofExecution20261113.B2825OriginalWholeDiskMeasureDomination
open KnotHolonomy.ProofExecution20261113.B2825NativeVolterraTimeMassBounds
open unitInterval
open FloerPerturbations
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.GaugeGeometry
open private nativeTimeRead nativeTimeRead_stronglyMeasurable actual_time_row_point_bounded_by_physical_frame
  unit_time_average_l2 from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomHasItsActualPhysicalMixedL2Hessian

/-- The genuine B2825 disk-time proof takes exactly the physical mass membership
that it previously obtained from compact support. Both measure and torus are unchanged. -/
theorem the_original_disk_time_mass_bound_uses_its_actual_native_physical_L2_only :
  ∀ (K : Representative) (P : IntrinsicGenerator K) (ν : ℕ), 0 < (ν:ℝ) →
    let μ := patchedConeMeasure K (ν:ℝ)
    let μD := (volume : Measure ℂ).restrict (Metric.closedBall (0:ℂ) 1)
    ∀ i : Fin P.arity, ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ H : SmoothConnection K, MemLp (physicalOriginalTestMagnitude ν H) 2 μ →
        MemLp (sameOriginalDiskTimeMass K P H i) 2 μD ∧
        eLpNorm (sameOriginalDiskTimeMass K P H i) 2 μD ≤
          C * eLpNorm (physicalOriginalTestMagnitude ν H) 2 μ := by
  classical
  intro K P ν hν μ μD i
  letI : SFinite μD := inferInstanceAs (SFinite ((volume : Measure ℂ).restrict (Metric.closedBall (0:ℂ) 1)))
  let τ := (volume : Measure ℝ).restrict (Icc (0:ℝ) 1)
  let Q := Icc (0:ℝ) 1 ×ˢ Metric.closedBall (0:ℂ) 1
  let q := P.tori.q i
  have hProd : τ.prod μD = (volume : Measure parameterTube).restrict Q :=
    Measure.prod_restrict (Icc (0:ℝ) 1) (Metric.closedBall (0:ℂ) 1)
  obtain ⟨A,hA,hq,hDom⟩ := each_original_full_disk_holonomy_tube_has_actual_physical_volume_domination K P (ν:ℝ) hν.ne' i
  obtain ⟨M,hM,hRead⟩ := actual_time_row_point_bounded_by_physical_frame K P ν hν.ne' i
  let C := ENNReal.ofReal M * ENNReal.ofReal A ^ (1/2:ℝ)
  have hC : C < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2) ENNReal.ofReal_ne_top)
  refine ⟨C,hC,?_⟩
  intro H hMemLp
  let g := physicalOriginalTestMagnitude ν H
  let R := nativeTimeRead K P H i
  have hg : MemLp g 2 μ := hMemLp
  have hg1 : MemLp g 2 (ENNReal.ofReal A • μ) := hg.smul_measure ENNReal.ofReal_ne_top
  have hgMap : MemLp g 2 (Measure.map q ((volume : Measure parameterTube).restrict Q)) := hg1.mono_measure hDom
  have hpull : eLpNorm (g ∘ q) 2 ((volume : Measure parameterTube).restrict Q) ≤
      ENNReal.ofReal A ^ (1/2:ℝ) * eLpNorm g 2 μ := by
    rw [← eLpNorm_map_measure hgMap.aestronglyMeasurable hq]
    calc
      _ ≤ eLpNorm g 2 (ENNReal.ofReal A • μ) := eLpNorm_mono_measure _ hDom
      _ = _ := by
        rw [eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num : (2:ℝ≥0∞) ≠ 0)
          (by norm_num : (2:ℝ≥0∞) ≠ (⊤ : ℝ≥0∞)) (ENNReal.ofReal A),smul_eq_mul]
        norm_num
  have hR : StronglyMeasurable R := nativeTimeRead_stronglyMeasurable K P H i
  have hpoint : ∀ᵐ x ∂(volume : Measure parameterTube).restrict Q, ‖R x‖ ≤ M * ‖(g ∘ q) x‖ :=
    (ae_restrict_mem (measurableSet_Icc.prod Metric.isClosed_closedBall.measurableSet)).mono (fun x hx => by
      have hnonneg : 0 ≤ (g ∘ q) x := Real.sqrt_nonneg _
      rw [Real.norm_of_nonneg hnonneg]
      exact hRead H x hx)
  have hRT : eLpNorm R 2 (τ.prod μD) ≤ C * eLpNorm g 2 μ := by
    rw [hProd]
    calc
      _ ≤ ENNReal.ofReal M * eLpNorm (g ∘ q) 2 ((volume : Measure parameterTube).restrict Q) :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul hR.aestronglyMeasurable hpoint 2
      _ ≤ ENNReal.ofReal M * (ENNReal.ofReal A ^ (1/2:ℝ) * eLpNorm g 2 μ) := by gcongr
      _ = _ := by dsimp [C]; rw [mul_assoc]
  have hEq (z : ℂ) : sameOriginalDiskTimeMass K P H i z = ∫ t, R (t,z) ∂τ := by
    by_cases hz : ‖z‖ ≤ 1
    · rw [sameOriginalDiskTimeMass,dif_pos hz,actualTimeCoefficientMass,
        intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      show _ = nativeTimeRead K P H i (t,z)
      rw [nativeTimeRead,dif_pos hz]
    · rw [sameOriginalDiskTimeMass,dif_neg hz]
      have he : (fun t => R (t,z)) = fun _ : ℝ => (0:ℝ) :=
        funext (fun t => dif_neg hz)
      rw [he,integral_zero]
  have heq : sameOriginalDiskTimeMass K P H i = fun z => ∫ t, R (t,z) ∂τ := funext hEq
  have hEst := (unit_time_average_l2 μD R hR).trans hRT
  rw [← heq] at hEst
  have hMeas : AEStronglyMeasurable (sameOriginalDiskTimeMass K P H i) μD := by
    rw [heq]
    exact hR.integral_prod_left'.aestronglyMeasurable
  have hFin : eLpNorm (sameOriginalDiskTimeMass K P H i) 2 μD < ⊤ :=
    hEst.trans_lt (ENNReal.mul_lt_top hC hg.eLpNorm_lt_top)
  exact And.intro (show MemLp (sameOriginalDiskTimeMass K P H i) 2 μD from hFin) hEst

/-- Arbitrary original high-core tests, not only compactly supported test forms. -/
theorem the_actual_high_core_time_masses_have_the_same_native_physical_bound :
  ∀ (s : TargetSetup) (g : IntrinsicGenerator s.x.representative),
    let K := s.x.representative
    let ν := s.degree
    let μD := (volume : Measure ℂ).restrict (Metric.closedBall (0 : ℂ) 1)
    ∀ i : Fin g.arity, ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ b : NativeCore s,
        let W := nativeLinearVariation b.val
        let Z := physicalZeroJet K ν s.exponent s.degree_ne_zero
          (targetReference s.x) s.order (nativeJ s b)
        MemLp (sameOriginalDiskTimeMass K g W i) 2 μD ∧
          eLpNorm (sameOriginalDiskTimeMass K g W i) 2 μD ≤ C * ENNReal.ofReal ‖Z‖ := by
  intro s g K ν μD i
  have hν : 0 < (ν : ℝ) := by exact_mod_cast s.degree_pos
  obtain ⟨C,hC,hMass⟩ := the_original_disk_time_mass_bound_uses_its_actual_native_physical_L2_only K g ν hν i
  refine ⟨C,hC,?_⟩
  intro b W Z
  obtain ⟨hL,hB⟩ := the_actual_high_core_matrix_magnitude_is_L2_and_bounded_by_its_physical_zero_jet s b
  obtain ⟨hM,hN⟩ := hMass W hL
  have hex : C * eLpNorm (physicalOriginalTestMagnitude ν W) 2 (patchedConeMeasure K (ν:ℝ)) ≤
      C * ENNReal.ofReal ‖Z‖ := by gcongr
  exact ⟨hM,hN.trans hex⟩

end KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomHasItsActualSmoothPhysicalHilbertGradient

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomHasItsActualSmoothPhysicalHilbertGradient
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open unitInterval
open FloerPerturbations
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedSecondVariation
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualAmbientClassDerivative
open KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedHolonomyAtomHasItsActualBanachDerivative
open KnotHolonomy.ProofExecution20261113.OriginalSignedNativeTransportDuhamel

section NativeTimeReader
open unitInterval
variable {D : Type} [TopologicalSpace D] [CompactSpace D]

/-- The scalar reader is the actual unit-time Bochner integral of the same
compactly parameterized native path; the extension merely clamps t. -/
private def originalUnitTimeBochnerReadLinear :
    C(D × I, ℝ) →ₗ[ℝ] C(D, ℝ) where
  toFun q := ⟨fun z => ∫ t in (0 : ℝ)..1, q (z, projIcc 0 1 zero_le_one t),
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume)
      (show Continuous (fun p : D × ℝ => q (p.1, projIcc 0 1 zero_le_one p.2)) from
        q.continuous.comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd))) 0 1⟩
  map_add' q w := by
    apply ContinuousMap.ext
    intro z
    change (∫ t in (0 : ℝ)..1, q (z, projIcc 0 1 zero_le_one t) +
      w (z, projIcc 0 1 zero_le_one t)) = _
    refine intervalIntegral.integral_add ?_ ?_
    · exact (q.continuous.comp (continuous_const.prodMk continuous_projIcc)).intervalIntegrable _ _
    · exact (w.continuous.comp (continuous_const.prodMk continuous_projIcc)).intervalIntegrable _ _
  map_smul' c q := by
    apply ContinuousMap.ext
    intro z
    change (∫ t in (0 : ℝ)..1, c • q (z, projIcc 0 1 zero_le_one t)) =
      c • (∫ t in (0 : ℝ)..1, q (z, projIcc 0 1 zero_le_one t))
    exact intervalIntegral.integral_smul c _

def originalUnitTimeBochnerRead : C(D × I, ℝ) →L[ℝ] C(D, ℝ) :=
  originalUnitTimeBochnerReadLinear.mkContinuous 1 fun q => by
    rw [one_mul]
    apply (ContinuousMap.norm_le _ (norm_nonneg q)).2
    intro z
    change ‖∫ t in (0 : ℝ)..1, q (z, projIcc 0 1 zero_le_one t)‖ ≤ ‖q‖
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := (1 : ℝ)) (f := fun t => q (z, projIcc 0 1 zero_le_one t))
      (fun t _ => q.norm_coe_le_norm (z,projIcc 0 1 zero_le_one t))
    simpa only [sub_zero, abs_one, mul_one] using h

@[simp] theorem originalUnitTimeBochnerRead_apply (q : C(D × I, ℝ)) (z : D) :
    originalUnitTimeBochnerRead q z =
      ∫ t in (0 : ℝ)..1, q (z, projIcc 0 1 zero_le_one t) := rfl

theorem the_original_unit_interval_reader_has_its_actual_Bochner_norm :
  ∀ {D : Type} [TopologicalSpace D] [CompactSpace D],
    ‖(originalUnitTimeBochnerRead : C(D × I, ℝ) →L[ℝ] C(D, ℝ))‖ ≤ 1 := by
    intro D _ _
    apply (originalUnitTimeBochnerRead : C(D × I, ℝ) →L[ℝ] C(D, ℝ)).opNorm_le_bound zero_le_one
    intro q
    rw [one_mul]
    apply (ContinuousMap.norm_le _ (norm_nonneg q)).2
    intro z
    rw [originalUnitTimeBochnerRead_apply]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := (1 : ℝ)) (f := fun t => q (z, projIcc 0 1 zero_le_one t))
      (fun t _ => q.norm_coe_le_norm (z,projIcc 0 1 zero_le_one t))
    simpa only [sub_zero, abs_one, mul_one] using h

end NativeTimeReader

section ActualAmbientDuhamelSlot

open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113.OriginalSignedNativeTransportDuhamel
open KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedHolonomyAtomHasItsActualBanachDerivative
open unitInterval

private def nativeDuhamelSlotInclusion {m : ℕ} (j : Fin m) :
    Matrix2 →L[ℝ] (Fin m → Matrix2) :=
  ContinuousLinearMap.pi (fun i => if i = j then
    ContinuousLinearMap.id ℝ Matrix2 else 0)

@[simp] private theorem nativeDuhamelSlotInclusion_apply {m : ℕ} (j : Fin m) (B : Matrix2) :
    nativeDuhamelSlotInclusion j B = Pi.single j B := by
  classical
  funext i
  by_cases h : i = j <;> simp [nativeDuhamelSlotInclusion, Pi.single_apply, h]

private theorem nativeTupleRead_split {m : ℕ} (d : (Fin m → Matrix2) →L[ℝ] ℝ)
    (B : Fin m → Matrix2) :
    d B = ∑ j, d (nativeDuhamelSlotInclusion j (B j)) := by
  classical
  simp only [nativeDuhamelSlotInclusion_apply]
  rw [← map_sum]
  congr 1
  funext i
  simp [Finset.sum_apply, Pi.single_apply]

private abbrev AmbientEndpointTimePair (m : ℕ) := (Fin m → Matrix2) × Matrix2

/-- Terminal multiplication with its actual negative chronological sign, at
one slot of the whole native tuple. No splitting of the class function. -/
def nativeAmbientSignedTerminalRead {m : ℕ} (F : AmbientClassFunction m) (j : Fin m)
    (E : Fin m → Matrix2) : Matrix2 →L[ℝ] ℝ :=
  (fderiv ℝ F.scalar E).comp
    ((nativeDuhamelSlotInclusion j).comp (-(matrixLeftMultiplication (E j))))

/-- Exact ambient Duhamel density functional for one genuine slot. -/
def nativeAmbientSignedDuhamelKernel {m : ℕ} (F : AmbientClassFunction m) (j : Fin m)
    (p : AmbientEndpointTimePair m) : Matrix2 →L[ℝ] ℝ :=
  (nativeAmbientSignedTerminalRead F j p.1).comp
    ((matrixLeftMultiplication ((p.2)ᴴ)).comp (matrixLeftMultiplication.flip p.2))

theorem the_actual_signed_endpoint_slot_is_its_same_time_kernel_integral :
  ∀ {m : ℕ} (F : AmbientClassFunction m) (j : Fin m) (E : Fin m → Matrix2)
    (B X : MatrixTimePath) (hB : ∀ t, B t ∈ su2)
    (hE : E j = actualCompactTransport B hB (1 : I)),
    (fderiv ℝ F.scalar E) (nativeDuhamelSlotInclusion j (actualSignedEndpointDuhamel B hB X)) =
      ∫ t in (0 : ℝ)..1, nativeAmbientSignedDuhamelKernel F j
        (E,actualCompactTransport B hB (projIcc 0 1 zero_le_one t))
        (matrixTimeExtend X t) := by
  intro m F j E B X hB hE
  let U := actualCompactTransport B hB
  let Q := actualOrderedInsertion (actualCompactTransportAdjoint B hB) U X
  let D := nativeAmbientSignedTerminalRead F j E
  have hDe (Y : Matrix2) :
      D Y = (fderiv ℝ F.scalar E) (nativeDuhamelSlotInclusion j (-(U (1 : I) * Y))) := by
    simp only [D,nativeAmbientSignedTerminalRead,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.neg_apply,matrixLeftMultiplication_apply]
    rw [hE]
  calc
    _ = D (matrixTimePrimitive Q (1 : I)) := by
      rw [hDe,actualSignedEndpointDuhamel_apply]
    _ = ∫ t in (0 : ℝ)..1, D (matrixTimeExtend Q t) := by
      rw [matrixTimePrimitive_apply]
      exact (D.intervalIntegral_comp_comm ((matrixTimeExtend Q).continuous.intervalIntegrable
        (0 : ℝ) 1)).symm
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t ht
      change D (Q (projIcc 0 1 zero_le_one t)) = _
      rw [show Q (projIcc 0 1 zero_le_one t) =
        (U (projIcc 0 1 zero_le_one t))ᴴ *
          (X (projIcc 0 1 zero_le_one t) * U (projIcc 0 1 zero_le_one t)) by
        rw [actualOrderedInsertion_apply,mul_assoc]; rfl]
      rfl

end ActualAmbientDuhamelSlot

section SameOriginalCoreDirection
open FloerPerturbations
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedHolonomyAtomHasItsActualBanachDerivative
open unitInterval

/-- The direction matrix at the exact high core point comes from the linear
part of the same certified affine coefficient, not a second coefficient map. -/
theorem the_same_certified_affine_path_reads_its_original_high_core_direction :
  ∀ (s : TargetSetup) (g : IntrinsicGenerator s.x.representative)
    (hν : 0 < (s.degree : ℝ))
    (L : Fin g.arity → s.BanachSpace →L[ℝ] C(ClosedAtomDisk × I,Matrix2))
    (hCore : ∀ (a : NativeCore s) j z,
      actualCompletedDiskCoefficient s.degree s.exponent hν (targetReference s.x)
        s.order g L (nativeJ s a) j z =
      actualOriginalDiskCurve s.x.representative g
        (coreConnection (targetReference s.x) a.val) j z)
    (b : NativeCore s) (j : Fin g.arity) (z : ClosedAtomDisk),
    actualAtomDiskSlice z (L j (nativeJ s b)) =
      actualOriginalDiskCurve s.x.representative g (nativeLinearVariation b.val) j z := by
  intro s g hν L hCore b j z
  apply ContinuousMap.ext
  intro t
  have h := congrArg (fun V : MatrixTimePath => V t) (hCore b j z)
  change actualOriginalDiskCurve s.x.representative g (targetReference s.x) j z t +
      actualAtomDiskSlice z (L j (nativeJ s b)) t =
    actualOriginalDiskCurve s.x.representative g
      (coreConnection (targetReference s.x) b.val) j z t at h
  have hSplit : actualOriginalDiskCurve s.x.representative g
      (coreConnection (targetReference s.x) b.val) j z t =
    actualOriginalDiskCurve s.x.representative g (targetReference s.x) j z t +
      actualOriginalDiskCurve s.x.representative g (nativeLinearVariation b.val) j z t := rfl
  exact add_left_cancel (h.trans hSplit)

end SameOriginalCoreDirection

end KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomHasItsActualSmoothPhysicalHilbertGradient

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomHasItsActualSmoothPhysicalHilbertGradient
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped InnerProductSpace

private abbrev ExactPhysicalTangent (s : TargetSetup) :=
  L2Tangent s.x.representative s.degree s.exponent s.degree_ne_zero (targetReference s.x) s.order

private abbrev ActualFixedPhysicalH (s : TargetSetup) := FixedCone.H s.x.representative (s.degree : ℝ)

def exactPhysicalZ (s : TargetSetup) : s.BanachSpace →L[ℝ] ActualFixedPhysicalH s :=
  physicalZeroJet s.x.representative s.degree s.exponent s.degree_ne_zero
    (targetReference s.x) s.order

def exactPhysicalTangentInclusion (s : TargetSetup) :
    ExactPhysicalTangent s →L[ℝ] ActualFixedPhysicalH s :=
  (l2TangentSubmodule s.x.representative s.degree s.exponent s.degree_ne_zero
    (targetReference s.x) s.order).subtypeL

def exactPhysicalRieszDual (s : TargetSetup) :
    ActualFixedPhysicalH s →L[ℝ] (ActualFixedPhysicalH s →L[ℝ] ℝ) :=
  innerSL ℝ

def exactPhysicalPostcomposeZeroJet (s : TargetSetup) :
    (ActualFixedPhysicalH s →L[ℝ] ℝ) →L[ℝ] (s.BanachSpace →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ s.BanachSpace (ActualFixedPhysicalH s) ℝ).flip (exactPhysicalZ s)

def exactPhysicalPairingCLM (s : TargetSetup) :
    ExactPhysicalTangent s →L[ℝ] (s.BanachSpace →L[ℝ] ℝ) :=
  (exactPhysicalPostcomposeZeroJet s).comp
    ((exactPhysicalRieszDual s).comp (exactPhysicalTangentInclusion s))

@[simp] theorem exactPhysicalPairingCLM_apply (s : TargetSetup) (v : ExactPhysicalTangent s) :
    exactPhysicalPairingCLM s v =
      gradientDifferential s.x.representative s.degree s.exponent s.degree_ne_zero
        (targetReference s.x) s.order v := rfl

theorem the_separately_typed_native_pairing_reads_its_true_physical_zero_jet :
  ∀ (s : TargetSetup) (v : ExactPhysicalTangent s) (d : s.BanachSpace),
    exactPhysicalPairingCLM s v = gradientDifferential s.x.representative s.degree s.exponent
      s.degree_ne_zero (targetReference s.x) s.order v ∧
    exactPhysicalPairingCLM s v d =
      ⟪(v : FixedCone.H s.x.representative (s.degree : ℝ)),
        physicalZeroJet s.x.representative s.degree s.exponent s.degree_ne_zero
          (targetReference s.x) s.order d⟫_ℝ := by
  intro s v d
  exact ⟨rfl,rfl⟩
end KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomHasItsActualSmoothPhysicalHilbertGradient

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomHasItsActualSmoothPhysicalHilbertGradient
open scoped InnerProductSpace
section BoundedLinearRieszFromFixedTypedReads
set_option synthInstance.maxHeartbeats 70000
set_option backward.isDefEq.respectTransparency false
open private originalHighZeroJetNaturallySuppliesItsRiesz from
  KnotHolonomy.ProofExecution20261113.OriginalTargetHighPhysicalZeroJetCarriesItsActualBoundaryRieszGradient

theorem the_original_zero_jet_supplies_the_actual_bounded_linear_Riesz_reader :
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : TargetSetup) (D : E →L[ℝ] (s.BanachSpace →L[ℝ] ℝ)) (C : ℝ), 0 ≤ C →
    (∀ a b, ‖D a b‖ ≤ (C * ‖a‖) * ‖exactPhysicalZ s b‖) →
    ∃ T : E →L[ℝ] ExactPhysicalTangent s,
      (∀ a, ‖T a‖ ≤ C * ‖a‖) ∧ exactPhysicalPairingCLM s ∘ T = D := by
  intro E _ _ s D C hC hD
  classical
  let U := ExactPhysicalTangent s
  let Q : U →L[ℝ] (s.BanachSpace →L[ℝ] ℝ) := exactPhysicalPairingCLM s
  have hE (a : E) : ∃ W : U, ‖W‖ ≤ C * ‖a‖ ∧ Q W = D a ∧
      ∀ V : U, Q V = D a → V = W := by
    obtain ⟨W,hNorm,hGrad,hUnique⟩ :=
      originalHighZeroJetNaturallySuppliesItsRiesz s (D a) (C * ‖a‖)
        (mul_nonneg hC (norm_nonneg a)) (hD a)
    refine ⟨W,hNorm, (exactPhysicalPairingCLM_apply s W).trans hGrad, ?_⟩
    intro V hV
    exact hUnique V ((exactPhysicalPairingCLM_apply s V).symm.trans hV)
  choose W hW hRead hOnly using hE
  let L : E →ₗ[ℝ] U :=
    { toFun := W
      map_add' := fun a b => (hOnly (a+b) (W a+W b)
        (by simp only [map_add,hRead])).symm
      map_smul' := fun c a => (hOnly (c • a) (c • W a)
        (by simp only [map_smul,hRead])).symm }
  have hL (a : E) : ‖L a‖ ≤ C * ‖a‖ := hW a
  let B : E →L[ℝ] U := L.mkContinuous C hL
  refine ⟨B,?_ ,?_⟩
  · intro a
    exact hW a
  · funext a
    exact hRead a

/-- Do the ordinary composition on fixed typed normed spaces before
specializing to the dependent physical tangent and high completed model. -/
private theorem fderiv_reads_through_the_fixed_postcomposition
    {X U V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (G : X → U) (Q : U →L[ℝ] V) (x : X) (hG : DifferentiableAt ℝ G x) :
    fderiv ℝ ((Q : U → V) ∘ G) x = Q.comp (fderiv ℝ G x) := by
  have houter : DifferentiableAt ℝ (Q : U → V) (G x) := Q.differentiableAt
  have h := fderiv_comp (f := G) (g := (Q : U → V)) x houter hG
  simpa only [ContinuousLinearMap.fderiv] using h

theorem the_same_native_high_derivative_reads_one_actual_physical_zero_jet :
  ∀ (s : TargetSetup) (φ : s.BanachSpace → ℝ)
    (G : s.BanachSpace → ExactPhysicalTangent s),
    Differentiable ℝ G →
    (∀ u, HasFDerivAt φ (exactPhysicalPairingCLM s (G u)) u) →
    ∀ x h v : s.BanachSpace,
      ⟪(fderiv ℝ G x h : FixedCone.H s.x.representative (s.degree : ℝ)),exactPhysicalZ s v⟫_ℝ =
        fderiv ℝ (fderiv ℝ φ) x h v := by
  intro s φ G hG hD x h v
  let X := s.BanachSpace
  let U := ExactPhysicalTangent s
  let V := X →L[ℝ] ℝ
  let Q : U →L[ℝ] V := exactPhysicalPairingCLM s
  have hEq : Q ∘ G = fderiv ℝ φ := funext fun u => (hD u).fderiv.symm
  have hcmp : fderiv ℝ (Q ∘ G) x = Q.comp (fderiv ℝ G x) :=
    fderiv_reads_through_the_fixed_postcomposition (X := X) (U := U) (V := V)
      (show X → U from G) (show U →L[ℝ] V from Q) (show X from x) (hG x)
  rw [hEq] at hcmp
  exact (congrArg (fun L : X →L[ℝ] V => L h v) hcmp).symm

end BoundedLinearRieszFromFixedTypedReads
end KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomHasItsActualSmoothPhysicalHilbertGradient

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomHasItsActualSmoothPhysicalHilbertGradient
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
section ActualSignedTimeKernelReader
set_option synthInstance.maxHeartbeats 210000
set_option backward.isDefEq.respectTransparency false
open unitInterval
open KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomsAndFinitePerturbationsAreBanachSmooth
open KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedHolonomyAtomHasItsActualBanachDerivative
open private actualClosedAtomDisk_compact from
  KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomsAndFinitePerturbationsAreBanachSmooth
attribute [local instance] actualClosedAtomDisk_compact

private abbrev ActualAtomSpace := ClosedAtomDisk × I
private abbrev ActualDualSlotField := C(ActualAtomSpace, Matrix2 →L[ℝ] ℝ)

/-- No new volume or scalar density: the existing original signed disk reader
samples the Bochner time integral and the actual bounded high coefficient. -/
def actualSignedTimeKernelSlotRead {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (rho : ClosedAtomDisk → ℝ) (hρ : Continuous rho)
    (L : X →L[ℝ] C(ActualAtomSpace,Matrix2)) :
    ActualDualSlotField →L[ℝ] (X →L[ℝ] ℝ) :=
  let T := (originalSignedDiskIntegralCLM rho hρ).comp originalUnitTimeBochnerRead
  (((ContinuousLinearMap.compL ℝ X C(ActualAtomSpace,Matrix2) ℝ).flip L).comp
    ((ContinuousLinearMap.compL ℝ C(ActualAtomSpace,Matrix2) C(ActualAtomSpace,ℝ) ℝ) T)).comp
     (compactPointwiseApplyCLM (T := ActualAtomSpace) (E := Matrix2) (F := ℝ))

@[simp] theorem actualSignedTimeKernelSlotRead_apply {X : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (rho : ClosedAtomDisk → ℝ) (hρ : Continuous rho)
    (L : X →L[ℝ] C(ActualAtomSpace,Matrix2))
    (a : ActualDualSlotField) (b : X) :
    actualSignedTimeKernelSlotRead rho hρ L a b =
      originalSignedDiskIntegralCLM rho hρ
        (originalUnitTimeBochnerRead (compactPointwiseApplyCLM a (L b))) := rfl

def actualSignedTimeKernelRead {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ}
    (rho : ClosedAtomDisk → ℝ) (hρ : Continuous rho)
    (L : Fin m → X →L[ℝ] C(ActualAtomSpace,Matrix2)) :
    (Fin m → ActualDualSlotField) →L[ℝ] (X →L[ℝ] ℝ) :=
  ∑ j : Fin m, (actualSignedTimeKernelSlotRead rho hρ (L j)).comp
    (ContinuousLinearMap.proj j : (Fin m → ActualDualSlotField) →L[ℝ] ActualDualSlotField)

theorem actualSignedTimeKernelRead_apply :
  ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ}
    (rho : ClosedAtomDisk → ℝ) (hρ : Continuous rho)
    (L : Fin m → X →L[ℝ] C(ActualAtomSpace,Matrix2))
    (a : Fin m → ActualDualSlotField) (b : X),
    actualSignedTimeKernelRead rho hρ L a b =
      ∑ j, originalSignedDiskIntegralCLM rho hρ
        (originalUnitTimeBochnerRead (compactPointwiseApplyCLM (a j) (L j b))) := by
  intro X _ _ m rho hρ L a b
  unfold actualSignedTimeKernelRead
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, actualSignedTimeKernelSlotRead_apply]

end ActualSignedTimeKernelReader
section AmbientSlotSmoothByFixedTypedOperators
open FloerPerturbations
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedSecondVariation
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualAmbientClassDerivative

private theorem smooth_three_actual_bounded_slot_compositions
    {Z M Y : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : M →L[ℝ] Y)
    (A B R : Z → M →L[ℝ] M) (D : Z → Y →L[ℝ] ℝ)
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (hR : ContDiff ℝ ∞ R)
    (hD : ContDiff ℝ ∞ D) :
    ContDiff ℝ ∞ (fun z : Z => ((D z).comp (S.comp (R z))).comp ((A z).comp (B z))) := by
  have hS : ContDiff ℝ ∞ (fun z : Z => S.comp (R z)) := contDiff_const.clm_comp hR
  have hDR : ContDiff ℝ ∞ (fun z : Z => (D z).comp (S.comp (R z))) := hD.clm_comp hS
  have hAB : ContDiff ℝ ∞ (fun z : Z => (A z).comp (B z)) := hA.clm_comp hB
  exact hDR.clm_comp hAB

/- All smooth operations are on the fixed ambient real spaces with explicit
projection and operator types. The earlier whole-body whnf is not replayed. -/
set_option maxHeartbeats 920000 in
theorem the_actual_ambient_duhamel_slot_is_banach_smooth :
  ∀ {m : ℕ} (F : AmbientClassFunction m) (j : Fin m),
    ContDiff ℝ ∞ (nativeAmbientSignedDuhamelKernel F j) := by
  intro m F j
  let H := Fin m → Matrix2
  let Z := H × Matrix2
  let P : Z →L[ℝ] H := ContinuousLinearMap.fst ℝ H Matrix2
  let Q : Z →L[ℝ] Matrix2 := ContinuousLinearMap.snd ℝ H Matrix2
  let J : H →L[ℝ] Matrix2 := ContinuousLinearMap.proj j
  let Adv : Matrix2 →L[ℝ] (Matrix2 →L[ℝ] Matrix2) := matrixLeftMultiplication
  let Rev : Matrix2 →L[ℝ] (Matrix2 →L[ℝ] Matrix2) := Adv.flip
  let A : Z → Matrix2 →L[ℝ] Matrix2 := fun p => Adv ((Q p)ᴴ)
  let B : Z → Matrix2 →L[ℝ] Matrix2 := Rev ∘ Q
  let R : Z → Matrix2 →L[ℝ] Matrix2 := fun p => -(Adv (J (P p)))
  let D : Z → H →L[ℝ] ℝ := fderiv ℝ F.scalar ∘ P
  have hAdj : ContDiff ℝ ∞ (fun p : Z => (Q p)ᴴ) :=
    matrix_conjTranspose_contDiff.comp Q.contDiff
  have hA : ContDiff ℝ ∞ A := Adv.contDiff.comp hAdj
  have hB : ContDiff ℝ ∞ B := Rev.contDiff.comp Q.contDiff
  have hR : ContDiff ℝ ∞ R :=
    (Adv.contDiff.comp ((J.comp P).contDiff)).neg
  have hF : ContDiff ℝ ∞ (fderiv ℝ F.scalar) :=
    (contDiff_infty_iff_fderiv.mp F.smooth).2
  have hD : ContDiff ℝ ∞ D := hF.comp P.contDiff
  exact smooth_three_actual_bounded_slot_compositions (nativeDuhamelSlotInclusion j)
    A B R D hA hB hR hD

end AmbientSlotSmoothByFixedTypedOperators

end KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomHasItsActualSmoothPhysicalHilbertGradient

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomHasItsActualSmoothPhysicalHilbertGradient
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

section CompactDualPostcompositionBudgets
open KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomsAndFinitePerturbationsAreBanachSmooth
variable {D X Z Y V : Type} [TopologicalSpace D] [CompactSpace D]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]

set_option maxHeartbeats 420000 in
theorem the_original_compact_dual_field_has_its_uniform_all_order_postcomposition_bound
    (E : X → C(D,Z)) (hE : ContDiff ℝ ∞ E)
    (B : ℕ → ℝ) (hB : ∀ r, 0 ≤ B r)
    (hEbd : ∀ r u, ‖iteratedFDeriv ℝ r E u‖ ≤ B r)
    (he : ∀ u z, ‖E u z‖ ≤ 1)
    (f : Z → Y) (hf : ContDiff ℝ ∞ f)
    (Q : C(D,Y) →L[ℝ] V) (d : ℕ) :
    ∃ b : ℝ, 0 ≤ b ∧
      ∀ u : X,
      ‖iteratedFDeriv ℝ d (Q ∘ compactPostcomposeMap f hf.continuous ∘ E) u‖ ≤ b := by
  let ev (z : D) : C(D,Z) →L[ℝ] Z := ContinuousMap.evalCLM ℝ z
  have hev (z : D) (v : C(D,Z)) : ‖ev z v‖ ≤ (1 : ℝ) * ‖v‖ := by
    rw [one_mul]
    exact v.norm_coe_le_norm z
  have hEz (z : D) : ContDiff ℝ ∞ (fun u => E u z) :=
    (ev z).contDiff.comp hE
  have hEzbd (r : ℕ) (u : X) (z : D) :
      ‖iteratedFDeriv ℝ r (fun v => E v z) u‖ ≤ B r := by
    change ‖iteratedFDeriv ℝ r (ev z ∘ E) u‖ ≤ B r
    have he' := (ev z).norm_iteratedFDeriv_comp_left (x := u) hE.contDiffAt (n := r) (by simp)
    have hn : ‖ev z‖ ≤ 1 := (ev z).opNorm_le_bound zero_le_one (hev z)
    exact he'.trans ((mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans
      (by simpa only [one_mul] using hEbd r u))
  letI : ProperSpace Z := FiniteDimensional.proper ℝ Z
  let W : Set Z := Metric.closedBall 0 1
  have hW : IsCompact W := isCompact_closedBall _ _
  have hWne : W.Nonempty := ⟨0,Metric.mem_closedBall_self zero_le_one⟩
  have hUnit (u : X) (z : D) : E u z ∈ W := by
    simpa only [W, Metric.mem_closedBall, dist_zero_right] using he u z
  have hClass (r : ℕ) : ∃ a : ℝ, 0 ≤ a ∧ ∀ x ∈ W, ‖iteratedFDeriv ℝ r f x‖ ≤ a := by
    obtain ⟨p,hp,hmax⟩ := hW.exists_isMaxOn hWne
      (hf.continuous_iteratedFDeriv (m := r) (by simp)).norm.continuousOn
    exact ⟨‖iteratedFDeriv ℝ r f p‖,norm_nonneg _,fun x hx => hmax hx⟩
  choose c hc0 hc using hClass
  let C : ℝ := ∑ r ∈ Finset.range (d+1), c r
  let A : ℝ := 1 + ∑ r ∈ Finset.range (d+1), B r
  have hC : 0 ≤ C := Finset.sum_nonneg (fun r _ => hc0 r)
  have hA : 1 ≤ A := by
    have h := Finset.sum_nonneg (s := Finset.range (d+1)) (fun r _ => hB r)
    dsimp only [A]; linarith
  have hCbd (r : ℕ) (hr : r ≤ d) : c r ≤ C :=
    Finset.single_le_sum (fun j _ => hc0 j) (Finset.mem_range_succ_iff.mpr hr)
  have hAbd (r : ℕ) (hr : r ≤ d) : B r ≤ A := by
    have h : B r ≤ ∑ j ∈ Finset.range (d+1), B j :=
      Finset.single_le_sum (fun j _ => hB j) (Finset.mem_range_succ_iff.mpr hr)
    dsimp only [A]; linarith
  let J : C(D,Z) → C(D,Y) := compactPostcomposeMap f hf.continuous
  let G : X → C(D,Y) := J ∘ E
  have hG : ContDiff ℝ ∞ G :=
    (the_actual_compact_field_postcomposition_is_banach_smooth (T := D) f hf).1.comp hE
  have hGbd (u : X) : ‖iteratedFDeriv ℝ d G u‖ ≤ (d.factorial : ℝ) * C * A^d := by
    let M := (d.factorial : ℝ) * C * A^d
    let L := iteratedFDeriv ℝ d G u
    have hM : 0 ≤ M := by dsimp only [M]; positivity
    change ‖L‖ ≤ M
    refine ContinuousMultilinearMap.opNorm_le_bound hM fun w => ?_
    apply (ContinuousMap.norm_le (L w) (show 0 ≤ M * ∏ j, ‖w j‖ by positivity)).2
    intro z
    let e : C(D,Y) →L[ℝ] Y := ContinuousMap.evalCLM ℝ z
    have hh := e.iteratedFDeriv_comp_left (x := u) hG.contDiffAt (i := d) (by simp)
    have hRead : (L w) z = iteratedFDeriv ℝ d (f ∘ fun v => E v z) u w := by
      have hT : e ∘ G = f ∘ fun v => E v z := rfl
      rw [hT] at hh
      exact (congrArg (fun O : X [×d]→L[ℝ] Y => O w) hh).symm
    have hb : ‖iteratedFDeriv ℝ d (f ∘ fun v => E v z) u‖ ≤ M := by
      apply norm_iteratedFDeriv_comp_le hf (hEz z) (by simp) u
      · exact fun j hj => (hc j (E u z) (hUnit u z)).trans (hCbd j hj)
      · intro j hj hd
        refine (hEzbd j u z).trans ((hAbd j hd).trans ?_)
        simpa only [pow_one] using pow_le_pow_right₀ hA hj
    rw [hRead]
    exact ((iteratedFDeriv ℝ d (f ∘ fun v => E v z) u).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right hb (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  refine ⟨‖Q‖ * ((d.factorial : ℝ) * C * A^d), by positivity, ?_⟩
  intro u
  change ‖iteratedFDeriv ℝ d (Q ∘ G) u‖ ≤ _
  exact (Q.norm_iteratedFDeriv_comp_left (x := u) hG.contDiffAt (n := d) (by simp)).trans
    (mul_le_mul_of_nonneg_left (hGbd u) (norm_nonneg Q))

end CompactDualPostcompositionBudgets

section ActualJointEndpointTimeField

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped unitInterval
open unitInterval
open FloerPerturbations
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryDiskTransportHasItsActualBanachSmoothness
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyCatalogueHasItsActualBanachSmoothness
open KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedHolonomyAtomHasItsActualBanachDerivative
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedSecondVariation
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualAmbientClassDerivative
open KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomsAndFinitePerturbationsAreBanachSmooth
open KnotHolonomy.ProofExecution20261113.OriginalSignedNativeTransportDuhamel
open private nativeClosedAtomDiskCompact nativeCompletedTransportField_norm_le nativeDiskEndomorphismHasItsActualOpNorm from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryDiskTransportHasItsActualBanachSmoothness
open private iterated_finite_joint_read_norm_le from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyCatalogueHasItsActualBanachSmoothness
attribute [local instance] nativeClosedAtomDiskCompact nativeDiskEndomorphismHasItsActualOpNorm

/-- Reading all actual terminal holonomies together and one full time path
is a fixed bounded operator on the same disk-wide transport. -/
private def nativeJointEndpointTimeLinear {m : ℕ} (j : Fin m) :
    (Fin m → NativeDiskTransportField) →ₗ[ℝ] C(ActualAtomSpace, AmbientEndpointTimePair m) where
  toFun U :=
    ⟨fun p => (fun i => U i p.1 (1 : I), U j p.1 p.2), by
      have hEnd : Continuous (fun p : ActualAtomSpace => fun i => U i p.1 (1 : I)) :=
        continuous_pi fun i => (continuous_eval_const (1 : I)).comp ((U i).continuous.comp continuous_fst)
      have hTime : Continuous (fun p : ActualAtomSpace => U j p.1 p.2) :=
        continuous_eval.comp (((U j).continuous.comp continuous_fst).prodMk continuous_snd)
      exact hEnd.prodMk hTime⟩
  map_add' U V := by
    apply ContinuousMap.ext
    intro p
    apply Prod.ext
    · funext i; rfl
    · rfl
  map_smul' c U := by
    apply ContinuousMap.ext
    intro p
    apply Prod.ext
    · funext i; rfl
    · rfl

private theorem nativeJointEndpointTimeLinear_bound {m : ℕ} (j : Fin m)
    (U : Fin m → NativeDiskTransportField) :
    ‖nativeJointEndpointTimeLinear j U‖ ≤ ‖U‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg U)).2
  intro p
  have hEnd : ‖fun i : Fin m => U i p.1 (1 : I)‖ ≤ ‖U‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg U)).2
    intro i
    exact ((((U i p.1).norm_coe_le_norm (1 : I)).trans
      ((U i).norm_coe_le_norm p.1)).trans (norm_le_pi_norm U i))
  have hTime : ‖U j p.1 p.2‖ ≤ ‖U‖ :=
    (((U j p.1).norm_coe_le_norm p.2).trans ((U j).norm_coe_le_norm p.1)).trans
      (norm_le_pi_norm U j)
  exact max_le hEnd hTime

def nativeJointEndpointTimeRead {m : ℕ} (j : Fin m) :
    (Fin m → NativeDiskTransportField) →L[ℝ] C(ActualAtomSpace, AmbientEndpointTimePair m) where
  toLinearMap := nativeJointEndpointTimeLinear j
  cont := by
    change Continuous (fun U : Fin m → NativeDiskTransportField => nativeJointEndpointTimeLinear j U)
    apply ContinuousMap.continuous_of_continuous_uncurry
    let P := (Fin m → NativeDiskTransportField) × ActualAtomSpace
    change Continuous (fun p : P =>
      (fun i : Fin m => p.1 i p.2.1 (1 : I), p.1 j p.2.1 p.2.2))
    have hZ : Continuous (fun p : P => p.2.1) := continuous_fst.comp continuous_snd
    have hT : Continuous (fun p : P => p.2.2) := continuous_snd.comp continuous_snd
    have hAt (i : Fin m) : Continuous (fun p : P => p.1 i) :=
      (continuous_apply i).comp continuous_fst
    have hSlice (i : Fin m) : Continuous (fun p : P => p.1 i p.2.1) :=
      continuous_eval.comp ((hAt i).prodMk hZ)
    have hEnd : Continuous (fun p : P => fun i : Fin m => p.1 i p.2.1 (1 : I)) :=
      continuous_pi fun i => (continuous_eval_const (1 : I)).comp (hSlice i)
    have hTime : Continuous (fun p : P => p.1 j p.2.1 p.2.2) :=
      continuous_eval.comp ((hSlice j).prodMk hT)
    exact hEnd.prodMk hTime

@[simp] theorem nativeJointEndpointTimeRead_apply {m : ℕ} (j : Fin m)
    (U : Fin m → NativeDiskTransportField) (z : ClosedAtomDisk) (t : I) :
    nativeJointEndpointTimeRead j U (z,t) = (fun i => U i z (1 : I),U j z t) := rfl

private theorem nativeJointEndpointTimeRead_bound {m : ℕ} (j : Fin m)
    (U : Fin m → NativeDiskTransportField) :
    ‖nativeJointEndpointTimeRead j U‖ ≤ ‖U‖ :=
  nativeJointEndpointTimeLinear_bound j U

/-- Use the exact actual setup in ordinary binders: no local macro
captures a section implementation name in a dependent binder. -/
def nativeActualSignedKernel (s : TargetSetup) (g : IntrinsicGenerator s.x.representative)
    (hn : 0 < (s.degree : ℝ))
    (L : Fin g.arity → s.BanachSpace →L[ℝ] C(ActualAtomSpace,Matrix2))
    (hSu : ∀ (u : s.BanachSpace) j z t,
      actualCompletedDiskCoefficient s.degree s.exponent hn (targetReference s.x)
        s.order g L u j z t ∈ su2)
    (hBc : ∀ (u : s.BanachSpace) j,
      Continuous (actualCompletedDiskCoefficient s.degree s.exponent hn (targetReference s.x)
        s.order g L u j))
    (F : AmbientClassFunction g.arity) :
    s.BanachSpace → Fin g.arity → ActualDualSlotField := fun u j =>
  compactPostcomposeMap (nativeAmbientSignedDuhamelKernel F j)
    (the_actual_ambient_duhamel_slot_is_banach_smooth F j).continuous
    (nativeJointEndpointTimeRead j
      (nativeCompletedTransportField s.x.representative s.degree s.exponent hn
        (targetReference s.x) s.order g L hSu hBc u))

end ActualJointEndpointTimeField

section GenuineNativeKernelAllOrder

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped unitInterval
open unitInterval
open FloerPerturbations
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryDiskTransportHasItsActualBanachSmoothness
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyCatalogueHasItsActualBanachSmoothness
open KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedHolonomyAtomHasItsActualBanachDerivative
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedSecondVariation
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualAmbientClassDerivative
open KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomsAndFinitePerturbationsAreBanachSmooth
open KnotHolonomy.ProofExecution20261113.OriginalSignedNativeTransportDuhamel
open private nativeClosedAtomDiskCompact nativeCompletedTransportField_norm_le nativeDiskEndomorphismHasItsActualOpNorm from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryDiskTransportHasItsActualBanachSmoothness
open private originalJointPathsAllOrders iterated_finite_joint_read_norm_le from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyCatalogueHasItsActualBanachSmoothness
attribute [local instance] nativeClosedAtomDiskCompact nativeDiskEndomorphismHasItsActualOpNorm


set_option synthInstance.maxHeartbeats 120000
/-- Canonical existing compact sup-norm and finite Pi sup-norm dictionaries,
pinned before the dependent native statement is elaborated. -/
private abbrev actualDualSlotNormedGroup : NormedAddCommGroup ActualDualSlotField :=
  inferInstanceAs (NormedAddCommGroup C(ActualAtomSpace, Matrix2 →L[ℝ] ℝ))

attribute [local instance] actualDualSlotNormedGroup

private abbrev actualDualSlotNormedSpace : NormedSpace ℝ ActualDualSlotField :=
  ContinuousMap.normedSpace

attribute [local instance] actualDualSlotNormedSpace

private abbrev actualDualTupleNormedGroup (m : ℕ) : NormedAddCommGroup (Fin m → ActualDualSlotField) := by
  letI : ∀ _ : Fin m, NormedAddCommGroup ActualDualSlotField := fun _ => actualDualSlotNormedGroup
  exact Pi.normedAddCommGroup

attribute [local instance] actualDualTupleNormedGroup

private abbrev actualDualTupleNormedSpace (m : ℕ) : NormedSpace ℝ (Fin m → ActualDualSlotField) := by
  letI : ∀ _ : Fin m, SeminormedAddCommGroup ActualDualSlotField :=
    fun _ => actualDualSlotNormedGroup.toSeminormedAddCommGroup
  letI : ∀ _ : Fin m, NormedSpace ℝ ActualDualSlotField := fun _ => actualDualSlotNormedSpace
  exact Pi.normedSpace

attribute [local instance] actualDualTupleNormedSpace

/-- Calculus on fixed normed spaces, before instantiating the genuine
dependent disk/transport/physical setup. -/
private theorem fixed_joint_compact_dual_assembly
    {D J X Y Z V : Type} [TopologicalSpace D] [CompactSpace D] [Fintype J]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (H : X → J → C(D,V))
    (U : X → Y) (hU : ContDiff ℝ ∞ U)
    (B : ℕ → ℝ) (hB : ∀ r, 0 ≤ B r)
    (hUbd : ∀ r u, ‖iteratedFDeriv ℝ r U u‖ ≤ B r)
    (P : J → Y →L[ℝ] C(D,Z)) (hP : ∀ j y, ‖P j y‖ ≤ ‖y‖)
    (hUnit : ∀ j u z, ‖P j (U u) z‖ ≤ 1)
    (f : J → Z → V) (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (hExact : ∀ j, (fun u : X => H u j) =
      compactPostcomposeMap (f j) (hf j).continuous ∘ ((P j : Y → C(D,Z)) ∘ U)) :
    ContDiff ℝ ∞ H ∧ ∀ r : ℕ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ u : X, ‖iteratedFDeriv ℝ r H u‖ ≤ M := by
  classical
  letI : ProperSpace Z := FiniteDimensional.proper ℝ Z
  let E (j : J) : X → C(D,Z) := (P j : Y → C(D,Z)) ∘ U
  have hE (j : J) : ContDiff ℝ ∞ (E j) := (P j).contDiff.comp hU
  have hEbd (j : J) (r : ℕ) (u : X) : ‖iteratedFDeriv ℝ r (E j) u‖ ≤ B r := by
    have hn (y : Y) : ‖P j y‖ ≤ (1 : ℝ) * ‖y‖ := by rw [one_mul]; exact hP j y
    have h := iterated_read_norm_le_from_pointwise_CLM U (P j) 1 zero_le_one hn hU r u
    rw [one_mul] at h
    exact h.trans (hUbd r u)
  have hH : ContDiff ℝ ∞ H := contDiff_pi.2 (fun j => by
    rw [hExact j]
    exact (the_actual_compact_field_postcomposition_is_banach_smooth (T := D) (f j) (hf j)).1.comp (hE j))
  refine ⟨hH, ?_⟩
  intro r
  have hSlot (j : J) : ∃ M : ℝ, 0 ≤ M ∧
      ∀ u : X, ‖iteratedFDeriv ℝ r (fun v : X => H v j) u‖ ≤ M := by
    let I₀ : C(D,V) →L[ℝ] C(D,V) := ContinuousLinearMap.id ℝ _
    obtain ⟨M,hM,hbd⟩ :=
      the_original_compact_dual_field_has_its_uniform_all_order_postcomposition_bound
        (E j) (hE j) B hB (hEbd j) (hUnit j) (f j) (hf j) I₀ r
    have he : I₀ ∘ compactPostcomposeMap (f j) (hf j).continuous ∘ E j =
        (fun v : X => H v j) := (hExact j).symm
    rw [he] at hbd
    exact ⟨M,hM,hbd⟩
  choose M hM hBd using hSlot
  exact ⟨∑ j, M j, Finset.sum_nonneg fun j _ => hM j, fun u =>
    iterated_finite_joint_read_norm_le H hH M hM r u (fun j => hBd j u)⟩

set_option maxHeartbeats 1200000 in
theorem the_actual_native_signed_kernel_is_smooth_with_uniform_all_order_budgets :
  ∀ (s : TargetSetup) (g : IntrinsicGenerator s.x.representative) (hn : 0 < (s.degree : ℝ)),
    let X := s.BanachSpace
    let K := s.x.representative
    let n := s.degree
    let e := s.exponent
    let A := targetReference s.x
    let k := s.order
    ∀ (L : Fin g.arity → X →L[ℝ] C(ClosedAtomDisk × I,Matrix2))
      (hSu : ∀ (u : X) j z t, actualCompletedDiskCoefficient n e hn A k g L u j z t ∈ su2)
      (hBc : ∀ (u : X) j, Continuous (actualCompletedDiskCoefficient n e hn A k g L u j))
      (F : AmbientClassFunction g.arity),
      let H := nativeActualSignedKernel s g hn L hSu hBc F
      ContDiff ℝ ∞ H ∧ ∀ r : ℕ, ∃ M : ℝ, 0 ≤ M ∧
        ∀ u : X, ‖iteratedFDeriv ℝ r H u‖ ≤ M := by
  intro s g hn X K n e A k L hSu hBc F H
  classical
  let J := Fin g.arity
  let Y := J → NativeDiskTransportField
  letI : CompleteSpace Y := inferInstanceAs (CompleteSpace (Fin g.arity → NativeDiskTransportField))
  let Z := AmbientEndpointTimePair g.arity
  let V := Matrix2 →L[ℝ] ℝ
  let U : X → Y := nativeCompletedTransportField K n e hn A k g L hSu hBc
  let P (j : J) : Y →L[ℝ] C(ActualAtomSpace,Z) := nativeJointEndpointTimeRead j
  let f (j : J) : Z → V := nativeAmbientSignedDuhamelKernel F j
  have hU : ContDiff ℝ ∞ U := nativeCompletedTransportField_contDiff K n e hn A k g L hSu hBc
  let B (d : ℕ) := ∑ j : J,
    fixedInverseAtIdentityBudget NativeDiskTransportField d * (8 * ‖L j‖)^d
  have hB (d : ℕ) : 0 ≤ B d ∧ ∀ u : X, ‖iteratedFDeriv ℝ d U u‖ ≤ B d :=
    originalJointPathsAllOrders K n e hn A k g L hSu hBc d
  have hP (j : J) (y : Y) : ‖P j y‖ ≤ ‖y‖ := nativeJointEndpointTimeRead_bound j y
  have hN (u : X) : ‖U u‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j =>
    nativeCompletedTransportField_norm_le K n e hn A k g L hSu hBc u j
  have hUnit (j : J) (u : X) (z : ActualAtomSpace) : ‖P j (U u) z‖ ≤ 1 :=
    (((P j (U u)).norm_coe_le_norm z).trans (hP j (U u))).trans (hN u)
  have hf (j : J) : ContDiff ℝ ∞ (f j) := the_actual_ambient_duhamel_slot_is_banach_smooth F j
  have hExact (j : J) : (fun u : X => H u j) =
      compactPostcomposeMap (f j) (hf j).continuous ∘ ((P j : Y → C(ActualAtomSpace,Z)) ∘ U) := rfl
  exact fixed_joint_compact_dual_assembly (D := ActualAtomSpace) (J := J)
    (X := X) (Y := Y) (Z := Z) (V := V)
    H U hU B (fun r => (hB r).1) (fun r => (hB r).2) P hP hUnit f hf hExact

end GenuineNativeKernelAllOrder
end KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomHasItsActualSmoothPhysicalHilbertGradient

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomHasItsActualSmoothPhysicalHilbertGradient
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

section ActualNativeKernelPhysicalBound

set_option synthInstance.maxHeartbeats 210000
set_option backward.isDefEq.respectTransparency false
open unitInterval
open FloerPerturbations
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.ProofExecution20261113.B2825NativeVolterraTimeMassBounds
open KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedHolonomyAtomHasItsActualBanachDerivative
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedSecondVariation
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualAmbientClassDerivative
open KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomsAndFinitePerturbationsAreBanachSmooth
open private actualDiskZeroTrace from
  KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedHolonomyAtomHasItsActualBanachDerivative
open private actualClosedAtomDisk_compact from
  KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomsAndFinitePerturbationsAreBanachSmooth
open private sameDirectionalMass_nonneg nonnegative_holder_real_lp_two from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomHasItsActualPhysicalMixedL2Hessian
attribute [local instance] actualClosedAtomDisk_compact

/-- The actual matrix norm is estimated by the actual left multiplication
operator that defines the original chronological time mass. -/
private theorem physicalMatrixNorm_bounded_by_actual_matrix_action (B : Matrix2) :
    ‖B‖ ≤ ‖matrixLeftMultiplication B‖ * ‖(1 : Matrix2)‖ := by
  simpa only [matrixLeftMultiplication_apply,mul_one] using
    (matrixLeftMultiplication B).le_opNorm (1 : Matrix2)

private theorem originalTimeKernel_bound_on_actual_coefficient_slice
    (a : ActualDualSlotField) (W : C(ActualAtomSpace,Matrix2)) (z : ClosedAtomDisk) :
    ‖originalUnitTimeBochnerRead (compactPointwiseApplyCLM a W) z‖ ≤
      (‖a‖ * ‖(1 : Matrix2)‖) * actualTimeCoefficientMass (matrixMultiplicationPath (actualAtomDiskSlice z W)) := by
  let t₁ (t : ℝ) := projIcc 0 1 zero_le_one t
  let c := ‖a‖ * ‖(1 : Matrix2)‖
  let V := actualAtomDiskSlice z W
  let r (t : ℝ) := a (z,t₁ t) (W (z,t₁ t))
  let m := actualTimeCoefficientNorm (matrixMultiplicationPath V)
  have hc : 0 ≤ c := by positivity
  have ht : Continuous (fun t : ℝ => (z,t₁ t)) :=
    continuous_const.prodMk continuous_projIcc
  have hr : Continuous r := ((a.continuous.comp ht).clm_apply (W.continuous.comp ht))
  have hm : Continuous m := actualTimeCoefficientNorm_continuous _
  have hpt (t : ℝ) : ‖r t‖ ≤ c * m t := by
    have h1 : ‖a (z,t₁ t)‖ ≤ ‖a‖ := a.norm_coe_le_norm _
    have h2 : ‖W (z,t₁ t)‖ ≤ m t * ‖(1 : Matrix2)‖ := by
      change ‖W (z,t₁ t)‖ ≤ ‖matrixLeftMultiplication (W (z,t₁ t))‖ * ‖(1 : Matrix2)‖
      exact physicalMatrixNorm_bounded_by_actual_matrix_action (W (z,t₁ t))
    calc
      _ ≤ ‖a (z,t₁ t)‖ * ‖W (z,t₁ t)‖ := (a (z,t₁ t)).le_opNorm _
      _ ≤ ‖a‖ * (m t * ‖(1 : Matrix2)‖) := mul_le_mul h1 h2 (norm_nonneg (W (z,t₁ t))) (norm_nonneg a)
      _ = _ := by dsimp only [c]; ring
  rw [originalUnitTimeBochnerRead_apply]
  change ‖∫ t in (0 : ℝ)..1, r t‖ ≤ c * actualTimeCoefficientMass (matrixMultiplicationPath V)
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, ‖r t‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, c * m t :=
      intervalIntegral.integral_mono_on zero_le_one (hr.norm.intervalIntegrable _ _)
        ((continuous_const.mul hm).intervalIntegrable _ _) (fun t _ => hpt t)
    _ = _ := by rw [intervalIntegral.integral_const_mul]; rfl

/-- A disk-time kernel is controlled by the original physical L² slot on the
same completed high space, not by a presumed smooth compact gradient. -/
theorem the_actual_signed_time_kernel_read_has_its_native_physical_L2_bound
    (s : TargetSetup) (g : IntrinsicGenerator s.x.representative)
    (hν : 0 < (s.degree : ℝ))
    (L : Fin g.arity → s.BanachSpace →L[ℝ] C(ActualAtomSpace,Matrix2))
    (hCore : ∀ (b : NativeCore s) j z,
      actualCompletedDiskCoefficient s.degree s.exponent hν (targetReference s.x) s.order g L (nativeJ s b) j z =
      actualOriginalDiskCurve s.x.representative g (coreConnection (targetReference s.x) b.val) j z)
    (hρ : Continuous (fun z : ClosedAtomDisk => g.disk_density.density z.val)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (κ : Fin g.arity → ActualDualSlotField) (b : s.BanachSpace),
      ‖actualSignedTimeKernelRead (fun z : ClosedAtomDisk => g.disk_density.density z.val) hρ L κ b‖ ≤
        (C * ‖κ‖) * ‖exactPhysicalZ s b‖ := by
  classical
  let K := s.x.representative
  let A : Set ℂ := Metric.closedBall (0 : ℂ) 1
  let μD := (volume : Measure ℂ).restrict A
  letI : IsFiniteMeasure μD := ⟨by simpa only [μD,Measure.restrict_apply_univ] using
    (isCompact_closedBall (0 : ℂ) 1).measure_lt_top (μ := (volume : Measure ℂ))⟩
  let rho : C(ClosedAtomDisk,ℝ) := ⟨fun z => g.disk_density.density z.val,hρ⟩
  have hOne : MemLp (fun _ : ℂ => (1 : ℝ)) 2 μD := memLp_const _
  let D := (eLpNorm (fun _ : ℂ => (1 : ℝ)) 2 μD).toReal
  choose C hC hMass using the_actual_high_core_time_masses_have_the_same_native_physical_bound s g
  let c (j : Fin g.arity) := ‖rho‖ * ‖(1 : Matrix2)‖ * D * (C j).toReal
  have hc (j : Fin g.arity) : 0 ≤ c j := by dsimp only [c,D]; positivity
  refine ⟨∑ j, c j, Finset.sum_nonneg fun j _ => hc j, ?_⟩
  intro a
  let G := actualSignedTimeKernelRead rho hρ L a
  let M := (∑ j : Fin g.arity, c j) * ‖a‖
  have hBoundCore (b : NativeCore s) : ‖G (nativeJ s b)‖ ≤ M * ‖exactPhysicalZ s (nativeJ s b)‖ := by
    let W := nativeLinearVariation b.val
    let Z := exactPhysicalZ s (nativeJ s b)
    let row (j : Fin g.arity) := originalUnitTimeBochnerRead
      (compactPointwiseApplyCLM (a j) (L j (nativeJ s b))
        : C(ActualAtomSpace,ℝ))
    have hSlot (j : Fin g.arity) :
        ‖originalSignedDiskIntegralCLM rho hρ (row j)‖ ≤ (c j * ‖a‖) * ‖Z‖ := by
      let m := sameOriginalDiskTimeMass K g W j
      let q := actualSignedDiskRow rho (row j)
      let B := ‖rho‖ * ‖a‖ * ‖(1 : Matrix2)‖
      have hB : 0 ≤ B := by dsimp only [B]; positivity
      obtain ⟨hm, hL2⟩ := hMass j b
      have hm0 : ∀ z, 0 ≤ m z := sameDirectionalMass_nonneg K g W j
      have hmi : Integrable m μD := by
        have hProd : Integrable (m * (fun _ : ℂ => (1 : ℝ))) μD := hm.integrable_mul hOne
        have hSame : (m * (fun _ : ℂ => (1 : ℝ))) = m := by
          funext z
          change m z * 1 = m z
          exact mul_one _
        rwa [hSame] at hProd
      have hH : (∫ z, m z ∂μD) ≤ (eLpNorm m 2 μD).toReal * D := by
        simpa only [mul_one] using nonnegative_holder_real_lp_two μD m (fun _ => 1)
          hm hOne hm0 (fun _ => zero_le_one)
      have hmn : (eLpNorm m 2 μD).toReal ≤ (C j).toReal * ‖Z‖ := by
        rw [← ENNReal.toReal_ofReal (norm_nonneg Z),← ENNReal.toReal_mul]
        exact ENNReal.toReal_mono (ENNReal.mul_ne_top (hC j).ne ENNReal.ofReal_ne_top) hL2
      have ht (z : ClosedAtomDisk) : ‖row j z‖ ≤ (‖a‖ * ‖(1 : Matrix2)‖) * m z.val := by
        have h := originalTimeKernel_bound_on_actual_coefficient_slice
          (a j) (L j (nativeJ s b)) z
        rw [the_same_certified_affine_path_reads_its_original_high_core_direction s g hν L hCore b j z] at h
        have hEq : m z.val = actualTimeCoefficientMass (matrixMultiplicationPath
            (actualOriginalDiskCurve K g W j z)) := by
          unfold m sameOriginalDiskTimeMass
          rw [dif_pos z.property]
        have h' := h
        rw [← hEq] at h'
        have hSup : ‖a j‖ ≤ ‖a‖ := norm_le_pi_norm a j
        exact h'.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hSup (norm_nonneg _)) (hm0 z.val))
      have hOn : ∀ᵐ z ∂μD, z ∈ A := ae_restrict_mem Metric.isClosed_closedBall.measurableSet
      have hq : ∀ᵐ z ∂μD, ‖q z‖ ≤ B * m z := by
        filter_upwards [hOn] with z hz
        have hz' : ‖z‖ ≤ 1 := by simpa only [A,Metric.mem_closedBall,dist_zero_right] using hz
        let y : ClosedAtomDisk := ⟨z,hz'⟩
        change ‖actualDiskZeroTrace (fun v => rho v * row j v) z‖ ≤ B * m z
        rw [show actualDiskZeroTrace (fun v => rho v * row j v) z = rho y * row j y from dif_pos hz',norm_mul]
        exact (mul_le_mul (rho.norm_coe_le_norm y) (ht y) (norm_nonneg _) (norm_nonneg _)).trans_eq (by
          dsimp only [B,y]
          ring)
      have hIntEq : (∫ z, q z) = ∫ z, q z ∂μD := by
        have hE : A.indicator q = q := by
          funext z
          by_cases hz : z ∈ A
          · exact indicator_of_mem hz _
          · rw [indicator_of_notMem hz]
            symm
            apply dif_neg
            simpa only [A,Metric.mem_closedBall,dist_zero_right] using hz
        rw [← integral_indicator Metric.isClosed_closedBall.measurableSet,hE]
      rw [originalSignedDiskIntegralCLM_apply]
      change ‖∫ z, q z‖ ≤ _
      rw [hIntEq]
      calc
        _ ≤ ∫ z, B * m z ∂μD := norm_integral_le_of_norm_le (hmi.const_mul B) hq
        _ = B * (∫ z, m z ∂μD) := integral_const_mul _ _
        _ ≤ B * ((eLpNorm m 2 μD).toReal * D) := mul_le_mul_of_nonneg_left hH hB
        _ ≤ B * (((C j).toReal * ‖Z‖) * D) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmn ENNReal.toReal_nonneg) hB
        _ = _ := by dsimp only [B,c]; ring
    rw [show G (nativeJ s b) = ∑ j, originalSignedDiskIntegralCLM rho hρ (row j) from
      actualSignedTimeKernelRead_apply rho hρ L a (nativeJ s b)]
    calc
      _ ≤ ∑ j, ‖originalSignedDiskIntegralCLM rho hρ (row j)‖ := norm_sum_le _ _
      _ ≤ ∑ j, (c j * ‖a‖) * ‖Z‖ := Finset.sum_le_sum fun j _ => hSlot j
      _ = _ := by dsimp only [M,Z]; rw [← Finset.sum_mul,← Finset.sum_mul]
  have hClosed : IsClosed {b : s.BanachSpace | ‖G b‖ ≤ M * ‖exactPhysicalZ s b‖} :=
    isClosed_le G.continuous.norm (continuous_const.mul (exactPhysicalZ s).continuous.norm)
  have hRange : Set.range (nativeJ s) ⊆
      {b : s.BanachSpace | ‖G b‖ ≤ M * ‖exactPhysicalZ s b‖} := by
    rintro _ ⟨b,rfl⟩
    exact hBoundCore b
  intro b
  exact closure_minimal hRange hClosed
    (OriginalTargetChernSimonsHasItsActualBanachCubic.original_target_same_core_has_dense_native_j s b)

end ActualNativeKernelPhysicalBound

end KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomHasItsActualSmoothPhysicalHilbertGradient

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomHasItsActualSmoothPhysicalHilbertGradient
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

section ExactNativeDuhamelAndScalarAssembly

set_option synthInstance.maxHeartbeats 210000
set_option backward.isDefEq.respectTransparency false
open unitInterval
open FloerPerturbations
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryDiskTransportHasItsActualBanachSmoothness
open KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedHolonomyAtomHasItsActualBanachDerivative
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedSecondVariation
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualAmbientClassDerivative
open KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomsAndFinitePerturbationsAreBanachSmooth
open private actualDiskZeroTrace from
  KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedHolonomyAtomHasItsActualBanachDerivative
open KnotHolonomy.ProofExecution20261113.OriginalSignedNativeTransportDuhamel
open private nativeClosedAtomDiskCompact from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryDiskTransportHasItsActualBanachSmoothness
attribute [local instance] nativeClosedAtomDiskCompact


/-- Match the actual first signed Banach Duhamel row at each original disk
parameter with the true unit-time integral of the joint compact kernel. -/
theorem the_original_signed_derivative_row_reads_the_same_true_time_kernel :
  ∀ (s : TargetSetup) (g : IntrinsicGenerator s.x.representative)
    (hn : 0 < (s.degree : ℝ))
    (L : Fin g.arity → s.BanachSpace →L[ℝ] C(ClosedAtomDisk × I,Matrix2))
    (hSu : ∀ (u : s.BanachSpace) j z t,
      actualCompletedDiskCoefficient s.degree s.exponent hn (targetReference s.x)
        s.order g L u j z t ∈ su2)
    (hBc : ∀ (u : s.BanachSpace) j,
      Continuous (actualCompletedDiskCoefficient s.degree s.exponent hn (targetReference s.x)
        s.order g L u j))
    (F : AmbientClassFunction g.arity) (u v : s.BanachSpace) (z : ClosedAtomDisk),
    actualCompletedIntrinsicDerivativeRow s.x.representative s.degree s.exponent hn (targetReference s.x) s.order g L hSu F u z v =
      ∑ j, originalUnitTimeBochnerRead
        (compactPointwiseApplyCLM (nativeActualSignedKernel s g hn L hSu hBc F u j) (L j v)) z := by
  intro s g hn L hSu hBc F u v z
  let E : Fin g.arity → Matrix2 := fun j =>
    (actualCompletedDiskHolonomy s.x.representative s.degree s.exponent hn (targetReference s.x) s.order g L hSu u z j : Matrix2)
  let T := nativeCompletedTransportField s.x.representative s.degree s.exponent hn (targetReference s.x) s.order g L hSu hBc u
  let C (j : Fin g.arity) := actualCompletedDiskCoefficient s.degree s.exponent hn (targetReference s.x) s.order g L u j z
  let W (j : Fin g.arity) := actualAtomDiskSlice z (L j v)
  let d₀ := fderiv ℝ F.scalar E
  let D (j : Fin g.arity) := actualSignedEndpointDuhamel (C j) (hSu u j z) (W j)
  have hEnd (i : Fin g.arity) : E i = actualCompactTransport (C i) (hSu u i z) (1 : I) := rfl
  change d₀ D = _
  rw [nativeTupleRead_split d₀ D]
  apply Finset.sum_congr rfl
  intro j _
  have hh := the_actual_signed_endpoint_slot_is_its_same_time_kernel_integral F j E
    (C j) (W j) (hSu u j z) (hEnd j)
  rw [hh,originalUnitTimeBochnerRead_apply]
  apply intervalIntegral.integral_congr
  intro t _
  let τ := projIcc 0 1 zero_le_one t
  have hE : (fun i => T i z (1 : I)) = E := funext fun i => (hEnd i).symm
  have hNativeEval :
      nativeActualSignedKernel s g hn L hSu hBc F u j (z,τ) =
        nativeAmbientSignedDuhamelKernel F j ((fun i => T i z (1 : I)),T j z τ) := by
    change compactPostcomposeMap (nativeAmbientSignedDuhamelKernel F j)
      (the_actual_ambient_duhamel_slot_is_banach_smooth F j).continuous
      (nativeJointEndpointTimeRead j T) (z,τ) = _
    rw [compactPostcomposeMap_apply,nativeJointEndpointTimeRead_apply]
  change nativeAmbientSignedDuhamelKernel F j
      (E, actualCompactTransport (C j) (hSu u j z) τ) (matrixTimeExtend (W j) t) =
    compactPointwiseApplyCLM (nativeActualSignedKernel s g hn L hSu hBc F u j) (L j v) (z,τ)
  rw [compactPointwiseApplyCLM_apply,hNativeEval,hE]
  all_goals rfl

/-- The fixed existing signed disk CLM - not a new invariant - integrates
the exact original first row. -/
theorem the_original_completed_signed_integral_has_its_same_compact_native_kernel :
  ∀ (s : TargetSetup) (g : IntrinsicGenerator s.x.representative)
    (hn : 0 < (s.degree : ℝ))
    (L : Fin g.arity → s.BanachSpace →L[ℝ] C(ClosedAtomDisk × I,Matrix2))
    (hSu : ∀ (u : s.BanachSpace) j z t,
      actualCompletedDiskCoefficient s.degree s.exponent hn (targetReference s.x)
        s.order g L u j z t ∈ su2)
    (hBc : ∀ (u : s.BanachSpace) j,
      Continuous (actualCompletedDiskCoefficient s.degree s.exponent hn (targetReference s.x)
        s.order g L u j))
    (F : AmbientClassFunction g.arity) (u v : s.BanachSpace)
    (hρ : Continuous (fun z : ClosedAtomDisk => g.disk_density.density z.val)),
    (∫ z : ℂ, actualSignedDiskRow (fun a => g.disk_density.density a.val)
      (fun a => actualCompletedIntrinsicDerivativeRow s.x.representative s.degree s.exponent hn (targetReference s.x) s.order g L hSu F u a v) z) =
      actualSignedTimeKernelRead (fun z : ClosedAtomDisk => g.disk_density.density z.val) hρ L
        (nativeActualSignedKernel s g hn L hSu hBc F u) v := by
  intro s g hn L hSu hBc F u v hρ
  classical
  let rho : ClosedAtomDisk → ℝ := fun a => g.disk_density.density a.val
  let Q (j : Fin g.arity) := originalUnitTimeBochnerRead
    (compactPointwiseApplyCLM (nativeActualSignedKernel s g hn L hSu hBc F u j) (L j v))
  rw [actualSignedTimeKernelRead_apply]
  change (∫ z : ℂ, actualSignedDiskRow rho _ z) = ∑ j, originalSignedDiskIntegralCLM rho hρ (Q j)
  rw [← map_sum (originalSignedDiskIntegralCLM rho hρ) Q Finset.univ,
    originalSignedDiskIntegralCLM_apply]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  by_cases hz : ‖z‖ ≤ 1
  · let z₀ : ClosedAtomDisk := ⟨z,hz⟩
    change (if hz : ‖z‖ ≤ 1 then rho ⟨z,hz⟩ *
      actualCompletedIntrinsicDerivativeRow s.x.representative s.degree s.exponent hn (targetReference s.x) s.order g L hSu F u ⟨z,hz⟩ v else 0) =
      (if hz : ‖z‖ ≤ 1 then rho ⟨z,hz⟩ * (∑ j, Q j) ⟨z,hz⟩ else 0)
    simp only [dif_pos hz]
    have hQ : (∑ j, Q j) z₀ = ∑ j, Q j z₀ := by
      change (ContinuousMap.evalCLM ℝ z₀) (∑ j, Q j) = ∑ j, (ContinuousMap.evalCLM ℝ z₀) (Q j)
      exact map_sum (ContinuousMap.evalCLM ℝ z₀) Q Finset.univ
    have hDay : actualCompletedIntrinsicDerivativeRow s.x.representative s.degree s.exponent hn (targetReference s.x) s.order g L hSu F u z₀ v =
        ∑ j, Q j z₀ :=
      the_original_signed_derivative_row_reads_the_same_true_time_kernel s g hn L hSu hBc F u v z₀
    exact congrArg (fun r : ℝ => rho z₀ * r) (hDay.trans hQ.symm)
  · simp only [actualSignedDiskRow,actualDiskZeroTrace,hz,dite_false]

end ExactNativeDuhamelAndScalarAssembly

end KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomHasItsActualSmoothPhysicalHilbertGradient


open private nativeClosedAtomDiskCompact nativeDiskEndomorphismHasItsActualOpNorm from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryDiskTransportHasItsActualBanachSmoothness
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] nativeClosedAtomDiskCompact nativeDiskEndomorphismHasItsActualOpNorm
attribute [local instance]
  KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomHasItsActualSmoothPhysicalHilbertGradient.actualDualSlotNormedGroup
  KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomHasItsActualSmoothPhysicalHilbertGradient.actualDualSlotNormedSpace
  KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomHasItsActualSmoothPhysicalHilbertGradient.actualDualTupleNormedGroup
  KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomHasItsActualSmoothPhysicalHilbertGradient.actualDualTupleNormedSpace
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
