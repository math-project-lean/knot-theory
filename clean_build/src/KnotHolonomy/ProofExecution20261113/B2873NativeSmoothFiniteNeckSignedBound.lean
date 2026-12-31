import KnotHolonomy.ProofExecution20261113.OriginalAffineWeakPhysicalBallHasItsSameSmoothCurvatureAndUniformMassRead
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalLogNeckHasItsActualGoodSpherePeriodsAndCaps
import KnotHolonomy.ProofExecution20261113.OriginalWeakPhysicalLogNeckHasItsActualSignedMassDefectVariation

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal NNReal ContDiff Topology BigOperators InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (nativeObservedEnergyDensity nativeCutoffEnergyDensity)
open OriginalSelectedPhysicalLogNeckHasItsNativeProjectedForcingBound
  (ActualB2150NativeProjectedEnvelope)
open OriginalSamePhysicalResidualHasItsActualLogShellAlternative.ShellSupport
  (actualClippedUnitLogShell actualLogCoreRing)
open OriginalSamePhysicalResidualHasItsActualLogShellAlternative.PhysicalSupport
  (ActualRawPhysicalLogShellDecision ActualUniformSmallFixedWidthLogShellBranch
   ActualRawLargeUnitLogShellBranch)
open OriginalWeakPhysicalLogNeckHasItsActualSignedMassDefectVariation
  (originalWeakLogSignedCoordinateDensity originalLogDefectRing originalLogDefectVolume
   originalWeakLogSignedMassDefect)
open OriginalLogShellMetricHasItsActualSelfDualEnergySplit (physicalMetricPlusDensity)

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.B2873NativeSmoothFiniteNeckSignedBound

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
local notation "Same2873_SameOriginalSmoothNeckRead" =>
  _root_.KnotHolonomy.ProofExecution20261113.OriginalPhysicalLogNeckHasItsActualGoodSpherePeriodsAndCaps.SameOriginalSmoothNeckRead
local notation "Same2873_SameActualSelectedNeckPeriodStage" =>
  _root_.KnotHolonomy.ProofExecution20261113.OriginalPhysicalLogNeckHasItsActualGoodSpherePeriodsAndCaps.SameActualSelectedNeckPeriodStage
local notation "Same2873_actualLeftClippedEndCap" =>
  _root_.KnotHolonomy.ProofExecution20261113.OriginalPhysicalLogNeckHasItsActualGoodSpherePeriodsAndCaps.actualLeftClippedEndCap
local notation "Same2873_actualRightClippedEndCap" =>
  _root_.KnotHolonomy.ProofExecution20261113.OriginalPhysicalLogNeckHasItsActualGoodSpherePeriodsAndCaps.actualRightClippedEndCap
local notation "Same2873_actualOriginalSignedNativeNeckDensity" =>
  _root_.KnotHolonomy.ProofExecution20261113.OriginalPhysicalLogNeckHasItsActualGoodSpherePeriodsAndCaps.actualOriginalSignedNativeNeckDensity
local notation "Same2873_actualNativeMatrixNeck" =>
  _root_.KnotHolonomy.ProofExecution20261113.OriginalPhysicalLogNeckHasItsActualGoodSpherePeriodsAndCaps.actualNativeMatrixNeck
local notation "Same2873_sameLogAnnulus" =>
  _root_.KnotHolonomy.ProofExecution20261113.OriginalSameSmoothLogNeckHasItsActualConstantIntegerPeriod.sameLogAnnulus
local notation "Same2873_sameLogRead" =>
  _root_.KnotHolonomy.ProofExecution20261113.OriginalSameSmoothLogNeckHasItsActualConstantIntegerPeriod.sameLogRead
local notation "Same2873_originalF" =>
  _root_.KnotHolonomy.ProofExecution20261113.OriginalGoodNativeSpheresSupplyTheirActualThreeDimensionalCurvature.originalF
local notation "Same2873_coordinateTwoSquare" =>
  _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.coordinateTwoSquare
local notation "Same2873_the_actual_native_curvature_cutoff_keeps_its_own_energy" =>
  _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau.the_actual_native_curvature_cutoff_keeps_its_own_energy

open private originalCompactMetric_uniform_curvature_bound actual_B2827_has_the_same_weak_gauge_on_each_chosen_physical_sphere
  actual_same_finite_log_stage_locks_its_original_weak_degrees actual_middle_log_annulus_open
  actualCommonNativeMatrixReadBound from
  KnotHolonomy.ProofExecution20261113.OriginalPhysicalLogNeckHasItsActualGoodSpherePeriodsAndCaps
open private actual_signed_native_wedge_weighted_formula from
  KnotHolonomy.ProofExecution20261113.OriginalAffineWeakPhysicalBallHasItsSameSmoothCurvatureAndUniformMassRead
open private physical_curvature_is_antisymmetric from
  KnotHolonomy.ProofExecution20261113.OriginalLogShellMetricHasItsActualSelfDualEnergySplit

private abbrev vol : Measure E4 := volume

private abbrev nativeSmoothD (B : Fin 4 → E4 → V) : Fin 4 → Fin 4 → E4 → V :=
  fun i j x => fderiv ℝ (B j) x (S4StereographicMetric.basis i)

private abbrev nativeFullSigned (B : Fin 4 → E4 → V) (P : Fin 4 → Fin 4 → E4 → V) : E4 → ℝ :=
  fun x => (4 * Real.pi ^ 2) * originalWeakLogSignedCoordinateDensity B P x

private theorem signed_three_pairs_abs_bound (F : Fin 4 → Fin 4 → V)
    (hF : ∀ i j, F j i = -F i j) :
    |(4 * Real.pi ^ 2) *
      OriginalLogShellMetricHasItsActualSelfDualEnergySplit.orderedNativeLogWedgeDensity F|
      ≤ Same2873_coordinateTwoSquare F := by
  have slot (u v : V) : |(2 : ℝ) * inner ℝ u v| ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    have hCS : |inner ℝ u v| ≤ ‖u‖ * ‖v‖ := by
      simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) u v
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  have slotNeg (u v : V) : |(-2 : ℝ) * inner ℝ u v| ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    simpa only [neg_mul,abs_neg] using slot u v
  have hPairs := add_le_add (add_le_add (slotNeg (F 0 1) (F 2 3))
      (slot (F 0 2) (F 1 3))) (slotNeg (F 0 3) (F 1 2))
  rw [actual_signed_native_wedge_weighted_formula]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans (hPairs.trans ?_))
  change _ ≤ (1 / 2 : ℝ) * ∑ i : Fin 4, ∑ j : Fin 4, ‖F i j‖ ^ 2
  simp only [Fin.sum_univ_four,hF 0 1,hF 0 2,hF 0 3,hF 1 2,hF 1 3,hF 2 3,norm_neg]
  nlinarith [sq_nonneg (‖F 0 0‖),sq_nonneg (‖F 1 1‖),sq_nonneg (‖F 2 2‖),sq_nonneg (‖F 3 3‖)]

private theorem native_signed_curvature_abs_bounded_by_actual_energy
    (g : MetricField) (K : Set E4) (C : ℝ)
    (hc : ∀ x ∈ K, ∀ A J, Same2873_coordinateTwoSquare (Same2873_originalF A J x) ≤ 4 * C * nativeObservedEnergyDensity g A J x)
    (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V) (x : E4) (hx : x ∈ K) :
    |nativeFullSigned A J x| ≤ 4 * C * nativeObservedEnergyDensity g A J x := by
  have hs := signed_three_pairs_abs_bound (Same2873_originalF A J x)
    (fun i j => physical_curvature_is_antisymmetric (fun k => A k x) (fun k l => J k l x) i j)
  exact hs.trans (hc x hx A J)

private theorem native_middle_left_right_partition (c : E4) (a R ℓ u : ℝ)
    (ha : a ≤ ℓ) (hu : Real.exp u ≤ R) (hlu : ℓ < u) :
    let W := actualLogCoreRing c a R
    let left := Same2873_actualLeftClippedEndCap c a R ℓ
    let right := Same2873_actualRightClippedEndCap c a R u
    let middle := Same2873_sameLogAnnulus c ℓ u
    MeasurableSet left ∧ MeasurableSet right ∧ MeasurableSet middle ∧
      left ⊆ W ∧ right ⊆ W ∧ middle ⊆ W ∧
      Disjoint left (middle ∪ right) ∧ Disjoint middle right ∧ W = left ∪ (middle ∪ right) := by
  intro W left right middle
  have hW : MeasurableSet W := by
    change MeasurableSet {x : E4 | Real.exp a < dist x c ∧ dist x c < R}
    exact (continuous_id.dist continuous_const).measurable (measurableSet_Ioo (a := Real.exp a) (b := R))
  have hleft : MeasurableSet left :=
    hW.inter ((continuous_id.dist continuous_const).measurable (measurableSet_Iic (a := Real.exp ℓ)))
  have hright : MeasurableSet right :=
    hW.inter ((continuous_id.dist continuous_const).measurable (measurableSet_Ici (a := Real.exp u)))
  have hML (x : E4) : x ∈ middle ↔ Real.exp ℓ < dist x c ∧ dist x c < Real.exp u := by
    change ‖x-c‖ ∈ Ioo (Real.exp ℓ) (Real.exp u) ↔ _
    simp only [dist_eq_norm,Set.mem_Ioo]
  have hM (x : E4) (hx : x ∈ middle) : x ∈ W := by
    have hs := (hML x).1 hx
    exact ⟨(Real.exp_le_exp.mpr ha).trans_lt hs.1,hs.2.trans_le hu⟩
  have hLs : left ⊆ W := inter_subset_left
  have hRs : right ⊆ W := inter_subset_left
  refine ⟨hleft,hright,(actual_middle_log_annulus_open c ℓ u).measurableSet,hLs,hRs,hM,?_,?_,?_⟩
  · apply Set.disjoint_left.2
    intro x hx hy
    rcases hy with hy | hy
    · exact (not_lt_of_ge hx.2) ((hML x).1 hy).1
    · exact (not_lt_of_ge (hy.2.trans hx.2)) (Real.exp_lt_exp.mpr hlu)
  · exact Set.disjoint_left.2 (fun x hx hy => (not_lt_of_ge hy.2) ((hML x).1 hx).2)
  · apply Set.Subset.antisymm ?_ (Set.union_subset hLs (Set.union_subset hM hRs))
    intro x hx
    by_cases hL : dist x c ≤ Real.exp ℓ
    · exact Or.inl ⟨hx,hL⟩
    · by_cases hR : Real.exp u ≤ dist x c
      · exact Or.inr (Or.inr ⟨hx,hR⟩)
      · exact Or.inr (Or.inl ((hML x).2 ⟨lt_of_not_ge hL,lt_of_not_ge hR⟩))

private theorem native_smooth_measure_reads_raw_on_its_actual_U
    (K U : Set E4) (θ : E4 → ℝ) (g : MetricField) (hK : IsCompact K) (hUK : U ⊆ K)
    (hθ : Continuous θ) (hθK : ∀ x ∈ K, 0 ≤ θ x ∧ θ x ≤ 1) (hθU : ∀ x ∈ U, θ x = 1)
    (hg : ∀ i j, ContinuousOn (fun x => g x i j) K) (hp : ∀ x ∈ K, (g x).PosDef)
    (B : Fin 4 → E4 → V) (hB : ∀ i, ContDiff ℝ ∞ (B i) ∧ HasCompactSupport (B i)) :
    let P := nativeSmoothD B
    let raw := nativeObservedEnergyDensity g B P
    let cutoff := nativeCutoffEnergyDensity K θ g B P
    ∃ μ : FiniteMeasure E4,
      (μ : Measure E4) = vol.withDensity (fun x => ENNReal.ofReal (cutoff x)) ∧
      IntegrableOn raw K vol ∧
      (∀ x, 0 ≤ raw x) ∧
      ∀ Z : Set E4, MeasurableSet Z → Z ⊆ U → (μ : Measure E4) Z = ENNReal.ofReal (∫ x in Z, raw x ∂vol) := by
  intro P raw cutoff
  have hA (i : Fin 4) : MemLp (B i) 4 (vol.restrict K) :=
    (hB i).1.continuous.memLp_of_hasCompactSupport (hB i).2
  have hP (i j : Fin 4) : MemLp (P i j) 2 (vol.restrict K) := by
    have hs : Continuous (P i j) :=
      ((hB j).1.continuous_fderiv (by simp)).clm_apply continuous_const
    have hc : HasCompactSupport (P i j) :=
      (hB j).2.of_isClosed_subset (isClosed_tsupport _)
        (tsupport_fderiv_apply_subset ℝ (S4StereographicMetric.basis i))
    exact hs.memLp_of_hasCompactSupport hc
  obtain ⟨hI,hCut,hCut0,_,hRead,_⟩ :=
    Same2873_the_actual_native_curvature_cutoff_keeps_its_own_energy K U θ g B P hK hUK hθ hθK hθU hg hp hA hP
  have hCutPos : 0 ≤ᵐ[vol] cutoff := Filter.Eventually.of_forall hCut0
  let μ := _root_.KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualFiniteAtomicDefects.JointSupport.nativeFiniteDensity cutoff hCut hCutPos
  refine ⟨μ,rfl,hI,?_ ,?_⟩
  · intro x; unfold raw nativeObservedEnergyDensity; positivity
  · intro Z hZ hZU
    have hμ := _root_.KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualFiniteAtomicDefects.JointSupport.nativeFiniteDensity_measure cutoff hCut hCutPos Z hZ
    exact hμ.trans (congrArg ENNReal.ofReal (setIntegral_congr_fun hZ (fun x hx => hRead (hZU hx))))

/-- Exact original finite smooth stage as a reusable quantitative signed-annulus estimate. The
selection, common integer degree, and the two native cap measures remain those of B2842. -/
theorem the_actual_smooth_trimmed_native_ring_has_its_signed_bound
    (K : Set E4) (g : MetricField) (hK : IsCompact K)
    (hg : ∀ i j, ContinuousOn (fun x => g x i j) K) (hp : ∀ x ∈ K, (g x).PosDef) :
    ∃ τ D : ℝ, 0 < τ ∧ 0 < D ∧
    ∀ (U : Set E4) (θ : E4 → ℝ) (c : E4) (a R : ℝ) (L : ℕ) (B : Fin 4 → E4 → V),
      let W := actualLogCoreRing c a R
      let raw := nativeObservedEnergyDensity g B (nativeSmoothD B)
      let signed := nativeFullSigned B (nativeSmoothD B)
      U ⊆ K → Continuous θ → (∀ x ∈ K, 0 ≤ θ x ∧ θ x ≤ 1) → (∀ x ∈ U, θ x = 1) →
      W ⊆ U → 0 < L → Real.exp (a+((L+1 : ℕ) : ℝ)) < R →
      R ≤ Real.exp (a+((L+2 : ℕ) : ℝ)) →
      (∀ i, ContDiff ℝ ∞ (B i) ∧ HasCompactSupport (B i)) → IntegrableOn signed W vol →
      ∃ μ : FiniteMeasure E4,
        let η := ⨆ i : Fin (L+2), (μ : Measure E4) (actualClippedUnitLogShell c a R i.val)
        (∀ Z : Set E4, MeasurableSet Z → Z ⊆ U →
          (μ : Measure E4) Z = ENNReal.ofReal (∫ x in Z, raw x ∂vol)) ∧ η ≠ ⊤ ∧
        (η.toReal < τ → |∫ x in W, signed x ∂vol| ≤ D * η.toReal) := by
  obtain ⟨Cg,hCg,hMetric⟩ := originalCompactMetric_uniform_curvature_bound K g hK hg hp
  obtain ⟨ε,C,hε,hC,hGauge⟩ := actual_B2827_has_the_same_weak_gauge_on_each_chosen_physical_sphere
  let Cj : ℝ := 1 + 32 * actualCommonNativeMatrixReadBound^2 * Cg
  let T : ℝ := 2 * (576 * C * Cg) + (Cj / (8 * Real.pi ^ 2)) * 2
  have hCg0 : 0 < Cg := zero_lt_one.trans_le hCg
  have hT : 0 < T := by dsimp [T,Cj]; positivity
  let τ : ℝ := min (ε^2 / (576 * Cg)) (1 / T)
  let DD : ℝ := (4 * Real.pi^2) * (1152 * C * Cg) + 12 * Cg
  have hτ : 0 < τ := lt_min (by positivity) (by positivity)
  have hDD : 0 < DD := by dsimp [DD]; positivity
  refine ⟨τ,DD,hτ,hDD,?_⟩
  intro U θ c a R L B W raw signed hUK hθ hθK hθU hWU hL hComplete hClipped hB hSign
  let P := nativeSmoothD B
  let cutoff := nativeCutoffEnergyDensity K θ g B P
  obtain ⟨μ,hμ,hI,hRaw0,hRead⟩ :=
    native_smooth_measure_reads_raw_on_its_actual_U K U θ g hK hUK hθ hθK hθU hg hp B hB
  let η := ⨆ i : Fin (L+2), (μ : Measure E4) (actualClippedUnitLogShell c a R i.val)
  have hη : η ≠ ⊤ := by
    apply ne_of_lt
    exact (iSup_le (fun _ => measure_mono (Set.subset_univ _))).trans_lt (measure_lt_top (μ : Measure E4) Set.univ)
  refine ⟨μ,hRead,hη,?_⟩
  intro hSmall
  have h1 := (lt_div_iff₀ (by positivity : 0 < 576 * Cg)).mp (hSmall.trans_le (min_le_left _ _))
  have h2 := (lt_div_iff₀ hT).mp (hSmall.trans_le (min_le_right _ _))
  have hTiny : 576 * (Cg * η.toReal) ≤ ε^2 := by nlinarith only [h1]
  have hLock : T * η.toReal < 1 := by rwa [mul_comm]
  have hRep : Same2873_SameOriginalSmoothNeckRead c a R B P Set.univ B :=
    ⟨isOpen_univ,Set.subset_univ _,fun i => (hB i).1.contDiffOn,
      (fun _ => Filter.EventuallyEq.rfl),(fun _ _ => Filter.EventuallyEq.rfl)⟩
  have stage : Same2873_SameActualSelectedNeckPeriodStage c a R μ L η B Cg C Cj :=
    actual_same_finite_log_stage_locks_its_original_weak_degrees K U θ g hg hp hUK hθU c a R L hL
      μ (fun x => ENNReal.ofReal (cutoff x)) B P Filter.EventuallyEq.rfl hμ hWU hComplete hClipped
      Set.univ B hRep ε C Cg hC hCg hMetric hGauge hη hTiny hLock
  obtain ⟨t,k,ht,hMono,_hFr,_hGaugeEnergy,_hRat,_hG,_hStep,_hDeg,hGap,_,_,hCaps,_hMidIn,_hMidEq,hStokes⟩ := stage
  let left := Same2873_actualLeftClippedEndCap c a R (t 0)
  let right := Same2873_actualRightClippedEndCap c a R (t (Fin.last L))
  let mid := Same2873_sameLogAnnulus c (t 0) (t (Fin.last L))
  have hFirst : a ≤ t 0 := by simpa using (ht 0).1.le
  have hLast : t (Fin.last L) < a + ((L+1 : ℕ) : ℝ) := by
    simpa only [Fin.val_last,Nat.cast_add,Nat.cast_one,add_assoc] using (ht (Fin.last L)).2
  have hLastR : Real.exp (t (Fin.last L)) ≤ R :=
    ((Real.exp_lt_exp.mpr hLast).trans hComplete).le
  have hLt : t 0 < t (Fin.last L) := hMono (by change (0:ℕ) < L; exact hL)
  obtain ⟨hLm,hRm,hMm,hLW,hRW,hMW,hDis₁,hDis₂,hDec⟩ :=
    native_middle_left_right_partition c a R (t 0) (t (Fin.last L)) hFirst hLastR hLt
  have hWk := hWU.trans hUK
  have hSignedRaw (Z : Set E4) (hZ : MeasurableSet Z) (hZW : Z ⊆ W) :
      |∫ x in Z, signed x ∂vol| ≤ 4 * Cg * ((μ : Measure E4) Z).toReal := by
    have hS : IntegrableOn signed Z vol := hSign.mono_set hZW
    have hS' : IntegrableOn (fun x => |signed x|) Z vol := by
      simpa only [IntegrableOn, Real.norm_eq_abs] using hS.norm
    have hRawZ := hI.mono_set (hZW.trans hWk)
    have hMr := hRead Z hZ (hZW.trans hWU)
    have hMr' : ((μ : Measure E4) Z).toReal = ∫ x in Z, raw x ∂vol := by
      rw [hMr,ENNReal.toReal_ofReal (integral_nonneg hRaw0)]
    calc
      _ ≤ ∫ x in Z, |signed x| ∂vol := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (μ := vol.restrict Z) signed
      _ ≤ ∫ x in Z, 4 * Cg * raw x ∂vol :=
        setIntegral_mono_on hS' (hRawZ.const_mul _) hZ (fun x hx =>
          native_signed_curvature_abs_bounded_by_actual_energy g K Cg hMetric B P x (hWk (hZW hx)))
      _ = _ := by rw [integral_const_mul, hMr']
  have hScaled : (∫ x in mid, signed x ∂vol) =
      (4 * Real.pi^2) * (Same2873_sameLogRead c (Same2873_actualNativeMatrixNeck B) (t (Fin.last L)) -
        Same2873_sameLogRead c (Same2873_actualNativeMatrixNeck B) (t 0)) := by
    change (∫ x in mid, (4 * Real.pi^2) * Same2873_actualOriginalSignedNativeNeckDensity B P x ∂vol) = _
    rw [integral_const_mul, ← hStokes]
  have hMid : |∫ x in mid, signed x ∂vol| ≤ (4 * Real.pi^2) * (1152 * C * Cg) * η.toReal := by
    rw [hScaled,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 4 * Real.pi^2)]
    have h' := mul_le_mul_of_nonneg_left hGap (by positivity : (0:ℝ) ≤ 4 * Real.pi^2)
    convert h' using 1 <;> ring
  have hCapsToReal : ((μ : Measure E4) left).toReal + ((μ : Measure E4) right).toReal ≤ 3 * η.toReal := by
    have hsum := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hη) hCaps
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),ENNReal.toReal_mul] at hsum
    simpa only [ENNReal.toReal_ofNat] using hsum
  have hWsum : (∫ x in W, signed x ∂vol) =
      (∫ x in left, signed x ∂vol) + ((∫ x in mid, signed x ∂vol) + ∫ x in right, signed x ∂vol) := by
    have hDec' : W = left ∪ (mid ∪ right) := hDec
    calc
      _ = ∫ x in left ∪ (mid ∪ right), signed x ∂vol :=
        congrArg (fun Z : Set E4 => ∫ x in Z, signed x ∂vol) hDec'
      _ = _ := by
        rw [setIntegral_union hDis₁ (hMm.union hRm) (hSign.mono_set hLW)
          (hSign.mono_set (Set.union_subset hMW hRW)),
          setIntegral_union hDis₂ hRm (hSign.mono_set hMW) (hSign.mono_set hRW)]
  let Iₗ := ∫ x in left, signed x ∂vol
  let Iₘ := ∫ x in mid, signed x ∂vol
  let Iᵣ := ∫ x in right, signed x ∂vol
  have hTri : |Iₗ + (Iₘ + Iᵣ)| ≤ |Iₗ| + (|Iₘ| + |Iᵣ|) :=
    (abs_add_le Iₗ (Iₘ + Iᵣ)).trans (add_le_add le_rfl (abs_add_le Iₘ Iᵣ))
  rw [hWsum]
  refine hTri.trans ?_
  dsimp only [Iₗ,Iₘ,Iᵣ,DD]
  have hL' := hSignedRaw left hLm hLW
  have hR' := hSignedRaw right hRm hRW
  calc
    _ ≤ 4 * Cg * ((μ : Measure E4) left).toReal +
        ((4 * Real.pi^2) * (1152 * C * Cg) * η.toReal + 4 * Cg * ((μ : Measure E4) right).toReal) :=
      add_le_add hL' (add_le_add hMid hR')
    _ = (4 * Real.pi^2) * (1152 * C * Cg) * η.toReal +
        (4 * Cg) * (((μ : Measure E4) left).toReal + ((μ : Measure E4) right).toReal) := by ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hCapsToReal (by positivity : 0 ≤ 4 * Cg)
      nlinarith only [h]

def IndependentNativeActualSmoothFiniteRingSignedBoundB2873 : Prop :=
  ∀
    (K : Set E4) (g : MetricField) (hK : IsCompact K)
    (hg : ∀ i j, ContinuousOn (fun x => g x i j) K) (hp : ∀ x ∈ K, (g x).PosDef),
    ∃ τ D : ℝ, 0 < τ ∧ 0 < D ∧
    ∀ (U : Set E4) (θ : E4 → ℝ) (c : E4) (a R : ℝ) (L : ℕ) (B : Fin 4 → E4 → V),
      let W := actualLogCoreRing c a R
      let raw := nativeObservedEnergyDensity g B (nativeSmoothD B)
      let signed := nativeFullSigned B (nativeSmoothD B)
      U ⊆ K → Continuous θ → (∀ x ∈ K, 0 ≤ θ x ∧ θ x ≤ 1) → (∀ x ∈ U, θ x = 1) →
      W ⊆ U → 0 < L → Real.exp (a+((L+1 : ℕ) : ℝ)) < R →
      R ≤ Real.exp (a+((L+2 : ℕ) : ℝ)) →
      (∀ i, ContDiff ℝ ∞ (B i) ∧ HasCompactSupport (B i)) → IntegrableOn signed W vol →
      ∃ μ : FiniteMeasure E4,
        let η := ⨆ i : Fin (L+2), (μ : Measure E4) (actualClippedUnitLogShell c a R i.val)
        (∀ Z : Set E4, MeasurableSet Z → Z ⊆ U →
          (μ : Measure E4) Z = ENNReal.ofReal (∫ x in Z, raw x ∂vol)) ∧ η ≠ ⊤ ∧
        (η.toReal < τ → |∫ x in W, signed x ∂vol| ≤ D * η.toReal)

example : IndependentNativeActualSmoothFiniteRingSignedBoundB2873 :=
  the_actual_smooth_trimmed_native_ring_has_its_signed_bound

#print axioms the_actual_smooth_trimmed_native_ring_has_its_signed_bound

end KnotHolonomy.ProofExecution20261113.B2873NativeSmoothFiniteNeckSignedBound

open Lean in
run_cmd do
  let env ← getEnv
  let root := `KnotHolonomy.ProofExecution20261113.B2873NativeSmoothFiniteNeckSignedBound.the_actual_smooth_trimmed_native_ring_has_its_signed_bound
  let a := `KnotHolonomy.ProofExecution20261113.OriginalPhysicalLogNeckHasItsActualGoodSpherePeriodsAndCaps
  let b := `KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  let c := `KnotHolonomy.ProofExecution20261113.OriginalAffineWeakPhysicalBallHasItsSameSmoothCurvatureAndUniformMassRead
  let d := `KnotHolonomy.ProofExecution20261113.OriginalLogShellMetricHasItsActualSelfDualEnergySplit
  let duties : Array (Name × String × Nat) := #[
    (a,"originalCompactMetric_uniform_curvature_bound",5),
    (a,"actual_B2827_has_the_same_weak_gauge_on_each_chosen_physical_sphere",0),
    (a,"actual_same_finite_log_stage_locks_its_original_weak_degrees",35),
    (a,"actual_middle_log_annulus_open",3),
    (b,"the_actual_native_curvature_cutoff_keeps_its_own_energy",15),
    (c,"actual_signed_native_wedge_weighted_formula",1),
    (d,"physical_curvature_is_antisymmetric",4)]
  let seen ← IO.mkRef (#[root] : Array Name)
  let pending ← IO.mkRef (#[root] : Array Name)
  let used ← IO.mkRef (#[] : Array (Name × Name × Nat))
  for _ in List.range 1000 do
    let stack ← pending.get
    if stack.isEmpty then break
    let n := stack.back!
    pending.set stack.pop
    let some decl := env.find? n | throwError "B2873_B_MISSING_LOCAL {n}"
    let some pf := decl.value? (allowOpaque := true) | continue
    let walk : BaseIO Unit := pf.forEach fun e => do
      if let .const f _ := e then
        if (env.getModuleIdxFor? f).isNone && !(← seen.get).contains f then
          seen.modify (·.push f)
          pending.modify (·.push f)
        if duties.any (fun row => row.2.2 == 0 && f.toString.endsWith ("." ++ row.2.1)) then
          used.modify (·.push (f,n,0))
      if e.isApp then
        if let .const f _ := e.getAppFn then
          if duties.any (fun row => f.toString.endsWith ("." ++ row.2.1)) then
            used.modify (·.push (f,n,e.getAppNumArgs'))
    liftM walk
  unless (← pending.get).isEmpty do throwError "B2873_B_REACHABILITY_LIMIT"
  for (home,leaf,k) in duties do
    let us := (← used.get).filter (fun z => z.1.toString.endsWith ("." ++ leaf))
    let ar := us.foldl (fun m z => max m z.2.2) 0
    unless !us.isEmpty && ar == k do throwError "B2873_B_ACTUAL_ARGC {leaf} expected={k} actual={ar}"
    let good := us.filter (fun z => z.2.2 == k)
    unless good.all (fun z => (env.getModuleIdxFor? z.1).map (fun i => env.header.moduleNames[i]!) == some home) do
      throwError "B2873_B_ACTUAL_ORIGIN {leaf}"
    logInfo m!"B2873_NATIVE_B_ACTUAL {leaf} argv={ar} home={home} proof={good.toList}"
  let ax ← Lean.collectAxioms root
  unless ax.all (fun n => [`propext,`Classical.choice,`Quot.sound].contains n) do
    throwError "B2873_B_NONSTANDARD_AXIOMS {ax}"
  logInfo m!"B2873_NATIVE_B_STAGE_STD3 {root} {ax}"
