import KnotHolonomy.ProofExecution20261113.OriginalLocalOrderedWeakRowsMultiplyByTheirActualCompactCutoff
import KnotHolonomy.ProofExecution20261113.OriginalAffineWeakPhysicalBallHasItsSameSmoothCurvatureAndUniformMassRead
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

namespace KnotHolonomy.ProofExecution20261113.B2873NativeWeakRingApproximation

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

local notation "SameNativeWeakDirection" =>
  _root_.KnotHolonomy.ProofExecution20261113.OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation.weakSixLocalDirection
local notation "SameNativeTestDerivative" =>
  _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore.D
open private support_direction_subset from
  KnotHolonomy.ProofExecution20261113.OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation

private abbrev v4 : Measure E4 := volume

private theorem native_test_restrict_eq_volume (S : Set E4) (hS : MeasurableSet S)
    (q : E4 → V) (hs : Function.support q ⊆ S) :
    (∫ x in S, q x ∂v4) = ∫ x, q x ∂v4 := by
  have hq : S.indicator q = q := by
    funext x
    by_cases hx : x ∈ S
    · exact Set.indicator_of_mem hx q
    · have h0 : q x = 0 := by
        by_contra h
        exact hx (hs h)
      simp only [Set.indicator_of_notMem hx,h0]
  rw [← integral_indicator hS,hq]

private theorem native_test_smul_support (φ : E4 → ℝ) (a : E4 → V) :
    Function.support (fun x => φ x • a x) ⊆ tsupport φ := by
  intro x hx
  apply subset_tsupport
  exact Function.mem_support.mpr (fun h0 => Function.mem_support.mp hx (by simp only [h0,zero_smul]))

private theorem native_derivative_test_support (φ : E4 → ℝ) (a : E4 → V) (i : Fin 4) :
    Function.support (fun x => SameNativeTestDerivative φ i x • a x) ⊆ tsupport φ :=
  (native_test_smul_support (SameNativeTestDerivative φ i) a).trans (support_direction_subset φ i)

private theorem native_weak_test_restrict_open
    (K O U : Set E4) (hK : IsCompact K) (hU : IsOpen U) (hUO : U ⊆ O) (hOK : O ⊆ K)
    (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V)
    (hWeak : OriginalNativeAffineWeakRows K O A J) :
    ∀ i j, SameNativeWeakDirection U (A j) (J i j) i := by
  intro i j φ hφ hφc hφU
  have hBase := hWeak.2.2 φ hφ hφc (hφU.trans hUO) i j
  have hsL := native_test_smul_support φ (J i j)
  have hsR := native_derivative_test_support φ (A j) i
  rw [native_test_restrict_eq_volume U hU.measurableSet _ (hsL.trans hφU),
      native_test_restrict_eq_volume U hU.measurableSet _ (hsR.trans hφU)]
  rw [native_test_restrict_eq_volume K hK.measurableSet _ (hsL.trans (hφU.trans (hUO.trans hOK))),
      native_test_restrict_eq_volume K hK.measurableSet _ (hsR.trans (hφU.trans (hUO.trans hOK)))] at hBase
  exact hBase

private theorem native_weak_global_test_restrict_ball
    (K O : Set E4) (hK : MeasurableSet K) (hOK : O ⊆ K)
    (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V)
    (hA : ∀ i, MemLp (A i) 2 v4) (hJ : ∀ i j, MemLp (J i j) 2 v4)
    (hWeak : ∀ i j, SameNativeWeakDirection Set.univ (A j) (J i j) i) :
    OriginalNativeAffineWeakRows K O A J := by
  refine ⟨fun i => (hA i).mono_measure Measure.restrict_le_self,
    fun i j => (hJ i j).mono_measure Measure.restrict_le_self, ?_⟩
  intro φ hφ hφc hφO i j
  have hTest := hWeak i j φ hφ hφc (Set.subset_univ _)
  rw [Measure.restrict_univ] at hTest
  have hsL := native_test_smul_support φ (J i j)
  have hsR := native_derivative_test_support φ (A j) i
  rw [native_test_restrict_eq_volume K hK _ (hsL.trans (hφO.trans hOK)),
      native_test_restrict_eq_volume K hK _ (hsR.trans (hφO.trans hOK))]
  exact hTest

private theorem native_compact_plateau (K U : Set E4) (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : E4 → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      ∀ x ∈ K, χ =ᶠ[𝓝 x] (fun _ => 1) := by
  obtain ⟨ε,hε,hεU⟩ := hK.exists_thickening_subset_open hU hKU
  let W := Metric.thickening (2 * ε / 3) K
  let T := Metric.cthickening (ε / 3) K
  have hTW : T ⊆ W := Metric.cthickening_subset_thickening' (by linarith) (by linarith) K
  obtain ⟨χ,hχ,_,hSupp,hOne⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) Metric.isOpen_thickening Metric.isClosed_cthickening hTW
  have hThick : tsupport χ ⊆ Metric.cthickening (2 * ε / 3) K := by
    change closure (Function.support χ) ⊆ _
    rw [hSupp]
    exact Metric.closure_thickening_subset_cthickening _ K
  have hχU := hThick.trans ((Metric.cthickening_subset_thickening' hε (by linarith) K).trans hεU)
  refine ⟨χ,hχ,(hK.cthickening.of_isClosed_subset (isClosed_tsupport χ) hThick),hχU,?_⟩
  intro x hx
  have hp : ∀ᶠ y in 𝓝 x, y ∈ Metric.thickening (ε / 3) K :=
    Metric.isOpen_thickening.mem_nhds (Metric.self_subset_thickening (by linarith) K hx)
  filter_upwards [hp] with y hy
  exact (hOne y).mp (Metric.thickening_subset_cthickening _ K hy)

private abbrev Word := List (Fin 4)

private def nativeWeakWord (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V) (i : Fin 4) :
    Word → E4 → V
  | [] => A i
  | j :: _ => J j i

private def sameOrderedCutoffWord (χ : E4 → ℝ) (Z : Word → E4 → V) (w : Word) (x : E4) : V :=
  let δ := fun (v : Word) (f : E4 → ℝ) =>
    v.foldr (fun i g y => fderiv ℝ g y (S4StereographicMetric.basis i)) f
  let splits := fun (v : Word) => v.foldr
    (fun i (s : List (Word × Word)) =>
      (s.map (fun p => (i :: p.1,p.2))) ++ (s.map (fun p => (p.1,i :: p.2)))) [([],[])]
  ((splits w).map (fun p => δ p.1 χ x • Z p.2 x)).sum

private theorem native_original_weak_rows_have_their_m1_compact_plateau
    (K O U H : Set E4) (hK : IsCompact K) (hU : IsOpen U) (hUO : U ⊆ O) (hOK : O ⊆ K)
    (hH : IsCompact H) (hHU : H ⊆ U) (A : Fin 4 → E4 → V)
    (J : Fin 4 → Fin 4 → E4 → V) (hWeak : OriginalNativeAffineWeakRows K O A J) :
    ∃ (Aχ : Fin 4 → E4 → V) (Jχ : Fin 4 → Fin 4 → E4 → V),
      (∀ i, MemLp (Aχ i) 2 v4) ∧ (∀ i j, MemLp (Jχ i j) 2 v4) ∧
      (∀ i j, SameNativeWeakDirection Set.univ (Aχ j) (Jχ i j) i) ∧
      (∀ i, EqOn (Aχ i) (A i) H) ∧ (∀ i j, EqOn (Jχ i j) (J i j) H) := by
  obtain ⟨χ,hχ,hχc,hχU,hOne⟩ := native_compact_plateau H U hH hU hHU
  have hW := native_weak_test_restrict_open K O U hK hU hUO hOK A J hWeak
  have hMem (i : Fin 4) (w : Word) (_hw : w.length ≤ 1) :
      MemLp (nativeWeakWord A J i w) 2 (v4.restrict U) := by
    cases w with
    | nil => exact (hWeak.1 i).mono_measure (Measure.restrict_mono (hUO.trans hOK) le_rfl)
    | cons j w => exact (hWeak.2.1 j i).mono_measure (Measure.restrict_mono (hUO.trans hOK) le_rfl)
  have hDir (i : Fin 4) (w : Word) (j : Fin 4) (hw : w.length < 1) :
      SameNativeWeakDirection U (nativeWeakWord A J i w) (nativeWeakWord A J i (j :: w)) j := by
    cases w with
    | nil => exact hW j i
    | cons k w => simp at hw
  let q := fun i => sameOrderedCutoffWord χ (nativeWeakWord A J i)
  have hCut (i : Fin 4) :
      (∀ w : Word, w.length ≤ 1 → Function.support (q i w) ⊆ tsupport χ ∧ MemLp (q i w) 2 v4) ∧
      (∀ w j, w.length < 1 → SameNativeWeakDirection Set.univ (q i w) (q i (j :: w)) j) ∧
      (∀ w x, (χ =ᶠ[𝓝 x] (fun _ => 1)) → q i w x = nativeWeakWord A J i w x) := by
    exact OriginalLocalOrderedWeakRowsMultiplyByTheirActualCompactCutoff.the_actual_local_ordered_weak_rows_multiply_by_their_same_compact_cutoff
      V U 1 χ (nativeWeakWord A J i) hU hχ hχc hχU (hMem i) (hDir i)
  refine ⟨fun i => q i [], fun j i => q i [j], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; exact ((hCut i).1 [] (by decide)).2
  · intro i j; exact ((hCut j).1 [i] (by simp)).2
  · intro i j; exact (hCut j).2.1 [] i (by decide)
  · intro i x hx; exact (hCut i).2.2 [] x (hOne x hx)
  · intro i j x hx; exact (hCut j).2.2 [i] x (hOne x hx)

local notation "SameNativePhysicalBallApprox" =>
  _root_.KnotHolonomy.ProofExecution20261113.OriginalAffineWeakPhysicalBallHasItsSameSmoothCurvatureAndUniformMassRead.actual_original_physical_affine_weak_rows_have_one_smooth_critical_approximation
local notation "SameNativeCurvatureRow" =>
  _root_.KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.curvatureRow
open private NativeL1Pair NativeStrongCurvaturePair
  actual_same_native_curvature_rows_converge_from_critical_rows
  actual_same_fixed_positive_metric_curvature_mass_l1 actual_same_signed_native_wedge_curvature_mass_l1
  nativeL1Pair_uniform_over_all_actual_portions nativeL1Pair_two_actual_errors_sum from
  KnotHolonomy.ProofExecution20261113.OriginalAffineWeakPhysicalBallHasItsSameSmoothCurvatureAndUniformMassRead

abbrev smoothFirstRows (B : Fin 4 → E4 → V) : Fin 4 → Fin 4 → E4 → V :=
  fun i j x => fderiv ℝ (B j) x (S4StereographicMetric.basis i)

abbrev physicalSignedRows (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V) :
    E4 → ℝ :=
  fun x => (4 * Real.pi ^ 2) * originalWeakLogSignedCoordinateDensity A J x

private theorem native_strong_curvature_pair_smaller_measure
    {μ ν : Measure E4} (hμ : μ ≤ ν)
    {f : ℕ → Fin 4 → Fin 4 → E4 → V} {F : Fin 4 → Fin 4 → E4 → V}
    (h : NativeStrongCurvaturePair ν f F) : NativeStrongCurvaturePair μ f F := by
  intro i j
  have p := h i j
  refine ⟨p.1.mono_measure hμ,fun n => (p.2.1 n).mono_measure hμ,?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds p.2.2
    (fun _ => bot_le) (fun _ => eLpNorm_mono_measure _ hμ)

private theorem native_same_rows_on_plateau_give_same_raw_and_signed
    (g : MetricField) {W : Set E4}
    {A B : Fin 4 → E4 → V} {J P : Fin 4 → Fin 4 → E4 → V}
    (hA : ∀ i, EqOn (A i) (B i) W) (hJ : ∀ i j, EqOn (J i j) (P i j) W) :
    EqOn (nativeObservedEnergyDensity g A J) (nativeObservedEnergyDensity g B P) W ∧
      EqOn (physicalSignedRows A J) (physicalSignedRows B P) W := by
  have hRows (x : E4) (hx : x ∈ W) :
      (fun i => A i x) = (fun i => B i x) ∧ (fun i j => J i j x) = (fun i j => P i j x) :=
    ⟨funext (fun i => hA i hx),funext (fun i => funext (fun j => hJ i j hx))⟩
  refine ⟨?_,?_⟩
  · intro x hx
    obtain ⟨ha,hj⟩ := hRows x hx
    unfold nativeObservedEnergyDensity
    simp only [ha,hj]
  · intro x hx
    obtain ⟨ha,hj⟩ := hRows x hx
    unfold physicalSignedRows originalWeakLogSignedCoordinateDensity
    rw [ha,hj]

/-- The approximation is on a compactly contained annulus only. The enlarged ball used for the
critical weak Sobolev approximation does not carry an assumption about the physical metric. -/
theorem the_same_native_weak_rows_have_raw_signed_approximation_on_trimmed_ring
    (K O U H W : Set E4) (hK : IsCompact K) (hU : IsOpen U) (hUO : U ⊆ O) (hOK : O ⊆ K)
    (hH : IsCompact H) (hHU : H ⊆ U) (hW : MeasurableSet W) (hWH : W ⊆ H)
    (g : MetricField) (hg : ∀ i j, ContinuousOn (fun x => g x i j) K)
    (hp : ∀ x ∈ K, (g x).PosDef)
    (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V)
    (hWeak : OriginalNativeAffineWeakRows K O A J) :
    let μ := v4.restrict W
    ∃ B : ℕ → Fin 4 → E4 → V,
      let raw₀ := nativeObservedEnergyDensity g A J
      let sig₀ := physicalSignedRows A J
      let rawₙ := fun n => nativeObservedEnergyDensity g (B n) (smoothFirstRows (B n))
      let sigₙ := fun n => physicalSignedRows (B n) (smoothFirstRows (B n))
      let err := fun n => ∫ x, |rawₙ n x - raw₀ x| + |sigₙ n x - sig₀ x| ∂μ
      (∀ n i, ContDiff ℝ ∞ (B n i) ∧ HasCompactSupport (B n i)) ∧
      Integrable raw₀ μ ∧ Integrable sig₀ μ ∧
      (∀ n, Integrable (rawₙ n) μ ∧ Integrable (sigₙ n) μ) ∧
      (∀ n, 0 ≤ err n) ∧ Tendsto err atTop (𝓝 0) ∧
      ∀ n Z, MeasurableSet Z → Z ⊆ W →
        |(∫ x in Z, rawₙ n x ∂v4) - ∫ x in Z, raw₀ x ∂v4| +
        |(∫ x in Z, sigₙ n x ∂v4) - ∫ x in Z, sig₀ x ∂v4| ≤ err n := by
  intro μ
  obtain ⟨Aχ,Jχ,hAχ,hJχ,hTestχ,hAr,hJr⟩ :=
    native_original_weak_rows_have_their_m1_compact_plateau K O U H hK hU hUO hOK hH hHU A J hWeak
  obtain ⟨b,hb⟩ := hH.exists_bound_of_continuousOn (continuous_id : Continuous (id : E4 → E4)).continuousOn
  let R : ℝ := max 1 (b + 1)
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  let G := Metric.ball (0 : E4) R
  let K' := Metric.closedBall (0 : E4) R
  have hGK : G ⊆ K' := Metric.ball_subset_closedBall
  have hHG : H ⊆ G := by
    intro x hx
    apply Metric.mem_ball.mpr
    rw [dist_zero_right]
    exact (hb x hx).trans_lt ((lt_add_of_pos_right b zero_lt_one).trans_le (le_max_right _ _))
  have hWeakχ := native_weak_global_test_restrict_ball K' G measurableSet_closedBall hGK Aχ Jχ hAχ hJχ hTestχ
  obtain ⟨B,hSmooth,hB,hP⟩ :=
    SameNativePhysicalBallApprox
      K' G Aχ Jχ 0 R (isCompact_closedBall _ _) Metric.isOpen_ball hGK hR Subset.rfl hWeakχ
  let ν := v4.restrict G
  let F := fun i j x => SameNativeCurvatureRow (fun a => Aχ a x) (fun a b => Jχ a b x) i j
  let Fs := fun n i j x => SameNativeCurvatureRow (fun a => B n a x) (fun a b => smoothFirstRows (B n) a b x) i j
  have hF : NativeStrongCurvaturePair ν Fs F :=
    actual_same_native_curvature_rows_converge_from_critical_rows ν Aχ Jχ B
      (fun n => smoothFirstRows (B n)) hB hP
  have hFG : NativeStrongCurvaturePair μ Fs F :=
    native_strong_curvature_pair_smaller_measure (Measure.restrict_mono (hWH.trans hHG) le_rfl) hF
  have hWK : W ⊆ K := hWH.trans (hHU.trans (hUO.trans hOK))
  let f := fun n => nativeObservedEnergyDensity g (B n) (smoothFirstRows (B n))
  let fc := nativeObservedEnergyDensity g Aχ Jχ
  let f0 := nativeObservedEnergyDensity g A J
  let k := fun n => physicalSignedRows (B n) (smoothFirstRows (B n))
  let kc := physicalSignedRows Aχ Jχ
  let k0 := physicalSignedRows A J
  have hRawC : NativeL1Pair μ f fc :=
    actual_same_fixed_positive_metric_curvature_mass_l1 g hK hW hWK hg hp Fs F hFG
  have hSignC : NativeL1Pair μ k kc :=
    actual_same_signed_native_wedge_curvature_mass_l1 hK hW hWK Fs F hFG
  obtain ⟨hfEq,hkEq⟩ := native_same_rows_on_plateau_give_same_raw_and_signed g
    (fun i => (hAr i).mono hWH) (fun i j => (hJr i j).mono hWH)
  have hef : fc =ᵐ[μ] f0 := (ae_restrict_iff' hW).2 (Filter.Eventually.of_forall hfEq)
  have hek : kc =ᵐ[μ] k0 := (ae_restrict_iff' hW).2 (Filter.Eventually.of_forall hkEq)
  have hRaw : NativeL1Pair μ f f0 := by
    refine ⟨hRawC.1,hRawC.2.1.congr hef,?_⟩
    exact hRawC.2.2.congr (fun n => integral_congr_ae (by
      filter_upwards [hef] with x hx; rw [hx]))
  have hSign : NativeL1Pair μ k k0 := by
    refine ⟨hSignC.1,hSignC.2.1.congr hek,?_⟩
    exact hSignC.2.2.congr (fun n => integral_congr_ae (by
      filter_upwards [hek] with x hx; rw [hx]))
  have hErr := nativeL1Pair_two_actual_errors_sum hRaw hSign
  refine ⟨B,hSmooth,hRaw.2.1,hSign.2.1,fun n => ⟨hRaw.1 n,hSign.1 n⟩,
    fun n => integral_nonneg (fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _)), hErr.2,?_⟩
  intro n Z _hZ hZW
  have a := nativeL1Pair_uniform_over_all_actual_portions hRaw n Z
  have b' := nativeL1Pair_uniform_over_all_actual_portions hSign n Z
  have hν : μ.restrict Z = v4.restrict Z := Measure.restrict_restrict_of_subset hZW
  change |(∫ x, f n x ∂μ.restrict Z) - ∫ x, f0 x ∂μ.restrict Z| ≤ _ at a
  change |(∫ x, k n x ∂μ.restrict Z) - ∫ x, k0 x ∂μ.restrict Z| ≤ _ at b'
  rw [hν] at a b'
  exact (add_le_add a b').trans_eq (hErr.1 n).symm

def IndependentOriginalNativeWeakTrimmedRingApproximation : Prop :=
  ∀ (K O U H W : Set E4) (hK : IsCompact K) (hU : IsOpen U) (hUO : U ⊆ O) (hOK : O ⊆ K)
    (hH : IsCompact H) (hHU : H ⊆ U) (hW : MeasurableSet W) (hWH : W ⊆ H)
    (g : MetricField) (hg : ∀ i j, ContinuousOn (fun x => g x i j) K)
    (hp : ∀ x ∈ K, (g x).PosDef)
    (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V)
    (hWeak : OriginalNativeAffineWeakRows K O A J),
    let μ := (volume : Measure E4).restrict W
    ∃ B : ℕ → Fin 4 → E4 → V,
      let raw₀ := nativeObservedEnergyDensity g A J
      let sig₀ := physicalSignedRows A J
      let rawₙ := fun n => nativeObservedEnergyDensity g (B n) (smoothFirstRows (B n))
      let sigₙ := fun n => physicalSignedRows (B n) (smoothFirstRows (B n))
      let err := fun n => ∫ x, |rawₙ n x - raw₀ x| + |sigₙ n x - sig₀ x| ∂μ
      (∀ n i, ContDiff ℝ ∞ (B n i) ∧ HasCompactSupport (B n i)) ∧
      Integrable raw₀ μ ∧ Integrable sig₀ μ ∧
      (∀ n, Integrable (rawₙ n) μ ∧ Integrable (sigₙ n) μ) ∧
      (∀ n, 0 ≤ err n) ∧ Tendsto err atTop (𝓝 0) ∧
      ∀ n Z, MeasurableSet Z → Z ⊆ W →
        |(∫ x in Z, rawₙ n x ∂(volume : Measure E4)) - ∫ x in Z, raw₀ x ∂(volume : Measure E4)| +
        |(∫ x in Z, sigₙ n x ∂(volume : Measure E4)) - ∫ x in Z, sig₀ x ∂(volume : Measure E4)| ≤ err n

example : IndependentOriginalNativeWeakTrimmedRingApproximation :=
  the_same_native_weak_rows_have_raw_signed_approximation_on_trimmed_ring

#print axioms the_same_native_weak_rows_have_raw_signed_approximation_on_trimmed_ring

end KnotHolonomy.ProofExecution20261113.B2873NativeWeakRingApproximation

open Lean in
run_cmd do
  let env ← getEnv
  let root := `KnotHolonomy.ProofExecution20261113.B2873NativeWeakRingApproximation.the_same_native_weak_rows_have_raw_signed_approximation_on_trimmed_ring
  let m58 := `KnotHolonomy.ProofExecution20261113.OriginalLocalOrderedWeakRowsMultiplyByTheirActualCompactCutoff
  let m68 := `KnotHolonomy.ProofExecution20261113.OriginalAffineWeakPhysicalBallHasItsSameSmoothCurvatureAndUniformMassRead
  let duties : Array (Name × String × Nat) := #[
    (m58,"the_actual_local_ordered_weak_rows_multiply_by_their_same_compact_cutoff",14),
    (m68,"actual_original_physical_affine_weak_rows_have_one_smooth_critical_approximation",12),
    (m68,"actual_same_native_curvature_rows_converge_from_critical_rows",7),
    (m68,"actual_same_fixed_positive_metric_curvature_mass_l1",11),
    (m68,"actual_same_signed_native_wedge_curvature_mass_l1",8),
    (m68,"nativeL1Pair_two_actual_errors_sum",7),
    (m68,"nativeL1Pair_uniform_over_all_actual_portions",6)]
  let seen ← IO.mkRef (#[root] : Array Name)
  let pending ← IO.mkRef (#[root] : Array Name)
  let used ← IO.mkRef (#[] : Array (Name × Name × Nat))
  for _ in List.range 1000 do
    let stack ← pending.get
    if stack.isEmpty then break
    let n := stack.back!
    pending.set stack.pop
    let some d := env.find? n | throwError "B2873_A_MISSING_LOCAL {n}"
    let some pf := d.value? (allowOpaque := true) | continue
    let walk : BaseIO Unit := pf.forEach fun e => do
      if let .const a _ := e then
        if (env.getModuleIdxFor? a).isNone && !(← seen.get).contains a then
          seen.modify (·.push a)
          pending.modify (·.push a)
      if e.isApp then
        if let .const a _ := e.getAppFn then
          if duties.any (fun row => a.toString.endsWith ("." ++ row.2.1)) then
            used.modify (·.push (a,n,e.getAppNumArgs'))
    liftM walk
  unless (← pending.get).isEmpty do throwError "B2873_A_REACHABILITY_LIMIT"
  for (home,leaf,k) in duties do
    let us := (← used.get).filter (fun z => z.1.toString.endsWith ("." ++ leaf))
    let maxArg := us.foldl (fun m z => max m z.2.2) 0
    unless maxArg == k do throwError "B2873_A_ACTUAL_ARGC {leaf} expected={k} actual={maxArg}"
    let right := us.filter (fun z => z.2.2 == k)
    unless right.all (fun z => (env.getModuleIdxFor? z.1).map (fun i => env.header.moduleNames[i]!) == some home) do
      throwError "B2873_A_ACTUAL_ORIGIN {leaf}"
    logInfo m!"B2873_NATIVE_A_ACTUAL {leaf} argv={maxArg} home={home} proof={right.toList}"
  let ax ← Lean.collectAxioms root
  unless ax.all (fun n => [`propext,`Classical.choice,`Quot.sound].contains n) do
    throwError "B2873_A_NONSTANDARD_AXIOMS {ax}"
  logInfo m!"B2873_NATIVE_A_STAGE_STD3 {root} {ax}"

