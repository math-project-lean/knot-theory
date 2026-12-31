import KnotHolonomy.ProofExecution20261113.OriginalSameNativeRelativeThreeFormGluesOnTheRawComplement
import KnotHolonomy.ProofExecution20261113.OriginalRelativeCutoffFluxSuppliesItsActualCollaredBoundary
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module
open scoped Topology ContDiff MeasureTheory ENNReal Matrix.Norms.Elementwise Manifold BigOperators Bundle InnerProductSpace
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113.OriginalRelativeCurvatureSuppliesItsActualOrientedBoxStokes
open KnotHolonomy.ProofExecution20261113.OriginalRelativeCutoffFluxSuppliesItsActualCollaredBoundary
open KnotHolonomy.ProofExecution20261113.OriginalAdaptedAnnuliKeepTheirActualAmbientOrientationSign
open KnotHolonomy.ProofExecution20261113.OriginalMetricVolumeRankTwoBoxesSupplyTheirActualPhysicalBulk.NativeWitnessAuxiliary
open KnotHolonomy.ProofExecution20261113.OriginalNativeCurvaturePairHasItsActualSignedPhysicalBoxTransgression
open KnotHolonomy.ProofExecution20261113.OriginalWeightedRelativeIntegralsKeepTheirActualOrientedChartValues
open KnotHolonomy.ProofExecution20261113.OriginalNativeTwoFrameOverlapHasItsActualRelativeFaceTransfer
open KnotHolonomy.ProofExecution20261113.OriginalSameNativeRelativeThreeFormGluesOnTheRawComplement
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
namespace KnotHolonomy.ProofExecution20261113.OriginalNativeRelativeCurvatureHasItsGlobalCompactTestStokes
universe u
local notation "E4" => Model 4
local notation "I4" => 𝓘(ℝ, E4)
local notation "IR" => 𝓘(ℝ, ℝ)

open private originalInverseChart originalNativeFrameOpen_open originalInverseChart_smooth_on_actual_frame
  originalNativeMatrixColumn_smooth genuineExtOrientationCoefficient_nonzero_in_actual_chart
  actual_native_box_measure_pulls_smooth_local_values rank_read_continuous_on_original_open
  nativeMatrixOnEnd from
    KnotHolonomy.ProofExecution20261113.OriginalNativeCurvaturePairHasItsActualSignedPhysicalBoxTransgression
open private actual_signed_rank_volume_factor actual_connection_chart_read_with_both_native_signs
  native_sign_square from
    KnotHolonomy.ProofExecution20261113.OriginalAdaptedAnnuliKeepTheirActualAmbientOrientationSign
open private native_real_sign_multiplies_the_exact_omitted_basis_triple from
    KnotHolonomy.ProofExecution20261113.OriginalSameNativeRelativeThreeFormGluesOnTheRawComplement
open private actualFrame frameSet frameSet_open frameSet_self gammaForm gamma gamma_basis
  frameColumn frameColumn_smoothOn from
    KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open private referenceFrameCoefficient from
    KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction

section SameOriginalRaw
variable {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d ν omega)
local notation "G" => S.completion
local notation "P" => ASDGeometry.Complement G

/-- Genuine compact localization of the same intrinsic relative form: the
alternatization is the ordinary real exterior product of a covector and
a three-form, with the native omitted-index signs. -/
def nativeDifferentialWedgedWithRelative
    (A B : ASDConfiguration.SmoothSU2Connection S.bundle) (f : P → ℝ) (p : P) :
    TangentSpace (𝓡 4) p [⋀^Fin 4]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin (𝕜 := ℝ) (E := E4) (F := ℝ) (n := 3)
    ((mvfderiv (𝓡 4) f p).smulRight (originalGlobalNativeRelativeThreeForm S.bundle A B p))

theorem native_differential_wedge_apply
    (A B : ASDConfiguration.SmoothSU2Connection S.bundle) (f : P → ℝ) (p : P)
    (w : Fin 4 → TangentSpace (𝓡 4) p) :
    nativeDifferentialWedgedWithRelative S A B f p w =
      ∑ i : Fin 4, ((-1 : ℤ)^i.val) •
        (mvfderiv (𝓡 4) f p (w i) •
          originalGlobalNativeRelativeThreeForm S.bundle A B p (i.removeNth w)) := by
  let Df : E4 →L[ℝ] ℝ := mvfderiv (𝓡 4) f p
  let T : E4 [⋀^Fin 3]→L[ℝ] ℝ := originalGlobalNativeRelativeThreeForm S.bundle A B p
  let w₀ : Fin 4 → E4 := w
  have h := ContinuousAlternatingMap.alternatizeUncurryFin_apply (𝕜 := ℝ) (E := E4)
    (F := ℝ) (n := 3) (Df.smulRight T) w₀
  unfold nativeDifferentialWedgedWithRelative
  change (ContinuousAlternatingMap.alternatizeUncurryFin (𝕜 := ℝ) (E := E4)
    (F := ℝ) (n := 3) (Df.smulRight T)) w₀ =
    ∑ i : Fin 4, ((-1 : ℤ)^i.val) • (Df (w₀ i) • T (i.removeNth w₀))
  simpa only [ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.smul_apply] using h

def nativeRelativeDerivativeDensity
    (A B : ASDConfiguration.SmoothSU2Connection S.bundle) (f : P → ℝ) (p : P) : ℝ :=
  nativeDifferentialWedgedWithRelative S A B f p (ASDGeometry.tangentFrame G p) /
    ASDGeometry.volumeCoefficient G S.metricData.metric p

def nativeSignedCurvatureDifference
    (A B : ASDConfiguration.SmoothSU2Connection S.bundle) (p : P) : ℝ :=
  ASDConfiguration.kappaDensity S.bundle S.metricData.metric A p -
    ASDConfiguration.kappaDensity S.bundle S.metricData.metric B p

/-- Equality of the actual covariant derivatives on all native section germs
which are smooth near the point. This is an operator equality on the given
bundle, not equality of arbitrary coordinate functions or of total charges. -/
def nativeConnectionsAgreeOutside
    (A B : ASDConfiguration.SmoothSU2Connection S.bundle) (L : Set P) : Prop := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let E := S.bundle
  letI := E.bundle.normedFiber
  letI := E.bundle.totalTopology
  exact ∀ p ∉ L, ∀ (s : ASDAdjoint.OriginalSection E),
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x => (⟨x, s x⟩ : TotalSpace SU2Model E.Fiber)) p →
    A.val.val s p = B.val.val s p

end SameOriginalRaw

def ExpectedWholeB2813OriginalGlobalCompactTestStokes : Prop :=
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} d ν omega), S.GeometryConditions →
    ∀ (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
      (FA FB : ASDClosedGraph.TwoForm S.bundle),
      ASDClosedGraph.CurvatureRepresents S.bundle A.val.val FA →
      ASDClosedGraph.CurvatureRepresents S.bundle B.val.val FB →
      let G := S.completion
      let P := ASDGeometry.Complement G
      letI : MeasurableSpace P := borel P
      let κ := nativeSignedCurvatureDifference S A B
      let j := nativeRelativeDerivativeDensity S A B
      (∀ (φ : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ φ → HasCompactSupport φ →
        Integrable (fun p => φ p * κ p) S.measure ∧
        Integrable (j φ) S.measure ∧
        (∫ p, φ p * κ p ∂S.measure) = -(∫ p, j φ p ∂S.measure)) ∧
      ∀ (L : Set P), IsCompact L → nativeConnectionsAgreeOutside S A B L →
        (∀ p ∉ L, κ p = 0 ∧ originalGlobalNativeRelativeThreeForm S.bundle A B p = 0) ∧
        Integrable κ S.measure ∧ (∫ p, κ p ∂S.measure) = 0

section CalcCompact
variable {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d ν omega)
local notation "R4" => (𝓡 4)
variable (A B : ASDConfiguration.SmoothSU2Connection S.bundle)

private theorem actual_signed_chart_kappa_on_box
    (FA FB : ASDClosedGraph.TwoForm S.bundle)
    (hFA : ASDClosedGraph.CurvatureRepresents S.bundle A.val.val FA)
    (hFB : ASDClosedGraph.CurvatureRepresents S.bundle B.val.val FB)
    (a : (ASDGeometry.Complement S.completion)) (lo hi : Fin 4 → ℝ) (hle : lo ≤ hi)
    (hBox : rankBox lo hi ⊆ originalNativeFrameOpen S.bundle a)
    (z : E4) (hz : z ∈ rankBox lo hi) :
    AdjointCoordinateDensity.density S.completion S.metricData.metric a z * (nativeSignedCurvatureDifference S A B) (originalInverseChart a z) =
      originalOrientedBoxSign a lo *
        (rank_read (originalNativeMatrixColumn S.bundle A a) z -
         rank_read (originalNativeMatrixColumn S.bundle B a) z) := by
  let Ac := originalNativeMatrixColumn S.bundle A a
  let Bc := originalNativeMatrixColumn S.bundle B a
  let ρ := AdjointCoordinateDensity.density S.completion S.metricData.metric a
  have ht : z ∈ (extChartAt I4 a).target := (hBox hz).1
  have hn := genuineExtOrientationCoefficient_nonzero_in_actual_chart a z ht
  let sign := nativeOrientationSign (genuineExtOrientationCoefficient a z)
  have hsign : sign = originalOrientedBoxSign a lo :=
    actual_original_closed_box_has_its_one_native_sign a lo hi hle (fun y hy => (hBox hy).1) z hz
  have hRead := the_two_actual_curvatures_share_their_original_native_matrix_read S A B FA FB hFA hFB a z (hBox hz)
  obtain ⟨o,ha,hb⟩ := hRead
  have hAs : ASDConfiguration.kappaDensity S.bundle S.metricData.metric A (originalInverseChart a z) * ρ z =
      sign * rank_read Ac z :=
    actual_connection_chart_read_with_both_native_signs S.bundle S.metricData.metric A FA hFA a Ac z ht hn o ha
  have hBs : ASDConfiguration.kappaDensity S.bundle S.metricData.metric B (originalInverseChart a z) * ρ z =
      sign * rank_read Bc z :=
    actual_connection_chart_read_with_both_native_signs S.bundle S.metricData.metric B FB hFB a Bc z ht hn o hb
  unfold nativeSignedCurvatureDifference
  rw [mul_sub,mul_comm (ρ z),mul_comm (ρ z),hAs,hBs,hsign,mul_sub]

private theorem actual_intrinsic_top_read_after_native_measure
    (a : (ASDGeometry.Complement S.completion)) (z : E4) (hz : z ∈ (extChartAt I4 a).target)
    (T : TangentSpace R4 (originalInverseChart a z) [⋀^Fin 4]→L[ℝ] ℝ) :
    AdjointCoordinateDensity.density S.completion S.metricData.metric a z *
        (T (ASDGeometry.tangentFrame S.completion (originalInverseChart a z)) /
          ASDGeometry.volumeCoefficient S.completion S.metricData.metric (originalInverseChart a z)) =
      nativeOrientationSign (genuineExtOrientationCoefficient a z) * T (chartFrame a z) := by
  let p := originalInverseChart a z
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map
    (ASDGeometry.tangentCoordinates S.completion p).symm.toLinearEquiv
  let v := chartFrame a z
  let ρ := AdjointCoordinateDensity.density S.completion S.metricData.metric a z
  let m := ASDGeometry.volumeCoefficient S.completion S.metricData.metric p
  let ε := nativeOrientationSign (genuineExtOrientationCoefficient a z)
  let t := T (ASDGeometry.tangentFrame S.completion p)
  have hB : (b : Fin 4 → TangentSpace R4 p) = ASDGeometry.tangentFrame S.completion p := rfl
  have hTv : T v = t * b.det v := by
    have hv := congrArg (fun L : TangentSpace R4 p [⋀^Fin 4]→ₗ[ℝ] ℝ => L v)
      (T.toAlternatingMap.eq_smul_basis_det b)
    change T v = T b * b.det v at hv
    rw [hB] at hv
    exact hv
  have hn := genuineExtOrientationCoefficient_nonzero_in_actual_chart a z hz
  have hF : m * b.det v = ε * ρ := actual_signed_rank_volume_factor S.completion S.metricData.metric a z hn
  have hε : ε * ε = 1 := native_sign_square _
  have hm : m ≠ 0 := by
    intro hm
    have h0 : ε * ρ = 0 := by rw [← hF,hm,zero_mul]
    rcases mul_eq_zero.mp h0 with h0|h0
    · simp [h0] at hε
    · exact (AdjointCoordinateDensity.density_pos S.metricData.metric a z hz).ne' h0
  change ρ * (t / m) = ε * T v
  calc
    ρ * (t / m) = (ε * ε) * (ρ * (t / m)) := by rw [hε,one_mul]
    _ = ε * (t * (ε * ρ) / m) := by ring
    _ = ε * (t * (m * b.det v) / m) := by rw [← hF]
    _ = ε * (t * b.det v) := by congr 1; field_simp
    _ = ε * T v := by rw [hTv]

private theorem native_chart_cutoff_derivative
    (f : (ASDGeometry.Complement S.completion) → ℝ) (hf : ContMDiff R4 IR ∞ f) (a : (ASDGeometry.Complement S.completion))
    (z : E4) (hz : z ∈ originalNativeFrameOpen S.bundle a) (v : E4) :
    fderiv ℝ (f ∘ originalInverseChart a) z v =
      mvfderiv R4 f (originalInverseChart a z) (originalRelativeNativeChartTangent a z v) := by
  have hφ := originalInverseChart_smooth_on_actual_frame S.bundle a
  have hAt := (hφ z hz).contMDiffAt ((originalNativeFrameOpen_open S.bundle a).mem_nhds hz)
  let v₀ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v
  have hD := mvfderiv_comp_apply z (hf.mdifferentiableAt (by simp)) (hAt.mdifferentiableAt (by simp)) v₀
  rw [mvfderiv_eq_fderiv,ContinuousLinearMap.comp_apply] at hD
  have hV : ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z) : _ →L[ℝ] E4) v₀ = v :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).apply_symm_apply v
  rw [hV] at hD
  exact hD

/-- Computed using the genuine global alternating form, not defined from the
coordinate answer: every omitted triple and its sign survive the pullback. -/
private theorem native_chart_test_wedge_read
    (A B : ASDConfiguration.SmoothSU2Connection S.bundle) (f : (ASDGeometry.Complement S.completion) → ℝ) (hf : ContMDiff R4 IR ∞ f)
    (a : (ASDGeometry.Complement S.completion)) (z : E4) (hz : z ∈ originalNativeFrameOpen S.bundle a) :
    nativeDifferentialWedgedWithRelative S A B f (originalInverseChart a z) (chartFrame a z) =
      ∑ i : Fin 4, fderiv ℝ (f ∘ originalInverseChart a) z (rbasis i) *
        nativeRelativeRealNormalization
          (rawSignedNativeRelativeCoeffs (nativeTwoFrameRelativeForm
            (originalNativeMatrixColumn S.bundle A a) (originalNativeMatrixColumn S.bundle B a) z) i) := by
  let p := originalInverseChart a z
  let D := originalRelativeNativeChartTangent a z
  let Tc := nativeTwoFrameRelativeForm (originalNativeMatrixColumn S.bundle A a)
    (originalNativeMatrixColumn S.bundle B a) z
  have hv (i : Fin 4) : chartFrame a z i = D (rbasis i) := by
    simp only [chartFrame, D, originalRelativeNativeChartTangent, originalInverseChart,
      rbasis, EuclideanSpace.basisFun_apply]
    rfl
  rw [native_differential_wedge_apply S A B f]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hv, ← native_chart_cutoff_derivative S f hf a z hz]
  have hremove : i.removeNth (chartFrame a z) = fun k => D ((i.removeNth rbasis) k) := by
    funext k
    exact hv (i.succAbove k)
  rw [hremove]
  change ((-1 : ℤ) ^ i.val) •
    (fderiv ℝ (f ∘ originalInverseChart a) z (rbasis i) •
      (actualNativeRelativeChartPullback (originalGlobalNativeRelativeThreeForm S.bundle A B) a z (i.removeNth rbasis))) = _
  rw [original_global_relative_threeform_reads_on_each_same_native_chart S A B a z hz]
  change ((-1 : ℤ) ^ i.val) •
    (fderiv ℝ (f ∘ originalInverseChart a) z (rbasis i) *
      nativeRelativeRealNormalization (Tc (i.removeNth rbasis))) = _
  rw [← Int.cast_smul_eq_zsmul ℝ, smul_eq_mul, mul_left_comm]
  congr 1
  rw [show (((-1 : ℤ) ^ i.val : ℤ) : ℝ) = (-1 : ℝ)^i.val by simp]
  change (-1 : ℝ)^i.val • nativeRelativeRealNormalization (Tc (i.removeNth rbasis)) = _
  rw [← map_smul, native_real_sign_multiplies_the_exact_omitted_basis_triple]

/-- The unweighted kappa and derivative correction transport with exactly the
same native metric and physical orientation multiplier, separately. -/
private theorem native_chart_signed_weighted_test_rows
    (FA FB : ASDClosedGraph.TwoForm S.bundle)
    (hFA : ASDClosedGraph.CurvatureRepresents S.bundle A.val.val FA)
    (hFB : ASDClosedGraph.CurvatureRepresents S.bundle B.val.val FB)
    (f : (ASDGeometry.Complement S.completion) → ℝ) (hf : ContMDiff R4 IR ∞ f) (a : (ASDGeometry.Complement S.completion))
    (lo hi : Fin 4 → ℝ) (hle : lo ≤ hi)
    (hBox : rankBox lo hi ⊆ originalNativeFrameOpen S.bundle a) :
    let χ := f ∘ originalInverseChart a
    let Ac := originalNativeMatrixColumn S.bundle A a
    let Bc := originalNativeMatrixColumn S.bundle B a
    let ρ := AdjointCoordinateDensity.density S.completion S.metricData.metric a
    let ε := originalOrientedBoxSign a lo
    let cor := fun z => ∑ i : Fin 4, fderiv ℝ χ z (rbasis i) *
      nativeRelativeRealNormalization (rawSignedNativeRelativeCoeffs (nativeTwoFrameRelativeForm Ac Bc z) i)
    ∀ z ∈ rankBox lo hi,
      ρ z * (χ z * (nativeSignedCurvatureDifference S A B) (originalInverseChart a z)) =
        ε * (χ z * (rank_read Ac z - rank_read Bc z)) ∧
      ρ z * (nativeRelativeDerivativeDensity S A B) f (originalInverseChart a z) = ε * cor z := by
  intro χ Ac Bc ρ ε cor z hz
  have htarget : z ∈ (extChartAt I4 a).target := (hBox hz).1
  have hS' : nativeOrientationSign (genuineExtOrientationCoefficient a z) = ε :=
    actual_original_closed_box_has_its_one_native_sign a lo hi hle (fun y hy => (hBox hy).1) z hz
  constructor
  · rw [mul_left_comm,actual_signed_chart_kappa_on_box S A B FA FB hFA hFB a lo hi hle hBox z hz,mul_left_comm]
  · unfold nativeRelativeDerivativeDensity
    rw [actual_intrinsic_top_read_after_native_measure S a z htarget, hS',
      native_chart_test_wedge_read S A B f hf a z (hBox hz)]

open private originalNativeRelativeCartanFlux from
  KnotHolonomy.ProofExecution20261113.OriginalNativeCurvaturePairHasItsActualSignedPhysicalBoxTransgression

private theorem chart_flux_is_the_same_intrinsic_omitted_triple
    (Ac Bc : RankForm) (z : E4) (i : Fin 4) :
    originalNativeRelativeCartanFlux Ac Bc i z =
      rawSignedNativeRelativeCoeffs (nativeTwoFrameRelativeForm Ac Bc z) i := by
  have h := (Classical.choose_spec the_same_weighted_relative_integrals_keep_their_actual_oriented_chart_values).1
  unfold originalNativeRelativeCartanFlux rawSignedNativeRelativeCoeffs
  dsimp only
  fin_cases i
  · exact (h Ac Bc z 1 2 3).symm
  · exact congrArg Neg.neg (h Ac Bc z 0 2 3).symm
  · exact (h Ac Bc z 0 1 3).symm
  · exact congrArg Neg.neg (h Ac Bc z 0 1 2).symm

private theorem actual_weighted_compact_native_cell_is_zero
    (a : (ASDGeometry.Complement S.completion)) (Ac Bc : RankForm) (χ : E4 → ℝ)
    (hAB : ∀ i : Fin 4, ContDiffOn ℝ ∞ (Ac i) (originalNativeFrameOpen S.bundle a) ∧
      ContDiffOn ℝ ∞ (Bc i) (originalNativeFrameOpen S.bundle a))
    (hχ : ContDiffOn ℝ ∞ χ (originalNativeFrameOpen S.bundle a))
    (lo hi : Fin 4 → ℝ) (hle : lo ≤ hi)
    (hBox : rankBox lo hi ⊆ originalNativeFrameOpen S.bundle a)
    (hFace : ∀ i : Fin 4, ∀ z ∈ Icc (lo ∘ i.succAbove) (hi ∘ i.succAbove),
      χ (rankPack (i.insertNth (lo i) z)) = 0 ∧ χ (rankPack (i.insertNth (hi i) z)) = 0) :
    (∫ z in rankBox lo hi,
      χ z * (rank_read Ac z - rank_read Bc z) +
        ∑ i : Fin 4, fderiv ℝ χ z (rbasis i) *
          nativeRelativeRealNormalization (rawSignedNativeRelativeCoeffs (nativeTwoFrameRelativeForm Ac Bc z) i)) = 0 := by
  let H := fun z : E4 => χ z * (rank_read Ac z - rank_read Bc z) +
      ∑ i : Fin 4, fderiv ℝ χ z (rbasis i) *
        ((originalNativeRelativeCartanFlux Ac Bc i z).re / (8 * Real.pi ^ 2))
  have hOriginal := (the_same_relative_cutoff_flux_supplies_its_actual_collared_boundary
    (originalNativeFrameOpen S.bundle a) Ac Bc χ (originalNativeFrameOpen_open S.bundle a) hAB hχ lo hi hle hBox).1
  change (∫ z in Icc lo hi, H (rankPack z)) =
    ∑ i : Fin 4,
      ((∫ y in Icc (lo ∘ i.succAbove) (hi ∘ i.succAbove),
        χ (rankPack (i.insertNth (hi i) y)) *
          ((originalNativeRelativeCartanFlux Ac Bc i
            (rankPack (i.insertNth (hi i) y))).re / (8 * Real.pi ^ 2))) -
       (∫ y in Icc (lo ∘ i.succAbove) (hi ∘ i.succAbove),
        χ (rankPack (i.insertNth (lo i) y)) *
          ((originalNativeRelativeCartanFlux Ac Bc i
            (rankPack (i.insertNth (lo i) y))).re / (8 * Real.pi ^ 2)))) at hOriginal
  have hr (i : Fin 4) (t : ℝ) (ht : t = lo i ∨ t = hi i) :
      (∫ y in Icc (lo ∘ i.succAbove) (hi ∘ i.succAbove),
        χ (rankPack (i.insertNth t y)) *
          ((originalNativeRelativeCartanFlux Ac Bc i
            (rankPack (i.insertNth t y))).re / (8 * Real.pi ^ 2))) = 0 := by
    calc
      _ = ∫ _ in Icc (lo ∘ i.succAbove) (hi ∘ i.succAbove), (0 : ℝ) := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro y hy
        have hz : χ (rankPack (i.insertNth t y)) = 0 := by
          rcases ht with rfl|rfl
          exact (hFace i y hy).1
          exact (hFace i y hy).2
        change χ (rankPack (i.insertNth t y)) * _ = 0
        rw [hz,zero_mul]
      _ = 0 := by simp
  have hrhs : (∫ z in Icc lo hi, H (rankPack z)) = 0 := by
    rw [hOriginal]
    simp only [hr _ _ (Or.inr rfl), hr _ _ (Or.inl rfl), sub_self, Finset.sum_const_zero]
  have hMP : MeasurePreserving rankPack volume volume := PiLp.volume_preserving_toLp (Fin 4)
  have hVolume := hMP.setIntegral_image_emb rankPack.toHomeomorph.measurableEmbedding H (Icc lo hi)
  have hH : (fun z : E4 => χ z * (rank_read Ac z - rank_read Bc z) +
      ∑ i : Fin 4, fderiv ℝ χ z (rbasis i) *
        nativeRelativeRealNormalization (rawSignedNativeRelativeCoeffs (nativeTwoFrameRelativeForm Ac Bc z) i)) = H := by
    funext z
    simp only [H,native_relative_real_normalization_value,chart_flux_is_the_same_intrinsic_omitted_triple]
  rw [hH]
  exact hVolume.trans hrhs

private theorem zero_off_set_integral_exact
    {M : Type*} [MeasurableSpace M] {m : Measure M} {D : Set M} (hD : MeasurableSet D)
    (g : M → ℝ) (hg : IntegrableOn g D m) (hz : ∀ x ∉ D, g x = 0) :
    Integrable g m ∧ (∫ x, g x ∂m) = ∫ x in D, g x ∂m := by
  have hI : D.indicator g = g := by
    funext x
    by_cases h : x ∈ D
    · exact Set.indicator_of_mem h _
    · rw [Set.indicator_of_notMem h, hz x h]
  constructor
  · rw [← hI]
    exact (integrable_indicator_iff hD).2 hg
  · rw [← integral_indicator hD,hI]

private theorem smooth_test_derivative_zero_outside_tsupport
    (f : (ASDGeometry.Complement S.completion) → ℝ) (p : (ASDGeometry.Complement S.completion)) (hp : p ∉ tsupport f) :
    mvfderiv R4 f p = 0 := by
  have hE : f =ᶠ[𝓝 p] (fun _ : (ASDGeometry.Complement S.completion) => (0 : ℝ)) := by
    filter_upwards [(isClosed_closure.isOpen_compl : IsOpen (tsupport f)ᶜ).mem_nhds hp]
      with x hx
    exact image_eq_zero_of_notMem_tsupport hx
  change mfderiv R4 IR f p = 0
  rw [hE.mfderiv_eq,mfderiv_const, ContinuousLinearMap.comp_zero]

private theorem localized_native_relative_stokes
    (hS : S.GeometryConditions)
    (FA FB : ASDClosedGraph.TwoForm S.bundle)
    (hFA : ASDClosedGraph.CurvatureRepresents S.bundle A.val.val FA)
    (hFB : ASDClosedGraph.CurvatureRepresents S.bundle B.val.val FB)
    (a : (ASDGeometry.Complement S.completion)) (lo hi : Fin 4 → ℝ) (hle : lo ≤ hi)
    (hBox : rankBox lo hi ⊆ originalNativeFrameOpen S.bundle a)
    (f : (ASDGeometry.Complement S.completion) → ℝ) (hf : ContMDiff R4 IR ∞ f)
    (hSupp : tsupport f ⊆ nativeRankRegion a (rankBox lo hi))
    (hFace : ∀ i : Fin 4, ∀ y ∈ Icc (lo ∘ i.succAbove) (hi ∘ i.succAbove),
      f (originalInverseChart a (rankPack (i.insertNth (lo i) y))) = 0 ∧
      f (originalInverseChart a (rankPack (i.insertNth (hi i) y))) = 0) :
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel (ASDGeometry.Complement S.completion)
    Integrable (fun p => f p * (nativeSignedCurvatureDifference S A B) p) S.measure ∧ Integrable ((nativeRelativeDerivativeDensity S A B) f) S.measure ∧
      (∫ p, f p * (nativeSignedCurvatureDifference S A B) p ∂S.measure) = -(∫ p, (nativeRelativeDerivativeDensity S A B) f p ∂S.measure) := by
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel (ASDGeometry.Complement S.completion)
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  let C := rankBox lo hi
  let W := nativeRankRegion a C
  let V := originalNativeFrameOpen S.bundle a
  let ρ := AdjointCoordinateDensity.density S.completion S.metricData.metric a
  let Ac := originalNativeMatrixColumn S.bundle A a
  let Bc := originalNativeMatrixColumn S.bundle B a
  let ε := originalOrientedBoxSign a lo
  let χ := f ∘ originalInverseChart a
  let L := fun z => χ z * (rank_read Ac z - rank_read Bc z)
  let corr := fun z => ∑ i : Fin 4, fderiv ℝ χ z (rbasis i) *
    nativeRelativeRealNormalization (rawSignedNativeRelativeCoeffs (nativeTwoFrameRelativeForm Ac Bc z) i)
  let fκ := fun p => f p * (nativeSignedCurvatureDifference S A B) p
  have hC : IsCompact C := isCompact_Icc.image rankPack.continuous
  have ht : C ⊆ (extChartAt I4 a).target := fun z hz => (hBox hz).1
  have hW : MeasurableSet W := (nativeRankRegion_compact a C hC ht).measurableSet
  have hV : IsOpen V := originalNativeFrameOpen_open S.bundle a
  have hA (i : Fin 4) : ContDiffOn ℝ ∞ (Ac i) V := originalNativeMatrixColumn_smooth S.bundle A a i
  have hB (i : Fin 4) : ContDiffOn ℝ ∞ (Bc i) V := originalNativeMatrixColumn_smooth S.bundle B a i
  have hχm : ContMDiffOn I4 IR ∞ χ V :=
    (hf.contMDiffOn (s := Set.univ)).comp (originalInverseChart_smooth_on_actual_frame S.bundle a)
      (fun _ _ => Set.mem_univ _)
  have hχ : ContDiffOn ℝ ∞ χ V := hχm.contDiffOn
  have hpos (z : E4) (hz : z ∈ C) : 0 < ρ z := AdjointCoordinateDensity.density_pos S.metricData.metric a z (ht hz)
  have hρ : ContinuousOn ρ C := (AdjointCoordinateDensity.density_contDiffOn S.metricData.metric a).continuousOn.mono ht
  have hL : ContinuousOn L C := (hχ.continuousOn.mul
    ((rank_read_continuous_on_original_open Ac V hV hA).sub
      (rank_read_continuous_on_original_open Bc V hV hB))).mono hBox
  have hFlux := (actual_b2674_relative_tensor_has_its_original_B904_signed_derivative V Ac Bc hV
    (fun i => ⟨hA i,hB i⟩)).1
  have hcor : ContinuousOn corr C := by
    apply ContinuousOn.mono _ hBox
    apply continuousOn_finsetSum
    intro i hi0
    exact ((hχ.continuousOn_fderiv_of_isOpen hV (by simp)).clm_apply continuousOn_const).mul
      (nativeRelativeRealNormalization.continuous.comp_continuousOn ((hFlux i).continuousOn))
  have hp := native_chart_signed_weighted_test_rows S A B FA FB hFA hFB f hf a lo hi hle hBox
  have hκC : ContinuousOn (fκ ∘ originalInverseChart a) C := by
    apply ((continuousOn_const.mul hL).div hρ (fun z hz => (hpos z hz).ne')).congr
    intro z hz
    exact (eq_div_iff (hpos z hz).ne').mpr (by rw [mul_comm]; exact (hp z hz).1)
  have hjC : ContinuousOn ((nativeRelativeDerivativeDensity S A B) f ∘ originalInverseChart a) C := by
    apply ((continuousOn_const.mul hcor).div hρ (fun z hz => (hpos z hz).ne')).congr
    intro z hz
    exact (eq_div_iff (hpos z hz).ne').mpr (by rw [mul_comm]; exact (hp z hz).2)
  obtain ⟨hIκ,hmκ⟩ := actual_native_box_measure_pulls_smooth_local_values S hS a C hC ht fκ hκC
  obtain ⟨hIj,hmj⟩ := actual_native_box_measure_pulls_smooth_local_values S hS a C hC ht ((nativeRelativeDerivativeDensity S A B) f) hjC
  have zeroκ (p : (ASDGeometry.Complement S.completion)) (hp : p ∉ W) : fκ p = 0 := by
    have hfp : f p = 0 := image_eq_zero_of_notMem_tsupport (fun h => hp (hSupp h))
    change f p * (nativeSignedCurvatureDifference S A B) p = 0
    rw [hfp,zero_mul]
  have zeroj (p : (ASDGeometry.Complement S.completion)) (hp : p ∉ W) : (nativeRelativeDerivativeDensity S A B) f p = 0 := by
    unfold nativeRelativeDerivativeDensity
    rw [native_differential_wedge_apply, smooth_test_derivative_zero_outside_tsupport S f p (fun h => hp (hSupp h))]
    simp
  obtain ⟨Iκ,totalκ⟩ := zero_off_set_integral_exact hW fκ hIκ zeroκ
  obtain ⟨Ij,totalj⟩ := zero_off_set_integral_exact hW ((nativeRelativeDerivativeDensity S A B) f) hIj zeroj
  have massκ : (∫ p, fκ p ∂S.measure) = ε * (∫ z in C,L z) := by
    rw [totalκ,hmκ, ← integral_const_mul]
    exact setIntegral_congr_fun hC.measurableSet (fun z hz => (hp z hz).1)
  have massj : (∫ p, (nativeRelativeDerivativeDensity S A B) f p ∂S.measure) = ε * (∫ z in C,corr z) := by
    rw [totalj,hmj, ← integral_const_mul]
    exact setIntegral_congr_fun hC.measurableSet (fun z hz => (hp z hz).2)
  have hzero := actual_weighted_compact_native_cell_is_zero S a Ac Bc χ
    (fun i => ⟨hA i,hB i⟩) hχ lo hi hle hBox hFace
  change (∫ z in C, L z + corr z) = 0 at hzero
  rw [integral_add (hL.integrableOn_compact hC) (hcor.integrableOn_compact hC)] at hzero
  refine ⟨Iκ,Ij,?_⟩
  change (∫ p, fκ p ∂S.measure) = - (∫ p, (nativeRelativeDerivativeDensity S A B) f p ∂S.measure)
  rw [massκ,massj]
  have hneg := eq_neg_of_add_eq_zero_left hzero
  rw [hneg, mul_neg]

end CalcCompact

section FiniteCompactNativeTests
variable {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d ν omega)
local notation "R4" => (𝓡 4)
variable (A B : ASDConfiguration.SmoothSU2Connection S.bundle)

/-- Compact outer box and the coordinatewise strict inner open. The
center is the actual B2807 original native chart-center point. -/
private theorem exists_actual_box_neighborhood (a : (ASDGeometry.Complement S.completion)) :
    ∃ (lo hi : Fin 4 → ℝ) (V : Set (ASDGeometry.Complement S.completion)), lo ≤ hi ∧
      rankBox lo hi ⊆ originalNativeFrameOpen S.bundle a ∧
      IsOpen V ∧ a ∈ V ∧ V ⊆ nativeRankRegion a (rankBox lo hi) ∧
      ∀ i : Fin 4, ∀ y ∈ Icc (lo ∘ i.succAbove) (hi ∘ i.succAbove),
        originalInverseChart a (rankPack (i.insertNth (lo i) y)) ∉ V ∧
        originalInverseChart a (rankPack (i.insertNth (hi i) y)) ∉ V := by
  let e0 := extChartAt I4 a
  let m := rankPack.symm (originalRelativeNativeChartCenter a)
  let O := rankPack ⁻¹' originalNativeFrameOpen S.bundle a
  have hO : IsOpen O := (originalNativeFrameOpen_open S.bundle a).preimage rankPack.continuous
  have hm : m ∈ O := by
    simpa only [O,m, mem_preimage, ContinuousLinearEquiv.apply_symm_apply] using
      original_relative_native_actual_center_lies_in_its_own_frame S.bundle a
  obtain ⟨ε,hε,hεO⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hm)
  let r := ε / 2
  let lo (i : Fin 4) := m i - r
  let hi (i : Fin 4) := m i + r
  have hr : 0 < r := by dsimp [r]; linarith
  have hle : lo ≤ hi := fun i => by dsimp [lo,hi]; linarith
  have hC (z : Fin 4 → ℝ) (hz : z ∈ Icc lo hi) : z ∈ Metric.closedBall m r := by
    rw [Metric.mem_closedBall,dist_pi_le_iff hr.le]
    intro i
    rw [Real.dist_eq, abs_le]
    have hlow := hz.1 i
    have hhigh := hz.2 i
    simp [lo,hi] at hlow hhigh
    exact ⟨by linarith,by linarith⟩
  have hBox : rankBox lo hi ⊆ originalNativeFrameOpen S.bundle a := by
    rintro x ⟨z,hz,rfl⟩
    have hrε : r < ε := by dsimp [r]; linarith
    exact hεO (Metric.closedBall_subset_ball hrε (hC z hz))
  let W := rankPack '' Metric.ball m r
  let V := e0.source ∩ e0 ⁻¹' W
  have hW : IsOpen W := rankPack.toHomeomorph.isOpenMap _ Metric.isOpen_ball
  have hV : IsOpen V := (continuousOn_extChartAt (I := R4) a).isOpen_inter_preimage
    (isOpen_extChartAt_source a) hW
  have ha : a ∈ V := by
    refine ⟨mem_extChartAt_source a,?_⟩
    exact ⟨m,Metric.mem_ball_self hr,rankPack.apply_symm_apply _⟩
  have hOpen : Metric.ball m r ⊆ Icc lo hi := by
    intro z hz
    have hp := (dist_pi_le_iff hr.le).1 (le_of_lt (Metric.mem_ball.mp hz))
    constructor <;> intro i
    · have hz0 := (abs_le.mp (by simpa only [Real.dist_eq] using hp i)).1
      dsimp [lo]; linarith
    · have hz0 := (abs_le.mp (by simpa only [Real.dist_eq] using hp i)).2
      dsimp [hi]; linarith
  have hWV : V ⊆ nativeRankRegion a (rankBox lo hi) := by
    rintro x ⟨hx,⟨z,hz,hz0⟩⟩
    exact ⟨hx,⟨z,hOpen hz,hz0⟩⟩
  refine ⟨lo,hi,V,hle,hBox,hV,ha,hWV,?_⟩
  intro i y hy
  have face (t : ℝ) (ht : t = lo i ∨ t = hi i) :
      originalInverseChart a (rankPack (i.insertNth t y)) ∉ V := by
    have hc : i.insertNth t y ∈ Icc lo hi := by
      have hlow : lo i ≤ t := by rcases ht with rfl|rfl; exact le_rfl; exact hle i
      have hhigh : t ≤ hi i := by rcases ht with rfl|rfl; exact hle i; exact le_rfl
      exact ⟨Fin.le_insertNth_iff.mpr ⟨hlow,hy.1⟩,Fin.insertNth_le_iff.mpr ⟨hhigh,hy.2⟩⟩
    have hct := (hBox ⟨_,hc,rfl⟩).1
    rintro ⟨_,⟨v,hv,hEq⟩⟩
    have hEq' : v = i.insertNth t y := rankPack.injective
      (hEq.trans (e0.right_inv hct))
    rw [hEq'] at hv
    have hb := (dist_pi_lt_iff hr).1 (Metric.mem_ball.mp hv) i
    rw [Real.dist_eq,Fin.insertNth_apply_same] at hb
    rcases ht with h|h
    · rw [h] at hb
      have hlow := (abs_lt.mp hb).1
      dsimp [lo] at hlow
      linarith
    · rw [h] at hb
      have hhigh := (abs_lt.mp hb).2
      dsimp [hi] at hhigh
      linarith
  exact ⟨face _ (Or.inl rfl),face _ (Or.inr rfl)⟩

private theorem actual_native_test_derivative_sum {ι : Type*} (s : Finset ι)
    (f : ι → (ASDGeometry.Complement S.completion) → ℝ) (hf : ∀ i, ContMDiff R4 IR ∞ (f i))
    (p : (ASDGeometry.Complement S.completion)) (v : TangentSpace R4 p) :
    mvfderiv R4 (fun y => ∑ i ∈ s, f i y) p v =
      ∑ i ∈ s, mvfderiv R4 (f i) p v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,mvfderiv_const,_root_.zero_apply]
  | insert i s hi ih =>
    have hs : ContMDiff R4 IR ∞ (fun p => ∑ k ∈ s, f k p) :=
      contMDiff_finsetSum (fun k _ => hf k)
    simp only [Finset.sum_insert hi]
    rw [mvfderiv_fun_add ((hf i).mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp)),add_apply,ih]

private theorem actual_native_test_signed_wedge_sum {ι : Type*} (s : Finset ι)
    (f : ι → (ASDGeometry.Complement S.completion) → ℝ) (hf : ∀ i, ContMDiff R4 IR ∞ (f i)) (p : (ASDGeometry.Complement S.completion)) :
    (nativeRelativeDerivativeDensity S A B) (fun y => ∑ i ∈ s, f i y) p = ∑ i ∈ s, (nativeRelativeDerivativeDensity S A B) (f i) p := by
  classical
  let v := ASDGeometry.tangentFrame S.completion p
  unfold nativeRelativeDerivativeDensity
  simp only [native_differential_wedge_apply, actual_native_test_derivative_sum S s f hf p]
  rw [← Finset.sum_div]
  simp only [Finset.sum_smul, Finset.smul_sum]
  congr 1
  exact Finset.sum_comm

private theorem all_actual_global_compact_tests_stokes
    (hS : S.GeometryConditions)
    (FA FB : ASDClosedGraph.TwoForm S.bundle)
    (hFA : ASDClosedGraph.CurvatureRepresents S.bundle A.val.val FA)
    (hFB : ASDClosedGraph.CurvatureRepresents S.bundle B.val.val FB)
    (f : (ASDGeometry.Complement S.completion) → ℝ) (hf : ContMDiff R4 IR ∞ f) (hF : HasCompactSupport f) :
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel (ASDGeometry.Complement S.completion)
    Integrable (fun p => f p * (nativeSignedCurvatureDifference S A B) p) S.measure ∧ Integrable ((nativeRelativeDerivativeDensity S A B) f) S.measure ∧
      (∫ p, f p * (nativeSignedCurvatureDifference S A B) p ∂S.measure) = -(∫ p, (nativeRelativeDerivativeDensity S A B) f p ∂S.measure) := by
  classical
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel (ASDGeometry.Complement S.completion)
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  letI : LocallyCompactSpace (ASDGeometry.Complement S.completion) := ChartedSpace.locallyCompactSpace (Model 4) (ASDGeometry.Complement S.completion)
  letI : SigmaCompactSpace (ASDGeometry.Complement S.completion) := inferInstance
  choose lo hi V hle hbox hV ha hVb hfaces using exists_actual_box_neighborhood S
  have hcover : tsupport f ⊆ ⋃ a, V a := fun p _ => mem_iUnion_of_mem p (ha p)
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate R4
    (isClosed_closure : IsClosed (tsupport f)) V hV hcover
  have hFinite : {a : (ASDGeometry.Complement S.completion) | (support (ρ a) ∩ tsupport f).Nonempty}.Finite :=
    ρ.locallyFinite.finite_nonempty_inter_compact hF
  let s := hFinite.toFinset
  let η (a p : (ASDGeometry.Complement S.completion)) := f p * ρ a p
  have hη (a : (ASDGeometry.Complement S.completion)) : ContMDiff R4 IR ∞ (η a) := hf.mul (ρ a).contMDiff
  have hηV (a : (ASDGeometry.Complement S.completion)) : tsupport (η a) ⊆ V a := fun p hp =>
    hρ a (tsupport_mul_subset_right hp)
  have hvalue (p : (ASDGeometry.Complement S.completion)) : (∑ a ∈ s, η a p) = f p := by
    by_cases hp : p ∈ tsupport f
    · have hs : ρ.finsupport p ⊆ s := by
        intro q hq
        change q ∈ hFinite.toFinset
        rw [hFinite.mem_toFinset]
        exact ⟨p,((ρ.mem_finsupport p).1 hq),hp⟩
      unfold η
      rw [← Finset.mul_sum,ρ.sum_finsupport' p hp hs,mul_one]
    · simp only [η,image_eq_zero_of_notMem_tsupport hp,zero_mul,Finset.sum_const_zero]
  have hLoc (a : (ASDGeometry.Complement S.completion)) : Integrable (fun p => η a p * (nativeSignedCurvatureDifference S A B) p) S.measure ∧ Integrable ((nativeRelativeDerivativeDensity S A B) (η a)) S.measure ∧
      (∫ p, η a p * (nativeSignedCurvatureDifference S A B) p ∂S.measure) = -(∫ p, (nativeRelativeDerivativeDensity S A B) (η a) p ∂S.measure) := by
    apply localized_native_relative_stokes S A B hS FA FB hFA hFB a (lo a) (hi a)
      (hle a) (hbox a) (η a) (hη a) ((hηV a).trans (hVb a))
    intro i y hy
    exact ⟨image_eq_zero_of_notMem_tsupport (fun h => (hfaces a i y hy).1 (hηV a h)),
      image_eq_zero_of_notMem_tsupport (fun h => (hfaces a i y hy).2 (hηV a h))⟩
  have hEκ : (fun p => f p * (nativeSignedCurvatureDifference S A B) p) = fun p => ∑ a ∈ s, η a p * (nativeSignedCurvatureDifference S A B) p := by
    funext p
    rw [← Finset.sum_mul,hvalue]
  have hj : (nativeRelativeDerivativeDensity S A B) f = fun p => ∑ a ∈ s, (nativeRelativeDerivativeDensity S A B) (η a) p := by
    funext p
    rw [← actual_native_test_signed_wedge_sum S A B s η hη p]
    exact congrArg (fun g : (ASDGeometry.Complement S.completion) → ℝ => (nativeRelativeDerivativeDensity S A B) g p) (funext hvalue).symm
  have hIntsκ : ∀ a ∈ s, Integrable (fun p => η a p * (nativeSignedCurvatureDifference S A B) p) S.measure := fun a _ => (hLoc a).1
  have hIntsj : ∀ a ∈ s, Integrable ((nativeRelativeDerivativeDensity S A B) (η a)) S.measure := fun a _ => (hLoc a).2.1
  rw [hEκ,hj]
  refine ⟨integrable_finsetSum s hIntsκ,integrable_finsetSum s hIntsj,?_⟩
  rw [integral_finsetSum s hIntsκ,integral_finsetSum s hIntsj,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun a _ => (hLoc a).2.2)

end FiniteCompactNativeTests

section NativeAgreementOffCompact
variable {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d ν omega)
local notation "R4" => (𝓡 4)
variable (A B : ASDConfiguration.SmoothSU2Connection S.bundle)

open private basis_ext from
  KnotHolonomy.ProofExecution20261113.OriginalRelativeThreeFormIsNaturalForActualChartChanges

private theorem same_native_operator_has_same_original_matrix_column
    (A B : ASDConfiguration.SmoothSU2Connection S.bundle) (L : Set (ASDGeometry.Complement S.completion)) (hEq : nativeConnectionsAgreeOutside S A B L)
    (a : (ASDGeometry.Complement S.completion)) (z : E4) (hz : z ∈ originalNativeFrameOpen S.bundle a)
    (hp : originalInverseChart a z ∉ L) (i : Fin 4) :
    originalNativeMatrixColumn S.bundle A a i z = originalNativeMatrixColumn S.bundle B a i z := by
  let EE := S.bundle
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let p := originalInverseChart a z
  let v := originalRelativeNativeChartTangent a z (rbasis i)
  letI := EE.bundle.normedFiber
  letI := EE.bundle.hermitianFiber
  letI := EE.bundle.realNormedFiber
  letI := EE.bundle.scalarTower
  letI := EE.bundle.totalTopology
  letI := EE.bundle.fiberBundle
  letI := EE.bundle.complexVectorBundle
  letI := EE.bundle.realVectorBundle
  letI := EE.bundle.smoothVectorBundle
  letI := EE.fiberBundle
  letI := EE.realVectorBundle
  letI := EE.complexVectorBundle
  have hpFrame : p ∈ frameSet S.bundle a := hz.2
  have hg : gamma S.bundle A a p v = gamma S.bundle B a p v := by
    apply ContinuousLinearMap.coe_injective
    apply (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.ext
    intro l
    change gamma S.bundle A a p v (EuclideanSpace.basisFun (Fin 2) ℂ l) =
      gamma S.bundle B a p v (EuclideanSpace.basisFun (Fin 2) ℂ l)
    rw [gamma_basis,gamma_basis]
    have hs := ((frameColumn_smoothOn S.bundle a l) p hpFrame).contMDiffAt
      ((frameSet_open S.bundle a).mem_nhds hpFrame)
    rw [hEq p hp (frameColumn S.bundle a l) hs]
  change nativeMatrixOnEnd (gamma S.bundle A a p v) = nativeMatrixOnEnd (gamma S.bundle B a p v)
  rw [hg]

private theorem native_relative_tensor_zero_of_equal_columns_at
    (Ac Bc : RankForm) (z : E4) (h : ∀ i, Ac i z = Bc i z) :
    originalRelativeNativeChartForm Ac Bc z = 0 := by
  have hC : nativeTwoFrameRelativeForm Ac Bc z = 0 := by
    apply basis_ext
    intro i j k
    unfold nativeTwoFrameRelativeForm
    rw [(Classical.choose_spec the_same_weighted_relative_integrals_keep_their_actual_oriented_chart_values).1]
    dsimp only
    simp only [h,sub_self,zero_mul,zero_add,smul_zero,Matrix.trace_zero,
      ]
    rfl
  unfold originalRelativeNativeChartForm
  rw [hC]
  ext v
  simp

private theorem original_relative_rows_vanish_outside_same_compact_agreement
    (FA FB : ASDClosedGraph.TwoForm S.bundle)
    (hFA : ASDClosedGraph.CurvatureRepresents S.bundle A.val.val FA)
    (hFB : ASDClosedGraph.CurvatureRepresents S.bundle B.val.val FB)
    (L : Set (ASDGeometry.Complement S.completion)) (hL : IsCompact L) (hEq : nativeConnectionsAgreeOutside S A B L) :
    ∀ p ∉ L, (nativeSignedCurvatureDifference S A B) p = 0 ∧ (originalGlobalNativeRelativeThreeForm S.bundle A B) p = 0 := by
  intro p hp
  let z := originalRelativeNativeChartCenter p
  let Ac := originalNativeMatrixColumn S.bundle A p
  let Bc := originalNativeMatrixColumn S.bundle B p
  have hz : z ∈ originalNativeFrameOpen S.bundle p :=
    original_relative_native_actual_center_lies_in_its_own_frame S.bundle p
  have hc : originalInverseChart p z = p := original_relative_native_actual_center_chart_reads_its_own_point p
  have hOp : IsOpen (originalNativeFrameOpen S.bundle p ∩ (originalInverseChart p) ⁻¹' Lᶜ) := by
    exact (originalInverseChart_smooth_on_actual_frame S.bundle p).continuousOn.isOpen_inter_preimage
      (originalNativeFrameOpen_open S.bundle p) hL.isClosed.isOpen_compl
  have hm : z ∈ originalNativeFrameOpen S.bundle p ∩ (originalInverseChart p) ⁻¹' Lᶜ :=
    ⟨hz, by change originalInverseChart p z ∉ L; rw [hc]; exact hp⟩
  have hg (i : Fin 4) : Ac i =ᶠ[𝓝 z] Bc i := by
    filter_upwards [hOp.mem_nhds hm] with q hq
    exact same_native_operator_has_same_original_matrix_column S A B L hEq p q hq.1 hq.2 i
  have hv (i : Fin 4) : Ac i z = Bc i z := (hg i).self_of_nhds
  have hw : rank_read Ac z = rank_read Bc z := by
    have hc' (i j : Fin 4) : rank_curv Ac i j z = rank_curv Bc i j z := by
      simp only [rank_curv,(hg i).fderiv_eq,(hg j).fderiv_eq,hv i,hv j]
    simp only [rank_read,rank_wedge,hc']
  obtain ⟨lo,hi,V,hle,hBox,_,hpV,hVW,_⟩ := exists_actual_box_neighborhood S p
  have hb : z ∈ rankBox lo hi := (hVW hpV).2
  have hκ := actual_signed_chart_kappa_on_box S A B FA FB hFA hFB p lo hi hle hBox z hb
  change AdjointCoordinateDensity.density S.completion S.metricData.metric p z * (nativeSignedCurvatureDifference S A B) (originalInverseChart p z) =
    originalOrientedBoxSign p lo * (rank_read Ac z - rank_read Bc z) at hκ
  rw [hc,hw,sub_self,mul_zero] at hκ
  have hρ := AdjointCoordinateDensity.density_pos S.metricData.metric p z hz.1
  refine ⟨(mul_eq_zero.mp hκ).resolve_left hρ.ne',?_⟩
  unfold originalGlobalNativeRelativeThreeForm
  change (originalRelativeNativeChartForm Ac Bc z).compContinuousLinearMap
      (originalRelativeActualCenterTangentEquiv S.bundle p).symm.toContinuousLinearMap = _
  rw [native_relative_tensor_zero_of_equal_columns_at Ac Bc z hv]
  ext v
  rfl

private theorem original_compact_operator_difference_has_zero_total
    (hS : S.GeometryConditions)
    (FA FB : ASDClosedGraph.TwoForm S.bundle)
    (hFA : ASDClosedGraph.CurvatureRepresents S.bundle A.val.val FA)
    (hFB : ASDClosedGraph.CurvatureRepresents S.bundle B.val.val FB)
    (L : Set (ASDGeometry.Complement S.completion)) (hL : IsCompact L) (hEq : nativeConnectionsAgreeOutside S A B L) :
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel (ASDGeometry.Complement S.completion)
    (∀ p ∉ L, (nativeSignedCurvatureDifference S A B) p = 0 ∧ (originalGlobalNativeRelativeThreeForm S.bundle A B) p = 0) ∧ Integrable (nativeSignedCurvatureDifference S A B) S.measure ∧ (∫ p, (nativeSignedCurvatureDifference S A B) p ∂S.measure) = 0 := by
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel (ASDGeometry.Complement S.completion)
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  letI : LocallyCompactSpace (ASDGeometry.Complement S.completion) := ChartedSpace.locallyCompactSpace (Model 4) (ASDGeometry.Complement S.completion)
  letI : SigmaCompactSpace (ASDGeometry.Complement S.completion) := inferInstance
  have hOutside := original_relative_rows_vanish_outside_same_compact_agreement S A B FA FB hFA hFB L hL hEq
  obtain ⟨V,hV,hLV,_,hVC⟩ := exists_open_between_and_isCompact_closure hL isOpen_univ (subset_univ L)
  obtain ⟨W,hW,hLW,hWV,_⟩ := exists_open_between_and_isCompact_closure hL hV hLV
  obtain ⟨f,hf,_,hSupp,hOne⟩ := exists_contMDiff_support_eq_eq_one_iff (I := R4) (n := (⊤ : ENat))
    hV isClosed_closure hWV
  have hF : HasCompactSupport f := by
    change IsCompact (tsupport f)
    rw [tsupport,hSupp]
    exact hVC
  have hFκ : (fun p => f p * (nativeSignedCurvatureDifference S A B) p) = (nativeSignedCurvatureDifference S A B) := by
    funext p
    by_cases hp : p ∈ L
    · rw [(hOne p).mp (subset_closure (hLW hp)),one_mul]
    · rw [(hOutside p hp).1,mul_zero]
  have hJ : (nativeRelativeDerivativeDensity S A B) f = 0 := by
    funext p
    change (nativeRelativeDerivativeDensity S A B) f p = 0
    unfold nativeRelativeDerivativeDensity
    rw [native_differential_wedge_apply]
    by_cases hp : p ∈ L
    · have hE : f =ᶠ[𝓝 p] (fun _ : (ASDGeometry.Complement S.completion) => (1 : ℝ)) := by
        filter_upwards [hW.mem_nhds (hLW hp)] with x hx
        exact (hOne x).mp (subset_closure hx)
      have hDeriv : mvfderiv R4 f p = 0 := by
        change mfderiv R4 IR f p = 0
        rw [hE.mfderiv_eq,mfderiv_const, ContinuousLinearMap.comp_zero]
      rw [hDeriv]
      simp
    · rw [(hOutside p hp).2]
      simp
  obtain ⟨hI,_,hm⟩ := all_actual_global_compact_tests_stokes S A B hS FA FB hFA hFB f hf hF
  have hMass : (∫ p, nativeSignedCurvatureDifference S A B p ∂S.measure) = 0 := by
    rw [hFκ,hJ] at hm
    simpa only [Pi.zero_apply,integral_zero,neg_zero] using hm
  exact ⟨hOutside,hFκ ▸ hI,hMass⟩

end NativeAgreementOffCompact

theorem the_same_original_native_curvature_pair_has_its_global_compact_test_stokes :
    ExpectedWholeB2813OriginalGlobalCompactTestStokes.{u} := by
  intro K d ν omega S hS A B FA FB hFA hFB
  exact ⟨fun φ hφ hSupp => all_actual_global_compact_tests_stokes S A B hS FA FB hFA hFB φ hφ hSupp,
    fun L hL hEq => original_compact_operator_difference_has_zero_total S A B hS FA FB hFA hFB L hL hEq⟩

end KnotHolonomy.ProofExecution20261113.OriginalNativeRelativeCurvatureHasItsGlobalCompactTestStokes
