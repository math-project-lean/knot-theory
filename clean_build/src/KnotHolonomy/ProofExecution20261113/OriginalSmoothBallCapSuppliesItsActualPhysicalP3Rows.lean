import KnotHolonomy.ProofExecution20261113.OriginalNormalizedBallCapCarriesItsActualDivergence
import KnotHolonomy.ProofExecution20261113.OriginalNormalizedBallCapHasItsActualInverseAndPasting
import KnotHolonomy.ProofExecution20261113.OriginalHalfSpaceAbsorbsItsActualP3CoefficientDefect

noncomputable section

open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal ContDiff BigOperators Pointwise Matrix

set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothBallCapSuppliesItsActualPhysicalP3Rows

open OriginalNormalZeroHalfSpaceJetsHaveTheirActualReflection (E E3 half atBoundary flatBasis)
open OriginalNormalZeroBallJetsHaveTheirActualFlatCapRows (E4 V)
open OriginalUnitBallHasItsActualInteriorAndCapPartition (Cap)
open OriginalBallCapHasItsActualNormalizedMetricAtTheBoundary
  (normalizedCollar actualPullbackMetric actualPullbackVolume actualConormalMatrix)
open OriginalNormalizedBallCapCarriesItsActualCovectorCurl
  (flatDir jacobian pullbackValue physicalCurl)
open OriginalNormalizedBallCapCarriesItsActualDivergence (physicalDiv)
open OriginalNormalizedBallCapHasItsActualInverseAndPasting (chartDomain normalizedReturn)
open OriginalHalfSpaceAbsorbsItsActualP3CoefficientDefect
  (halfVolume HalfLp Values Jets coefficientBound divergenceDefect curlTransport)

def pastedValue (U : Set E) (F : E → E4) (a : Fin 4 → E4 → V) (i : Fin 4) : E → V :=
  U.indicator (pullbackValue F a i)

def pastedJet (U : Set E) (F : E → E4) (a : Fin 4 → E4 → V) (j i : Fin 4) (q : E) : V :=
  fderiv ℝ (pastedValue U F a i) q (flatDir j)

def pastedDiv (U : Set E) (F : E → E4) (a : Fin 4 → E4 → V) : E → V :=
  U.indicator (fun q => actualPullbackVolume F q • physicalDiv a (F q))

def pastedCurl (U : Set E) (F : E → E4) (a : Fin 4 → E4 → V) (k l : Fin 4) : E → V :=
  U.indicator (fun q => physicalCurl a k l (F q))

def pastedLower (U : Set E) (F : E → E4) (i j : Fin 4) : E → ℝ :=
  U.indicator (fun q => fderiv ℝ (fun x => actualConormalMatrix F x i j) q (flatDir i))

def pastedPrincipal (U : Set E) (F : E → E4) (i j : Fin 4) : E → ℝ :=
  U.indicator (fun q => actualConormalMatrix F q i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j)

def pastedJacobian (U : Set E) (F : E → E4) (k i : Fin 4) : E → ℝ :=
  U.indicator (fun q => jacobian F q k i)

def smoothSupportedNormalZero (a : Fin 4 → E4 → V) (K : Set E4) : Prop :=
  (∀ i, ContDiff ℝ ∞ (a i) ∧ tsupport (a i) ⊆ K) ∧
  ∀ x ∈ Metric.sphere (0 : E4) 1, (∑ i : Fin 4, x i • a i x) = 0

def ExpectedActualPastedCapSmoothGreen : Prop :=
  ∀ (cap : Cap) (z : E3) (A : E3 ≃L[ℝ] E3) (U : Set E) (K : Set E4)
    (a : Fin 4 → E4 → V),
    IsOpen U → U ⊆ chartDomain z A →
    let F := normalizedCollar cap z A
    let R := normalizedReturn cap z A
    IsCompact K → K ⊆ F '' U → smoothSupportedNormalZero a K →
    let w := pastedValue U F a
    let dw := pastedJet U F a
    let tr := fun i y => w i (atBoundary y)
    let ν := halfVolume
    let ν₀ : Measure E3 := volume
    IsCompact (R '' K) ∧
    (∀ i, ContDiff ℝ ∞ (w i) ∧ tsupport (w i) ⊆ R '' K ∧
      ContDiff ℝ ∞ (tr i) ∧ MemLp (w i) 3 ν ∧ MemLp (tr i) 3 ν₀) ∧
    (∀ j i, tsupport (dw j i) ⊆ R '' K ∧ MemLp (dw j i) 3 ν) ∧
    tr 0 = 0 ∧
    ∀ (ψ : E → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ j i : Fin 4,
      Integrable (fun x : E => ψ x • dw j i x) ν ∧
      Integrable (fun x : E => fderiv ℝ ψ x (flatBasis j) • w i x) ν ∧
      Integrable (fun y : E3 => ψ (atBoundary y) • tr i y) ν₀ ∧
      (∫ x : E, ψ x • dw j i x ∂ν) + (∫ x : E, fderiv ℝ ψ x (flatBasis j) • w i x ∂ν) =
        if j = 0 then -(∫ y : E3, ψ (atBoundary y) • tr i y ∂ν₀) else 0

def ExpectedActualPastedCapPhysicalLpRows : Prop :=
  ∀ (cap : Cap) (z : E3) (A : E3 ≃L[ℝ] E3) (U : Set E) (K : Set E4)
    (a : Fin 4 → E4 → V) (B ε M : ℝ),
    IsOpen U → U ⊆ chartDomain z A →
    let F := normalizedCollar cap z A
    IsCompact K → K ⊆ F '' U → smoothSupportedNormalZero a K →
    0 ≤ B → 0 ≤ ε → 0 ≤ M →
    (∀ q ∈ U, (actualPullbackMetric F q).PosDef) →
    (∀ q ∈ U, ∀ i j : Fin 4, |pastedLower U F i j q| ≤ B ∧
      |pastedPrincipal U F i j q| ≤ ε ∧ |pastedJacobian U F i j q| ≤ M) →
    ∃ (u : Values) (J R : Jets) (D : HalfLp),
      (∀ i, (fun q : E => u i q) =ᵐ[halfVolume] pastedValue U F a i) ∧
      (∀ j i, (fun q : E => J j i q) =ᵐ[halfVolume] pastedJet U F a j i) ∧
      (∀ k l, (fun q : E => R k l q) =ᵐ[halfVolume] pastedCurl U F a k l) ∧
      ((fun q : E => D q) =ᵐ[halfVolume] pastedDiv U F a) ∧
      coefficientBound (pastedLower U F) B ∧ coefficientBound (pastedPrincipal U F) ε ∧
      coefficientBound (pastedJacobian U F) M ∧
      divergenceDefect u J D (pastedLower U F) (pastedPrincipal U F) ∧
      curlTransport J R (pastedJacobian U F)

open OriginalNormalizedBallCapHasItsActualInverseAndPasting
  (ExpectedActualNormalizedInverse ExpectedActualRestrictedChartImageAndCompactReturn
    ExpectedActualPastingOfCompactPulledField)
open OriginalNormalizedBallCapCarriesItsActualCovectorCurl
  (physicalDir the_same_smooth_covector_curl_transports_by_the_actual_differential
    the_same_normalized_cap_preserves_the_literal_zero_normal)
open OriginalCompactFieldsHaveTheirActualP3DivCurlEstimate (divergence curl)
open private smooth_local_green from
  KnotHolonomy.ProofExecution20261113.OriginalNormalZeroBallJetsHaveTheirActualFlatCapRows
open private sum_read from
  KnotHolonomy.ProofExecution20261113.OriginalHalfSpaceAbsorbsItsActualP3CoefficientDefect

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 150000

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

local instance : IsFiniteMeasureOnCompacts halfVolume := by
  unfold halfVolume
  infer_instance

private theorem supported_pullback {U : Set E} {K : Set E4} {F : E → E4} {R : E4 → E}
    {f : E → V} (hImage : U ∩ F ⁻¹' K = R '' K)
    (hZero : ∀ q, F q ∉ K → f q = 0) : Function.support f ∩ U ⊆ R '' K := by
  intro q hq
  rw [← hImage]
  refine ⟨hq.2, ?_⟩
  by_contra h
  exact hq.1 (hZero q h)

private theorem cap_pasted_values
    (hInverse : ExpectedActualNormalizedInverse)
    (hImage : ExpectedActualRestrictedChartImageAndCompactReturn)
    (hPaste : ExpectedActualPastingOfCompactPulledField)
    (cap : Cap) (z : E3) (A : E3 ≃L[ℝ] E3) (U : Set E) (K : Set E4) (a : Fin 4 → E4 → V)
    (hU : IsOpen U) (hSub : U ⊆ chartDomain z A) (hK : IsCompact K)
    (hKSub : K ⊆ normalizedCollar cap z A '' U) (ha : smoothSupportedNormalZero a K) :
    let F := normalizedCollar cap z A
    let R := normalizedReturn cap z A
    let w := pastedValue U F a
    IsCompact (R '' K) ∧ R '' K ⊆ U ∧ U ∩ F ⁻¹' K = R '' K ∧ ContDiffOn ℝ ∞ F U ∧
    ∀ i, ContDiff ℝ ∞ (w i) ∧ tsupport (w i) ⊆ R '' K ∧
      (∀ q ∈ U, w i q = pullbackValue F a i q ∧
        fderiv ℝ (w i) q = fderiv ℝ (pullbackValue F a i) q) ∧
      (∀ q ∉ R '' K, w i q = 0 ∧ fderiv ℝ (w i) q = 0) := by
  dsimp only
  let F := normalizedCollar cap z A
  obtain ⟨_, _, hSmooth, _⟩ := hInverse cap z A
  have hF : ContDiffOn ℝ ∞ F U := hSmooth.mono hSub
  obtain ⟨_, _, _, _, hComp⟩ := hImage cap z A U hU hSub
  obtain ⟨hL, hLU, hEq, _⟩ := hComp K hK hKSub
  have haSmooth (i : Fin 4) : ContDiff ℝ ∞ (a i) := (ha.1 i).1
  have hPull := (the_same_smooth_covector_curl_transports_by_the_actual_differential
    F U a hU hF haSmooth).1
  refine ⟨hL, hLU, hEq, hF, ?_⟩
  intro i
  have hSource : Function.support (pullbackValue F a i) ∩ U ⊆ normalizedReturn cap z A '' K := by
    apply supported_pullback hEq
    intro q hq
    unfold pullbackValue
    refine Finset.sum_eq_zero (fun k _ => ?_)
    have hk : a k (F q) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hn => hq ((ha.1 k).2 hn))
    rw [hk, smul_zero]
  obtain ⟨hws, hwt, _, hOn, hOff⟩ :=
    hPaste cap z A U K (pullbackValue F a i) hU hSub hK hKSub (hPull i) hSource
  exact ⟨hws, hwt, hOn, hOff⟩

private theorem cap_trace_smooth {f : E → V} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun y : E3 => f (atBoundary y)) := by
  have hB : ContDiff ℝ ∞ (atBoundary : E3 → E) := contDiff_const.prodMk contDiff_id
  exact hf.comp hB

private theorem cap_trace_compact {K : Set E} {f : E → V} (hK : IsCompact K)
    (hf : tsupport f ⊆ K) : HasCompactSupport (fun y : E3 => f (atBoundary y)) := by
  have hImage : IsCompact (Prod.snd '' K) := hK.image continuous_snd
  apply hImage.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hImage.isClosed
  intro y hy
  exact ⟨atBoundary y, hf (subset_tsupport f hy), rfl⟩

private theorem cap_derivative_continuous {f : E → V} (hf : ContDiff ℝ ∞ f) (j : Fin 4) :
    Continuous (fun q => fderiv ℝ f q (flatDir j)) :=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem smooth_green_of_pasting
    (hInverse : ExpectedActualNormalizedInverse)
    (hImage : ExpectedActualRestrictedChartImageAndCompactReturn)
    (hPaste : ExpectedActualPastingOfCompactPulledField) : ExpectedActualPastedCapSmoothGreen := by
  classical
  intro cap z A U K a hU hSub
  dsimp only
  intro hK hKSub ha
  let F := normalizedCollar cap z A
  let R := normalizedReturn cap z A
  let w := pastedValue U F a
  let dw := pastedJet U F a
  let tr (i : Fin 4) (y : E3) := w i (atBoundary y)
  obtain ⟨hL, _, _, _, hW⟩ := cap_pasted_values hInverse hImage hPaste cap z A U K a hU hSub hK hKSub ha
  have hWc (i : Fin 4) : HasCompactSupport (w i) :=
    hL.of_isClosed_subset (isClosed_tsupport _) (hW i).2.1
  have hTrS (i : Fin 4) : ContDiff ℝ ∞ (tr i) := cap_trace_smooth (hW i).1
  have hTrC (i : Fin 4) : HasCompactSupport (tr i) := cap_trace_compact hL (hW i).2.1
  have hDCont (j i : Fin 4) : Continuous (dw j i) := cap_derivative_continuous (hW i).1 j
  have hDST (j i : Fin 4) : tsupport (dw j i) ⊆ R '' K :=
    (tsupport_fderiv_apply_subset ℝ (flatDir j)).trans (hW i).2.1
  have hDc (j i : Fin 4) : HasCompactSupport (dw j i) :=
    hL.of_isClosed_subset (isClosed_tsupport _) (hDST j i)
  have hTrZero : tr 0 = 0 := by
    funext y
    change U.indicator (pullbackValue F a 0) (atBoundary y) = 0
    by_cases hy : atBoundary y ∈ U
    · rw [indicator_of_mem hy]
      exact (the_same_normalized_cap_preserves_the_literal_zero_normal cap z A a ha.2
        (atBoundary y) (hSub hy) rfl).2.2.2
    · exact indicator_of_notMem hy _
  refine ⟨hL, ?_, ?_, hTrZero, ?_⟩
  · intro i
    exact ⟨(hW i).1, (hW i).2.1, hTrS i,
      (hW i).1.continuous.memLp_of_hasCompactSupport (hWc i),
      (hTrS i).continuous.memLp_of_hasCompactSupport (hTrC i)⟩
  · intro j i
    exact ⟨hDST j i, (hDCont j i).memLp_of_hasCompactSupport (hDc j i)⟩
  · intro ψ hψ _ j i
    have hψ' : Continuous (fun x => fderiv ℝ ψ x (flatBasis j)) :=
      (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hψFace : Continuous (fun y : E3 => ψ (atBoundary y)) :=
      hψ.continuous.comp (continuous_const.prodMk continuous_id)
    exact ⟨(hψ.continuous.smul (hDCont j i)).integrable_of_hasCompactSupport (hDc j i).smul_left,
      (hψ'.smul (hW i).1.continuous).integrable_of_hasCompactSupport (hWc i).smul_left,
      (hψFace.smul (hTrS i).continuous).integrable_of_hasCompactSupport (hTrC i).smul_left,
      smooth_local_green (hW i).1 (hWc i) hψ j⟩

theorem the_same_normal_zero_smooth_cap_has_its_actual_half_green_rows :
    ExpectedActualPastedCapSmoothGreen := by
  exact smooth_green_of_pasting
    OriginalNormalizedBallCapHasItsActualInverseAndPasting.the_same_normalized_ball_cap_has_its_two_smooth_inverse_rows
    OriginalNormalizedBallCapHasItsActualInverseAndPasting.the_actual_restricted_normalized_cap_keeps_its_open_image_and_compact_return
    OriginalNormalizedBallCapHasItsActualInverseAndPasting.the_same_compact_pulled_field_has_its_smooth_zero_pasting

open OriginalNormalizedBallCapCarriesItsActualDivergence
  (ExpectedActualJacobianHasClosedRows ExpectedActualConormalCoefficientsAreSmooth
    ExpectedActualFlatDivergenceDefect)

private theorem physical_slot_smooth (a : Fin 4 → E4 → V)
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (k l : Fin 4) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ (a l) x (physicalDir k)) :=
  ((ha l).fderiv_right (by simp)).clm_apply contDiff_const

private theorem physical_slot_zero {a : Fin 4 → E4 → V} {K : Set E4}
    (ha : ∀ i, tsupport (a i) ⊆ K) {x : E4} (hx : x ∉ K) (k l : Fin 4) :
    fderiv ℝ (a l) x (physicalDir k) = 0 := by
  rw [fderiv_of_notMem_tsupport ℝ (f := a l) (fun h => hx (ha l h)), _root_.zero_apply]

private theorem supported_indicator_memLp
    (hPaste : ExpectedActualPastingOfCompactPulledField)
    (cap : Cap) (z : E3) (A : E3 ≃L[ℝ] E3) (U : Set E) (K : Set E4) (f : E → V)
    (hU : IsOpen U) (hSub : U ⊆ chartDomain z A) (hK : IsCompact K)
    (hKSub : K ⊆ normalizedCollar cap z A '' U)
    (hL : IsCompact (normalizedReturn cap z A '' K))
    (hEq : U ∩ normalizedCollar cap z A ⁻¹' K = normalizedReturn cap z A '' K)
    (hf : ContDiffOn ℝ ∞ f U) (hZero : ∀ q, normalizedCollar cap z A q ∉ K → f q = 0) :
    MemLp (U.indicator f) 3 halfVolume := by
  obtain ⟨hS, hST, _⟩ :=
    hPaste cap z A U K f hU hSub hK hKSub hf (supported_pullback hEq hZero)
  exact hS.continuous.memLp_of_hasCompactSupport (hL.of_isClosed_subset (isClosed_tsupport _) hST)

private theorem coefficient_bound_of_pasting {U : Set E} {c : Fin 4 → Fin 4 → E → ℝ}
    (hU : IsOpen U) {C : ℝ} (hC : 0 ≤ C) (hc : ∀ i j, ContinuousOn (c i j) U)
    (hBound : ∀ q ∈ U, ∀ i j, |U.indicator (c i j) q| ≤ C) :
    coefficientBound (fun i j => U.indicator (c i j)) C := by
  classical
  intro i j
  have hM : Measurable (U.indicator (c i j)) := by
    simpa only [Set.piecewise_eq_indicator] using
      (hc i j).measurable_piecewise (g := (0 : E → ℝ)) continuousOn_const hU.measurableSet
  refine ⟨hM.aestronglyMeasurable, Eventually.of_forall (fun q => ?_)⟩
  by_cases hq : q ∈ U
  · exact hBound q hq i j
  · simpa only [indicator_of_notMem hq, abs_zero] using hC

private theorem physical_vectors_of_pasting
    (hInverse : ExpectedActualNormalizedInverse)
    (hImage : ExpectedActualRestrictedChartImageAndCompactReturn)
    (hPaste : ExpectedActualPastingOfCompactPulledField)
    (hJacobian : ExpectedActualJacobianHasClosedRows)
    (hCoefficients : ExpectedActualConormalCoefficientsAreSmooth)
    (hDefect : ExpectedActualFlatDivergenceDefect) : ExpectedActualPastedCapPhysicalLpRows := by
  classical
  intro cap z A U K a B ε M hU hSub
  dsimp only
  intro hK hKSub ha hB hε hM hPos hBound
  let F := normalizedCollar cap z A
  let w := pastedValue U F a
  let dw := pastedJet U F a
  let ρ := actualPullbackVolume F
  let G := actualConormalMatrix F
  have haS (i : Fin 4) : ContDiff ℝ ∞ (a i) := (ha.1 i).1
  have haK (i : Fin 4) : tsupport (a i) ⊆ K := (ha.1 i).2
  obtain ⟨hL, hLU, hEq, hF, hW⟩ := cap_pasted_values hInverse hImage hPaste cap z A U K a hU hSub hK hKSub ha
  obtain ⟨hρ, hG, _⟩ := hCoefficients F U hU hF hPos
  have hJac := (hJacobian F U hU hF).1
  have hCurl := (the_same_smooth_covector_curl_transports_by_the_actual_differential F U a hU hF haS).2
  have hValueMem (i : Fin 4) : MemLp (w i) 3 halfVolume :=
    (hW i).1.continuous.memLp_of_hasCompactSupport
      (hL.of_isClosed_subset (isClosed_tsupport _) (hW i).2.1)
  have hJetMem (j i : Fin 4) : MemLp (dw j i) 3 halfVolume :=
    (cap_derivative_continuous (hW i).1 j).memLp_of_hasCompactSupport
      (hL.of_isClosed_subset (isClosed_tsupport _)
        ((tsupport_fderiv_apply_subset ℝ (flatDir j)).trans (hW i).2.1))
  have hSmoothDiv : ContDiff ℝ ∞ (physicalDiv a) :=
    ContDiff.sum (fun k _ => physical_slot_smooth a haS k k)
  have hSmoothCurl (k l : Fin 4) : ContDiff ℝ ∞ (physicalCurl a k l) :=
    (physical_slot_smooth a haS k l).sub (physical_slot_smooth a haS l k)
  have hDivMem : MemLp (pastedDiv U F a) 3 halfVolume := by
    apply supported_indicator_memLp hPaste cap z A U K _ hU hSub hK hKSub hL hEq
      (hρ.smul (hSmoothDiv.comp_contDiffOn hF))
    intro q hq
    have hZ : physicalDiv a (F q) = 0 := by
      unfold physicalDiv
      exact Finset.sum_eq_zero (fun k _ => physical_slot_zero haK hq k k)
    change ρ q • physicalDiv a (F q) = 0
    rw [hZ, smul_zero]
  have hCurlMem (k l : Fin 4) : MemLp (pastedCurl U F a k l) 3 halfVolume := by
    apply supported_indicator_memLp hPaste cap z A U K _ hU hSub hK hKSub hL hEq
      ((hSmoothCurl k l).comp_contDiffOn hF)
    intro q hq
    change physicalCurl a k l (normalizedCollar cap z A q) = 0
    unfold physicalCurl
    rw [physical_slot_zero haK hq k l, physical_slot_zero haK hq l k, sub_self]
  have hLower : coefficientBound (pastedLower U F) B := by
    apply coefficient_bound_of_pasting (c := fun i j q =>
        fderiv ℝ (fun x => G x i j) q (flatDir i)) hU hB ?_ (fun q hq i j => (hBound q hq i j).1)
    intro i j
    have hD : ContDiffOn ℝ ∞ (fderiv ℝ (fun x => G x i j)) U :=
      (hG i j).fderiv_of_isOpen hU (by simp)
    exact (hD.clm_apply contDiffOn_const).continuousOn
  have hPrincipal : coefficientBound (pastedPrincipal U F) ε :=
    coefficient_bound_of_pasting (c := fun i j q => G q i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j)
      hU hε (fun i j => (hG i j).continuousOn.sub continuousOn_const)
      (fun q hq i j => (hBound q hq i j).2.1)
  have hJacBound : coefficientBound (pastedJacobian U F) M :=
    coefficient_bound_of_pasting (c := fun k i q => jacobian F q k i) hU hM
      (fun k i => (hJac k i).continuousOn) (fun q hq i j => (hBound q hq i j).2.2)
  have hWOn (q : E) (hq : q ∈ U) (i : Fin 4) : w i q = pullbackValue F a i q :=
    ((hW i).2.2.1 q hq).1
  have hJetOn (q : E) (hq : q ∈ U) (j i : Fin 4) :
      dw j i q = fderiv ℝ (pullbackValue F a i) q (flatDir j) :=
    DFunLike.congr_fun ((hW i).2.2.1 q hq).2 (flatDir j)
  have hJetOff (q : E) (hq : q ∉ U) (j i : Fin 4) : dw j i q = 0 := by
    have h := ((hW i).2.2.2 q (fun hp => hq (hLU hp))).2
    change fderiv ℝ (w i) q (flatDir j) = 0
    rw [h, _root_.zero_apply]
  have hDivPoint (q : E) : (∑ i : Fin 4, dw i i q) = pastedDiv U F a q -
      (∑ i : Fin 4, ∑ j : Fin 4, pastedLower U F i j q • w j q) -
      (∑ i : Fin 4, ∑ j : Fin 4, pastedPrincipal U F i j q • dw i j q) := by
    by_cases hq : q ∈ U
    · simpa only [hWOn q hq, hJetOn q hq, pastedDiv, pastedLower, pastedPrincipal, indicator_of_mem hq]
        using hDefect F U a hU hF hPos haS q hq
    · simp only [hJetOff q hq, pastedDiv, pastedLower, pastedPrincipal, indicator_of_notMem hq,
        zero_smul, Finset.sum_const_zero, sub_zero]
  have hCurlPoint (q : E) (i j : Fin 4) : dw i j q - dw j i q = ∑ k : Fin 4, ∑ l : Fin 4,
      (pastedJacobian U F k i q * pastedJacobian U F l j q) • pastedCurl U F a k l q := by
    by_cases hq : q ∈ U
    · simpa only [hJetOn q hq, pastedJacobian, pastedCurl, indicator_of_mem hq] using hCurl q hq i j
    · simp only [hJetOff q hq, pastedJacobian, indicator_of_notMem hq,
        zero_mul, zero_smul, Finset.sum_const_zero, sub_zero]
  let u : Values := fun i => (hValueMem i).toLp (w i)
  let J : Jets := fun j i => (hJetMem j i).toLp (dw j i)
  let Rlp : Jets := fun k l => (hCurlMem k l).toLp (pastedCurl U F a k l)
  let D : HalfLp := hDivMem.toLp (pastedDiv U F a)
  have hu (i : Fin 4) : (fun q : E => u i q) =ᵐ[halfVolume] w i := (hValueMem i).coeFn_toLp
  have hJ (j i : Fin 4) : (fun q : E => J j i q) =ᵐ[halfVolume] dw j i := (hJetMem j i).coeFn_toLp
  have hR (k l : Fin 4) : (fun q : E => Rlp k l q) =ᵐ[halfVolume] pastedCurl U F a k l :=
    (hCurlMem k l).coeFn_toLp
  have hD : (fun q : E => D q) =ᵐ[halfVolume] pastedDiv U F a := hDivMem.coeFn_toLp
  refine ⟨u, J, Rlp, D, hu, hJ, hR, hD, hLower, hPrincipal, hJacBound, ?_, ?_⟩
  · unfold divergenceDefect
    have hReadSum : (fun q : E => (divergence J) q) =ᵐ[halfVolume] fun q => ∑ i : Fin 4, dw i i q :=
      sum_read (fun i => J i i) (fun i => dw i i) (fun i => hJ i i)
    have hAllU : ∀ᵐ q ∂halfVolume, ∀ i : Fin 4, u i q = w i q := eventually_all.2 hu
    have hAllJ : ∀ᵐ q ∂halfVolume, ∀ j i : Fin 4, J j i q = dw j i q :=
      eventually_all.2 (fun j => eventually_all.2 (hJ j))
    filter_upwards [hReadSum, hAllU, hAllJ, hD] with q hsum huq hjq hdq
    simpa only [hsum, huq, hjq, hdq] using hDivPoint q
  · unfold curlTransport
    intro i j
    have hAllR : ∀ᵐ q ∂halfVolume, ∀ k l : Fin 4, Rlp k l q = pastedCurl U F a k l q :=
      eventually_all.2 (fun k => eventually_all.2 (hR k))
    filter_upwards [Lp.coeFn_sub (J i j) (J j i), hJ i j, hJ j i, hAllR] with q hc h₁ h₂ hr
    change (J i j - J j i) q = ∑ k : Fin 4, ∑ l : Fin 4,
      (pastedJacobian U F k i q * pastedJacobian U F l j q) • Rlp k l q
    change (J i j - J j i) q = J i j q - J j i q at hc
    simpa only [hc, h₁, h₂, hr] using hCurlPoint q i j

theorem the_same_pasted_cap_supplies_the_actual_p3_vectors :
    ExpectedActualPastedCapPhysicalLpRows := by
  exact physical_vectors_of_pasting
    OriginalNormalizedBallCapHasItsActualInverseAndPasting.the_same_normalized_ball_cap_has_its_two_smooth_inverse_rows
    OriginalNormalizedBallCapHasItsActualInverseAndPasting.the_actual_restricted_normalized_cap_keeps_its_open_image_and_compact_return
    OriginalNormalizedBallCapHasItsActualInverseAndPasting.the_same_compact_pulled_field_has_its_smooth_zero_pasting
    OriginalNormalizedBallCapCarriesItsActualDivergence.the_same_actual_jacobian_has_its_closed_ordered_rows
    OriginalNormalizedBallCapCarriesItsActualDivergence.the_same_actual_conormal_coefficients_are_smooth
    OriginalNormalizedBallCapCarriesItsActualDivergence.the_same_flat_divergence_has_the_actual_two_coefficient_defects

#print axioms the_same_normal_zero_smooth_cap_has_its_actual_half_green_rows
#print axioms the_same_pasted_cap_supplies_the_actual_p3_vectors

end KnotHolonomy.ProofExecution20261113.OriginalSmoothBallCapSuppliesItsActualPhysicalP3Rows
