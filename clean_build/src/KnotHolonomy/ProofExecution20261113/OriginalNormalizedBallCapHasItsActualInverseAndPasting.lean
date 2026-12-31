import KnotHolonomy.ProofExecution20261113.OriginalUnitBallCapHasItsActualPaddedReturn
import KnotHolonomy.ProofExecution20261113.OriginalBallCapHasItsActualNormalizedMetricAtTheBoundary

noncomputable section

open Set Filter Function
open scoped _root_.Topology ContDiff Pointwise

set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalizedBallCapHasItsActualInverseAndPasting

open OriginalNormalZeroHalfSpaceJetsHaveTheirActualReflection (E E3 half)
open OriginalNormalZeroBallJetsHaveTheirActualFlatCapRows (E4 V extendedStrip)
open OriginalUnitBallHasItsActualInteriorAndCapPartition (Cap)
open OriginalUnitBallCapHasItsActualPaddedReturn (uncollar physicalCap)
open OriginalBallCapHasItsActualNormalizedMetricAtTheBoundary (normalizeTangent normalizedCollar)

def normalizedReturn (cap : Cap) (z : E3) (A : E3 ≃L[ℝ] E3) (x : E4) : E :=
  ((uncollar cap.1 x).1, A.symm ((uncollar cap.1 x).2 - z))

def chartDomain (z : E3) (A : E3 ≃L[ℝ] E3) : Set E :=
  (normalizeTangent z A) ⁻¹' extendedStrip

def ExpectedActualNormalizedInverse : Prop :=
  ∀ (cap : Cap) (z : E3) (A : E3 ≃L[ℝ] E3),
    let U := chartDomain z A
    let F := normalizedCollar cap z A
    let R := normalizedReturn cap z A
    IsOpen U ∧ IsOpen (physicalCap cap) ∧
    ContDiffOn ℝ ∞ F U ∧ ContDiffOn ℝ ∞ R (physicalCap cap) ∧
    MapsTo F U (physicalCap cap) ∧ MapsTo R (physicalCap cap) U ∧
    LeftInvOn R F U ∧ LeftInvOn F R (physicalCap cap) ∧
    (∀ q ∈ U, ‖F q‖ = 1 - q.1) ∧
    (∀ q ∈ U,
      (F q ∈ Metric.ball (0 : E4) 1 ↔ q ∈ half) ∧
      (F q ∈ Metric.sphere (0 : E4) 1 ↔ q.1 = 0)) ∧
    (∀ q ∈ U, (fderiv ℝ R (F q)).comp (fderiv ℝ F q) = ContinuousLinearMap.id ℝ E) ∧
    (∀ x ∈ physicalCap cap,
      (fderiv ℝ F (R x)).comp (fderiv ℝ R x) = ContinuousLinearMap.id ℝ E4)

def ExpectedActualRestrictedChartImageAndCompactReturn : Prop :=
  ∀ (cap : Cap) (z : E3) (A : E3 ≃L[ℝ] E3) (U : Set E),
    IsOpen U → U ⊆ chartDomain z A →
    let F := normalizedCollar cap z A
    let R := normalizedReturn cap z A
    F '' U = physicalCap cap ∩ R ⁻¹' U ∧ IsOpen (F '' U) ∧
    BijOn F U (F '' U) ∧
    F '' (U ∩ half) = (F '' U) ∩ Metric.ball (0 : E4) 1 ∧
    (∀ K : Set E4, IsCompact K → K ⊆ F '' U →
      IsCompact (R '' K) ∧ R '' K ⊆ U ∧
      U ∩ F ⁻¹' K = R '' K ∧ F '' (R '' K) = K)

def ExpectedActualPastingOfCompactPulledField : Prop :=
  ∀ (cap : Cap) (z : E3) (A : E3 ≃L[ℝ] E3) (U : Set E) (K : Set E4) (u : E → V),
    IsOpen U → U ⊆ chartDomain z A →
    let F := normalizedCollar cap z A
    let R := normalizedReturn cap z A
    IsCompact K → K ⊆ F '' U →
    ContDiffOn ℝ ∞ u U → Function.support u ∩ U ⊆ R '' K →
    let w := U.indicator u
    ContDiff ℝ ∞ w ∧ tsupport w ⊆ R '' K ∧
    tsupport (fun q => fderiv ℝ w q) ⊆ R '' K ∧
    (∀ q ∈ U, w q = u q ∧ fderiv ℝ w q = fderiv ℝ u q) ∧
    (∀ q ∉ R '' K, w q = 0 ∧ fderiv ℝ w q = 0)

def ExpectedActualPairedCompactDerivativeBounds : Prop :=
  ∀ (cap : Cap) (z : E3) (A : E3 ≃L[ℝ] E3) (K : Set E),
    IsCompact K → K ⊆ chartDomain z A →
    let F := normalizedCollar cap z A
    let R := normalizedReturn cap z A
    ∃ C : ℝ, 0 < C ∧ ∀ q ∈ K,
      ‖fderiv ℝ F q‖ ≤ C ∧ ‖fderiv ℝ (fun y => fderiv ℝ F y) q‖ ≤ C ∧
      ‖fderiv ℝ R (F q)‖ ≤ C ∧ ‖fderiv ℝ (fun y => fderiv ℝ R y) (F q)‖ ≤ C

open OriginalNormalZeroBallJetsHaveTheirActualFlatCapRows (flatCollar boundaryCap)
open OriginalUnitBallCapHasItsActualPaddedReturn (the_same_ball_cap_has_its_actual_smooth_inverse_and_normal_direction)
open private derivative_of_inverse_pair from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallCapHasItsActualPaddedReturn
open private normalize_smooth boundary_norm from
  KnotHolonomy.ProofExecution20261113.OriginalBallCapHasItsActualNormalizedMetricAtTheBoundary

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 2800000

private def denormalizeTangent (z : E3) (A : E3 ≃L[ℝ] E3) (q : E) : E :=
  (q.1, A.symm (q.2 - z))

private theorem denormalize_smooth (z : E3) (A : E3 ≃L[ℝ] E3) :
    ContDiff ℝ ∞ (denormalizeTangent z A) := by
  exact contDiff_fst.prodMk
    (A.symm.toContinuousLinearMap.contDiff.comp (contDiff_snd.sub contDiff_const))

private theorem denormalize_normalize (z : E3) (A : E3 ≃L[ℝ] E3) (q : E) :
    denormalizeTangent z A (normalizeTangent z A q) = q := by
  apply Prod.ext
  · rfl
  · change A.symm (z + A q.2 - z) = q.2
    rw [add_comm z, add_sub_cancel_right, A.symm_apply_apply]

private theorem normalize_denormalize (z : E3) (A : E3 ≃L[ℝ] E3) (q : E) :
    normalizeTangent z A (denormalizeTangent z A q) = q := by
  apply Prod.ext
  · rfl
  · change z + A (A.symm (q.2 - z)) = q.2
    rw [A.apply_symm_apply, add_comm z, sub_add_cancel]

private theorem norm_normalized_collar (cap : Cap) (z : E3) (A : E3 ≃L[ℝ] E3)
    (q : E) (hq : q ∈ chartDomain z A) : ‖normalizedCollar cap z A q‖ = 1 - q.1 := by
  have ht : |q.1| < (1 / 2 : ℝ) := hq.1
  have hz : ‖(normalizeTangent z A q).2‖ ^ 2 < (15 / 16 : ℝ) := hq.2
  have hRadius : 0 < 1 - q.1 := by linarith only [(abs_lt.mp ht).2]
  change ‖(1 - q.1) • boundaryCap cap.1 cap.2 (normalizeTangent z A q).2‖ = 1 - q.1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hRadius, boundary_norm cap hz, mul_one]

theorem the_same_normalized_ball_cap_has_its_two_smooth_inverse_rows :
    ExpectedActualNormalizedInverse := by
  intro cap z A
  dsimp only
  let U := chartDomain z A
  let F := normalizedCollar cap z A
  let R := normalizedReturn cap z A
  let T := normalizeTangent z A
  let S := denormalizeTangent z A
  have hTS (q : E) : T (S q) = q := normalize_denormalize z A q
  obtain ⟨hCap, hStrip, hFlat, hUn, hmFlat, hmUn, hLeftFlat, hRightFlat, _⟩ :=
    the_same_ball_cap_has_its_actual_smooth_inverse_and_normal_direction cap
  have hT : ContDiff ℝ ∞ T := normalize_smooth z A
  have hU : IsOpen U := hStrip.preimage hT.continuous
  have hF : ContDiffOn ℝ ∞ F U := hFlat.comp hT.contDiffOn (fun _ hq => hq)
  have hR : ContDiffOn ℝ ∞ R (physicalCap cap) := (denormalize_smooth z A).comp_contDiffOn hUn
  have hmF : MapsTo F U (physicalCap cap) := fun _ hq => hmFlat hq
  have hmR : MapsTo R (physicalCap cap) U := by
    intro x hx
    change T (S (uncollar cap.1 x)) ∈ extendedStrip
    rw [hTS]
    exact hmUn hx
  have hLeft : LeftInvOn R F U := by
    intro q hq
    change S (uncollar cap.1 (flatCollar cap.1 cap.2 (T q))) = q
    rw [hLeftFlat hq]
    exact denormalize_normalize z A q
  have hRight : LeftInvOn F R (physicalCap cap) := by
    intro x hx
    change flatCollar cap.1 cap.2 (T (S (uncollar cap.1 x))) = x
    rw [hTS]
    exact hRightFlat hx
  refine ⟨hU, hCap, hF, hR, hmF, hmR, hLeft, hRight, norm_normalized_collar cap z A, ?_,
    derivative_of_inverse_pair hU hCap hF hR hmF hLeft,
    derivative_of_inverse_pair hCap hU hR hF hmR hRight⟩
  intro q hq
  have hn : ‖F q‖ = 1 - q.1 := norm_normalized_collar cap z A q hq
  constructor
  · rw [Metric.mem_ball, dist_zero_right, hn]
    change (1 - q.1 < 1) ↔ 0 < q.1
    constructor <;> intro h <;> linarith only [h]
  · rw [Metric.mem_sphere, dist_zero_right, hn]
    constructor <;> intro h <;> linarith only [h]

theorem the_actual_restricted_normalized_cap_keeps_its_open_image_and_compact_return :
    ExpectedActualRestrictedChartImageAndCompactReturn := by
  intro cap z A U hU hSub
  dsimp only
  let F := normalizedCollar cap z A
  let R := normalizedReturn cap z A
  obtain ⟨_, hCap, _, hR, hmF, _, hL₀, hR₀, _, hHalf, _⟩ :=
    the_same_normalized_ball_cap_has_its_two_smooth_inverse_rows cap z A
  have hLeft : LeftInvOn R F (chartDomain z A) := hL₀
  have hRight : LeftInvOn F R (physicalCap cap) := hR₀
  have hImage : F '' U = physicalCap cap ∩ R ⁻¹' U := by
    apply Set.Subset.antisymm
    · rintro x ⟨q, hq, rfl⟩
      exact ⟨hmF (hSub hq), by change R (F q) ∈ U; rwa [hLeft (hSub hq)]⟩
    · rintro x ⟨hx, hq⟩
      exact ⟨R x, hq, hRight hx⟩
  have hOpenImage : IsOpen (F '' U) := by
    rw [hImage]
    exact hR.continuousOn.isOpen_inter_preimage hCap hU
  have hBI : BijOn F U (F '' U) := by
    refine ⟨fun q hq => ⟨q, hq, rfl⟩, hLeft.injOn.mono hSub, ?_⟩
    exact fun _ hx => hx
  have hInside : F '' (U ∩ half) = (F '' U) ∩ Metric.ball (0 : E4) 1 := by
    apply Set.Subset.antisymm
    · rintro x ⟨q, hq, rfl⟩
      exact ⟨⟨q, hq.1, rfl⟩, (hHalf q (hSub hq.1)).1.mpr hq.2⟩
    · rintro x ⟨⟨q, hq, rfl⟩, hx⟩
      exact ⟨q, ⟨hq, (hHalf q (hSub hq)).1.mp hx⟩, rfl⟩
  refine ⟨hImage, hOpenImage, hBI, hInside, ?_⟩
  intro K hK hKSub
  have hKRows (x : E4) (hx : x ∈ K) : x ∈ physicalCap cap ∧ R x ∈ U := by
    have h := hKSub hx
    rw [hImage] at h
    exact h
  have hKCap : K ⊆ physicalCap cap := fun x hx => (hKRows x hx).1
  have hKR : R '' K ⊆ U := by
    rintro q ⟨x, hx, rfl⟩
    exact (hKRows x hx).2
  refine ⟨hK.image_of_continuousOn (hR.continuousOn.mono hKCap), hKR, ?_, ?_⟩
  · apply Set.Subset.antisymm
    · rintro q ⟨hq, hqK⟩
      exact ⟨F q, hqK, hLeft (hSub hq)⟩
    · rintro q ⟨x, hx, rfl⟩
      refine ⟨(hKRows x hx).2, ?_⟩
      change F (R x) ∈ K
      rwa [hRight (hKCap hx)]
  · apply Set.Subset.antisymm
    · rintro x ⟨q, ⟨x', hx', rfl⟩, rfl⟩
      change F (R x') ∈ K
      rwa [hRight (hKCap hx')]
    · intro x hx
      exact ⟨R x, ⟨x, hx, rfl⟩, hRight (hKCap hx)⟩

theorem the_same_compact_pulled_field_has_its_smooth_zero_pasting :
    ExpectedActualPastingOfCompactPulledField := by
  intro cap z A U K u hU hSub
  dsimp only
  intro hK hKSub hu hSupport
  let R := normalizedReturn cap z A
  let L := R '' K
  let w := U.indicator u
  obtain ⟨_, _, _, _, hCompact⟩ :=
    the_actual_restricted_normalized_cap_keeps_its_open_image_and_compact_return cap z A U hU hSub
  obtain ⟨hL, hLU, _, _⟩ := hCompact K hK hKSub
  have hLClosed : IsClosed L := hL.isClosed
  have hSupW : Function.support w ⊆ L := by
    intro q hq
    change w q ≠ 0 at hq
    by_cases hqU : q ∈ U
    · have hqNZ : u q ≠ 0 := by
        simpa only [w, indicator_of_mem hqU] using hq
      exact hSupport ⟨hqNZ, hqU⟩
    · exact (hq (indicator_of_notMem hqU u)).elim
  have hTs : tsupport w ⊆ L := closure_minimal hSupW hLClosed
  have hInside (q : E) (hq : q ∈ U) : w =ᶠ[𝓝 q] u := by
    filter_upwards [hU.mem_nhds hq] with y hy
    exact indicator_of_mem hy u
  have hZero (q : E) (hq : q ∉ L) : w q = 0 := by
    by_contra hn
    exact hq (hSupW hn)
  have hOutside (q : E) (hq : q ∉ L) : w =ᶠ[𝓝 q] (fun _ : E => (0 : V)) := by
    filter_upwards [hLClosed.isOpen_compl.mem_nhds hq] with y hy
    exact hZero y hy
  have hw : ContDiff ℝ ∞ w := by
    rw [contDiff_iff_contDiffAt]
    intro q
    by_cases hq : q ∈ U
    · exact (hu.contDiffAt (hU.mem_nhds hq)).congr_of_eventuallyEq (hInside q hq)
    · have hqL : q ∉ L := fun hy => hq (hLU hy)
      exact contDiffAt_const.congr_of_eventuallyEq (hOutside q hqL)
  refine ⟨hw, hTs, (tsupport_fderiv_subset ℝ).trans hTs, ?_, ?_⟩
  · intro q hq
    exact ⟨indicator_of_mem hq u, (hInside q hq).fderiv_eq⟩
  · intro q hq
    refine ⟨hZero q hq, ?_⟩
    rw [(hOutside q hq).fderiv_eq]
    simp

private theorem compact_real_bound {K : Set E} {f : E → ℝ} (hK : IsCompact K)
    (hf : ContinuousOn f K) : ∃ b : ℝ, ∀ q ∈ K, f q ≤ b := by
  obtain ⟨b, hb⟩ := hK.exists_bound_of_continuousOn hf
  exact ⟨b, fun q hq => (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hb q hq)⟩

theorem the_actual_normalized_cap_inverse_has_its_paired_compact_derivative_bounds :
    ExpectedActualPairedCompactDerivativeBounds := by
  intro cap z A K hK hSub
  dsimp only
  let U := chartDomain z A
  let F := normalizedCollar cap z A
  let R := normalizedReturn cap z A
  obtain ⟨hU, hCap, hF, hR, hmF, _⟩ :=
    the_same_normalized_ball_cap_has_its_two_smooth_inverse_rows cap z A
  have hDF : ContDiffOn ℝ ∞ (fderiv ℝ F) U := hF.fderiv_of_isOpen hU (by simp)
  have hDDF : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ F)) U := hDF.fderiv_of_isOpen hU (by simp)
  have hDR : ContDiffOn ℝ ∞ (fderiv ℝ R) (physicalCap cap) := hR.fderiv_of_isOpen hCap (by simp)
  have hDDR : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ R)) (physicalCap cap) :=
    hDR.fderiv_of_isOpen hCap (by simp)
  have hNormF := continuous_norm (E := E →L[ℝ] (E →L[ℝ] E4))
  have hNormR := continuous_norm (E := E4 →L[ℝ] (E4 →L[ℝ] E))
  have hDDFNorm := hNormF.comp_continuousOn hDDF.continuousOn
  have hDDRNorm := hNormR.comp_continuousOn hDDR.continuousOn
  obtain ⟨b₁, hb₁⟩ : ∃ b : ℝ, ∀ q ∈ K, ‖fderiv ℝ F q‖ ≤ b :=
    compact_real_bound hK (hDF.continuousOn.mono hSub).norm
  obtain ⟨b₂, hb₂⟩ : ∃ b : ℝ, ∀ q ∈ K, ‖fderiv ℝ (fderiv ℝ F) q‖ ≤ b :=
    compact_real_bound hK (hDDFNorm.mono hSub)
  obtain ⟨b₃, hb₃⟩ : ∃ b : ℝ, ∀ q ∈ K, ‖fderiv ℝ R (F q)‖ ≤ b :=
    compact_real_bound hK ((hDR.continuousOn.comp hF.continuousOn hmF).mono hSub).norm
  obtain ⟨b₄, hb₄⟩ : ∃ b : ℝ, ∀ q ∈ K, ‖fderiv ℝ (fderiv ℝ R) (F q)‖ ≤ b :=
    compact_real_bound hK ((hDDRNorm.comp hF.continuousOn hmF).mono hSub)
  let C := |b₁| + |b₂| + |b₃| + |b₄| + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  have hBounds : b₁ ≤ C ∧ b₂ ≤ C ∧ b₃ ≤ C ∧ b₄ ≤ C := by
    dsimp only [C]
    have h₁ := abs_nonneg b₁
    have h₂ := abs_nonneg b₂
    have h₃ := abs_nonneg b₃
    have h₄ := abs_nonneg b₄
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      linarith only [h₁, h₂, h₃, h₄, le_abs_self b₁, le_abs_self b₂, le_abs_self b₃, le_abs_self b₄]
  refine ⟨C, hC, fun q hq => ?_⟩
  exact ⟨(hb₁ q hq).trans hBounds.1, (hb₂ q hq).trans hBounds.2.1,
    (hb₃ q hq).trans hBounds.2.2.1, (hb₄ q hq).trans hBounds.2.2.2⟩

#print axioms the_same_normalized_ball_cap_has_its_two_smooth_inverse_rows
#print axioms the_actual_restricted_normalized_cap_keeps_its_open_image_and_compact_return
#print axioms the_same_compact_pulled_field_has_its_smooth_zero_pasting
#print axioms the_actual_normalized_cap_inverse_has_its_paired_compact_derivative_bounds

end KnotHolonomy.ProofExecution20261113.OriginalNormalizedBallCapHasItsActualInverseAndPasting
