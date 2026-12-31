import KnotHolonomy.ProofExecution20261113.OriginalUnitBallCapHasItsActualPaddedReturn
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallMetricDilationMakesItsActualCoefficientDefectSmall

noncomputable section

open Set Function Matrix
open scoped _root_.Topology ContDiff BigOperators InnerProductSpace Matrix

set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalBallCapHasItsActualNormalizedMetricAtTheBoundary

open OriginalNormalZeroHalfSpaceJetsHaveTheirActualReflection (E E3 atBoundary flatBasis)
open OriginalNormalZeroBallJetsHaveTheirActualFlatCapRows (E4 boundaryCap flatCollar extendedStrip)
open OriginalUnitBallHasItsActualInteriorAndCapPartition (Cap)
open OriginalUnitBallCapHasItsActualPaddedReturn (physicalCap)

def normalizeTangent (z : E3) (A : E3 ≃L[ℝ] E3) (q : E) : E :=
  (q.1, z + A q.2)

def normalizedCollar (cap : Cap) (z : E3) (A : E3 ≃L[ℝ] E3) (q : E) : E4 :=
  flatCollar cap.1 cap.2 (normalizeTangent z A q)

def actualPullbackMetric (F : E → E4) (q : E) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => inner ℝ (fderiv ℝ F q (flatBasis i)) (fderiv ℝ F q (flatBasis j))

def actualPullbackVolume (F : E → E4) (q : E) : ℝ :=
  Real.sqrt (actualPullbackMetric F q).det

def actualConormalMatrix (F : E → E4) (q : E) : Matrix (Fin 4) (Fin 4) ℝ :=
  actualPullbackVolume F q • (actualPullbackMetric F q)⁻¹

def ExpectedActualTangentialNormalization : Prop :=
  ∀ (cap : Cap) (z : E3), ‖z‖ ^ 2 < (15 / 16 : ℝ) →
    ∃ A : E3 ≃L[ℝ] E3,
      let T := normalizeTangent z A
      let F := normalizedCollar cap z A
      T (0 : E) = atBoundary z ∧ (∀ q : E, (T q).1 = q.1) ∧
      F (0 : E) = boundaryCap cap.1 cap.2 z ∧
      fderiv ℝ F (0 : E) (flatBasis 0) = -boundaryCap cap.1 cap.2 z ∧
      ContDiffOn ℝ ∞ F (T ⁻¹' extendedStrip) ∧
      (∀ q ∈ T ⁻¹' extendedStrip, F q ∈ physicalCap cap) ∧
      (∀ q ∈ T ⁻¹' extendedStrip, (actualPullbackMetric F q).PosDef) ∧
      actualPullbackMetric F (0 : E) = 1

def ExpectedActualNormalizedMetricSmallPrincipal : Prop :=
  ∀ (cap : Cap) (z : E3) (A : E3 ≃L[ℝ] E3), ‖z‖ ^ 2 < (15 / 16 : ℝ) →
    let T := normalizeTangent z A
    let F := normalizedCollar cap z A
    actualPullbackMetric F (0 : E) = 1 →
    ∃ C : ℝ, 0 < C ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ r : ℝ, 0 < r ∧
          Metric.closedBall (0 : E) r ⊆ T ⁻¹' extendedStrip ∧
          ∀ q ∈ Metric.closedBall (0 : E) r,
            (actualPullbackMetric F q).PosDef ∧
            (1 / 2 : ℝ) ≤ actualPullbackVolume F q ∧ actualPullbackVolume F q ≤ 2 ∧
            (∀ i j : Fin 4, |(actualConormalMatrix F q) i j -
              (1 : Matrix (Fin 4) (Fin 4) ℝ) i j| ≤ ε) ∧
            ∀ i j k : Fin 4,
              |fderiv ℝ (fun x => actualConormalMatrix F x i j) q (flatBasis k)| ≤ C

open Filter Module Metric
open OriginalUnitBallCapHasItsActualPaddedReturn
  (uncollar the_same_ball_cap_has_its_actual_smooth_inverse_and_normal_direction)

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

private abbrev tangentialBasis := EuclideanSpace.basisFun (Fin 3) ℝ
private abbrev capCoordinates :=
  OriginalUnitBallP3SphereHasItsActualFiniteCoordinateCaps.the_same_unit_ball_p3_sphere_has_its_actual_finite_coordinate_caps

private theorem flatBasis_zero : flatBasis 0 = ((1 : ℝ), (0 : E3)) := rfl

private theorem flatBasis_succ (i : Fin 3) :
    flatBasis i.succ = ((0 : ℝ), tangentialBasis i) := by
  simp only [flatBasis, Fin.cases_succ, tangentialBasis, EuclideanSpace.basisFun_apply]
  rfl

private theorem flatBasis_independent : LinearIndependent ℝ flatBasis := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c hc i
  have hhead := congrArg (fun p : E => p.1) hc
  have htail := congrArg (fun p : E => p.2) hc
  have hc₀ : c 0 = 0 := by
    simpa [Fin.sum_univ_succ, flatBasis_zero, flatBasis_succ, Prod.fst_sum] using hhead
  have hct : (∑ j : Fin 3, c j.succ • tangentialBasis j) = 0 := by
    simpa [Fin.sum_univ_succ, flatBasis_zero, flatBasis_succ, Prod.snd_sum] using htail
  have hfree : LinearIndependent ℝ (fun j : Fin 3 => tangentialBasis j) :=
    tangentialBasis.toBasis.linearIndependent
  refine Fin.cases hc₀ (fun j => ?_) i
  exact (Fintype.linearIndependent_iff.mp hfree) (fun j => c j.succ) hct j

private def tangentEquiv (A : E3 ≃L[ℝ] E3) : E ≃L[ℝ] E :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr A

private theorem tangentEquiv_apply (A : E3 ≃L[ℝ] E3) (q : E) :
    tangentEquiv A q = (q.1, A q.2) := rfl

private theorem normalize_zero (z : E3) (A : E3 ≃L[ℝ] E3) :
    normalizeTangent z A 0 = atBoundary z := by
  simp [normalizeTangent, atBoundary]

private theorem normalize_eq (z : E3) (A : E3 ≃L[ℝ] E3) :
    normalizeTangent z A = fun q => atBoundary z + tangentEquiv A q := by
  funext q
  ext <;> simp [normalizeTangent, atBoundary, tangentEquiv_apply]

private theorem normalize_smooth (z : E3) (A : E3 ≃L[ℝ] E3) :
    ContDiff ℝ ∞ (normalizeTangent z A) := by
  rw [normalize_eq]
  exact contDiff_const.add (tangentEquiv A).toContinuousLinearMap.contDiff

private theorem normalize_hasFDerivAt (z : E3) (A : E3 ≃L[ℝ] E3) (q : E) :
    HasFDerivAt (normalizeTangent z A) (tangentEquiv A).toContinuousLinearMap q := by
  rw [normalize_eq]
  exact (tangentEquiv A).toContinuousLinearMap.hasFDerivAt.const_add (atBoundary z)

private theorem boundary_in_strip {z : E3} (hz : ‖z‖ ^ 2 < (15 / 16 : ℝ)) :
    atBoundary z ∈ extendedStrip :=
  ⟨by norm_num [atBoundary], hz⟩

private theorem boundary_norm (cap : Cap) {z : E3} (hz : ‖z‖ ^ 2 < (15 / 16 : ℝ)) :
    ‖boundaryCap cap.1 cap.2 z‖ = 1 :=
  (capCoordinates.2.2.2.1 cap.1 cap.2 z hz).1

private theorem flatCollar_at_boundary (cap : Cap) (z : E3) :
    flatCollar cap.1 cap.2 (atBoundary z) = boundaryCap cap.1 cap.2 z := by
  simp [flatCollar, atBoundary]

private theorem collar_normal_column (cap : Cap) {z : E3} (hz : ‖z‖ ^ 2 < (15 / 16 : ℝ)) :
    fderiv ℝ (flatCollar cap.1 cap.2) (atBoundary z) (flatBasis 0) =
      -boundaryCap cap.1 cap.2 z := by
  obtain ⟨_, _, _, _, hMap, _, hLeft, _, hRadial, _, hRightDer⟩ :=
    the_same_ball_cap_has_its_actual_smooth_inverse_and_normal_direction cap
  let p := boundaryCap cap.1 cap.2 z
  have hValue : flatCollar cap.1 cap.2 (atBoundary z) = p := flatCollar_at_boundary cap z
  have hp : p ∈ physicalCap cap := by
    rw [← hValue]
    exact hMap (boundary_in_strip hz)
  have hr : uncollar cap.1 p = atBoundary z := by
    rw [← hValue]
    exact hLeft (boundary_in_strip hz)
  have h := DFunLike.congr_fun (hRightDer p hp) p
  change fderiv ℝ (flatCollar cap.1 cap.2) (uncollar cap.1 p)
      (fderiv ℝ (uncollar cap.1) p p) = p at h
  rw [hr, hRadial p hp, show ‖p‖ = 1 from boundary_norm cap hz] at h
  have hNeg : (-(1 : ℝ), (0 : E3)) = -(flatBasis 0) := by simp [flatBasis_zero]
  rw [hNeg, map_neg] at h
  exact neg_eq_iff_eq_neg.mp h

private theorem collar_derivative_injective (cap : Cap) {x : E} (hx : x ∈ extendedStrip) :
    Injective (fderiv ℝ (flatCollar cap.1 cap.2) x) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hLeftDer, _⟩ :=
    the_same_ball_cap_has_its_actual_smooth_inverse_and_normal_direction cap
  have hl : LeftInverse (fderiv ℝ (uncollar cap.1) (flatCollar cap.1 cap.2 x))
      (fderiv ℝ (flatCollar cap.1 cap.2) x) := fun y => DFunLike.congr_fun (hLeftDer x hx) y
  exact hl.injective

private def tangentDerivative (cap : Cap) (z : E3) : E3 →L[ℝ] E4 :=
  (fderiv ℝ (flatCollar cap.1 cap.2) (atBoundary z)).comp (ContinuousLinearMap.inr ℝ ℝ E3)

private theorem tangentDerivative_apply (cap : Cap) (z y : E3) :
    tangentDerivative cap z y =
      fderiv ℝ (flatCollar cap.1 cap.2) (atBoundary z) ((0 : ℝ), y) := rfl

private theorem tangent_injective (cap : Cap) {z : E3} (hz : ‖z‖ ^ 2 < (15 / 16 : ℝ)) :
    Injective (tangentDerivative cap z) := by
  intro y y' h
  have hh := collar_derivative_injective cap (boundary_in_strip hz) h
  exact congrArg (fun q : E => q.2) hh

private theorem tangent_orthogonal (cap : Cap) {z : E3} (hz : ‖z‖ ^ 2 < (15 / 16 : ℝ)) (y : E3) :
    inner ℝ (boundaryCap cap.1 cap.2 z) (tangentDerivative cap z y) = 0 := by
  obtain ⟨_, hOpen, hSmooth, _⟩ :=
    the_same_ball_cap_has_its_actual_smooth_inverse_and_normal_direction cap
  let L := ContinuousLinearMap.inr ℝ ℝ E3
  have hSmoothAt := (hSmooth.contDiffAt (hOpen.mem_nhds (boundary_in_strip hz))).differentiableAt (by simp)
  have hF := hSmoothAt.hasFDerivAt.comp z L.hasFDerivAt
  have hFn : (flatCollar cap.1 cap.2 ∘ atBoundary) = boundaryCap cap.1 cap.2 := by
    funext q
    exact flatCollar_at_boundary cap q
  rw [hFn] at hF
  have hNear : ∀ᶠ q : E3 in 𝓝 z, ‖q‖ ^ 2 < (15 / 16 : ℝ) :=
    (isOpen_lt (continuous_norm.pow 2) continuous_const).mem_nhds hz
  have hGerm : (fun _ : E3 => (1 : ℝ)) =ᶠ[𝓝 z]
      (fun q => ‖boundaryCap cap.1 cap.2 q‖ ^ 2) :=
    hNear.mono fun q hq => by simp only [boundary_norm cap hq, one_pow]
  have hZero := (hF.norm_sq.congr_of_eventuallyEq hGerm).unique
    (hasFDerivAt_const (1 : ℝ) z)
  have hEval := DFunLike.congr_fun hZero y
  simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, _root_.zero_apply,
    innerSL_apply_apply] at hEval
  have hEq : (2 : ℕ) • inner ℝ (boundaryCap cap.1 cap.2 z) (tangentDerivative cap z y) = 0 := hEval
  rw [two_nsmul] at hEq
  linarith only [hEq]

private theorem normalized_derivative (cap : Cap) (z : E3) (A : E3 ≃L[ℝ] E3) {q : E}
    (hq : normalizeTangent z A q ∈ extendedStrip) :
    fderiv ℝ (normalizedCollar cap z A) q =
      (fderiv ℝ (flatCollar cap.1 cap.2) (normalizeTangent z A q)).comp
        (tangentEquiv A).toContinuousLinearMap := by
  obtain ⟨_, hOpen, hSmooth, _⟩ :=
    the_same_ball_cap_has_its_actual_smooth_inverse_and_normal_direction cap
  have hφ := (hSmooth.contDiffAt (hOpen.mem_nhds hq)).differentiableAt (by simp)
  exact (hφ.hasFDerivAt.comp q (normalize_hasFDerivAt z A q)).fderiv

private theorem normalized_geometry (cap : Cap) (z : E3) (A : E3 ≃L[ℝ] E3) :
    let T := normalizeTangent z A
    let F := normalizedCollar cap z A
    IsOpen (T ⁻¹' extendedStrip) ∧
    ContDiffOn ℝ ∞ F (T ⁻¹' extendedStrip) ∧
    MapsTo F (T ⁻¹' extendedStrip) (physicalCap cap) ∧
    ∀ q ∈ T ⁻¹' extendedStrip, (actualPullbackMetric F q).PosDef := by
  dsimp only
  obtain ⟨_, hOpen, hSmooth, _, hMap, _⟩ :=
    the_same_ball_cap_has_its_actual_smooth_inverse_and_normal_direction cap
  have hT := normalize_smooth z A
  refine ⟨hOpen.preimage hT.continuous,
    hSmooth.comp hT.contDiffOn (fun _ hq => hq), fun _ hq => hMap hq, ?_⟩
  intro q hq
  have hD : Injective (fderiv ℝ (normalizedCollar cap z A) q) := by
    rw [normalized_derivative cap z A hq]
    exact (collar_derivative_injective cap hq).comp (tangentEquiv A).injective
  change (Matrix.gram ℝ (fun i : Fin 4 => fderiv ℝ (normalizedCollar cap z A) q (flatBasis i))).PosDef
  exact Matrix.posDef_gram_of_linearIndependent
    (flatBasis_independent.map' (fderiv ℝ (normalizedCollar cap z A) q).toLinearMap
      (LinearMap.ker_eq_bot.mpr hD))

theorem the_same_actual_ball_cap_has_its_tangent_normalization :
    ExpectedActualTangentialNormalization := by
  intro cap z hz
  let L := tangentDerivative cap z
  let S : Submodule ℝ E4 := LinearMap.range L.toLinearMap
  let e : E3 ≃ₗ[ℝ] S := LinearEquiv.ofInjective L.toLinearMap (tangent_injective cap hz)
  have hDim : finrank ℝ S = 3 := by
    rw [← e.finrank_eq]
    exact finrank_euclideanSpace_fin
  let normalizedBasis : OrthonormalBasis (Fin 3) ℝ S :=
    (stdOrthonormalBasis ℝ S).reindex (finCongr hDim)
  let I : E3 ≃ₗᵢ[ℝ] S := tangentialBasis.repr.trans normalizedBasis.repr.symm
  let A : E3 ≃L[ℝ] E3 := (I.toLinearEquiv.trans e.symm).toContinuousLinearEquiv
  have hBasis (y : E3) : L (A y) = (I y : E4) :=
    congrArg (fun x : S => (x : E4)) (e.apply_symm_apply (I y))
  let F := normalizedCollar cap z A
  have hT₀ := normalize_zero z A
  have hq : normalizeTangent z A 0 ∈ extendedStrip := hT₀ ▸ boundary_in_strip hz
  have hD (q : E) :
      fderiv ℝ F (0 : E) q =
        fderiv ℝ (flatCollar cap.1 cap.2) (atBoundary z) (tangentEquiv A q) := by
    dsimp only [F]
    rw [normalized_derivative cap z A hq, hT₀]
    rfl
  have hNormal : fderiv ℝ F (0 : E) (flatBasis 0) = -boundaryCap cap.1 cap.2 z := by
    have hFix : tangentEquiv A (flatBasis 0) = flatBasis 0 := by
      simp [flatBasis_zero, tangentEquiv_apply]
    rw [hD, hFix]
    exact collar_normal_column cap hz
  have hTangent (i : Fin 3) :
      fderiv ℝ F (0 : E) (flatBasis i.succ) = (I (tangentialBasis i) : E4) := by
    rw [hD, flatBasis_succ, tangentEquiv_apply]
    exact hBasis (tangentialBasis i)
  have hCross (i : Fin 3) :
      inner ℝ (boundaryCap cap.1 cap.2 z) (fderiv ℝ F (0 : E) (flatBasis i.succ)) = 0 := by
    rw [hD, flatBasis_succ, tangentEquiv_apply]
    exact tangent_orthogonal cap hz (A (tangentialBasis i))
  have hCross' (i : Fin 3) :
      inner ℝ (fderiv ℝ F (0 : E) (flatBasis i.succ)) (boundaryCap cap.1 cap.2 z) = 0 :=
    (real_inner_comm (boundaryCap cap.1 cap.2 z) _).trans (hCross i)
  obtain ⟨_, hSmooth, hMap, hPos⟩ := normalized_geometry cap z A
  refine ⟨A, hT₀, fun _ => rfl, ?_, hNormal, hSmooth, hMap, hPos, ?_⟩
  · dsimp only [F, normalizedCollar]
    rw [hT₀, flatCollar_at_boundary]
  · ext i j
    change inner ℝ (fderiv ℝ F (0 : E) (flatBasis i))
      (fderiv ℝ F (0 : E) (flatBasis j)) = (1 : Matrix (Fin 4) (Fin 4) ℝ) i j
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · simp only [hNormal, real_inner_self_eq_norm_sq, norm_neg, boundary_norm cap hz, one_pow,
          Matrix.one_apply_eq]
      · rw [hNormal, inner_neg_left, hCross, neg_zero, Matrix.one_apply_ne (Fin.succ_ne_zero j).symm]
    · refine Fin.cases ?_ (fun j => ?_) j
      · simp [hNormal, hCross']
      · rw [hTangent, hTangent, Matrix.one_apply]
        change inner ℝ (I (tangentialBasis i)) (I (tangentialBasis j)) =
          (if i.succ = j.succ then 1 else 0)
        rw [I.inner_map_map]
        simpa only [Fin.succ_inj] using (orthonormal_iff_ite.mp tangentialBasis.orthonormal) i j

#print axioms the_same_actual_ball_cap_has_its_tangent_normalization


private abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ

private theorem pullback_entries_smooth {U : Set E} (hU : IsOpen U) {F : E → E4}
    (hF : ContDiffOn ℝ ∞ F U) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun q => actualPullbackMetric F q i j) U := by
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ F) U := hF.fderiv_of_isOpen hU (by simp)
  have hCol (k : Fin 4) :
      ContDiffOn ℝ ∞ (fun q => fderiv ℝ F q (flatBasis k)) U :=
    hD.clm_apply contDiffOn_const
  exact (hCol i).inner ℝ (hCol j)

private theorem det_smooth_on {n : ℕ} {U : Set E} (g : E → Matrix (Fin n) (Fin n) ℝ)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) U) :
    ContDiffOn ℝ ∞ (fun q => (g q).det) U := by
  classical
  simp only [Matrix.det_apply']
  refine ContDiffOn.sum fun σ _ => ?_
  exact contDiffOn_const.mul (contDiffOn_prod fun i _ => hg (σ i) i)

private theorem adjugate_entry_smooth_on {U : Set E} (g : E → M4)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) U) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun q => (g q).adjugate i j) U := by
  simp only [Matrix.adjugate_fin_succ_eq_det_submatrix]
  exact contDiffOn_const.mul
    (det_smooth_on (fun q => (g q).submatrix j.succAbove i.succAbove)
      (fun a b => hg (j.succAbove a) (i.succAbove b)))

private theorem volume_matrix_smooth_on {U : Set E} (hU : IsOpen U) {F : E → E4}
    (hF : ContDiffOn ℝ ∞ F U) (hPos : ∀ q ∈ U, (actualPullbackMetric F q).PosDef) :
    ContDiffOn ℝ ∞ (actualPullbackVolume F) U ∧
    ∀ i j, ContDiffOn ℝ ∞ (fun q => actualConormalMatrix F q i j) U := by
  have hEntry := pullback_entries_smooth hU hF
  have hDet := det_smooth_on (actualPullbackMetric F) hEntry
  have hNZ : ∀ q ∈ U, (actualPullbackMetric F q).det ≠ 0 :=
    fun q hq => (hPos q hq).det_pos.ne'
  have hρ : ContDiffOn ℝ ∞ (actualPullbackVolume F) U := hDet.sqrt hNZ
  refine ⟨hρ, fun i j => ?_⟩
  simp only [actualConormalMatrix, Matrix.smul_apply, Matrix.inv_def, Ring.inverse_eq_inv, smul_eq_mul]
  exact hρ.mul ((hDet.inv hNZ).mul (adjugate_entry_smooth_on (actualPullbackMetric F) hEntry i j))

private theorem uniform_finite_bound {ι : Type} [Fintype ι] {K : Set E}
    (hK : IsCompact K) (f : ι → E → ℝ) (hf : ∀ i, ContinuousOn (f i) K) :
    ∃ C : ℝ, 0 < C ∧ ∀ q ∈ K, ∀ i, |f i q| ≤ C := by
  classical
  have hBound (i : ι) : ∃ b : ℝ, ∀ q ∈ K, ‖f i q‖ ≤ b :=
    hK.exists_bound_of_continuousOn (hf i)
  choose b hb using hBound
  let total := ∑ i : ι, max 0 (b i)
  have ht : 0 ≤ total := Finset.sum_nonneg (fun i _ => le_max_left _ _)
  refine ⟨total + 1, by positivity, ?_⟩
  intro q hq i
  have hsum : max 0 (b i) ≤ total :=
    Finset.single_le_sum (f := fun j => max 0 (b j)) (fun j _ => le_max_left _ _)
      (Finset.mem_univ i)
  calc
    _ ≤ b i := by simpa only [Real.norm_eq_abs] using hb i q hq
    _ ≤ max 0 (b i) := le_max_right _ _
    _ ≤ total := hsum
    _ ≤ total + 1 := by linarith

theorem the_same_normalized_ball_cap_has_its_actual_small_principal_matrix :
    ExpectedActualNormalizedMetricSmallPrincipal := by
  intro cap z A hz
  dsimp only
  intro hCenter
  let U := (normalizeTangent z A) ⁻¹' extendedStrip
  let F := normalizedCollar cap z A
  let ρ := actualPullbackVolume F
  let G := actualConormalMatrix F
  obtain ⟨hU, hF, _, hPD⟩ := normalized_geometry cap z A
  have hZero : (0 : E) ∈ U := by
    change normalizeTangent z A 0 ∈ extendedStrip
    rw [normalize_zero]
    exact boundary_in_strip hz
  obtain ⟨hρ, hG⟩ := volume_matrix_smooth_on hU hF hPD
  have hρZero : ρ 0 = 1 := by
    change Real.sqrt (actualPullbackMetric F 0).det = 1
    rw [hCenter, Matrix.det_one, Real.sqrt_one]
  have hGZero : G 0 = 1 := by
    change ρ 0 • (actualPullbackMetric F 0)⁻¹ = 1
    rw [hρZero, hCenter, inv_one, one_smul]
  have hρAt : ContinuousAt ρ (0 : E) :=
    hρ.continuousOn.continuousAt (hU.mem_nhds hZero)
  have hLow : ∀ᶠ q in 𝓝 (0 : E), (1 / 2 : ℝ) < ρ q :=
    continuousAt_const.eventually_lt hρAt (by rw [hρZero]; norm_num)
  have hHigh : ∀ᶠ q in 𝓝 (0 : E), ρ q < 2 :=
    hρAt.eventually_lt continuousAt_const (by rw [hρZero]; norm_num)
  obtain ⟨R, hR, hBall⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hZero)
  let K := Metric.closedBall (0 : E) (R / 2)
  have hKU : K ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith : R / 2 < R)).trans hBall
  let entries (s : Fin 4 × Fin 4 × Fin 4) (q : E) :=
    fderiv ℝ (fun x => G x s.1 s.2.1) q (flatBasis s.2.2)
  have hEntry (s : Fin 4 × Fin 4 × Fin 4) : ContinuousOn (entries s) K := by
    have hD : ContDiffOn ℝ ∞ (fderiv ℝ (fun x : E => G x s.1 s.2.1)) U :=
      (hG s.1 s.2.1).fderiv_of_isOpen hU (by simp)
    exact (hD.clm_apply contDiffOn_const).continuousOn.mono hKU
  obtain ⟨C, hC, hBound⟩ := uniform_finite_bound (isCompact_closedBall _ _) entries hEntry
  refine ⟨C, hC, ?_⟩
  intro ε hε
  have hNearEntry (i j : Fin 4) : ∀ᶠ q in 𝓝 (0 : E),
      |G q i j - (1 : M4) i j| < ε := by
    have hAt : ContinuousAt (fun q => G q i j) (0 : E) :=
      (hG i j).continuousOn.continuousAt (hU.mem_nhds hZero)
    simpa only [Real.dist_eq, hGZero] using Metric.tendsto_nhds.mp hAt ε hε
  have hNearEntries : ∀ᶠ q in 𝓝 (0 : E), ∀ i j : Fin 4,
      |G q i j - (1 : M4) i j| < ε :=
    eventually_all.2 fun i => eventually_all.2 fun j => hNearEntry i j
  obtain ⟨δ, hδ, hClose⟩ := Metric.mem_nhds_iff.1 (hLow.and (hHigh.and hNearEntries))
  let r := min (R / 2) (δ / 2)
  have hr : 0 < r := lt_min (half_pos hR) (half_pos hδ)
  have hrK : Metric.closedBall (0 : E) r ⊆ K :=
    Metric.closedBall_subset_closedBall (min_le_left _ _)
  have hrClose : Metric.closedBall (0 : E) r ⊆ Metric.ball (0 : E) δ :=
    Metric.closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hδ))
  refine ⟨r, hr, hrK.trans hKU, ?_⟩
  intro q hq
  obtain ⟨hql, hqh, hqEntries⟩ := hClose (hrClose hq)
  exact ⟨hPD q (hKU (hrK hq)), hql.le, hqh.le, fun i j => (hqEntries i j).le,
    fun i j k => hBound q (hrK hq) (i, j, k)⟩

#print axioms the_same_normalized_ball_cap_has_its_actual_small_principal_matrix


end KnotHolonomy.ProofExecution20261113.OriginalBallCapHasItsActualNormalizedMetricAtTheBoundary
