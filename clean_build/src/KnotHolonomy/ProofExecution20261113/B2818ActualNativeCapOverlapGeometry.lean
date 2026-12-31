import KnotHolonomy.ProofExecution20261113.B2811NativeScaledStereographicSlabGeometry
import KnotHolonomy.Dots.Development.SphereIntegration.ChartSmoothInverse

noncomputable section

open Set Filter Metric Manifold MeasureTheory
open scoped BigOperators ContDiff Manifold InnerProductSpace ENNReal NNReal _root_.Topology
open KnotHolonomy.Geometry KnotHolonomy.Unknotting KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity
  (X IntrinsicOneFormCoefficients)
open KnotHolonomy.ProofExecution20261113.OriginalSmallCurvatureOnTheFixedNativeRoundSphereHasItsTwoLocalGauges
  (E₃ capBasis capBall actualCapChart actualSouthPole actualCapDerivative actualCapConnection nativeCapFactor
    actualCapOutwardFirstMatrix actualCapChart_smooth actualCapChart_same_pole_coordinate
    actualCapChart_is_the_native_overlapping_pole_patch actualCap_has_its_positive_ordered_outward_determinant
    actualCap_reads_the_same_native_measure_with_its_cubed_factor)
open KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate (V)

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

namespace KnotHolonomy.ProofExecution20261113.B2818ActualNativeCapOverlapGeometry

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
local instance : CompactSpace S3 := isCompact_iff_compactSpace.mp (isCompact_sphere (0:E4) 1)

abbrev north : S3 := SphereChart.northPole
abbrev south : S3 := actualSouthPole

def originalNorthHeight (q : S3) : ℝ := ⟪(north : E4), (q : E4)⟫_ℝ

def originalEquatorialBand : Set S3 := {q | |originalNorthHeight q| ≤ (1/8:ℝ)}

def originalBothCapImage : Set S3 := actualCapChart north '' capBall ∩ actualCapChart south '' capBall

def originalOverlapDomain (p : S3) : Set E₃ := actualCapChart p ⁻¹' originalBothCapImage

def originalBandDomain (p : S3) : Set E₃ := actualCapChart p ⁻¹' originalEquatorialBand

/-- The actual inverse of the calibrated, rotated radius-two chart, away from its omitted pole. -/
def actualCapInverse (p q : S3) : E₃ :=
  (1/5:ℝ) • SphereChart.euclideanCoordinates (rotatedChartInverse p q)

/-- The physically read common point is unchanged. The source coordinates are north, not
the ambient S³ position or a changed spherical radius. -/
def northToSouth (x : E₃) : E₃ := actualCapInverse south (actualCapChart north x)

def southToNorth (y : E₃) : E₃ := actualCapInverse north (actualCapChart south y)

def originalPatchWeight (q : S3) : ℝ := Real.smoothTransition (8 * originalNorthHeight q + 1/2)

/-- The genuine two chart directions, same B2811 cap images and fixed compact physical band.
The nontrivial last row explicitly changes the actual pulled original B, not just its domain. -/
def ExactB2818ActualNativeCapOverlapGeometry : Prop :=
  (originalBothCapImage = {q | |originalNorthHeight q| < (9/41:ℝ)}) ∧
  IsCompact originalEquatorialBand ∧ originalEquatorialBand ⊆ originalBothCapImage ∧
  (originalOverlapDomain north = {x | (8/25:ℝ) < ‖x‖ ∧ ‖x‖ < 1/2}) ∧
  IsOpen (originalOverlapDomain north) ∧ IsOpen (originalOverlapDomain south) ∧
  (∀ p : S3, p = north ∨ p = south → IsCompact (originalBandDomain p)) ∧
  (∀ q : S3, originalNorthHeight q ≤ -(1/16:ℝ) → originalPatchWeight q = 0) ∧
  (∀ q : S3, (1/16:ℝ) ≤ originalNorthHeight q → originalPatchWeight q = 1) ∧
  (∀ x ∈ originalOverlapDomain north,
    northToSouth x ∈ originalOverlapDomain south ∧
    actualCapChart south (northToSouth x) = actualCapChart north x ∧
    southToNorth (northToSouth x) = x ∧ ContDiffAt ℝ ∞ northToSouth x ∧
    (actualCapDerivative south (northToSouth x)).comp (fderiv ℝ northToSouth x) =
      actualCapDerivative north x) ∧
  (∀ y ∈ originalOverlapDomain south,
    southToNorth y ∈ originalOverlapDomain north ∧
    actualCapChart north (southToNorth y) = actualCapChart south y ∧
    northToSouth (southToNorth y) = y ∧ ContDiffAt ℝ ∞ southToNorth y ∧
    (actualCapDerivative north (southToNorth y)).comp (fderiv ℝ southToNorth y) =
      actualCapDerivative south y) ∧
  (∀ (B : IntrinsicOneFormCoefficients) x, x ∈ originalOverlapDomain north →
    ∀ i : Fin 3,
      actualCapConnection north B i x =
        ∑ j : Fin 3, (fderiv ℝ northToSouth x (capBasis i)) j •
          actualCapConnection south B j (northToSouth x))

private theorem originalSphereNorm (q : S3) : ‖(q : E4)‖ = 1 :=
  (dist_zero_right (q:E4)).symm.trans (Metric.mem_sphere.1 q.property)

private theorem originalSouthInner (q : S3) :
    ⟪(south : E4), (q : E4)⟫_ℝ = -originalNorthHeight q := by
  change ⟪-(north : E4), (q : E4)⟫_ℝ = _
  simp [originalNorthHeight]

private theorem originalHeight_continuous : Continuous originalNorthHeight := by
  exact continuous_const.inner continuous_subtype_val

theorem originalBothCapImage_height :
    originalBothCapImage = {q | |originalNorthHeight q| < (9/41:ℝ)} := by
  ext q
  change (q ∈ actualCapChart north '' capBall ∧ q ∈ actualCapChart south '' capBall) ↔ _
  rw [actualCapChart_is_the_native_overlapping_pole_patch,actualCapChart_is_the_native_overlapping_pole_patch,
    originalSouthInner]
  change (originalNorthHeight q < (9/41:ℝ) ∧ -originalNorthHeight q < (9/41:ℝ)) ↔
    |originalNorthHeight q| < (9/41:ℝ)
  rw [abs_lt]
  constructor
  · intro h
    exact ⟨by linarith only [h.2],h.1⟩
  · intro h
    exact ⟨h.2,by linarith only [h.1]⟩

private theorem originalEquatorialBand_isClosed : IsClosed originalEquatorialBand :=
  isClosed_le originalHeight_continuous.abs continuous_const

theorem originalBand_in_both_native_caps : originalEquatorialBand ⊆ originalBothCapImage := by
  rw [originalBothCapImage_height]
  intro q h
  change |originalNorthHeight q| ≤ (1/8:ℝ) at h
  exact lt_of_le_of_lt h (by norm_num)

private theorem originalNativeCap_ne_its_omitted_pole (p : S3) (x : E₃) :
    actualCapChart p x ≠ p := by
  exact rotatedChart_ne_pole p _

theorem actualCapInverse_left (p : S3) (x : E₃) : actualCapInverse p (actualCapChart p x) = x := by
  unfold actualCapInverse actualCapChart
  rw [rotatedChart_left_inv,ContinuousLinearEquiv.apply_symm_apply,smul_smul]
  norm_num

theorem actualCapInverse_right (p q : S3) (h : q ≠ p) :
    actualCapChart p (actualCapInverse p q) = q := by
  unfold actualCapChart actualCapInverse
  rw [smul_smul,show (5:ℝ)*(1/5:ℝ)=1 by norm_num,one_smul,ContinuousLinearEquiv.symm_apply_apply]
  exact rotatedChart_right_inv _ _ h

private theorem in_actual_image_ne_omitted (p q : S3) (h : q ∈ actualCapChart p '' capBall) : q ≠ p := by
  rcases h with ⟨x,_,rfl⟩
  exact originalNativeCap_ne_its_omitted_pole p x

theorem originalOverlapDomain_open (p : S3) : IsOpen (originalOverlapDomain p) := by
  rw [originalOverlapDomain,originalBothCapImage_height]
  exact (isOpen_lt originalHeight_continuous.abs continuous_const).preimage (actualCapChart_smooth p).continuous

theorem originally_calibrated_overlap_is_the_actual_open_annulus :
    originalOverlapDomain north = {x | (8/25:ℝ) < ‖x‖ ∧ ‖x‖ < 1/2} := by
  ext x
  change (actualCapChart north x ∈ originalBothCapImage) ↔ _
  rw [originalBothCapImage_height]
  change |originalNorthHeight (actualCapChart north x)| < (9/41:ℝ) ↔ _
  rw [originalNorthHeight,actualCapChart_same_pole_coordinate,abs_lt]
  have hden : 0 < (25:ℝ)*‖x‖^2+4 := by positivity
  rw [lt_div_iff₀ hden,div_lt_iff₀ hden]
  constructor
  · intro h
    have hlo : (8/25:ℝ)^2 < ‖x‖^2 := by linarith only [h.1]
    have hhi : ‖x‖^2 < (1/2:ℝ)^2 := by linarith only [h.2]
    exact ⟨(sq_lt_sq₀ (by norm_num) (norm_nonneg _)).1 hlo,(sq_lt_sq₀ (norm_nonneg _) (by norm_num)).1 hhi⟩
  · intro h
    have hlo := (sq_lt_sq₀ (by norm_num : (0:ℝ) ≤ 8/25) (norm_nonneg x)).2 h.1
    have hhi := (sq_lt_sq₀ (norm_nonneg x) (by norm_num : (0:ℝ) ≤ 1/2)).2 h.2
    exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

theorem originalBandDomain_compact (p : S3) (hp : p = north ∨ p = south) :
    IsCompact (originalBandDomain p) := by
  have hc : IsClosed (originalBandDomain p) :=
    originalEquatorialBand_isClosed.preimage (actualCapChart_smooth p).continuous
  refine (isCompact_closedBall (0:E₃) (1/2)).of_isClosed_subset hc ?_
  intro x hx
  have hi := originalBand_in_both_native_caps (show actualCapChart p x ∈ originalEquatorialBand from hx)
  have hz : actualCapChart p x ∈ actualCapChart p '' capBall := by
    rcases hp with rfl | rfl
    · exact hi.1
    · exact hi.2
  obtain ⟨y,hy,hxy⟩ := hz
  have he : y=x := by simpa only [actualCapInverse_left] using congrArg (actualCapInverse p) hxy
  exact Metric.ball_subset_closedBall (he ▸ hy)

private theorem actualCapInverse_smoothAt (p q : S3) (h : q ≠ p) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ,E₃) ∞ (actualCapInverse p) q := by
  have hL : ContDiff ℝ ∞ (fun z : R3 => (1/5:ℝ) • SphereChart.euclideanCoordinates z) := by
    fun_prop
  exact hL.contMDiff.contMDiffAt.comp q (rotatedChartInverse_contMDiffAt p q h)

private theorem capAmbient_smooth (p : S3) : ContDiff ℝ ∞ (fun x : E₃ => (actualCapChart p x : E4)) :=
  (contMDiff_coe_sphere.comp (actualCapChart_smooth p)).contDiff

private def actualReadBetween (p q : S3) (x : E₃) : E₃ := actualCapInverse q (actualCapChart p x)

private theorem actualTwoChart_read (p q : S3)
    (h : p = north ∧ q = south ∨ p = south ∧ q = north)
    (x : E₃) (hx : x ∈ originalOverlapDomain p) :
    actualReadBetween p q x ∈ originalOverlapDomain q ∧
    actualCapChart q (actualReadBetween p q x) = actualCapChart p x ∧
    actualReadBetween q p (actualReadBetween p q x) = x ∧ ContDiffAt ℝ ∞ (actualReadBetween p q) x ∧
    (actualCapDerivative q (actualReadBetween p q x)).comp
      (fderiv ℝ (actualReadBetween p q) x) = actualCapDerivative p x := by
  have hMem : ∀ y ∈ originalOverlapDomain p, actualCapChart p y ∈ actualCapChart q '' capBall := by
    intro y hy
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hy.2
    · exact hy.1
  have hNe : ∀ y ∈ originalOverlapDomain p, actualCapChart p y ≠ q :=
    fun y hy => in_actual_image_ne_omitted _ _ (hMem y hy)
  have hSame : ∀ y ∈ originalOverlapDomain p,
      actualCapChart q (actualReadBetween p q y) = actualCapChart p y :=
    fun y hy => actualCapInverse_right _ _ (hNe y hy)
  have hSmooth : ContDiffAt ℝ ∞ (actualReadBetween p q) x :=
    ((actualCapInverse_smoothAt _ _ (hNe x hx)).comp x (actualCapChart_smooth p).contMDiffAt).contDiffAt
  have e : (fun y : E₃ => (actualCapChart q (actualReadBetween p q y) : E4)) =ᶠ[𝓝 x]
      (fun y : E₃ => (actualCapChart p y : E4)) := by
    have hE : ∀ᶠ y in 𝓝 x, y ∈ originalOverlapDomain p := (originalOverlapDomain_open p).mem_nhds hx
    filter_upwards [hE] with y hy
    exact congrArg (fun z : S3 => (z : E4)) (hSame y hy)
  refine ⟨?_, hSame x hx, ?_,hSmooth,?_⟩
  · change actualCapChart q (actualReadBetween p q x) ∈ originalBothCapImage
    rwa [hSame x hx]
  · unfold actualReadBetween
    rw [show actualCapChart q (actualCapInverse q (actualCapChart p x)) = actualCapChart p x from hSame x hx]
    exact actualCapInverse_left _ _
  · unfold actualCapDerivative
    rw [← e.fderiv_eq]
    exact (((capAmbient_smooth q).differentiable (by simp) _).hasFDerivAt.comp x
      (hSmooth.differentiableAt (by simp)).hasFDerivAt).fderiv.symm


private theorem originalPatchWeight_zero (q : S3)
    (hq : originalNorthHeight q ≤ -(1/16:ℝ)) : originalPatchWeight q = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith only [hq])

private theorem originalPatchWeight_one (q : S3)
    (hq : (1/16:ℝ) ≤ originalNorthHeight q) : originalPatchWeight q = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith only [hq])

private def nativeCovectorAt (B : IntrinsicOneFormCoefficients) (p : S3) : E4 →ₗ[ℝ] V :=
  ∑ k : Fin 3, ((innerSL ℝ (X k (p:E4))).toLinearMap).smulRight (B k p)

private theorem nativeCovectorAt_read (B : IntrinsicOneFormCoefficients) (p : S3) (z : E4) :
    nativeCovectorAt B p z = ∑ k : Fin 3, ⟪X k (p:E4),z⟫_ℝ • B k p := by
  simp [nativeCovectorAt]

private theorem actualCapConnection_is_covector_eval (p : S3) (B : IntrinsicOneFormCoefficients)
    (x : E₃) (i : Fin 3) :
    actualCapConnection p B i x =
      nativeCovectorAt B (actualCapChart p x) (actualCapDerivative p x (capBasis i)) :=
  (nativeCovectorAt_read B _ _).symm

private theorem actualCapBasis_expansion (v : E₃) : ∑ i : Fin 3, v i • capBasis i = v := by
  simpa only [capBasis, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    OrthonormalBasis.coe_toBasis] using (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.sum_repr v

/-- The actual same original rank-two order is transported by the differentiated
transition. This is the input for subtracting two gauge derivative rows later. -/
theorem originalCapConnection_transports_through_actual_transition
    (B : IntrinsicOneFormCoefficients) (x : E₃) (hx : x ∈ originalOverlapDomain north) (i : Fin 3) :
    actualCapConnection north B i x =
      ∑ j : Fin 3, (fderiv ℝ northToSouth x (capBasis i)) j •
        actualCapConnection south B j (northToSouth x) := by
  have h := actualTwoChart_read north south (Or.inl ⟨rfl,rfl⟩) x hx
  rcases h with ⟨_,hPoint,_,_,hDeriv⟩
  change actualCapChart south (northToSouth x) = actualCapChart north x at hPoint
  change (actualCapDerivative south (northToSouth x)).comp (fderiv ℝ northToSouth x) =
    actualCapDerivative north x at hDeriv
  let v := fderiv ℝ northToSouth x (capBasis i)
  let K := (nativeCovectorAt B (actualCapChart south (northToSouth x))).comp
    (actualCapDerivative south (northToSouth x)).toLinearMap
  have hApplied : actualCapDerivative south (northToSouth x) v = actualCapDerivative north x (capBasis i) :=
    DFunLike.congr_fun hDeriv (capBasis i)
  calc
    _ = nativeCovectorAt B (actualCapChart north x) (actualCapDerivative north x (capBasis i)) :=
      actualCapConnection_is_covector_eval _ _ _ _
    _ = K v := by rw [←hPoint,←hApplied]; rfl
    _ = K (∑ j : Fin 3, v j • capBasis j) := congrArg K (actualCapBasis_expansion v).symm
    _ = ∑ j : Fin 3, v j • K (capBasis j) := by simp only [map_sum,map_smul]
    _ = _ := by simp only [K,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,← actualCapConnection_is_covector_eval,v]

theorem originalClosedBand_has_its_actual_north_radial_bounds :
    originalBandDomain north = {x : E₃ | (28/225:ℝ) ≤ ‖x‖ ^ 2 ∧ ‖x‖^2 ≤ (36/175:ℝ)} := by
  ext x
  change |originalNorthHeight (actualCapChart north x)| ≤ (1/8:ℝ) ↔
    (28/225:ℝ) ≤ ‖x‖ ^ 2 ∧ ‖x‖^2 ≤ (36/175:ℝ)
  rw [originalNorthHeight,actualCapChart_same_pole_coordinate,abs_le]
  have hden : 0 < (25:ℝ)*‖x‖^2+4 := by positivity
  rw [le_div_iff₀ hden,div_le_iff₀ hden]
  constructor <;> intro h <;> exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

theorem the_two_B2811_caps_have_their_actual_same_sphere_overlap_transition :
    ExactB2818ActualNativeCapOverlapGeometry := by
  refine ⟨originalBothCapImage_height, originalEquatorialBand_isClosed.isCompact,
    originalBand_in_both_native_caps, originally_calibrated_overlap_is_the_actual_open_annulus,
    originalOverlapDomain_open north, originalOverlapDomain_open south,originalBandDomain_compact,
    originalPatchWeight_zero,originalPatchWeight_one,?_,?_,?_⟩
  · intro x hx
    exact actualTwoChart_read north south (Or.inl ⟨rfl,rfl⟩) x hx
  · intro y hy
    exact actualTwoChart_read south north (Or.inr ⟨rfl,rfl⟩) y hy
  · exact originalCapConnection_transports_through_actual_transition

def actualTransitionRows (L : E₃ →L[ℝ] E₃) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => L (capBasis i) j

private def outwardExtendedRows (L : E₃ →L[ℝ] E₃) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => Fin.cases (Fin.cases 1 (fun _ => 0) j)
    (fun a => Fin.cases 0 (fun b => actualTransitionRows L a b) j) i

private theorem outwardExtendedRows_det (L : E₃ →L[ℝ] E₃) :
    (outwardExtendedRows L).det = (actualTransitionRows L).det := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ]
  have h : (outwardExtendedRows L).submatrix Fin.succ (0 : Fin 4).succAbove =
      actualTransitionRows L := by
    ext i j
    simp [Matrix.submatrix,outwardExtendedRows]
  rw [h]
  simp [outwardExtendedRows]

private theorem nativeOutwardRows_both_caps_change_by_actual_transition (x : E₃)
    (hx : x ∈ originalOverlapDomain north) :
    actualCapOutwardFirstMatrix north x =
      outwardExtendedRows (fderiv ℝ northToSouth x) *
        actualCapOutwardFirstMatrix south (northToSouth x) := by
  obtain ⟨_, hPoint, _, _, hD⟩ := actualTwoChart_read north south (Or.inl ⟨rfl,rfl⟩) x hx
  change actualCapChart south (northToSouth x) = actualCapChart north x at hPoint
  change (actualCapDerivative south (northToSouth x)).comp (fderiv ℝ northToSouth x) =
    actualCapDerivative north x at hD
  ext i j
  induction i using Fin.cases with
  | zero =>
    simp [Matrix.mul_apply,Fin.sum_univ_succ,outwardExtendedRows,actualCapOutwardFirstMatrix,hPoint]
  | succ k =>
    let F := actualCapDerivative south (northToSouth x)
    let v := fderiv ℝ northToSouth x (capBasis k)
    have hv : F v = actualCapDerivative north x (capBasis k) :=
      DFunLike.congr_fun hD (capBasis k)
    have hExpand : F v j = ∑ l : Fin 3, v l * F (capBasis l) j := by
      conv_lhs => rw [←actualCapBasis_expansion v]
      simp only [map_sum,map_smul]
      simp [Fin.sum_univ_three,PiLp.add_apply,PiLp.smul_apply]
    rw [hv] at hExpand
    simpa [Matrix.mul_apply,Fin.sum_univ_succ,outwardExtendedRows,actualTransitionRows,
      actualCapOutwardFirstMatrix,F,v] using hExpand

/-- It is the same outward normal and two actual ordered triples. In particular
the transition determinant is positive, not merely nonzero or assumed orientation-preserving. -/
def ExactB2818NativePositiveOverlapJacobian : Prop :=
  ∀ x ∈ originalOverlapDomain north,
    (actualTransitionRows (fderiv ℝ northToSouth x)).det =
      nativeCapFactor x^3 / nativeCapFactor (northToSouth x)^3 ∧
    0 < (actualTransitionRows (fderiv ℝ northToSouth x)).det

theorem actualNorthToSouth_has_its_positive_physical_jacobian :
    ExactB2818NativePositiveOverlapJacobian := by
  intro x hx
  have hc : ∀ z : E₃, 0 < nativeCapFactor z := by
    intro z
    unfold nativeCapFactor
    positivity
  have hA : nativeCapFactor x ^ 3 =
      (actualTransitionRows (fderiv ℝ northToSouth x)).det *
        nativeCapFactor (northToSouth x)^3 := by
    have hm := congrArg Matrix.det (nativeOutwardRows_both_caps_change_by_actual_transition x hx)
    rw [Matrix.det_mul,outwardExtendedRows_det,actualCap_has_its_positive_ordered_outward_determinant,
      actualCap_has_its_positive_ordered_outward_determinant] at hm
    exact hm
  have hEq : (actualTransitionRows (fderiv ℝ northToSouth x)).det =
      nativeCapFactor x^3 / nativeCapFactor (northToSouth x)^3 :=
    (eq_div_iff (pow_ne_zero _ (hc _).ne')).2 hA.symm
  refine ⟨hEq,?_⟩
  rw [hEq]
  exact div_pos (pow_pos (hc _) 3) (pow_pos (hc _) 3)

end KnotHolonomy.ProofExecution20261113.B2818ActualNativeCapOverlapGeometry
