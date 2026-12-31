import KnotHolonomy.Dots.Development.SingularAnalysis.SingularEuclideanReference
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The actual normal cone metric in the fixed Euclidean normal carrier

This module keeps the shared Euclidean norm untouched. The cone metric is an
explicit positive bilinear pairing on the punctured E2 carrier. Its coframe is
(dr, r/nu dtheta), with the radial and nu-angular dual vectors proved below.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open scoped InnerProductSpace ContDiff

namespace KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ReferenceConnection

/-- Positive quarter-turn in the unchanged oriented normal plane. -/
def quarterTurn : E2 →L[ℝ] E2 := LinearMap.toContinuousLinearMap {
  toFun z := WithLp.toLp 2 ![-z 1, z 0]
  map_add' z w := by ext i; fin_cases i <;> simp; ring
  map_smul' c z := by ext i; fin_cases i <;> simp }

theorem quarterTurn_apply (z : E2) :
    quarterTurn z = WithLp.toLp 2 ![-z 1, z 0] := rfl

@[simp] theorem quarterTurn_twice (z : E2) : quarterTurn (quarterTurn z) = -z := by
  ext i; fin_cases i <;> simp [quarterTurn]

theorem inner_coordinates (u v : E2) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ]
  ring

@[simp] theorem quarterTurn_inner (u v : E2) :
    ⟪quarterTurn u, quarterTurn v⟫_ℝ = ⟪u, v⟫_ℝ := by
  simp [inner_coordinates, quarterTurn]
  ring

@[simp] theorem inner_quarterTurn_self (z : E2) : ⟪z, quarterTurn z⟫_ℝ = 0 := by
  simp [inner_coordinates, quarterTurn]
  ring

@[simp] theorem quarterTurn_norm (z : E2) : ‖quarterTurn z‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, quarterTurn_inner]

/-- Euclidean unit radial vector. The zero value is totalized only for notation. -/
def radialUnit (z : E2) : E2 := ‖z‖⁻¹ • z

/-- Euclidean unit positive angular vector. -/
def angularUnit (z : E2) : E2 := ‖z‖⁻¹ • quarterTurn z

@[simp] theorem radialUnit_norm {z : E2} (hz : z ≠ 0) : ‖radialUnit z‖ = 1 := by
  simp [radialUnit, norm_smul, hz]

@[simp] theorem angularUnit_norm {z : E2} (hz : z ≠ 0) : ‖angularUnit z‖ = 1 := by
  simp [angularUnit, norm_smul, hz]

@[simp] theorem radial_angular_inner (z : E2) : ⟪radialUnit z, angularUnit z⟫_ℝ = 0 := by
  simp only [radialUnit, angularUnit, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, inner_quarterTurn_self, mul_zero]

/-- The radial one-form dr in actual Cartesian normal coordinates. -/
def radialForm (z : E2) : E2 →L[ℝ] ℝ := innerSL ℝ (radialUnit z)

/-- The Euclidean unit-angular one-form r dtheta. -/
def angularForm (z : E2) : E2 →L[ℝ] ℝ := innerSL ℝ (angularUnit z)

theorem radialForm_apply (z u : E2) : radialForm z u = ⟪radialUnit z, u⟫_ℝ := rfl
theorem angularForm_apply (z u : E2) : angularForm z u = ⟪angularUnit z, u⟫_ℝ := rfl

@[simp] theorem radialForm_radialUnit {z : E2} (hz : z ≠ 0) :
    radialForm z (radialUnit z) = 1 := by
  rw [radialForm_apply, real_inner_self_eq_norm_sq, radialUnit_norm hz, one_pow]

@[simp] theorem angularForm_angularUnit {z : E2} (hz : z ≠ 0) :
    angularForm z (angularUnit z) = 1 := by
  rw [angularForm_apply, real_inner_self_eq_norm_sq, angularUnit_norm hz, one_pow]

@[simp] theorem radialForm_angularUnit (z : E2) : radialForm z (angularUnit z) = 0 :=
  radial_angular_inner z

@[simp] theorem angularForm_radialUnit (z : E2) : angularForm z (radialUnit z) = 0 := by
  rw [angularForm_apply, real_inner_comm, radial_angular_inner]

/-- Exact Euclidean decomposition, proved in the actual normal E2 carrier. -/
theorem frame_expansion {z : E2} (hz : z ≠ 0) (u : E2) :
    radialForm z u • radialUnit z + angularForm z u • angularUnit z = u := by
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hs : z 0 ^ 2 + z 1 ^ 2 = ‖z‖ ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  ext i
  fin_cases i <;>
    simp [radialForm_apply, angularForm_apply, radialUnit, angularUnit,
      inner_smul_left, inner_coordinates, quarterTurn] <;>
    field_simp <;> nlinarith [congrArg (fun t : ℝ => t * u 0) hs, congrArg (fun t : ℝ => t * u 1) hs]

/-- Cone angular coframe component: r/nu dtheta. -/
def coneAngularForm (nu : ℝ) (z : E2) : E2 →L[ℝ] ℝ := nu⁻¹ • angularForm z

/-- The cone unit angular tangent is nu times the Euclidean one. -/
def coneAngularUnit (nu : ℝ) (z : E2) : E2 := nu • angularUnit z

theorem coneAngularForm_apply (nu : ℝ) (z u : E2) :
    coneAngularForm nu z u = nu⁻¹ * angularForm z u := rfl

@[simp] theorem coneAngularForm_radialUnit (nu : ℝ) (z : E2) :
    coneAngularForm nu z (radialUnit z) = 0 := by rw [coneAngularForm_apply, angularForm_radialUnit, mul_zero]

@[simp] theorem radialForm_coneAngularUnit (nu : ℝ) (z : E2) :
    radialForm z (coneAngularUnit nu z) = 0 := by simp [coneAngularUnit]

@[simp] theorem coneAngularForm_coneAngularUnit {nu : ℝ} (hnu : nu ≠ 0)
    {z : E2} (hz : z ≠ 0) : coneAngularForm nu z (coneAngularUnit nu z) = 1 := by
  simp [coneAngularForm_apply, coneAngularUnit, hz, hnu]

/-- The actual normal cone pairing, without a replacement norm instance. -/
def metric (nu : ℝ) (z u v : E2) : ℝ :=
  radialForm z u * radialForm z v + coneAngularForm nu z u * coneAngularForm nu z v

theorem metric_comm (nu : ℝ) (z u v : E2) : metric nu z u v = metric nu z v u := by
  unfold metric; ring

theorem metric_add_left (nu : ℝ) (z u v w : E2) :
    metric nu z (u + v) w = metric nu z u w + metric nu z v w := by
  simp only [metric, map_add]; ring

theorem metric_smul_left (nu c : ℝ) (z u v : E2) :
    metric nu z (c • u) v = c * metric nu z u v := by
  simp only [metric, map_smul, smul_eq_mul]; ring

theorem metric_self_nonneg (nu : ℝ) (z u : E2) : 0 ≤ metric nu z u u :=
  add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

theorem metric_self_eq_zero_iff {nu : ℝ} (hnu : nu ≠ 0) {z : E2} (hz : z ≠ 0)
    (u : E2) : metric nu z u u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have hr : radialForm z u = 0 := by
      dsimp only [metric] at h
      nlinarith [sq_nonneg (coneAngularForm nu z u)]
    have ha : coneAngularForm nu z u = 0 := by
      dsimp only [metric] at h
      nlinarith [sq_nonneg (radialForm z u)]
    have ha' : angularForm z u = 0 := by simpa [coneAngularForm_apply, hnu] using ha
    have he := frame_expansion hz u
    simpa [hr, ha'] using he.symm
  · rintro rfl; simp [metric]

theorem metric_self_pos {nu : ℝ} (hnu : nu ≠ 0) {z : E2} (hz : z ≠ 0)
    {u : E2} (hu : u ≠ 0) : 0 < metric nu z u u :=
  lt_of_le_of_ne (metric_self_nonneg nu z u)
    (Ne.symm (mt ((metric_self_eq_zero_iff hnu hz u).mp) hu))

@[simp] theorem metric_radialUnit {z : E2} (hz : z ≠ 0) (nu : ℝ) :
    metric nu z (radialUnit z) (radialUnit z) = 1 := by simp [metric, hz]

@[simp] theorem metric_coneAngularUnit {nu : ℝ} (hnu : nu ≠ 0)
    {z : E2} (hz : z ≠ 0) :
    metric nu z (coneAngularUnit nu z) (coneAngularUnit nu z) = 1 := by
  simp [metric, hz, hnu]

@[simp] theorem metric_radial_coneAngular (nu : ℝ) {z : E2} (hz : z ≠ 0) :
    metric nu z (radialUnit z) (coneAngularUnit nu z) = 0 := by simp [metric, hz]

/-- The cone frame is actually dual to the stated cone coframe. -/
theorem cone_frame_expansion {nu : ℝ} (hnu : nu ≠ 0) {z : E2} (hz : z ≠ 0) (u : E2) :
    radialForm z u • radialUnit z + coneAngularForm nu z u • coneAngularUnit nu z = u := by
  rw [coneAngularForm_apply, coneAngularUnit, smul_smul]
  have h : nu⁻¹ * angularForm z u * nu = angularForm z u := by field_simp
  rw [h]
  exact frame_expansion hz u

/-- The unscaled cone is exactly the original Euclidean inner product. -/
theorem metric_one {z : E2} (hz : z ≠ 0) (u v : E2) : metric 1 z u v = ⟪u, v⟫_ℝ := by
  conv_rhs => rw [← frame_expansion hz u]
  simp [metric, coneAngularForm_apply, radialForm_apply, angularForm_apply, inner_add_left, inner_smul_left]

theorem radialUnit_contDiffAt {z : E2} (hz : z ≠ 0) : ContDiffAt ℝ ∞ radialUnit z :=
  ((contDiffAt_norm ℝ hz).inv (norm_ne_zero_iff.mpr hz)).smul contDiffAt_id

theorem angularUnit_contDiffAt {z : E2} (hz : z ≠ 0) : ContDiffAt ℝ ∞ angularUnit z :=
  ((contDiffAt_norm ℝ hz).inv (norm_ne_zero_iff.mpr hz)).smul quarterTurn.contDiff.contDiffAt

/-- The radial coframe is the genuine Fréchet differential of the norm. -/
theorem norm_hasFDerivAt {z : E2} (hz : z ≠ 0) :
    HasFDerivAt (fun w : E2 => ‖w‖) (radialForm z) z := by
  have h := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.sqrt
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))
  convert h using 1
  · funext w; simp
  · ext u
    simp [radialForm, radialUnit]
    ring

/-- Literal dtheta from the actual fixed normal complex coordinate. -/
def thetaForm (z : E2) : E2 →L[ℝ] ℝ :=
  Complex.imCLM.comp ((ContinuousLinearMap.mul ℝ ℂ (normalComplexCLM z)⁻¹).comp
    normalComplexCLM)

theorem normalComplexCLM_coordinates (z : E2) :
    normalComplexCLM z = (z 0 : ℂ) + (z 1 : ℂ) * Complex.I := by
  change Complex.orthonormalBasisOneI.repr.symm z = _
  rw [Complex.orthonormalBasisOneI_repr_symm_apply]

theorem thetaForm_eq {z : E2} (hz : z ≠ 0) :
    thetaForm z = ‖z‖⁻¹ • angularForm z := by
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hs : Complex.normSq (normalComplexCLM z) = ‖z‖ ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    congr 1
    exact Complex.orthonormalBasisOneI.repr.symm.norm_map z
  ext u
  change ((normalComplexCLM z)⁻¹ * normalComplexCLM u).im =
    ‖z‖⁻¹ * angularForm z u
  rw [Complex.mul_im, Complex.inv_re, Complex.inv_im, hs]
  simp [normalComplexCLM_coordinates, angularForm_apply, angularUnit,
    inner_smul_left, inner_coordinates, quarterTurn]
  field_simp
  ring

/-- The declared cone angular covector is exactly (r/nu) times actual dtheta. -/
theorem coneAngularForm_eq_thetaForm {z : E2} (hz : z ≠ 0) (nu : ℝ) :
    coneAngularForm nu z = (‖z‖ / nu) • thetaForm z := by
  rw [thetaForm_eq hz, smul_smul]
  have h : ‖z‖ / nu * ‖z‖⁻¹ = nu⁻¹ := by
    field_simp
  rw [h]
  rfl

theorem radialForm_contDiffAt {z : E2} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ radialForm z :=
  (innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ).contDiff.contDiffAt.comp z
    (radialUnit_contDiffAt hz)

theorem angularForm_contDiffAt {z : E2} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ angularForm z :=
  (innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ).contDiff.contDiffAt.comp z
    (angularUnit_contDiffAt hz)

theorem metric_contDiffAt (nu : ℝ) {z : E2} (hz : z ≠ 0) (u v : E2) :
    ContDiffAt ℝ ∞ (fun w => metric nu w u v) z := by
  have hr := radialForm_contDiffAt hz
  have ha := (angularForm_contDiffAt hz).const_smul nu⁻¹
  exact ((hr.clm_apply contDiffAt_const).mul (hr.clm_apply contDiffAt_const)).add
    ((ha.clm_apply contDiffAt_const).mul (ha.clm_apply contDiffAt_const))

/-- The cone pairing as an actual continuous bilinear tensor. -/
def metricTensor (nu : ℝ) (z : E2) : E2 →L[ℝ] E2 →L[ℝ] ℝ :=
  (radialForm z).smulRight (radialForm z) +
    (coneAngularForm nu z).smulRight (coneAngularForm nu z)

theorem metricTensor_apply (nu : ℝ) (z u v : E2) :
    metricTensor nu z u v = metric nu z u v := rfl

theorem metricTensor_contDiffAt (nu : ℝ) {z : E2} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (metricTensor nu) z := by
  have hr := radialForm_contDiffAt hz
  have ha := (angularForm_contDiffAt hz).const_smul nu⁻¹
  exact (hr.smulRight hr).add (ha.smulRight ha)

end KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
