import KnotHolonomy.ContractRevision20261031.NativeActualMeridianCircle

/-!
The literal incoming unknot and its ORIGINAL normal frame. Its normal
adjoint vanishes on the sphere exactly on the actual knot image. This is
the geometric input to a same-meridian deformation retraction, not an
assumed presentation of the complement or a boundary-kernel conclusion.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Topology Manifold
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceUnknotNormalCoordinates
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotNormalFrame KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotBoundaryTorus

theorem unknot_position (z : Circle) :
    ambientPosition unknotRepresentative z =
      (z : ℂ).re • EuclideanSpace.single 0 1 +
        (z : ℂ).im • EuclideanSpace.single 1 1 := TauCeti.coe_unknot_apply z

@[simp] theorem unknot_position_one :
    ambientPosition unknotRepresentative 1 = EuclideanSpace.single 0 1 := by
  simp [unknot_position]

theorem unknot_angularTangent_one :
    angularTangent unknotRepresentative 1 = EuclideanSpace.single 1 1 := by
  have hf : (fun t : ℝ => ambientPosition unknotRepresentative (1 * Circle.exp t)) =
      (fun t : ℝ => Real.cos t • EuclideanSpace.single 0 1 +
        Real.sin t • EuclideanSpace.single 1 1) := by
    funext t
    simp [unknot_position, Circle.coe_exp, Complex.exp_mul_I,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  unfold angularTangent
  rw [hf]
  have h := ((Real.hasDerivAt_cos 0).smul_const
    (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))).add
    ((Real.hasDerivAt_sin 0).smul_const (EuclideanSpace.single (1 : Fin 4) (1 : ℝ)))
  simpa using h.deriv

@[simp] theorem unknot_unitTangent_one :
    unitTangent unknotRepresentative 1 = EuclideanSpace.single 1 1 := by
  simp [unitTangent, unknot_angularTangent_one]

theorem sphere_unknot_image_iff (p : S3) :
    p ∈ range unknotRepresentative ↔ (p : E4) 2 = 0 ∧ (p : E4) 3 = 0 := by
  constructor
  · rintro ⟨z, rfl⟩
    simp [unknotRepresentative, TauCeti.coe_unknot_apply]
  · rintro ⟨h2, h3⟩
    have hn : ‖(p : E4)‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using p.property
    have hs : ((p : E4) 0)^2 + ((p : E4) 1)^2 = 1 := by
      have h := EuclideanSpace.real_norm_sq_eq (p : E4)
      rw [hn] at h
      simpa [Fin.sum_univ_succ, h2, h3] using h.symm
    let z : ℂ := ⟨(p : E4) 0, (p : E4) 1⟩
    have hz : ‖z‖ = 1 := by
      have hh : ‖z‖^2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simpa [z, pow_two] using hs
      nlinarith [norm_nonneg z]
    let c : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
    refine ⟨c, ?_⟩
    apply Subtype.ext
    rw [TauCeti.coe_unknot_apply]
    ext i
    fin_cases i <;> simp [c, z, h2, h3]

/-- Adjoint of the SAME original two-normal linear isometry at longitude one. -/
def unknotNormalReadout : E4 →L[ℝ] E2 :=
  ContinuousLinearMap.adjoint (normalDirections unknotRepresentative 1).toContinuousLinearMap

@[simp] theorem unknotNormalReadout_normal (v : E2) :
    unknotNormalReadout (normalDirections unknotRepresentative 1 v) = v := by
  have h := (normalDirections unknotRepresentative 1).adjoint_comp_self
  exact congrArg (fun A : E2 →L[ℝ] E2 => A v) h

@[simp] theorem unknotNormalReadout_position :
    unknotNormalReadout (ambientPosition unknotRepresentative 1) = 0 := by
  apply ext_inner_left ℝ
  intro w
  rw [inner_zero_right]
  change ⟪w, (ContinuousLinearMap.adjoint
    (normalDirections unknotRepresentative 1).toContinuousLinearMap)
      (ambientPosition unknotRepresentative 1)⟫_ℝ = 0
  rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  exact ((normalPlane_mem_iff _ _ _).mp (normalDirections_mem _ _ w)).1

@[simp] theorem unknotNormalReadout_tangent :
    unknotNormalReadout (angularTangent unknotRepresentative 1) = 0 := by
  apply ext_inner_left ℝ
  intro w
  rw [inner_zero_right]
  change ⟪w, (ContinuousLinearMap.adjoint
    (normalDirections unknotRepresentative 1).toContinuousLinearMap)
      (angularTangent unknotRepresentative 1)⟫_ℝ = 0
  rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  exact ((normalPlane_mem_iff _ _ _).mp (normalDirections_mem _ _ w)).2

theorem unknotNormalReadout_eq_zero_iff (v : E4) :
    unknotNormalReadout v = 0 ↔ v 2 = 0 ∧ v 3 = 0 := by
  constructor
  · intro hv
    have hi (w : E2) : ⟪normalDirections unknotRepresentative 1 w, v⟫_ℝ = 0 := by
      change ⟪(normalDirections unknotRepresentative 1).toContinuousLinearMap w, v⟫_ℝ = 0
      rw [← ContinuousLinearMap.adjoint_inner_right]
      change ⟪w, unknotNormalReadout v⟫_ℝ = 0
      rw [hv, inner_zero_right]
    have hn : ⟪unitNormal unknotRepresentative 1, v⟫_ℝ = 0 := by
      simpa [normalDirections_apply] using hi (EuclideanSpace.single 0 1)
    have hs : ⟪secondNormal unknotRepresentative 1, v⟫_ℝ = 0 := by
      simpa [normalDirections_apply] using hi (EuclideanSpace.single 1 1)
    have hb := (frameBasis unknotRepresentative 1).sum_repr v
    simp only [OrthonormalBasis.repr_apply_apply, frameBasis_apply] at hb
    simp [Fin.sum_univ_succ, fourFrame, unknot_position_one,
      unknot_unitTangent_one, hn, hs] at hb
    constructor
    · have h := congrArg (fun q : E4 => q 2) hb
      simpa using h.symm
    · have h := congrArg (fun q : E4 => q 3) hb
      simpa using h.symm
  · rintro ⟨h2, h3⟩
    have he : v = v 0 • ambientPosition unknotRepresentative 1 +
        v 1 • angularTangent unknotRepresentative 1 := by
      rw [unknot_position_one, unknot_angularTangent_one]
      ext i
      fin_cases i <;> simp [h2, h3]
    rw [he, map_add, map_smul, map_smul, unknotNormalReadout_position,
      unknotNormalReadout_tangent, smul_zero, smul_zero, add_zero]

theorem unknotNormalReadout_complement_ne_zero (p : Complement unknotRepresentative) :
    unknotNormalReadout (p.val : E4) ≠ 0 := by
  intro h
  exact p.property ((sphere_unknot_image_iff p.val).mpr
    ((unknotNormalReadout_eq_zero_iff _).mp h))

#print axioms unknot_position
#print axioms unknot_angularTangent_one
#print axioms sphere_unknot_image_iff
#print axioms unknotNormalReadout_eq_zero_iff
#print axioms unknotNormalReadout_complement_ne_zero
end KnotHolonomy.ContractRevision20261109.SourceUnknotNormalCoordinates
