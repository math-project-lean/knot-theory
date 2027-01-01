import KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeChristoffel

/-! The actual inverse-Gram Christoffel formula satisfies the Koszul identity.
This closes the algebraic supplier needed for genuine coordinate covariance;
the Christoffel coefficients are the constructed original formula. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Filter
open scoped Topology ContDiff BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryChristoffelKoszul
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram
open BoundaryNativeChristoffel

universe u
variable {M : Type u} [TopologicalSpace M] (A : NativeAtlasData M)

abbrev basisVector (j : Fin A.dimension) : A.Model :=
  EuclideanSpace.basisFun (Fin A.dimension) ℝ j

def koszul (g : NativeMetricData A) (i : A.Chart) (x v w z : A.Model) : ℝ :=
  (fderiv ℝ (g.tensor i) x v) w z + (fderiv ℝ (g.tensor i) x w) v z -
    (fderiv ℝ (g.tensor i) x z) v w

theorem evaluation_derivative (g : NativeMetricData A) (i : A.Chart) (x : A.Model)
    (hx : x ∈ A.domain i) (v w z : A.Model) :
    fderiv ℝ (fun y => g.tensor i y w z) x v = (fderiv ℝ (g.tensor i) x v) w z := by
  have hg := ((g.smooth i).contDiffAt ((A.domain_open i).mem_nhds hx)).differentiableAt
    (by simp)
  have h := ((hg.hasFDerivAt.clm_apply (hasFDerivAt_const w x)).clm_apply
    (hasFDerivAt_const z x)).fderiv
  have hv := congrArg (fun L => L v) h
  simpa only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, zero_apply, map_zero, zero_add] using hv

theorem derivative_symmetric (g : NativeMetricData A) (i : A.Chart) (x : A.Model)
    (hx : x ∈ A.domain i) (v w z : A.Model) :
    (fderiv ℝ (g.tensor i) x v) w z = (fderiv ℝ (g.tensor i) x v) z w := by
  have he : (fun y => g.tensor i y w z) =ᶠ[𝓝 x] (fun y => g.tensor i y z w) := by
    filter_upwards [(A.domain_open i).mem_nhds hx] with y hy
    exact g.symmetric i y hy w z
  have h := congrArg (fun L => L v) (he.fderiv_eq (𝕜 := ℝ))
  simpa only [evaluation_derivative A g i x hx] using h

theorem coordinate_basis (j k : Fin A.dimension) :
    coordinate A j (basisVector A k) = if j = k then 1 else 0 := by
  simp [coordinate, basisVector, Module.Basis.coord_apply]

theorem christoffel_basis (g : NativeMetricData A) (i : A.Chart) (x : A.Model)
    (j k : Fin A.dimension) :
    christoffel A g i x (basisVector A j) (basisVector A k) =
      ∑ out : Fin A.dimension, coefficient A g i x out j k • basisVector A out := by
  rw [christoffel_apply]
  simp [coordinate, Module.Basis.coord_apply]

theorem coefficient_koszul (g : NativeMetricData A) (i : A.Chart) (x : A.Model)
    (hx : x ∈ A.domain i) (out j k : Fin A.dimension) :
    coefficient A g i x out j k =
      (1/2 : ℝ) * ∑ l : Fin A.dimension, (gram A g i x)⁻¹ out l *
        koszul A g i x (basisVector A j) (basisVector A k) (basisVector A l) := by
  unfold coefficient
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  congr 1
  change (fderiv ℝ (fun y => g.tensor i y (basisVector A l) (basisVector A k)) x
      (basisVector A j) +
    fderiv ℝ (fun y => g.tensor i y (basisVector A j) (basisVector A l)) x
      (basisVector A k) -
    fderiv ℝ (fun y => g.tensor i y (basisVector A j) (basisVector A k)) x
      (basisVector A l)) = _
  rw [evaluation_derivative A g i x hx, evaluation_derivative A g i x hx,
    evaluation_derivative A g i x hx,
    derivative_symmetric A g i x hx (basisVector A j) (basisVector A l) (basisVector A k)]
  rfl

theorem gram_mul_inverse_vector (g : NativeMetricData A) (i : A.Chart) (x : A.Model)
    (hx : x ∈ A.domain i) (R : Fin A.dimension → ℝ) (k : Fin A.dimension) :
    (∑ out : Fin A.dimension, gram A g i x k out *
      ∑ l : Fin A.dimension, (gram A g i x)⁻¹ out l * R l) = R k := by
  have hunit : IsUnit (gram A g i x).det :=
    isUnit_iff_ne_zero.mpr (ne_of_gt (metricGram_det_pos
      (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis (g.tensor i x)
      (g.symmetric i x hx) (g.positive i x hx)))
  have h := congrArg (fun B : Matrix (Fin A.dimension) (Fin A.dimension) ℝ => (B *ᵥ R) k)
    (Matrix.mul_nonsing_inv (gram A g i x) hunit)
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec] at h
  simpa only [Matrix.one_mulVec, Matrix.mulVec, dotProduct] using h

theorem koszul_basis (g : NativeMetricData A) (i : A.Chart) (x : A.Model)
    (hx : x ∈ A.domain i) (j k l : Fin A.dimension) :
    2 * g.tensor i x (christoffel A g i x (basisVector A j) (basisVector A k))
      (basisVector A l) =
      koszul A g i x (basisVector A j) (basisVector A k) (basisVector A l) := by
  rw [g.symmetric i x hx, christoffel_basis]
  simp only [map_sum, map_smul, smul_eq_mul]
  change 2 * (∑ out : Fin A.dimension,
    coefficient A g i x out j k * gram A g i x l out) = _
  simp_rw [coefficient_koszul A g i x hx]
  rw [Finset.mul_sum]
  calc
    (∑ out : Fin A.dimension,
      2 * ((1/2 : ℝ) * (∑ r : Fin A.dimension, (gram A g i x)⁻¹ out r *
        koszul A g i x (basisVector A j) (basisVector A k) (basisVector A r)) *
          gram A g i x l out)) =
        ∑ out : Fin A.dimension, gram A g i x l out *
          ∑ r : Fin A.dimension, (gram A g i x)⁻¹ out r *
            koszul A g i x (basisVector A j) (basisVector A k) (basisVector A r) := by
              apply Finset.sum_congr rfl
              intro out ho
              ring
    _ = _ := gram_mul_inverse_vector A g i x hx _ l

def leftTrilinear (g : NativeMetricData A) (i : A.Chart) (x : A.Model) :
    A.Model →ₗ[ℝ] A.Model →ₗ[ℝ] A.Model →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v w => (2 : ℝ) • (g.tensor i x (christoffel A g i x v w)).toLinearMap)
    (by intro v w z; ext u; simp [map_add])
    (by intro r v w; ext u; simp [map_smul, smul_eq_mul]; ring)
    (by intro v w z; ext u; simp [map_add])
    (by intro r v w; ext u; simp [map_smul, smul_eq_mul]; ring)

def rightTrilinear (g : NativeMetricData A) (i : A.Chart) (x : A.Model) :
    A.Model →ₗ[ℝ] A.Model →ₗ[ℝ] A.Model →ₗ[ℝ] ℝ :=
  let D := fderiv ℝ (g.tensor i) x
  LinearMap.mk₂ ℝ (fun v w => (D v w + D w v - (D.flip v).flip w).toLinearMap)
    (by intro v w z; ext u; simp [map_add]; ring)
    (by intro r v w; ext u; simp [map_smul, smul_eq_mul]; ring)
    (by intro v w z; ext u; simp [map_add]; ring)
    (by intro r v w; ext u; simp [map_smul, smul_eq_mul]; ring)

theorem christoffel_koszul (g : NativeMetricData A) (i : A.Chart) (x : A.Model)
    (hx : x ∈ A.domain i) (v w z : A.Model) :
    2 * g.tensor i x (christoffel A g i x v w) z =
      (fderiv ℝ (g.tensor i) x v) w z + (fderiv ℝ (g.tensor i) x w) v z -
        (fderiv ℝ (g.tensor i) x z) v w := by
  have h : leftTrilinear A g i x = rightTrilinear A g i x := by
    apply (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis.ext
    intro j
    apply (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis.ext
    intro k
    apply (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis.ext
    intro l
    simpa only [leftTrilinear, rightTrilinear, LinearMap.mk₂_apply,
      LinearMap.smul_apply, ContinuousLinearMap.coe_coe, smul_eq_mul,
      add_apply,
      sub_apply, ContinuousLinearMap.flip_apply, koszul, basisVector, OrthonormalBasis.coe_toBasis]
      using koszul_basis A g i x hx j k l
  simpa only [leftTrilinear, rightTrilinear, LinearMap.mk₂_apply,
    LinearMap.smul_apply, ContinuousLinearMap.coe_coe, smul_eq_mul,
    add_apply,
    sub_apply, ContinuousLinearMap.flip_apply]
    using congrArg (fun T => T v w z) h

#print axioms christoffel_koszul

end KnotHolonomy.ContractRevision20261125.P003.BoundaryChristoffelKoszul
