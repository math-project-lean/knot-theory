import KnotHolonomy.P002I02.MetricChristoffelKoszul
import KnotHolonomy.P002I02.NativeFirstArrowFromCoefficients

/-! Intrinsic coordinate Koszul identity of the constructed metric coefficients. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff BigOperators
namespace KnotHolonomy.P002I02
open ContractRevision20261117.SourceForward0306
universe u
variable {M : Type u} [TopologicalSpace M] {A : NativeAtlasData M}

private theorem trilinear_ext_basis
    (f h : A.Model →ₗ[ℝ] A.Model →ₗ[ℝ] A.Model →ₗ[ℝ] ℝ)
    (he : ∀ j k l, f (nativeCoordinateBasis j) (nativeCoordinateBasis k)
      (nativeCoordinateBasis l) = h (nativeCoordinateBasis j)
        (nativeCoordinateBasis k) (nativeCoordinateBasis l)) : f = h := by
  apply (nativeCoordinateBasis (A := A)).toBasis.ext
  intro j
  apply (nativeCoordinateBasis (A := A)).toBasis.ext
  intro k
  apply (nativeCoordinateBasis (A := A)).toBasis.ext
  intro l
  exact he j k l

variable (g : NativeMetricData A)

def metricKoszulLinear (i : A.Chart) (x : A.Model) :
    A.Model →ₗ[ℝ] A.Model →ₗ[ℝ] A.Model →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v =>
    { toFun := fun w => (1 / 2 : ℝ) *
        ((fderiv ℝ (g.tensor i) x u) v w +
          (fderiv ℝ (g.tensor i) x v) u w -
          (fderiv ℝ (g.tensor i) x w) u v)
      map_add' := by intro w z; simp only [map_add, add_apply]; ring
      map_smul' := by intro r w; simp only [map_smul, smul_apply, smul_eq_mul, RingHom.id_apply]; ring })
    (by intro u v w; ext z; dsimp; simp only [map_add, add_apply]; ring)
    (by intro r u v; ext z; dsimp; simp only [map_smul, smul_apply,
      smul_eq_mul]; ring)
    (by intro u v w; ext z; dsimp; simp only [map_add, add_apply]; ring)
    (by intro r u v; ext z; dsimp; simp only [map_smul, smul_apply,
      smul_eq_mul]; ring)

def metricChristoffelLoweredLinear (i : A.Chart) (x : A.Model) :
    A.Model →ₗ[ℝ] A.Model →ₗ[ℝ] A.Model →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => (g.tensor i x (metricChristoffel g i x u v)).toLinearMap)
    (by intro u v w; ext z; dsimp; simp only [map_add, add_apply])
    (by intro r u v; ext z; dsimp; simp only [map_smul, smul_apply]; rfl)
    (by intro u v w; ext z; dsimp; simp only [map_add, add_apply])
    (by intro r u v; ext z; dsimp; simp only [map_smul, smul_apply]; rfl)

theorem nativeMetricDerivative_evaluate (i : A.Chart) (x : A.Model)
    (hx : x ∈ A.domain i) (u v w : A.Model) :
    fderiv ℝ (fun y => g.tensor i y v w) x u =
      (fderiv ℝ (g.tensor i) x u) v w := by
  have hg : DifferentiableAt ℝ (g.tensor i) x :=
    ((g.smooth i x hx).contDiffAt ((A.domain_open i).mem_nhds hx)).differentiableAt
      (by simp)
  rw [fderiv_fixed_clm_apply (fun y => g.tensor i y v) x u w
      (hg.clm_apply (differentiableAt_const v)),
    fderiv_fixed_clm_apply (g.tensor i) x u v hg]

theorem metricChristoffel_Koszul (i : A.Chart) (x : A.Model)
    (hx : x ∈ A.domain i) (u v w : A.Model) :
    g.tensor i x (metricChristoffel g i x u v) w = (1 / 2 : ℝ) *
      ((fderiv ℝ (g.tensor i) x u) v w +
        (fderiv ℝ (g.tensor i) x v) u w -
        (fderiv ℝ (g.tensor i) x w) u v) := by
  have h : metricChristoffelLoweredLinear g i x = metricKoszulLinear g i x := by
    apply trilinear_ext_basis
    intro j k l
    change g.tensor i x (metricChristoffel g i x (nativeCoordinateBasis j)
        (nativeCoordinateBasis k)) (nativeCoordinateBasis l) = _
    rw [metricChristoffel_Koszul_basis g i x hx]
    change (1 / 2 : ℝ) *
      (fderiv ℝ (fun y => g.tensor i y (nativeCoordinateBasis l) (nativeCoordinateBasis k)) x
        (nativeCoordinateBasis j) +
       fderiv ℝ (fun y => g.tensor i y (nativeCoordinateBasis j) (nativeCoordinateBasis l)) x
        (nativeCoordinateBasis k) -
       fderiv ℝ (fun y => g.tensor i y (nativeCoordinateBasis j) (nativeCoordinateBasis k)) x
        (nativeCoordinateBasis l)) = _
    simp_rw [nativeMetricDerivative_evaluate g i x hx]
    have hsym := nativeCoordinateGramDerivative_symmetric g i x hx l k
    have hs := congrArg (fun L : A.Model →L[ℝ] ℝ => L (nativeCoordinateBasis j)) hsym
    change fderiv ℝ (fun y => g.tensor i y (nativeCoordinateBasis l)
        (nativeCoordinateBasis k)) x (nativeCoordinateBasis j) =
      fderiv ℝ (fun y => g.tensor i y (nativeCoordinateBasis k)
        (nativeCoordinateBasis l)) x (nativeCoordinateBasis j) at hs
    simp_rw [nativeMetricDerivative_evaluate g i x hx] at hs
    rw [hs]
    rfl
  exact congrArg (fun L => L u v w) h

theorem nativeMetricDerivative_symmetric (i : A.Chart) (x : A.Model)
    (hx : x ∈ A.domain i) (u v w : A.Model) :
    (fderiv ℝ (g.tensor i) x u) v w = (fderiv ℝ (g.tensor i) x u) w v := by
  rw [← nativeMetricDerivative_evaluate g i x hx,
    ← nativeMetricDerivative_evaluate g i x hx]
  apply congrArg (fun L : A.Model →L[ℝ] ℝ => L u)
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [(A.domain_open i).mem_nhds hx] with y hy
  exact g.symmetric i y hy v w

theorem nativeMetric_eq_of_pairing (i : A.Chart) (x : A.Model)
    (hx : x ∈ A.domain i) (u v : A.Model)
    (h : ∀ w, g.tensor i x u w = g.tensor i x v w) : u = v := by
  apply sub_eq_zero.mp
  by_contra hne
  have hp := g.positive i x hx (u - v) hne
  have hz : g.tensor i x (u - v) (u - v) = 0 := by
    simp only [map_sub, sub_apply, h u, h v, sub_self]
  linarith

#print axioms metricChristoffel_Koszul
#print axioms nativeMetricDerivative_symmetric
#print axioms nativeMetric_eq_of_pairing
end KnotHolonomy.P002I02
