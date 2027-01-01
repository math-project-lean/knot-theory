import GeometryDensity

/-! Literal normalized chart density: the finite chart order occurs once,
inside the half-density used to identify the actual physical L2 pairing. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Set
open scoped ContDiff Topology
open KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace P053.NormalizedChartDensity
universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M} (g : NativeMetricData A)

def density (i : A.Chart) (z : A.Model) : ℝ :=
  (A.order i : ℝ)⁻¹ * NativeChartWeakJets.nativeMetricDensity g i z

theorem density_pos (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i) :
    0 < density g i z :=
  mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (A.order_pos i)))
    (I06956.metricDensity_positive g i z hz)

theorem density_smooth (i : A.Chart) : ContDiffOn ℝ ∞ (density g i) (A.domain i) :=
  contDiffOn_const.mul (I06956.metricDensity_smooth g i)

def half (i : A.Chart) (z : A.Model) : ℝ := Real.sqrt (density g i z)
def inverseHalf (i : A.Chart) (z : A.Model) : ℝ := (half g i z)⁻¹

theorem half_pos (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i) : 0 < half g i z :=
  Real.sqrt_pos.mpr (density_pos g i z hz)
theorem half_smooth (i : A.Chart) : ContDiffOn ℝ ∞ (half g i) (A.domain i) :=
  (density_smooth g i).sqrt (fun z hz => (density_pos g i z hz).ne')
theorem inverseHalf_smooth (i : A.Chart) : ContDiffOn ℝ ∞ (inverseHalf g i) (A.domain i) :=
  (half_smooth g i).inv (fun z hz => (half_pos g i z hz).ne')
theorem half_square (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i) :
    half g i z ^ 2 = density g i z := Real.sq_sqrt (density_pos g i z hz).le

theorem half_mul_inverse (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i) :
    half g i z * inverseHalf g i z = 1 := mul_inv_cancel₀ (half_pos g i z hz).ne'
theorem inverse_mul_half (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i) :
    inverseHalf g i z * half g i z = 1 := inv_mul_cancel₀ (half_pos g i z hz).ne'

#print axioms density_pos
#print axioms half_smooth
#print axioms inverseHalf_smooth
end P053.NormalizedChartDensity
