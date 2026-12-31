import KnotHolonomy.Dots.Development.FlatCorrespondence.OpenIntervalCoordinates
import KnotHolonomy.Dots.Development.ManifoldConnections.TangentForms

/-! A native parameter one-form is realized as a genuine real-time matrix
coefficient through the proved actual unit tangent of its open domain. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Manifold Bundle NormedSpace
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.ManifoldConnections
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable (S : TopologicalSpace.Opens ℝ) (a : S)
  (A : TangentMatrixForm 𝓘(ℝ, ℝ) (M := S))

/-- Literal coefficient along the actual inverse inclusion, including its
native tangent derivative rather than a definitional tangent identification. -/
def openIntervalCoefficient (t : ℝ) : Matrix2 :=
  A (openIntervalLift S a t) (openIntervalUnitTangent S a t)

theorem openIntervalCoefficient_mem_su2 (hA : ∀ t u, A t u ∈ su2) (t : ℝ) :
    openIntervalCoefficient S a A t ∈ su2 := hA _ _

/-- Native tangent-evaluation smoothness gives actual real coordinate C∞
on the true interval by the constructed smooth bundled time tangent. -/
theorem openIntervalCoefficient_contDiffOn
    (hA : ContMDiff 𝓘(ℝ, ℝ).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle 𝓘(ℝ, ℝ) S => A z.proj z.2)) :
    ContDiffOn ℝ ∞ (openIntervalCoefficient S a A) S := by
  have hc := hA.comp_contMDiffOn (openIntervalUnitTangent_contMDiffOn S a)
  exact contMDiffOn_iff_contDiffOn.mp hc

/-- The actual coordinate realization is linear in the given native form. -/
theorem openIntervalCoefficient_sum {ι : Type*} (L : Finset ι)
    (w : ι → ℝ) (B : ι → TangentMatrixForm 𝓘(ℝ, ℝ) (M := S)) (t : ℝ) :
    openIntervalCoefficient S a (∑ k ∈ L, w k • B k) t =
      ∑ k ∈ L, w k • openIntervalCoefficient S a (B k) t := by
  simp only [openIntervalCoefficient, Finset.sum_apply, Pi.smul_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]

end KnotHolonomy.Dots.Development.FlatCorrespondence
