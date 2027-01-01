import Lean.Elab.Command
import P053FourDimensionalNormalSplit
import P053ParallelMetricExtension4D
import KnotHolonomy.FullContracts20261013.ASDGeometry


/-! Exact binding of the codimension-two extension calculus to the
original ASDGeometry normal projection on the ordered four-dimensional
native chart. No geometric field or connection is replaced. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 200000
open Set
open scoped Topology ContDiff InnerProductSpace
namespace P053.ParallelMetricExtension4D
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

theorem original_normalProjection_eq (z : Model 4) :
    ASDGeometry.normalProjection z = canonicalNormalProjection z := by
  ext i
  fin_cases i <;>
    simp [ASDGeometry.normalProjection, canonicalNormalProjection,
      EuclideanSpace.inner_single_left]

theorem original_split_normal (z : Model 4) :
    (canonicalSplit z).2 =
      Complex.orthonormalBasisOneI.repr.symm (ASDGeometry.normalProjection z) :=
  (canonicalSplit_normal z).trans
    (congrArg Complex.orthonormalBasisOneI.repr.symm (original_normalProjection_eq z).symm)

theorem original_normalProjection_eq_zero_iff (z : Model 4) :
    ASDGeometry.normalProjection z = 0 ↔ (canonicalSplit z).2 = 0 := by
  rw [original_normalProjection_eq]
  exact canonicalNormalProjection_eq_zero_iff z

theorem original_punctured_eq (U : Set (Model 4)) :
    U ∩ {z | ASDGeometry.normalProjection z ≠ 0} = punctured canonicalSplit U := by
  ext z
  change (z ∈ U ∧ ASDGeometry.normalProjection z ≠ 0) ↔
    (z ∈ U ∧ (canonicalSplit z).2 ≠ 0)
  constructor
  · rintro ⟨hz,hn⟩
    exact ⟨hz,fun h => hn ((original_normalProjection_eq_zero_iff z).mpr h)⟩
  · rintro ⟨hz,hn⟩
    exact ⟨hz,fun h => hn ((original_normalProjection_eq_zero_iff z).mp h)⟩

theorem continuous_eq_of_original_offAxis {U : Set (Model 4)} (hU : IsOpen U)
    {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {f g : Model 4 → Z} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (he : ∀ z ∈ U, ASDGeometry.normalProjection z ≠ 0 → f z = g z)
    {z : Model 4} (hz : z ∈ U) : f z = g z :=
  continuous_eq_of_offAxis canonicalSplit hU hf hg
    (fun x hx hne => he x hx (fun h => hne ((original_normalProjection_eq_zero_iff x).mp h))) hz

#print axioms original_normalProjection_eq
#print axioms original_split_normal
#print axioms original_normalProjection_eq_zero_iff
#print axioms original_punctured_eq
#print axioms continuous_eq_of_original_offAxis
end P053.ParallelMetricExtension4D
