import KnotHolonomy.ContractRevision20261109.SourceSmoothTensorPullback
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] (I : ModelWithCorners ℝ E H)
  [ChartedSpace H M] [IsManifold I 1 M]

/-- A continuous symmetric intrinsic tensor is determined by its values on a
proved dense subset of the SAME original manifold, including every axis point. -/
theorem continuous_symmetricTensor_eq_of_dense
    (g h : (a : M) → TangentSpace I a →L[ℝ] TangentSpace I a →L[ℝ] ℝ)
    (hg : ∀ a u v, g a u v = g a v u) (hh : ∀ a u v, h a u v = h a v u)
    (hgq : Continuous (fun z : TangentBundle I M => g z.proj z.snd z.snd))
    (hhq : Continuous (fun z : TangentBundle I M => h z.proj z.snd z.snd))
    (R : Set M) (hR : Dense R)
    (heq : ∀ a∈R, ∀ u v, g a u v = h a u v) : g = h := by
  have hd : Dense {z : TangentBundle I M | z.proj∈R} :=
    hR.preimage (FiberBundle.isOpenMap_proj E (TangentSpace I))
  have hdiag := Continuous.ext_on hd hgq hhq (fun z hz => heq z.proj hz z.snd z.snd)
  funext a
  ext u v
  have hu := congrFun hdiag (TotalSpace.mk' E a u)
  have hv := congrFun hdiag (TotalSpace.mk' E a v)
  have huv := congrFun hdiag (TotalSpace.mk' E a (u+v))
  change g a u u = h a u u at hu
  change g a v v = h a v v at hv
  change g a (u+v) (u+v) = h a (u+v) (u+v) at huv
  simp only [map_add,ContinuousLinearMap.add_apply] at huv
  rw [hg a v u,hh a v u,hu,hv] at huv
  linarith

#print axioms continuous_symmetricTensor_eq_of_dense
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
