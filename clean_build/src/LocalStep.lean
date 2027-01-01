import P053N12OriginalChannelDifferential
/-! Comparing two weighted core evaluations in common coordinates. -/
noncomputable section
namespace Knot036.LocalStep
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativePositiveWeights NativeInvariantSmoothing
open I13OriginalNormalizedConjugation KnotHolonomy.P007I13.GaugeTrace
open Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 12288
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {M F : Type*} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {A : NativeAtlasData M}
  (C : LocalConnectionCoefficients A (fun _ => F))
  (g : NativeMetricData A) (H : NativeHodgeTwoData A (fun _ => F))

theorem tensor_germ {q : ℕ} (i j : A.Chart) (z : A.Model)
    (f h : A.Model → NativeOrdered A.dimension q F)
    (hf : DifferentiableAt ℝ h z)
    (hcol : C.coefficient i z = C.coefficient j z)
    (hlc : C.christoffel i z = C.christoffel j z)
    (c : ℝ) (he : f =ᶠ[𝓝 z] fun y => c • h y) :
    orderedCovariantTensor C i f z = c • orderedCovariantTensor C j h z := by
  rw [← orderedCovariantTensor_smul C j h z hf c]
  unfold orderedCovariantTensor orderedDerivativeTensor colourConnectionTensor tangentConnectionTensor
  rw [he.fderiv_eq,he.eq_of_nhds,hcol,hlc]
  rfl

theorem metric_germ (i j : A.Chart) (z : A.Model) (hg : g.tensor i z = g.tensor j z)
    (T : NativeOrdered A.dimension 2 F) (c : ℝ) :
    metricTrace g i z (c • T) = c • metricTrace g j z T := by
  have h : Geometry.GG37.nativeMetricFrame A g i z = Geometry.GG37.nativeMetricFrame A g j z := by
    unfold Geometry.GG37.nativeMetricFrame
    rw [hg]
  unfold metricTrace frameTrace
  rw [h]
  simp only [ContinuousMultilinearMap.smul_apply,Finset.smul_sum]

theorem hodge_germ (i j : A.Chart) (z : A.Model)
    (h : ∀ t, H.star i z t = H.star j z t)
    (T : NativeOrdered A.dimension 2 F) (c : ℝ) :
    nativeSelfDualProjection A (fun _ => F) H i z
        (realAlternationLinear A.dimension 2 F (c • T)) =
      c • nativeSelfDualProjection A (fun _ => F) H j z
        (realAlternationLinear A.dimension 2 F T) := by
  simp only [nativeSelfDualProjection, map_smul, h, smul_add]
  rw [smul_comm (1/2 : ℝ) c,smul_comm (1/2 : ℝ) c]

theorem cancel_weight {V : Type*} [AddCommGroup V] [Module ℝ V] (p q a b : ℝ)
    (hp : 0 < p) (hq : 0 < q) (he : p*a=b*q) (z : V) :
    p⁻¹ • b • z = a • q⁻¹ • z := by
  rw [smul_smul,smul_smul]
  congr 1
  field_simp
  nlinarith only [he]

#print axioms tensor_germ
#print axioms metric_germ
#print axioms hodge_germ
#print axioms cancel_weight
end Knot036.LocalStep
end
