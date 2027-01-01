import P037OrientedMetricRefinement
import P037CalibratedHodge

/-! Exact full two-form readback between the actual raw calibrated chart
and its positive reflected refinement. Both base tangent slots use the
proved fixed coordinate equivalence, and the metric is literally the
same raw metric pulled through that equivalence. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
open Set Function Topology Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037RefinedHodge
open P037NativeAtlas P037OrientedCharts P037OrientedMetric
universe u v
variable {M ι : Type u} {EM HM : Type*} [TopologicalSpace M]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  [ChartedSpace HM M] (I : ModelWithCorners ℝ EM HM)
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE 4) M (NativeE 4) ∞)
  (σ : ∀ i, (C i).source → ℝ) (hσ : ∀ i, IsLocallyConstant (σ i))
  (ε : ι → NativeE 4 → ℝ)
  (hread : ∀ i (p : (C i).source), σ i p = ε i (C i p.val))

include hread in
theorem refined_target_sign (a : ι × Bool) (z : NativeE 4)
    (hz : z ∈ (refinedChart I C σ hσ a).target) :
    ε a.1 ((signEquiv (m := 4) a.2).symm z)=signValue a.2 := by
  let D := refinedChart I C σ hσ
  let p := (D a).symm z
  have hp : p ∈ signSource I C σ a.1 a.2 := by
    have h := (D a).map_target hz
    rwa [refinedChart_source] at h
  have hv : C a.1 p = (signEquiv (m := 4) a.2).symm z := by
    apply (signEquiv (m := 4) a.2).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (D a).right_inv hz
  have hs := signSource_value I C σ a.1 a.2 p hp
  rw [hread,hv] at hs
  exact hs

variable (cover : ∀ p : M, ∃ i, p ∈ (C i).source)
  (g : NativeMetricData (ofDiffeomorphicCover I C cover))
  {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]

include hread in
theorem actual_hodge_readback (a : ι × Bool) (z : NativeE 4)
    (hz : z ∈ (refinedChart I C σ hσ a).target)
    (t : (NativeE 4) [⋀^Fin 2]→L[ℝ] V) :
    (P037Hodge.calibratedHodge (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (g.tensor a.1 ((signEquiv (m := 4) a.2).symm z))
      (ε a.1 ((signEquiv (m := 4) a.2).symm z)) t).compContinuousLinearMap
        (signEquiv (m := 4) a.2).symm.toContinuousLinearMap =
    P037Hodge.calibratedHodge (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (refinedTensor I C cover g a z) 1
      (t.compContinuousLinearMap (signEquiv (m := 4) a.2).symm.toContinuousLinearMap) := by
  have hs := refined_target_sign I C σ hσ ε hread a z hz
  have hsq : (ε a.1 ((signEquiv (m := 4) a.2).symm z))^2=1 := by
    rw [hs]
    cases a.2 <;> norm_num [signValue]
  have hp : 0 < ε a.1 ((signEquiv (m := 4) a.2).symm z) *
      (signEquiv (m := 4) a.2).symm.toLinearMap.det * (1:ℝ) := by
    rw [hs,show (signEquiv (m := 4) a.2).symm.toLinearMap.det=signValue a.2 from
      signEquiv_symm_det a.2]
    cases a.2 <;> norm_num [signValue]
  have h := P037Hodge.calibratedHodge_covariant (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (refinedTensor I C cover g a z) (g.tensor a.1 ((signEquiv (m := 4) a.2).symm z))
    (signEquiv (m := 4) a.2).symm (ContinuousLinearMap.id ℝ V)
    1 (ε a.1 ((signEquiv (m := 4) a.2).symm z)) (by norm_num) hsq hp
    (fun _ _ => rfl)
    (t.compContinuousLinearMap (signEquiv (m := 4) a.2).symm.toContinuousLinearMap) t
    (by
      intro v w
      change t ![(signEquiv (m := 4) a.2).symm v,(signEquiv (m := 4) a.2).symm w] =
        t (fun j => (signEquiv (m := 4) a.2).symm (![v,w] j))
      apply congrArg t
      funext j
      fin_cases j <;> rfl)
  exact h

#print axioms refined_target_sign
#print axioms actual_hodge_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037RefinedHodge
