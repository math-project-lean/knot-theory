import P037RefinedHodgeReadout
import P037CalibratedLowHodge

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

variable (cover : ∀ p : M, ∃ i, p ∈ (C i).source)
  (g : NativeMetricData (ofDiffeomorphicCover I C cover))
  {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]

include hread in
theorem actual_hodge0_readback (a : ι × Bool) (z : NativeE 4)
    (hz : z ∈ (refinedChart I C σ hσ a).target)
    (t : (NativeE 4) [⋀^Fin 0]→L[ℝ] V) (v : Fin 4 → NativeE 4) :
    P037Hodge.calibratedHodge0 (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (g.tensor a.1 ((signEquiv (m:=4) a.2).symm z))
      (ε a.1 ((signEquiv (m:=4) a.2).symm z)) t
      (fun i => (signEquiv (m:=4) a.2).symm (v i)) =
    P037Hodge.calibratedHodge0 (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (refinedTensor I C cover g a z) 1
      (t.compContinuousLinearMap (signEquiv (m:=4) a.2).symm.toContinuousLinearMap) v := by
  have hs := refined_target_sign I C σ hσ ε hread a z hz
  have hsq : (ε a.1 ((signEquiv (m:=4) a.2).symm z))^2=1 := by
    rw [hs];cases a.2 <;> norm_num [signValue]
  have hp : 0 < ε a.1 ((signEquiv (m:=4) a.2).symm z) *
      (signEquiv (m:=4) a.2).symm.toLinearMap.det * (1:ℝ) := by
    rw [hs,signEquiv_symm_det]
    cases a.2 <;> norm_num [signValue]
  exact P037Hodge.calibratedHodge0_all_slots (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (refinedTensor I C cover g a z) (g.tensor a.1 ((signEquiv (m:=4) a.2).symm z))
    (signEquiv (m:=4) a.2).symm (ContinuousLinearMap.id ℝ V)
    1 (ε a.1 ((signEquiv (m:=4) a.2).symm z)) (by norm_num) hsq hp
    (fun _ _ => rfl)
    (t.compContinuousLinearMap (signEquiv (m:=4) a.2).symm.toContinuousLinearMap) t
    (by
      change t 0 = t (fun i => (signEquiv (m:=4) a.2).symm (0 : NativeE 4))
      exact congrArg t (Subsingleton.elim _ _)) v

include hread in
theorem actual_hodge1_readback (a : ι × Bool) (z : NativeE 4)
    (hz : z ∈ (refinedChart I C σ hσ a).target)
    (t : (NativeE 4) [⋀^Fin 1]→L[ℝ] V) (v : Fin 3 → NativeE 4) :
    P037Hodge.calibratedHodge1 (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (g.tensor a.1 ((signEquiv (m:=4) a.2).symm z))
      (ε a.1 ((signEquiv (m:=4) a.2).symm z)) t
      (fun i => (signEquiv (m:=4) a.2).symm (v i)) =
    P037Hodge.calibratedHodge1 (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (refinedTensor I C cover g a z) 1
      (t.compContinuousLinearMap (signEquiv (m:=4) a.2).symm.toContinuousLinearMap) v := by
  have hs := refined_target_sign I C σ hσ ε hread a z hz
  have hsq : (ε a.1 ((signEquiv (m:=4) a.2).symm z))^2=1 := by
    rw [hs];cases a.2 <;> norm_num [signValue]
  have hp : 0 < ε a.1 ((signEquiv (m:=4) a.2).symm z) *
      (signEquiv (m:=4) a.2).symm.toLinearMap.det * (1:ℝ) := by
    rw [hs,signEquiv_symm_det]
    cases a.2 <;> norm_num [signValue]
  exact P037Hodge.calibratedHodge1_all_slots (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (refinedTensor I C cover g a z) (g.tensor a.1 ((signEquiv (m:=4) a.2).symm z))
    (signEquiv (m:=4) a.2).symm (ContinuousLinearMap.id ℝ V)
    1 (ε a.1 ((signEquiv (m:=4) a.2).symm z)) (by norm_num) hsq hp
    (fun _ _ => rfl)
    (t.compContinuousLinearMap (signEquiv (m:=4) a.2).symm.toContinuousLinearMap) t
    (by
      intro w
      change t ![(signEquiv (m:=4) a.2).symm w] =
        t (fun i => (signEquiv (m:=4) a.2).symm (![w] i))
      apply congrArg t
      funext i
      fin_cases i
      rfl) v

#print axioms actual_hodge0_readback
#print axioms actual_hodge1_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037RefinedHodge
