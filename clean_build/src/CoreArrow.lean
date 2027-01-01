import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I02JetArrowAndEnergy
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1510000
set_option maxRecDepth 9100
open Set Function Filter
open scoped ContDiff Topology
namespace Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets
variable {M : Type*} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {V : A.Chart → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  {B : NativeAdjointData A V} {r : ℕ} {R : NativeOrderedTensorData A V B r}
  (C : LocalConnectionCoefficients A V)
  (s : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension r (V i)) R.toNativeLinearTransport)

theorem core_arrow : ActualJetArrowLaw B (r:=r) s.val := by
  intro a z hz v
  rw [(NativeCompactCore.core_compatible s).2 a z hz, R.overlap_apply _ _ hz]
  simp only [ContinuousLinearEquiv.symm_apply_apply]

theorem core_first (hc : ActualFirstCovariantArrowLaw B C) :
    ActualJetArrowLaw B (r:=r+1) (fun i => orderedCovariantTensor C i (s.val i)) :=
  hc r s.val (NativeCompactCore.core_smooth s) (core_arrow s)

theorem core_jet_one (i : A.Chart) (z : A.Model) :
    orderedCovariantTensorJet C s 1 i z = orderedCovariantTensor C i (s.val i) z := by
  rw [orderedCovariantTensorJet_succ]
  have h : orderedCovariantTensorJet C s 0 i = s.val i :=
    funext (orderedCovariantTensorJet_zero C s i)
  rw [h]

theorem smooth_from_chart (i : A.Chart) (f : M → ℝ)
    (h : ContDiffOn ℝ ∞ (fun z => f (A.projection i z)) (A.domain i))
    (a : A.Arrow) (ht : A.targetChart a = i)
    (z : A.Model) (hz : z ∈ A.arrowDomain a) :
    ContDiffAt ℝ ∞ (fun y => f (A.projection (A.sourceChart a) y)) z := by
  subst i
  have hZ := (A.arrowDomain_open a).mem_nhds hz
  have hT := (A.domain_open _).mem_nhds (A.arrow_mem a z hz)
  exact ((h.contDiffAt hT).comp z ((A.arrow_smooth a).contDiffAt hZ)).congr_of_eventuallyEq
    (by filter_upwards [hZ] with y hy; exact congrArg f (A.arrow_projection a y hy).symm)

#print axioms core_arrow
#print axioms core_first
#print axioms core_jet_one
#print axioms smooth_from_chart
end Knot036.Cutoff
end
