import Outgoing718RelativeOriginalOrdered
import Outgoing717OrderedIndexing
import Outgoing717LiteralNativeLift
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter Topology Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapBranchedCarrier SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel
open SourceCapFilledTubeDiffeomorph SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : CapSurface x) (n : ℕ)
theorem outgoing718_relative_arbitrary_joined_endpointApprox (hn : 0<n)
    (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (U : Set (CapFilledCarrier x d n)) (hU : IsOpen U)
    (a b : CapFilledCarrier x d n)
    (ha : a∉range (capBranchInclusion x d n)) (hb : b∉range (capBranchInclusion x d n)) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    Continuous (fun z : TangentBundle (𝓡∂ 4) (CapFilledCarrier x d n)=>g z.proj z.2 z.2) →
    ∀ l : ℝ,ambientPathLength (𝓡∂ 4) g (U∩range (capFullChartMap x d n p)) a b l →
      ∀ ε : ℝ,0<ε → ∃ j : ℝ,ambientPathLength (𝓡∂ 4) g (U∩outgoingLocalPuncturedDomain x d p n) a b j ∧ j<l+ε := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro cg l path ε he
  obtain ⟨L,chain,length,regular⟩ := trueCompetitor_normalizedFiniteLegs (𝓡∂ 4) g cg
    (U∩range (capFullChartMap x d n p)) path
  obtain ⟨N,c,mem,start,stop,adj,sum⟩ := orderedOriginalLegs_indexed (𝓡∂ 4)
    (U∩range (capFullChartMap x d n p)) chain (originalLegLen (𝓡∂ 4) g)
  have ic : ∀ i,∀ t,c i t∈range (capFullChartMap x d n p) := by
    intro i t
    obtain ⟨_,K,_,sub,ran⟩ := regular (c i) (mem i)
    exact (sub (ran ⟨t,rfl⟩)).2
  have iu : ∀ i,∀ t,c i t∈U := by
    intro i t
    obtain ⟨_,K,_,sub,ran⟩ := regular (c i) (mem i)
    exact (sub (ran ⟨t,rfl⟩)).1
  let q := fun i=>outgoing717NativeLift x d p n hn (c i) (ic i)
  have hq : ∀ i,ContMDiff 𝓘(ℝ,ℝ) NativeCapProductModel 1 (q i) :=
    fun i=>outgoing717NativeLift_C1 x d p n hn (c i) (ic i) (regular (c i) (mem i)).1
  have hstep : ∀ i : Fin N,q i.castSucc 1=q i.succ 0 :=
    fun i=>outgoing717NativeLift_endpoints x d p n hn (c i.castSucc) (c i.succ)
      (ic i.castSucc) (ic i.succ) 1 0 (adj i)
  have readback : ∀ i,capFullChartMap x d n p ∘ q i=c i := by
    intro i
    funext t
    exact outgoing717NativeLift_readback x d p n hn (c i) (ic i) t
  have qU : ∀ i,∀ t∈Icc (0:ℝ) 1,capFullChartMap x d n p (q i t)∈U := by
    intro i t _
    change (capFullChartMap x d n p ∘ q i) t∈U
    rw [readback i]
    exact iu i t
  have ea : capFullChartMap x d n p (q 0 0)=a :=
    (congrFun (readback 0) 0).trans start
  have eb : capFullChartMap x d n p (q (Fin.last N) 1)=b :=
    (congrFun (readback (Fin.last N)) 1).trans stop
  obtain ⟨j,leg,budget⟩ := outgoing718_relative_original_ordered_actual_endpoint_approximation x d p n hn N q
    (fun i t _=>hq i t) hstep (by rwa [ea]) (by rwa [eb]) U hU qU g ε he cg
  have costs : (∑ i,∫ t in (0:ℝ)..1,ambientSpeed (𝓡∂ 4) g (capFullChartMap x d n p ∘ q i) t)=l := by
    change (∑ i,originalLegLen (𝓡∂ 4) g (capFullChartMap x d n p ∘ q i))=l
    have eq : (∑ i,originalLegLen (𝓡∂ 4) g (capFullChartMap x d n p ∘ q i))=
        ∑ i,originalLegLen (𝓡∂ 4) g (c i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [readback i]
    exact eq.trans (sum.trans length)
  rw [ea,eb] at leg
  rw [costs] at budget
  exact ⟨j,leg,budget⟩
#print axioms outgoing718_relative_arbitrary_joined_endpointApprox
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
