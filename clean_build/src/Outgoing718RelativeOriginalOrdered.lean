import Outgoing718RelativeNativeApproximation
import Outgoing714NativeCutoff
import OriginalOutgoingRelativeCutoffEnvelope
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
theorem outgoing718_relative_original_ordered_endpoint_approximation (hn : 0<n) (N : ℕ)
    (q : Fin (N+1) → ℝ → CapSmoothFullDomain x d p)
    (reg : ∀ i,∀ t∈Icc (0:ℝ) 1,ContMDiffAt 𝓘(ℝ,ℝ) NativeCapProductModel 1 (q i) t)
    (adj : ∀ i : Fin N,q i.castSucc 1=q i.succ 0)
    (ha : (q 0 0).2.val≠0) (hb : (q (Fin.last N) 1).2.val≠0)
    (U : Set (CapFilledCarrier x d n)) (hU : IsOpen U)
    (qU : ∀ i,∀ t∈Icc (0:ℝ) 1,capFullChartMap x d n p (q i t)∈U)
    (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) (ε : ℝ) (he : 0<ε) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    Continuous (fun z : TangentBundle (𝓡∂ 4) (CapFilledCarrier x d n)=>g z.proj z.2 z.2) →
    ∃ L : ℝ,ambientPathLength (𝓡∂ 4) g (U∩outgoingLocalPuncturedDomain x d p n)
      (capFullChartMap x d n p (q 0 0)) (capFullChartMap x d n p (q (Fin.last N) 1)) L ∧
      L<(∑ i,∫ t in (0:ℝ)..1,ambientSpeed (𝓡∂ 4) g (capFullChartMap x d n p ∘ q i) t)+ε := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro cg
  let r := fun i=>outgoingNativeCutoff x d p (q i)
  have hr := fun i=>outgoingNativeCutoff_C1 x d p (q i) (reg i)
  have hstep : ∀ i : Fin N,r i.castSucc 1=r i.succ 0 := by
    intro i;simpa [r] using adj i
  have cont : ∀ i,ContinuousOn (q i) (Icc (0:ℝ) 1) :=
    fun i t ht=>(reg i t ht).continuousAt.continuousWithinAt
  obtain ⟨K,hK,aK,bK,bounded,inside⟩ := originalOutgoingRelativeCutoff_compactEnvelope x d p n q 0 1 cont
    Real.smoothTransition (fun t=>⟨Real.smoothTransition.nonneg t,Real.smoothTransition.le_one t⟩)
    (q 0 0) (q (Fin.last N) 1) U (qU 0 0 ⟨le_rfl,zero_le_one⟩)
    (qU (Fin.last N) 1 ⟨zero_le_one,le_rfl⟩) qU
  obtain ⟨L,leg,budget⟩ := outgoing718_relative_native_endpoint_approximation x d p n hn N r hr hstep
    (q 0 0) (q (Fin.last N) 1) (by simp [r]) (by simp [r]) ha hb K hK aK bK bounded U hU inside g ε he cg
  have costs : (∑ i,∫ t in (0:ℝ)..1,ambientSpeed (𝓡∂ 4) g (capFullChartMap x d n p ∘ r i) t)=
      ∑ i,∫ t in (0:ℝ)..1,ambientSpeed (𝓡∂ 4) g (capFullChartMap x d n p ∘ q i) t := by
    apply Finset.sum_congr rfl
    intro i _
    exact outgoingNativeCutoff_actualLength x d p n hn (q i) (reg i) g cg
  rw [costs] at budget
  exact ⟨L,leg,budget⟩
theorem outgoing718_relative_original_ordered_actual_endpoint_approximation (hn : 0<n) (N : ℕ)
    (q : Fin (N+1) → ℝ → CapSmoothFullDomain x d p)
    (reg : ∀ i,∀ t∈Icc (0:ℝ) 1,ContMDiffAt 𝓘(ℝ,ℝ) NativeCapProductModel 1 (q i) t)
    (adj : ∀ i : Fin N,q i.castSucc 1=q i.succ 0)
    (ha : capFullChartMap x d n p (q 0 0)∉range (capBranchInclusion x d n))
    (hb : capFullChartMap x d n p (q (Fin.last N) 1)∉range (capBranchInclusion x d n))
    (U : Set (CapFilledCarrier x d n)) (hU : IsOpen U)
    (qU : ∀ i,∀ t∈Icc (0:ℝ) 1,capFullChartMap x d n p (q i t)∈U)
    (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) (ε : ℝ) (he : 0<ε) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    Continuous (fun z : TangentBundle (𝓡∂ 4) (CapFilledCarrier x d n)=>g z.proj z.2 z.2) →
    ∃ L : ℝ,ambientPathLength (𝓡∂ 4) g (U∩outgoingLocalPuncturedDomain x d p n)
      (capFullChartMap x d n p (q 0 0)) (capFullChartMap x d n p (q (Fin.last N) 1)) L ∧
      L<(∑ i,∫ t in (0:ℝ)..1,ambientSpeed (𝓡∂ 4) g (capFullChartMap x d n p ∘ q i) t)+ε := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro cg
  exact outgoing718_relative_original_ordered_endpoint_approximation x d p n hn N q reg adj
    ((originalOutgoingFullChart_puncture_iff x d n p (q 0 0)).mp ha)
    ((originalOutgoingFullChart_puncture_iff x d n p (q (Fin.last N) 1)).mp hb) U hU qU g ε he cg
#print axioms outgoing718_relative_original_ordered_actual_endpoint_approximation
#print axioms outgoing718_relative_original_ordered_endpoint_approximation
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
