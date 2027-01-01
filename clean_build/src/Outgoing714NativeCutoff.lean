import Outgoing714ActualNativeLeg
import Reparam710LengthEquality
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
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : CapSurface x)
def outgoingNativeCutoff (q : ℝ → CapSmoothFullDomain x d p) : ℝ → CapSmoothFullDomain x d p :=
  fun t=>q (Real.smoothTransition t)
theorem outgoingNativeCutoff_C1 (q : ℝ → CapSmoothFullDomain x d p)
    (reg : ∀ t∈Icc (0:ℝ) 1,ContMDiffAt 𝓘(ℝ,ℝ) NativeCapProductModel 1 q t) :
    ContMDiff 𝓘(ℝ,ℝ) NativeCapProductModel 1 (outgoingNativeCutoff x d p q) := by
  intro t
  exact (reg _ ⟨Real.smoothTransition.nonneg t,Real.smoothTransition.le_one t⟩).comp t
    (Real.smoothTransition.contDiff.contMDiff t)
@[simp] theorem outgoingNativeCutoff_start (q : ℝ → CapSmoothFullDomain x d p) :
    outgoingNativeCutoff x d p q 0=q 0 := by simp [outgoingNativeCutoff]
@[simp] theorem outgoingNativeCutoff_end (q : ℝ → CapSmoothFullDomain x d p) :
    outgoingNativeCutoff x d p q 1=q 1 := by simp [outgoingNativeCutoff]
theorem outgoingNativeCutoff_actualLength (n : ℕ) (hn : 0<n)
    (q : ℝ → CapSmoothFullDomain x d p)
    (reg : ∀ t∈Icc (0:ℝ) 1,ContMDiffAt 𝓘(ℝ,ℝ) NativeCapProductModel 1 q t)
    (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    Continuous (fun z : TangentBundle (𝓡∂ 4) (CapFilledCarrier x d n)=>g z.proj z.2 z.2) →
    (∫ t in (0:ℝ)..1,ambientSpeed (𝓡∂ 4) g (capFullChartMap x d n p ∘ outgoingNativeCutoff x d p q) t)=
      (∫ t in (0:ℝ)..1,ambientSpeed (𝓡∂ 4) g (capFullChartMap x d n p ∘ q) t) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro cg
  apply smoothReparam_physicalLength_eq (𝓡∂ 4) g cg (capFullChartMap x d n p ∘ q)
  intro t ht
  exact (((capFullChartMap_smooth x d n hn p).of_le (by simp)).contMDiffAt).comp t (reg t ht)
#print axioms outgoingNativeCutoff_C1
#print axioms outgoingNativeCutoff_actualLength
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
