import Incoming882InfiniteChartV2
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open GC03 GC06
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001

open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingGlobalMetric001
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
theorem incoming882_actual_coefficients (hS:S.GeometryConditions) (hn:0<n)
    (center:incomingCapBall) (e:Coord 4 ≃L[ℝ] E4) :
    let j:=incoming872CoordinateChart center e
    let T:=fun y=>tensorMatrix (chart872Tensor 𝓘(ℝ,E4) (incomingGlobalTensor x d S hn) j y)
    (∀ i k,ContDiffOn ℝ ∞ (fun y=>T y i k) j.source) ∧ ∀ y∈j.source,(T y).PosDef := by
  intro j T
  obtain ⟨f,b⟩:=incoming882_chart_infinite center e
  have md:OpenPartialHomeomorph.MDifferentiable 𝓘(ℝ,Coord 4) 𝓘(ℝ,E4) j :=
    ⟨f.mdifferentiableOn (by simp),b.mdifferentiableOn (by simp)⟩
  exact chart882_original_coefficients 𝓘(ℝ,E4) (incomingGlobalTensor x d S hn) j f
    (incomingGlobalTensor_quadratic_smooth x d S hS hn) (incomingGlobalTensor_symmetric x d S hn)
    (incomingGlobalTensor_positive x d S hn) (fun _ hy=>(md.mfderiv_bijective hy).1)
#print axioms incoming882_actual_coefficients
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
