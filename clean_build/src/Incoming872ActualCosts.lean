import Incoming872CoordinateChart
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open GC03 GC06
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingGlobalMetric001
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
theorem incoming872_actual_all_costs (hn : 0<n) (center : incomingCapBall)
    (e : Coord 4 ≃L[ℝ] E4) (O : Set (Coord 4))
    (sub : O ⊆ (incoming872CoordinateChart center e).source)
    (a b : Coord 4) (ha : a ∈ O) (hb : b ∈ O) (l : ℝ) :
    let j := incoming872CoordinateChart center e
    let G := incomingGlobalTensor x d S hn
    let T := fun y => tensorMatrix (chart872Tensor 𝓘(ℝ,E4) G j y)
    Unit866Length T O a b l ↔ ambientPathLength 𝓘(ℝ,E4) G (j '' O) (j a) (j b) l := by
  intro j G T
  obtain ⟨fw,bw⟩ := incoming872_coordinate_smooth center e
  exact chart872_all_unit_costs 𝓘(ℝ,E4) G j fw bw O sub a b ha hb l
#print axioms incoming872_actual_all_costs
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
