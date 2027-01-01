import GG39bOriginalWholeProductCoordinates

/-! All fixed native product jets of actual ORIGINAL source scalar fields.
The representatives are equated as germs with the literal original native
postings, including branch axes. No ordinary coarse-map smoothness is assumed. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 800000
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bActualOriginalBounds
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open Geometry.GG41Original Geometry.GG41Product
open GG39bOriginalNative GG39bOriginalProducts GG39bOriginalWhole
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)

def incomingCoordinate (f : Completion.Ambient d.disk→ℝ) (i : IncomingChartIndex) (q : Model) : ℝ := by
  classical
  exact if ht : 0<q.2 then f (GG39bOriginalEnds.incomingPosting x d n ((incomingFixedBoundaryChart i).symm q.1,⟨q.2,ht⟩)) else 0

theorem incoming_eventuallyEq (g : Bool) (v : FamilyIndex x d n S hn anchor B) (i : IncomingChartIndex)
    (q : Model) (ht : (sameBandLevels x d n S hn anchor B).low<q.2) :
    incomingCoordinate x d n (field x d n S hn anchor B g v) i=ᶠ[𝓝 q]
      (fun z=>incomingProduct x d n S hn anchor B g v ((incomingFixedBoundaryChart i).symm z.1,z.2)) := by
  filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds ht] with z hz
  have hpos : 0<z.2 := (sameBandLevels x d n S hn anchor B).low_pos.trans hz
  simp only [incomingCoordinate,dif_pos hpos]
  exact (incoming_exact x d n S hn anchor B g v ((incomingFixedBoundaryChart i).symm z.1,⟨z.2,hpos⟩) hz.le).symm

theorem incoming_bound (g : Bool) (m k : ℕ) (hk : k≤m) (i : IncomingChartIndex)
    (v : FamilyIndex x d n S hn anchor B) (q : Model) (hq : q.1∈(incomingFixedBoundaryChart i).target)
    (ht : (sameBandLevels x d n S hn anchor B).low<q.2)
    (hy : (incomingFixedBoundaryChart i).symm q.1∈tsupport (GG39bActualBoundary.incomingCover.scalar i)) :
    ‖iteratedFDeriv ℝ k (incomingCoordinate x d n (field x d n S hn anchor B g v) i) q‖≤
      incomingBound x d n S hn anchor B g m := by
  rw [((incoming_eventuallyEq x d n S hn anchor B g v i q ht).iteratedFDeriv ℝ k).eq_of_nhds]
  exact GG39bOriginalProducts.incoming_finite_bound x d n S hn anchor B g m k hk v i q hq hy

variable [NeZero n]
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) := outgoingBoundaryChartedSpace x d n (NeZero.pos n)

def outgoingCoordinate (f : Completion.Ambient d.disk→ℝ) (i : OutgoingChartIndex x d n hn) (q : Model) : ℝ := by
  classical
  exact if ht : 0<q.2 then f (GG39bOriginalEnds.outgoingPosting x d n ((outgoingFixedBoundaryChart x d n hn i).symm q.1,⟨q.2,ht⟩)) else 0

theorem outgoing_eventuallyEq (g : Bool) (v : FamilyIndex x d n S hn anchor B) (i : OutgoingChartIndex x d n hn)
    (q : Model) (ht : (sameBandLevels x d n S hn anchor B).low<q.2) :
    outgoingCoordinate x d n hn (field x d n S hn anchor B g v) i=ᶠ[𝓝 q]
      (fun z=>outgoingProduct x d n S hn anchor B g v ((outgoingFixedBoundaryChart x d n hn i).symm z.1,z.2)) := by
  filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds ht] with z hz
  have hpos : 0<z.2 := (sameBandLevels x d n S hn anchor B).low_pos.trans hz
  simp only [outgoingCoordinate,dif_pos hpos]
  exact (outgoing_exact x d n S hn anchor B g v ((outgoingFixedBoundaryChart x d n hn i).symm z.1,⟨z.2,hpos⟩) hz.le).symm

theorem outgoing_bound (hS : S.GeometryConditions) (g : Bool) (m k : ℕ) (hk : k≤m) (i : OutgoingChartIndex x d n hn)
    (v : FamilyIndex x d n S hn anchor B) (q : Model) (hq : q.1∈(outgoingFixedBoundaryChart x d n hn i).target)
    (ht : (sameBandLevels x d n S hn anchor B).low<q.2)
    (hy : (outgoingFixedBoundaryChart x d n hn i).symm q.1∈tsupport ((GG39bActualBoundary.outgoingCover x d n hn).scalar i)) :
    ‖iteratedFDeriv ℝ k (outgoingCoordinate x d n hn (field x d n S hn anchor B g v) i) q‖≤
      outgoingBound x d n S hn anchor B g m := by
  rw [((outgoing_eventuallyEq x d n S hn anchor B g v i q ht).iteratedFDeriv ℝ k).eq_of_nhds]
  exact GG39bOriginalProducts.outgoing_finite_bound x d n S hn anchor B hS g m k hk v i q hq hy

#print axioms incoming_bound
#print axioms outgoing_bound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bActualOriginalBounds
