import P023AbsoluteDataStorage
import P023SelectedGeometry

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
open Set CategoryTheory Manifold
open scoped ContDiff Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P023Actual
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel
open GC01 SC01 DR01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (V : TopologicalSpace.Opens (SC01.Filled x d n))
local instance : ∀ k, AddCommGroup (localForms x d n hn V k) := fun _ => inferInstance
local instance : ∀ k, Module ℂ (localForms x d n hn V k) := fun _ => inferInstance

def interiorFaceLaw (A : P023Selected.ActualLocalInteriorGeometry x d n hn V) :
    ∀ (t : unitInterval) (y : V), y ∈ P023OriginalLocalIntegration.openFace x d n hn V →
      A.homotopy (t,y) ∈ P023OriginalLocalIntegration.openFace x d n hn V := by
  intro t y hy
  have he : y ∈ ({z : V | z.val ∈ actualBoundary x d n hn} : Set V) := hy
  rw [A.boundary_empty] at he
  exact he.elim

/-- Both original operators consume the directly retained interior H. -/
def ofInterior (A : P023Selected.ActualLocalInteriorGeometry x d n hn V) :
    AbsoluteData x d n hn V where
  point := A.point
  homotopy := A.homotopy
  fixes_point := A.fixes_point
  map := A.map
  map_agrees := A.map_agrees
  formData := P023Forms.absoluteData x d n hn V A.point A.map A.map_smooth
    (fun p => (A.map_agrees (0,p)).trans (A.homotopy.map_zero_left p))
    (fun p => (A.map_agrees (1,p)).trans (A.homotopy.map_one_left p))
  faceLaw := interiorFaceLaw x d n hn V A
  certificate := P013Local.certificate x d n hn
    (P023OriginalLocalIntegration.openFace x d n hn V)
    (P023OriginalLocalIntegration.inclusion x d n V) A.point A.homotopy
    (interiorFaceLaw x d n hn V A) A.chartExtension

#print axioms ofInterior
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P023Actual
