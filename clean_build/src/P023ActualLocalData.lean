import P023InteriorData
import P023SelectedChains
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DR01ActualConsumer

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
open Set CategoryTheory Manifold
open scoped ContDiff Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P023Actual
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open GC01 SC01 DR01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "F" => SC01.Filled x d n
local notation "DF" => range (inclusion (actualBoundary x d n hn) true)
local notation "DI" => range (actualInteriorInclusion x d n hn)

local instance (V : TopologicalSpace.Opens F) :
    ∀ k, AddCommGroup (localForms x d n hn V k) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens F) :
    ∀ k, Module ℂ (localForms x d n hn V k) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens F) :
    ∀ k, AddCommGroup (localRelative x d n hn V k) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens F) :
    ∀ k, Module ℂ (localRelative x d n hn V k) := fun _ => inferInstance

/-- The adopted DR01 parent is fixed internally, with its actual parents. -/
def parent : DR01Data x d n hn raw :=
  actualDR01Data x d n hn raw (actualSC01Data x d n hn) (GC12Data.actual x d n hn raw)

/-- Retain the complete original selector once, including its interior
readbacks and the chart extension of the exact boundary homotopy. -/
def selection : P023Selected.SelectedGeometry x d n hn :=
  P023Selected.expandGC12Selection x d n hn raw (GC12Data.actual x d n hn raw)

theorem selection_core :
    (selection x d n hn raw).core =
      actualGC12Selection x d n hn raw (GC12Data.actual x d n hn raw) :=
  P023Selected.expandGC12Selection_core x d n hn raw (GC12Data.actual x d n hn raw)

theorem parent_cover :
    (parent x d n hn raw).S = (selection x d n hn raw).core.S ∧
    (parent x d n hn raw).labels = (selection x d n hn raw).core.labels := by
  constructor
  · exact congrArg (fun G : ActualGC12Selection x d n hn => G.S) (selection_core x d n hn raw).symm
  · exact congrArg (fun G : ActualGC12Selection x d n hn => G.labels) (selection_core x d n hn raw).symm

/-- Transfer only along the proved identity of the full original core;
the retained data are returned directly, with no additional geometry choice. -/
def interiorFromCore : P023Selected.SelectedInteriorProperty x d n hn
    (actualGC12Selection x d n hn raw (GC12Data.actual x d n hn raw)) :=
  Eq.mp (congrArg (P023Selected.SelectedInteriorProperty x d n hn)
    (selection_core x d n hn raw)) (selection x d n hn raw).interior

theorem boundaryChartsFromCore : P023Selected.SelectedBoundaryProperty x d n hn
    (actualGC12Selection x d n hn raw (GC12Data.actual x d n hn raw)) :=
  Eq.mp (congrArg (P023Selected.SelectedBoundaryProperty x d n hn)
    (selection_core x d n hn raw)) (selection x d n hn raw).boundaryCharts

variable (J : Set (range (GC01.inclusion (actualBoundary x d n hn) true))) (hJ : J.Nonempty)
variable (hJa : J ⊆ (↑(parent x d n hn raw).labels :
  Set (range (GC01.inclusion (actualBoundary x d n hn) true))))
variable (hW : ((⋂ p ∈ J, (parent x d n hn raw).S p) ∩
  range (GC01.inclusion (actualBoundary x d n hn) true)).Nonempty)

include hJa in
def openAt : TopologicalSpace.Opens F :=
  actualIntersectionOpen x d n hn (parent x d n hn raw).S
    (parent x d n hn raw).labels (parent x d n hn raw).open_sets J hJa

include hJ hW in
def boundaryLocal (hboundary : ∀ p ∈ J, p.val ∉ DI) :
    ActualLocalDR01Data x d n hn (openAt x d n hn raw J hJa) :=
  (parent x d n hn raw).localData J hJ hJa hboundary hW

theorem boundary_geometry (hboundary : ∀ p ∈ J, p.val ∉ DI) :
    (boundaryLocal x d n hn raw J hJ hJa hW hboundary).geometry =
      (actualGC12Selection x d n hn raw (GC12Data.actual x d n hn raw)).localGeometry
        J hJ hJa hboundary hW := rfl

theorem boundaryCertificate (hboundary : ∀ p ∈ J, p.val ∉ DI) :
    P023Comparison.BoundaryCertificate x d n hn (openAt x d n hn raw J hJa)
      (boundaryLocal x d n hn raw J hJ hJa hW hboundary) := by
  exact P023Selected.boundaryCertificate x d n hn (openAt x d n hn raw J hJa)
    ((actualGC12Selection x d n hn raw (GC12Data.actual x d n hn raw)).localGeometry
      J hJ hJa hboundary hW)
    (boundaryChartsFromCore x d n hn raw J hJ hJa hboundary hW)

include hJ hW in
/-- The actual interior witness is extracted from the full retained GC12
selection. This branch has no boundary-point premise. -/
def interiorGeometry (hi : ∃ p ∈ J, p.val ∈ DI) :
    P023Selected.ActualLocalInteriorGeometry x d n hn (openAt x d n hn raw J hJa) :=
  interiorFromCore x d n hn raw J hJ hJa
    (Classical.choose hi) (Classical.choose_spec hi).1 (Classical.choose_spec hi).2 hW

include hJ hW in
/-- All actual nonempty selected intersections. Interior and boundary
branches retain their own original point/H; no points from different
intersections or different existential choices are equated. -/
def actualAbsolute : AbsoluteData x d n hn (openAt x d n hn raw J hJa) := by
  classical
  exact if hi : ∃ p ∈ J, p.val ∈ DI then
    ofInterior x d n hn (openAt x d n hn raw J hJa)
      (interiorGeometry x d n hn raw J hJ hJa hW hi)
  else
    ofBoundary x d n hn (openAt x d n hn raw J hJa)
      (boundaryLocal x d n hn raw J hJ hJa hW (fun p hp hpi => hi ⟨p,hp,hpi⟩))
      (boundaryCertificate x d n hn raw J hJ hJa hW (fun p hp hpi => hi ⟨p,hp,hpi⟩))

theorem actualAbsolute_interior (hi : ∃ p ∈ J, p.val ∈ DI) :
    actualAbsolute x d n hn raw J hJ hJa hW =
      ofInterior x d n hn (openAt x d n hn raw J hJa)
        (interiorGeometry x d n hn raw J hJ hJa hW hi) := by
  simp only [actualAbsolute, dif_pos hi]

theorem actualAbsolute_boundary (hboundary : ∀ p ∈ J, p.val ∉ DI) :
    actualAbsolute x d n hn raw J hJ hJa hW =
      ofBoundary x d n hn (openAt x d n hn raw J hJa)
        (boundaryLocal x d n hn raw J hJ hJa hW hboundary)
        (boundaryCertificate x d n hn raw J hJ hJa hW hboundary) := by
  have hi : ¬ ∃ p ∈ J, p.val ∈ DI := by
    rintro ⟨p,hp,hpi⟩
    exact hboundary p hp hpi
  simp only [actualAbsolute, dif_neg hi]

theorem actualAbsolute_boundary_integral (hboundary : ∀ p ∈ J, p.val ∉ DI) :
    (actualAbsolute x d n hn raw J hJ hJa hW).formData.K =
      (boundaryLocal x d n hn raw J hJ hJa hW hboundary).K := by
  rw [actualAbsolute_boundary x d n hn raw J hJ hJa hW hboundary]
  rfl

theorem actualAbsolute_boundary_point (hboundary : ∀ p ∈ J, p.val ∉ DI) :
    (actualAbsolute x d n hn raw J hJ hJa hW).point =
      (boundaryLocal x d n hn raw J hJ hJa hW hboundary).geometry.point := by
  rw [actualAbsolute_boundary x d n hn raw J hJ hJa hW hboundary]
  rfl

theorem actualAbsolute_boundary_map (hboundary : ∀ p ∈ J, p.val ∉ DI) :
    (actualAbsolute x d n hn raw J hJ hJa hW).map =
      (boundaryLocal x d n hn raw J hJ hJa hW hboundary).geometry.map := by
  rw [actualAbsolute_boundary x d n hn raw J hJ hJa hW hboundary]
  rfl

theorem actualAbsolute_boundary_homotopy (hboundary : ∀ p ∈ J, p.val ∉ DI) :
    HEq (actualAbsolute x d n hn raw J hJ hJa hW).homotopy
      (boundaryLocal x d n hn raw J hJ hJa hW hboundary).geometry.homotopy := by
  rw [actualAbsolute_boundary x d n hn raw J hJ hJa hW hboundary]
  exact HEq.rfl

#print axioms selection_core
#print axioms boundary_geometry
#print axioms boundaryCertificate
#print axioms actualAbsolute
#print axioms actualAbsolute_boundary_integral
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P023Actual
