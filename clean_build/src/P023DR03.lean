import P023ActualLocalData
import P023LocalResults
import P023IntegrationResults
import P023SelectedResults
import P023SelectedCochains
import P023SelectedLocalResults
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.AD04

universe uRaw36

/-!
The complete C0306-267 local contract.  All geometric and analytic inputs
are the adopted original SC22, AD04 and DR01.  Every local field fixes the
actual GC12 labels and the retained actual point/homotopy internally.
The final canonical module gives this contract its original DR03Data name.
-/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
open Set CategoryTheory Manifold
open scoped Simplicial ContDiff Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open GC01 SC01 DR01 SC20Actual SC22
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "F" => SC01.Filled x d n
local notation "DF" => range (GC01.inclusion (actualBoundary x d n hn) true)
local notation "DI" => range (actualInteriorInclusion x d n hn)
local notation "D" => P023Actual.parent x d n hn raw

local instance (V : TopologicalSpace.Opens F) :
    ∀ k, AddCommGroup (localForms x d n hn V k) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens F) :
    ∀ k, Module ℂ (localForms x d n hn V k) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens F) :
    ∀ k, AddCommGroup (localRelative x d n hn V k) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens F) :
    ∀ k, Module ℂ (localRelative x d n hn V k) := fun _ => inferInstance

/-- Full original local de Rham comparison: exact degree-zero generators,
positive exactness, boundary-relative acyclicity, and the unchanged original
integration/restriction/quotient maps. No local result is an input premise. -/
structure P023DR03Contract : Prop where
  original_DR01 : D = actualDR01Data x d n hn raw
    (actualSC01Data x d n hn) (GC12Data.actual x d n hn raw)
  original_AD04 : AD04Data x d n hn raw
  original_selection : (P023Actual.selection x d n hn raw).core =
    actualGC12Selection x d n hn raw (GC12Data.actual x d n hn raw)
  original_cover : (D).S = (P023Actual.selection x d n hn raw).core.S ∧
    (D).labels = (P023Actual.selection x d n hn raw).core.labels
  integration : P023Results.IntegrationResults x d n hn
  absolute : ∀ (J : Set DF) (hJ : J.Nonempty)
    (hJa : J ⊆ (↑(D).labels : Set DF))
    (hW : ((⋂ p ∈ J, (D).S p) ∩ DF).Nonempty),
    let V := P023Actual.openAt x d n hn raw J hJa
    let L := P023Actual.actualAbsolute x d n hn raw J hJ hJa hW
    P023Results.AbsoluteResults x d n hn V L.point L.map L.formData
      (P023OriginalLocalIntegration.openFace x d n hn V) L.homotopy L.faceLaw
  same_homotopy : ∀ (J : Set DF) (hJ : J.Nonempty)
    (hJa : J ⊆ (↑(D).labels : Set DF))
    (hW : ((⋂ p ∈ J, (D).S p) ∩ DF).Nonempty),
    let V := P023Actual.openAt x d n hn raw J hJa
    let L := P023Actual.actualAbsolute x d n hn raw J hJ hJa hW
    ∀ q : unitInterval × V, L.map (q.1.val,q.2) = L.homotopy q
  native_integral : ∀ (J : Set DF) (hJ : J.Nonempty)
    (hJa : J ⊆ (↑(D).labels : Set DF))
    (hW : ((⋂ p ∈ J, (D).S p) ∩ DF).Nonempty),
    let V := P023Actual.openAt x d n hn raw J hJa
    let L := P023Actual.actualAbsolute x d n hn raw J hJ hJa hW
    letI := capFilledChartedSpace x d n hn
    ∀ (k : ℕ) (a : localForms x d n hn V (k+1)),
      (L.formData.K k a).val = nativeIntegralK (𝓡∂ 4) L.map k a.val
  boundary : ∀ (J : Set DF) (hJ : J.Nonempty)
    (hJa : J ⊆ (↑(D).labels : Set DF))
    (hW : ((⋂ p ∈ J, (D).S p) ∩ DF).Nonempty)
    (hboundary : ∀ p ∈ J, p.val ∉ DI),
    P023Results.BoundaryResults x d n hn (P023Actual.openAt x d n hn raw J hJa)
      (P023Actual.boundaryLocal x d n hn raw J hJ hJa hW hboundary)
  boundary_readback : ∀ (J : Set DF) (hJ : J.Nonempty)
    (hJa : J ⊆ (↑(D).labels : Set DF))
    (hW : ((⋂ p ∈ J, (D).S p) ∩ DF).Nonempty)
    (hboundary : ∀ p ∈ J, p.val ∉ DI),
    let A := P023Actual.actualAbsolute x d n hn raw J hJ hJa hW
    let L := P023Actual.boundaryLocal x d n hn raw J hJ hJa hW hboundary
    A.point = L.geometry.point ∧ A.map = L.geometry.map ∧
      HEq A.homotopy L.geometry.homotopy ∧ A.formData.K = L.K
  interior_face : ∀ (J : Set DF) (hJ : J.Nonempty)
    (hJa : J ⊆ (↑(D).labels : Set DF))
    (hW : ((⋂ p ∈ J, (D).S p) ∩ DF).Nonempty)
    (hi : ∃ p ∈ J, p.val ∈ DI),
    P023OriginalLocalIntegration.openFace x d n hn
      (P023Actual.openAt x d n hn raw J hJa) = ∅
  interior_readback : ∀ (J : Set DF) (hJ : J.Nonempty)
    (hJa : J ⊆ (↑(D).labels : Set DF))
    (hW : ((⋂ p ∈ J, (D).S p) ∩ DF).Nonempty)
    (hi : ∃ p ∈ J, p.val ∈ DI),
    P023Actual.actualAbsolute x d n hn raw J hJ hJa hW =
      P023Actual.ofInterior x d n hn (P023Actual.openAt x d n hn raw J hJa)
        (P023Actual.interiorGeometry x d n hn raw J hJ hJa hW hi)
  selected : ∀ (J : Set DF) (hJa : J ⊆ (↑(D).labels : Set DF)),
    P023Results.SelectedTransportResults x d n hn (D).S (D).labels (D).open_sets J hJa
  selected_integration : ∀ (J : Set DF) (hJa : J ⊆ (↑(D).labels : Set DF)),
    P023Results.SelectedIntegrationResults x d n hn (D).S (D).labels (D).open_sets J hJa
  selected_absolute : ∀ (J : Set DF) (hJ : J.Nonempty)
    (hJa : J ⊆ (↑(D).labels : Set DF))
    (hW : ((⋂ p ∈ J, (D).S p) ∩ DF).Nonempty),
    let V := P023Actual.openAt x d n hn raw J hJa
    let L := P023Actual.actualAbsolute x d n hn raw J hJ hJa hW
    P023Results.SelectedAbsoluteResults x d n hn (D).S (D).labels (D).open_sets J hJa
      L.point L.map L.formData (P023OriginalLocalIntegration.openFace x d n hn V)
      L.homotopy L.faceLaw
  selected_boundary : ∀ (J : Set DF) (hJ : J.Nonempty)
    (hJa : J ⊆ (↑(D).labels : Set DF))
    (hW : ((⋂ p ∈ J, (D).S p) ∩ DF).Nonempty)
    (hboundary : ∀ p ∈ J, p.val ∉ DI),
    P023Results.SelectedBoundaryResults x d n hn (D).S (D).labels (D).open_sets J hJa
      (P023Actual.boundaryLocal x d n hn raw J hJ hJa hW hboundary)
  restriction_direction : ∀ (J K : Set DF)
    (hJa : J ⊆ (↑(D).labels : Set DF)) (hKa : K ⊆ (↑(D).labels : Set DF)),
    J ⊆ K → P023Actual.openAt x d n hn raw K hKa ≤ P023Actual.openAt x d n hn raw J hJa
  original_point_comparison : ∀ J : Set DF,
    DR03.LocalPointComparison x d n hn (D).S (D).labels J
  original_point_restriction : ∀ (J K : Set DF) (hJK : J ⊆ K),
    DR03.LocalPointRestriction x d n hn (D).S (D).labels J K hJK

/-- Complete producer, fixing all original parents internally. Its only
inputs are the original x,d,n,hn and physical datum. -/
def actualP023DR03Data : P023DR03Contract x d n hn raw where
  original_DR01 := rfl
  original_AD04 := AD04Data.actual x d n hn raw
  original_selection := P023Actual.selection_core x d n hn raw
  original_cover := P023Actual.parent_cover x d n hn raw
  integration := P023Results.actualIntegrationResults x d n hn
  absolute := by
    intro J hJ hJa hW
    let V := P023Actual.openAt x d n hn raw J hJa
    let L := P023Actual.actualAbsolute x d n hn raw J hJ hJa hW
    exact P023Results.actualAbsoluteResults x d n hn V L.point L.map L.formData
      (P023OriginalLocalIntegration.openFace x d n hn V) L.homotopy L.faceLaw L.certificate
  same_homotopy := by
    intro J hJ hJa hW
    exact (P023Actual.actualAbsolute x d n hn raw J hJ hJa hW).map_agrees
  native_integral := by
    intro J hJ hJa hW
    exact (P023Actual.actualAbsolute x d n hn raw J hJ hJa hW).formData.integral_readback
  boundary := by
    intro J hJ hJa hW hboundary
    exact P023Results.actualBoundaryResults x d n hn (P023Actual.openAt x d n hn raw J hJa)
      (P023Actual.boundaryLocal x d n hn raw J hJ hJa hW hboundary)
      (P023Actual.boundaryCertificate x d n hn raw J hJ hJa hW hboundary)
  boundary_readback := by
    intro J hJ hJa hW hboundary
    exact ⟨P023Actual.actualAbsolute_boundary_point x d n hn raw J hJ hJa hW hboundary,
      P023Actual.actualAbsolute_boundary_map x d n hn raw J hJ hJa hW hboundary,
      P023Actual.actualAbsolute_boundary_homotopy x d n hn raw J hJ hJa hW hboundary,
      P023Actual.actualAbsolute_boundary_integral x d n hn raw J hJ hJa hW hboundary⟩
  interior_face := by
    intro J hJ hJa hW hi
    exact (P023Actual.interiorGeometry x d n hn raw J hJ hJa hW hi).boundary_empty
  interior_readback := P023Actual.actualAbsolute_interior x d n hn raw
  selected := P023Results.actualSelectedTransportResults x d n hn (D).S (D).labels (D).open_sets
  selected_integration :=
    P023Results.actualSelectedIntegrationResults x d n hn (D).S (D).labels (D).open_sets
  selected_absolute := by
    intro J hJ hJa hW
    let V := P023Actual.openAt x d n hn raw J hJa
    let L := P023Actual.actualAbsolute x d n hn raw J hJ hJa hW
    exact P023Results.actualSelectedAbsoluteResults x d n hn (D).S (D).labels (D).open_sets J hJa
      L.point L.map L.formData (P023OriginalLocalIntegration.openFace x d n hn V)
      L.homotopy L.faceLaw L.certificate
  selected_boundary := by
    intro J hJ hJa hW hboundary
    exact P023Results.actualSelectedBoundaryResults x d n hn (D).S (D).labels (D).open_sets J hJa
      (P023Actual.boundaryLocal x d n hn raw J hJ hJa hW hboundary)
      (P023Actual.boundaryCertificate x d n hn raw J hJ hJa hW hboundary)
  restriction_direction := P023PairTransport.open_antitone x d n hn (D).S (D).labels (D).open_sets
  original_point_comparison := DR03.localPointComparison x d n hn (D).S (D).labels
  original_point_restriction := DR03.localPointRestriction x d n hn (D).S (D).labels

#check @P023DR03Contract
#check @actualP023DR03Data
#print axioms actualP023DR03Data
end KnotHolonomy.ContractRevision20261117.SourceForward0306
