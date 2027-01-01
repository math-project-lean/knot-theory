import P026OriginalContext
import CutoffsNested
import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualAtlas

/-! Original P038 E16 chart witnesses. Both specializations use the exact
restored native atlas and its own deck action, with no additional geometry. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open Set Function
open scoped Topology ContDiff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

namespace P038.Cutoffs
universe u
section Boundary
variable {Knot : Representative} {d : ImmersedDisk Knot} {n : ℕ} {omega : ℝ}
open KnotHolonomy.ContractRevision20261125.P003

def boundaryNestedCutoffs (S : ASDSetup.Raw.{u} d n omega)
    (hS : S.GeometryConditions) (side : Bool)
    (i : (BoundaryActualAtlas.atlas S hS side).Chart)
    (K : Set BoundaryI01Atlas.E3) (hK : IsCompact K)
    (hKU : K ⊆ (BoundaryActualAtlas.atlas S hS side).domain i) :
    NestedCutoffs (BoundaryActualAtlas.atlas S hS side) i K :=
  nestedCutoffs (BoundaryActualAtlas.atlas S hS side) i K hK hKU

theorem boundaryNestedCutoffs_supports (S : ASDSetup.Raw.{u} d n omega)
    (hS : S.GeometryConditions) (side : Bool)
    (i : (BoundaryActualAtlas.atlas S hS side).Chart)
    (K : Set BoundaryI01Atlas.E3) (hK : IsCompact K)
    (hKU : K ⊆ (BoundaryActualAtlas.atlas S hS side).domain i) :
    let c := boundaryNestedCutoffs S hS side i K hK hKU
    tsupport c.inner.value ⊆ c.middle.plateau ∧
      tsupport c.middle.value ⊆ c.outer.plateau ∧
      c.inner.carrier ⊆ c.middle.carrier ∧
      c.middle.carrier ⊆ c.outer.carrier ∧ K ⊆ c.outer.carrier :=
  (boundaryNestedCutoffs S hS side i K hK hKU).actual_nested_supports

end Boundary

section Original4D
open FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open ASDNormalConventions ASDCharacteristicNumbers P026OriginalContext
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle) (hn : 0 < n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
variable (Q : C0 x d n S hn anchor)

def originalNestedCutoffs (i : Q.D7.native.Chart)
    (K : Set E4) (hK : IsCompact K) (hKU : K ⊆ Q.D7.native.domain i) :
    NestedCutoffs Q.D7.native i K := nestedCutoffs Q.D7.native i K hK hKU

theorem originalNestedCutoffs_supports (i : Q.D7.native.Chart)
    (K : Set E4) (hK : IsCompact K) (hKU : K ⊆ Q.D7.native.domain i) :
    let c := originalNestedCutoffs x d n S anchor hn Q i K hK hKU
    tsupport c.inner.value ⊆ c.middle.plateau ∧
      tsupport c.middle.value ⊆ c.outer.plateau ∧
      c.inner.carrier ⊆ c.middle.carrier ∧
      c.middle.carrier ⊆ c.outer.carrier ∧ K ⊆ c.outer.carrier :=
  (originalNestedCutoffs x d n S anchor hn Q i K hK hKU).actual_nested_supports

end Original4D
end P038.Cutoffs
