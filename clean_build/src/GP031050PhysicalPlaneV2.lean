import GP031050NativePlane
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)


open SourceActualCapAttachment

open KnotHolonomy.Geometry.SurfaceLocalGeometry
open Manifold
open scoped Manifold ContDiff
local notation "IP" => 𝓘(ℝ,Plane)

/-- Physical chart and exact readback on source and inverse target. The quotient itself
has no assumed surface smooth atlas: these are charts from the native outgoing source. -/
theorem fullDivisorOutgoingPlaneChart (p : outgoingParameterOpen x d) :
    ∃ c : PartialDiffeomorph boundaryModel IP ((sourceCapSurface x).core.carrier) Plane ∞,
    ∃ E : OpenPartialHomeomorph (quotientPhysicalDivisor x d G) Plane,
       p.val ∈ c.source ∧ c.source ⊆ (outgoingParameterOpen x d : Set ((sourceCapSurface x).core.carrier)) ∧
       (∀ q : outgoingParameterOpen x d,q.val ∈ c.source → pushedOutgoingToFull x d G q ∈ E.source ∧
         E (pushedOutgoingToFull x d G q) = c q.val) ∧
       E.target = c.target ∧
       (∀ y (_hy : y ∈ c.target), ∃ q : outgoingParameterOpen x d,q.val = c.symm y ∧
          E.symm y = pushedOutgoingToFull x d G q) := by
  obtain ⟨c,cp,cs⟩ := outgoingPlaneChart x d p
  let : Nonempty (outgoingParameterOpen x d) := ⟨p⟩
  let f := pushedOutgoingToFull x d G
  let hf := pushedOutgoingToFull_isOpenEmbedding x d G
  let A := IsOpenEmbedding.toOpenPartialHomeomorph f hf
  let g := fun q : outgoingParameterOpen x d => q.val
  let hg : IsOpenEmbedding g := (outgoingParameterOpen x d).isOpen.isOpenEmbedding_subtypeVal
  let B := IsOpenEmbedding.toOpenPartialHomeomorph g hg
  let C : OpenPartialHomeomorph ((sourceCapSurface x).core.carrier) Plane := {
    toPartialEquiv := c.toPartialEquiv
    open_source := c.open_source
    open_target := c.open_target
    continuousOn_toFun := c.contMDiffOn_toFun.continuousOn
    continuousOn_invFun := c.contMDiffOn_invFun.continuousOn }
  let E := A.symm.trans (B.trans C)
  have a0 (q : outgoingParameterOpen x d) : q ∈ A.source := by rw [IsOpenEmbedding.toOpenPartialHomeomorph_source]; trivial
  have b0 (q : outgoingParameterOpen x d) : q ∈ B.source := by rw [IsOpenEmbedding.toOpenPartialHomeomorph_source]; trivial
  have ainv (q : outgoingParameterOpen x d) : A.symm (f q) = q := A.left_inv (a0 q)
  have binv (q : outgoingParameterOpen x d) : B.symm q.val = q := B.left_inv (b0 q)
  refine ⟨c,E,cp,cs,?_,?_,?_⟩
  · intro q hq
    refine ⟨?_,?_⟩
    · change f q ∈ A.target ∧ A.symm (f q) ∈ B.source ∧ B (A.symm (f q)) ∈ C.source
      rw [ainv]; exact ⟨A.map_source (a0 q),b0 q,hq⟩
    · change C (B (A.symm (f q))) = c q.val; rw [ainv]; rfl
  · ext y; constructor
    · intro h; exact h.1.1
    · intro hy
      let q : outgoingParameterOpen x d := ⟨c.symm y,cs (c.map_target hy)⟩
      have he : B.symm (C.symm y) = q := binv q
      change (y ∈ C.target ∧ C.symm y ∈ B.target) ∧ B.symm (C.symm y) ∈ A.source
      rw [he]; exact ⟨⟨hy,B.map_source (b0 q)⟩,a0 q⟩
  · intro y hy
    let q : outgoingParameterOpen x d := ⟨c.symm y,cs (c.map_target hy)⟩
    refine ⟨q,rfl,?_⟩
    change A (B.symm (C.symm y)) = f q
    rw [show B.symm (C.symm y) = q from binv q]; rfl
#print axioms fullDivisorOutgoingPlaneChart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
