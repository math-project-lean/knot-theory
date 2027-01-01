import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG36

/-! GG42's original/compact shared neck band, with the literal physical
width already fixed in C0. The endpoints are exactly 2+gamma/3 and
2+2*gamma/3. The copied point is the original open-gluing inclusion into
that SAME compact carrier. Its inverse is defined only on this band image.
This is the original/compact receiver prefix, not a construction of the
future two auxiliary cap/cylinder channels. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff BigOperators Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P030GG42
open P026OriginalContext P026Hodge GG28Construction P026Ordinary P030ExactHodge
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG02.Reentry983
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open SourceTruncatedCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open SourceActualTwoCapComplement SourceActualTwoCapDivisor001
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n) (anchor : Circle)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (Q : C0 x d n S hn anchor)

/-- The actual physical matching width, identical to the selected atlas width. -/
def gamma : ℝ := Q.beta

theorem gamma_eq_selected : gamma x d n S hn anchor Q = Q.D7.charts.beta :=
  Q.betaEq.symm

theorem gamma_positive : 0 < gamma x d n S hn anchor Q := by
  have h := Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec Q.physical)))
  exact h.2.1

theorem gamma_lt_attachment : gamma x d n S hn anchor Q < capAttachmentWidth x d := by
  have h := Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec Q.physical)))
  exact h.2.2.1

/-- The literal original-complement neck band; no extra geometric premise. -/
def OriginalBand := {p : Complement S.completion //
  2 + gamma x d n S hn anchor Q / 3 < actualAttachedTime d.disk p.val ∧
  actualAttachedTime d.disk p.val < 2 + 2 * gamma x d n S hn anchor Q / 3}

def originalPiecePoint (p : OriginalBand x d n S hn anchor Q) :
    capAttachmentOriginalPiece x d S.completion := by
  refine ⟨p.val.val, ?_⟩
  change actualAttachedTime d.disk p.val.val < (1 + capAttachmentWidth x d) + 1
  have hp := p.property.2
  have hg := gamma_positive x d n S hn anchor Q
  have hw := gamma_lt_attachment x d n S hn anchor Q
  linarith

/-- The SAME original open-gluing inclusion, not a surrogate point map. -/
def copyPoint (p : OriginalBand x d n S hn anchor Q) :
    ActualTwoCapAttachment x d S.completion :=
  rightInclusion (actualTwoCapOverlap x d S.completion)
    (originalPiecePoint x d n S hn anchor Q p)

theorem copyPoint_injective : Injective (copyPoint x d n S hn anchor Q) := by
  intro p q h
  have h' := rightInclusion_injective (actualTwoCapOverlap x d S.completion) h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun r : capAttachmentOriginalPiece x d S.completion => r.val) h'

def CopiedBand := Set.range (copyPoint x d n S hn anchor Q)

def copyEquiv : OriginalBand x d n S hn anchor Q ≃ CopiedBand x d n S hn anchor Q :=
  Equiv.ofInjective (copyPoint x d n S hn anchor Q)
    (copyPoint_injective x d n S hn anchor Q)

theorem copyEquiv_value (p : OriginalBand x d n S hn anchor Q) :
    (copyEquiv x d n S hn anchor Q p).val = copyPoint x d n S hn anchor Q p := rfl

theorem copyEquiv_left_inverse (p : OriginalBand x d n S hn anchor Q) :
    (copyEquiv x d n S hn anchor Q).symm (copyEquiv x d n S hn anchor Q p) = p :=
  (copyEquiv x d n S hn anchor Q).symm_apply_apply p

theorem copyEquiv_right_inverse (p : CopiedBand x d n S hn anchor Q) :
    copyEquiv x d n S hn anchor Q ((copyEquiv x d n S hn anchor Q).symm p) = p :=
  (copyEquiv x d n S hn anchor Q).apply_symm_apply p

theorem copyPoint_original_lift (p : OriginalBand x d n S hn anchor Q) :
    P026FullOriginalRead.OriginalLift x d n S (copyPoint x d n S hn anchor Q p) p.val :=
  ⟨originalPiecePoint x d n S hn anchor Q p, rfl, rfl⟩

theorem copyPoint_original_value (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S)
    (p : OriginalBand x d n S hn anchor Q) :
    P026FullOriginalRead.originalPoint x d n S hS hAb anchor
      (copyPoint x d n S hn anchor Q p) = p.val :=
  P026FullOriginalRead.originalPoint_eq x d n S hS hAb anchor
    (copyPoint_original_lift x d n S hn anchor Q p)

#print axioms gamma_positive
#print axioms copyEquiv
#print axioms copyPoint_original_value
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030GG42
