import P030GG42SharedBand
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P030GG42
open P026OriginalContext Geometry.GG02
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapDivisor001
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n) (anchor : Circle)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  originalNativeFilledAttachmentTopology x d S.completion
variable (Q : C0 x d n S hn anchor)

/-- The actual neck copy remains in the regular compact complement. -/
theorem copyPoint_not_divisor (p : OriginalBand x d n S hn anchor Q) :
    copyPoint x d n S hn anchor Q p ∉ actualTwoCapDivisor x d S.completion := by
  intro h
  have ht := (actualTwoCapDivisor_original_readback x d S.completion
    (originalPiecePoint x d n S hn anchor Q p)).mp h
  exact p.val.property ht

theorem copiedBand_regular (p : CopiedBand x d n S hn anchor Q) :
    p.val ∉ actualTwoCapDivisor x d S.completion := by
  obtain ⟨q,hq⟩ := p.property
  exact hq ▸ copyPoint_not_divisor x d n S hn anchor Q q

#print axioms copyPoint_not_divisor
#print axioms copiedBand_regular
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030GG42
