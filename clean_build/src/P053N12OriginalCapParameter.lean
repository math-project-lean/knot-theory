import GG39bOriginalProductEnds
import GG39bOriginalSeamReadback
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CompactWeight
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
def parameterOffset : actualTwoCapParameters x d → ℝ :=
  Sum.elim (fun p => p.2.val) (fun p => p.2.val)

theorem parameter_height (p : actualTwoCapParameters x d) :
    KnotHolonomy.ContractRevision20261020.PositiveWeightSupply.actualAttachedTime d.disk
      (actualTwoCapOriginalPoint x d S.completion p).val=2+parameterOffset x d p := by
  cases p with
  | inl p =>
      exact KnotHolonomy.ContractRevision20261020.PositiveWeightSupply.actualAttachedTime_openEnd_all
        d.disk true (p.1,capAttachmentShift x d p.2)
  | inr p =>
      exact KnotHolonomy.ContractRevision20261020.PositiveWeightSupply.actualAttachedTime_openEnd_all
        d.disk false (p.1,capAttachmentShift x d p.2)


#print axioms parameter_height
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CompactWeight
