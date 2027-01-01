import GG39bOriginalCorePartition

/-! The original core/tail join uses the same exact selected gamma and the
same a,b comparison band as the original P037 contract. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bOriginalNative
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
def sameBandLevels : CoreLevels x d where
  low := 2+B.gamma/3
  high := 2+2*B.gamma/3
  low_pos := by
    have hp : 0<B.gamma := B.gamma_pos
    linarith
  ordered := by
    have hp : 0<B.gamma := B.gamma_pos
    linarith
  inside_retained := by
    have hp : 0<B.gamma := B.gamma_pos
    have hw : B.gamma<capAttachmentWidth x d := B.gamma_lt_width
    linarith
theorem sameBandLevels_low_gt_two : 2<(sameBandLevels x d n S hn anchor B).low := by
  change 2<2+B.gamma/3
  have hp : 0<B.gamma := B.gamma_pos
  linarith
theorem sameBandLevels_high_lt_retained :
    (sameBandLevels x d n S hn anchor B).high<2+capAttachmentWidth x d := by
  change 2+2*B.gamma/3<2+capAttachmentWidth x d
  have hp : 0<B.gamma := B.gamma_pos
  have hw : B.gamma<capAttachmentWidth x d := B.gamma_lt_width
  linarith
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bOriginalNative
