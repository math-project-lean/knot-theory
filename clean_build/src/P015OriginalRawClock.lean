import P015OutgoingFullProduct
import P015IncomingProductGraph
import P015ProductCore

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Filter
open scoped ContDiff Topology Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.Dots.Development.ImmersedCobordism
open GG01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

/-- The literal retained raw-clock image of the actual attachment interval. -/
def originalRawTimeBand : TopologicalSpace.Opens ℝ :=
  ⟨Ioo 2 (2 + capAttachmentWidth x d),isOpen_Ioo⟩

def attachmentRawTimeForward (s : capAttachmentTimeOpen x d) : originalRawTimeBand x d :=
  ⟨2+s.val,⟨by linarith [s.property.1],by linarith [s.property.2]⟩⟩

def attachmentRawTimeInverse (t : originalRawTimeBand x d) : capAttachmentTimeOpen x d :=
  ⟨t.val-2,⟨by linarith [t.property.1],by linarith [t.property.2]⟩⟩

def attachmentRawTimeHomeomorph :
    capAttachmentTimeOpen x d ≃ₜ originalRawTimeBand x d where
  toFun := attachmentRawTimeForward x d
  invFun := attachmentRawTimeInverse x d
  left_inv s := by apply Subtype.ext;change 2+s.val-2=s.val;ring
  right_inv t := by apply Subtype.ext;change 2+(t.val-2)=t.val;ring
  continuous_toFun := (continuous_const.add continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.sub continuous_const).subtype_mk _

@[simp] theorem attachmentRawTimeHomeomorph_apply (s : capAttachmentTimeOpen x d) :
    (attachmentRawTimeHomeomorph x d s).val = 2+s.val := rfl

@[simp] theorem attachmentRawTimeHomeomorph_symm (t : originalRawTimeBand x d) :
    ((attachmentRawTimeHomeomorph x d).symm t).val = t.val-2 := rfl

theorem attachmentRawTime_is_original (s : capAttachmentTimeOpen x d) :
    (attachmentRawTimeHomeomorph x d s).val = (capAttachmentShift x d s).val := rfl

theorem originalRawTimeBand_in_tail (t : originalRawTimeBand x d) : 1 < t.val := by
  have ht : 2 < t.val := t.property.1
  linarith

def productAttachmentRawTime (Y : Type*) [TopologicalSpace Y] :
    (Y × capAttachmentTimeOpen x d) ≃ₜ (Y × originalRawTimeBand x d) :=
  (Homeomorph.refl Y).prodCongr (attachmentRawTimeHomeomorph x d)

def outgoingCollarRawCylinder (n : ℕ) (hn : 0<n) :
    ActualOutgoingFilledSeam x d n ≃ₜ (OutgoingBoundary x d n × originalRawTimeBand x d) :=
  (outgoingFullProductHomeomorph x d n hn).symm.trans
    (productAttachmentRawTime x d (OutgoingBoundary x d n))

theorem outgoingCollarRawCylinder_time (n : ℕ) (hn : 0<n)
    (z : ActualOutgoingFilledSeam x d n) :
    (outgoingCollarRawCylinder x d n hn z).2.val = 2+z.val.1.2.val := by
  change 2+((outgoingFullProductHomeomorph x d n hn).symm z).2.val = _
  congr 1
  exact congrArg (fun q => q.2.val)
    (outgoingFullProductHomeomorph_inverse_parameter x d n hn z)

def incomingCollarRawCylinder (n : ℕ) :
    IncomingNativeFilledSeam x d n ≃ₜ (UnitS3 × originalRawTimeBand x d) :=
  (GG41.incomingNativeProductHomeomorph x d n).symm.trans
    (productAttachmentRawTime x d UnitS3)

theorem incomingCollarRawCylinder_time (n : ℕ) (z : IncomingNativeFilledSeam x d n) :
    (incomingCollarRawCylinder x d n z).2.val = 2+z.val.1.2.val := rfl

theorem attachmentRawTime_smooth :
    ContMDiff (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ ℝ) ∞
      (attachmentRawTimeHomeomorph x d) := by
  apply (ContMDiff.subtypeVal_comp_iff (originalRawTimeBand x d) _).mp
  exact contMDiff_const.add contMDiff_subtype_val

theorem attachmentRawTime_inverse_smooth :
    ContMDiff (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ ℝ) ∞
      (attachmentRawTimeHomeomorph x d).symm := by
  apply (ContMDiff.subtypeVal_comp_iff (capAttachmentTimeOpen x d) _).mp
  exact contMDiff_subtype_val.sub contMDiff_const

#print axioms outgoingCollarRawCylinder
#print axioms incomingCollarRawCylinder
#print axioms outgoingCollarRawCylinder_time
#print axioms attachmentRawTime_smooth

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
