import P015OutgoingRootPath
import Mathlib.Geometry.Manifold.Instances.Icc

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapIntrinsicCollar
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def outgoingSmallTime (δ : ℝ) : TopologicalSpace.Opens ℝ := ⟨Ioo 0 δ,isOpen_Ioo⟩

def outgoingSmallTimeToCollar (δ : ℝ) (hδ : δ ≤ capCollarWidth x d)
    (s : outgoingSmallTime δ) : CapCollarTime x d :=
  ⟨s.val,s.property.1.le,s.property.2.le.trans hδ⟩

theorem outgoingSmallTimeToCollar_smooth (δ : ℝ) (hδ : δ ≤ capCollarWidth x d) :
    ContMDiff (modelWithCornersSelf ℝ ℝ) (modelWithCornersEuclideanHalfSpace 1) ∞
      (outgoingSmallTimeToCollar x d δ hδ) := by
  apply contMDiff_iff_comp_subtypeVal_Icc.mpr
  refine ⟨continuous_subtype_val.subtype_mk _,?_⟩
  exact contMDiff_subtype_val

def outgoingSmallTimeToAttachment (δ : ℝ) (hδ : δ ≤ capAttachmentWidth x d)
    (s : outgoingSmallTime δ) : capAttachmentTimeOpen x d :=
  ⟨s.val,s.property.1,s.property.2.trans_le hδ⟩

theorem outgoingSmallTimeToAttachment_smooth (δ : ℝ) (hδ : δ ≤ capAttachmentWidth x d) :
    ContMDiff (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ ℝ) ∞
      (outgoingSmallTimeToAttachment x d δ hδ) := by
  apply (ContMDiff.subtypeVal_comp_iff (capAttachmentTimeOpen x d) _).mp
  exact contMDiff_subtype_val

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
