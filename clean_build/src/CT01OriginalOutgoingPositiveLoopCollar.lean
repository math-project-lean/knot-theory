import CT01OriginalRetainedSignedSuppliers
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
open Set Function CategoryTheory Manifold AlgebraicTopology
open scoped unitInterval ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalOutgoingPositiveLoopCollar
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualSeifertCap
open SourceActualTwoCapGluing001 SourceOpenCollarGluing SourceTruncatedCollarGluing
open SourceActualCapIntrinsicCollar SourceActualCapBoundaryParameter SourceActualCapBoundaryTube
open GP031045V2 GP031047 GP031048 GP031050 GP031053 GP031055 GP031058
open CT01OutgoingSameSeamSupportedChain CT01CurrentOutgoingPhysicalProductCollar
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "F" => (sourceCapSurface x).core.carrier
local notation "T" => capAttachmentTimeOpen x d
local notation "B" => unitInterval × Circle

/-- The exact native parameter of the full outgoing boundary is transported
to the actual physical seam on the SAME two-dimensional Seifert surface. -/
theorem actual_outgoing_boundary_positive_seam_homotopy :
    ∃ t : T, ∃ H : C(B,F),
      (∀ θ, H (0,θ) = sourceCapBoundaryMap x d θ) ∧
      (∀ θ, H (1,θ) = (outgoingSeam x d G t θ).val) := by
  let r := min (capAttachmentWidth x d) (capCollarWidth x d) / 2
  have rpos : 0 < r := div_pos (lt_min (capAttachmentWidth_pos x d) (capCollarWidth_pos x d)) (by norm_num)
  have rA : r < capAttachmentWidth x d := by
    unfold r
    linarith [min_le_left (capAttachmentWidth x d) (capCollarWidth x d),capAttachmentWidth_pos x d]
  have rF : r ≤ capCollarWidth x d := by
    unfold r
    linarith [min_le_right (capAttachmentWidth x d) (capCollarWidth x d),capCollarWidth_pos x d]
  let t : T := ⟨r,rpos,rA⟩
  let v : unitInterval → CapCollarTime x d := fun u =>
    ⟨u.val * r,mul_nonneg u.property.1 rpos.le,(mul_le_mul_of_nonneg_right u.property.2 rpos.le).trans (by simpa using rF)⟩
  have cv : Continuous v := (continuous_subtype_val.mul continuous_const).subtype_mk _
  let h : C(B,F) := ⟨fun p => capCollarParameter x d (p.2,v p.1),
    (capCollarParameter_smooth x d).continuous.comp (continuous_snd.prodMk (cv.comp continuous_fst))⟩
  refine ⟨t,h,?_,?_⟩
  · intro θ
    have ev : v 0 = ⟨0,le_rfl,(capCollarWidth_pos x d).le⟩ := Subtype.ext (zero_mul r)
    change capCollarParameter x d (θ,v 0) = _
    rw [ev,capCollarParameter_zero]
  · intro θ
    apply (sourceCap x d).map.isEmbedding.injective
    have ev : v 1 = ⟨r,rpos.le,rF⟩ := Subtype.ext (one_mul r)
    change (sourceCap x d).map (capCollarParameter x d (θ,v 1)) =
      (sourceCap x d).map (outgoingSeam x d G t θ).val
    rw [ev]
    have l := capCollarParameter_value x d (θ,⟨r,rpos.le,rF⟩)
    change _ = (capBoundaryTube x d) ((θ,0),r) at l
    rw [l,capBoundaryTube_axis_value]
    exact (congrArg Subtype.val (GP031058.physicalOutgoingOverlapParam_point x d G (θ,t))).symm

#print axioms actual_outgoing_boundary_positive_seam_homotopy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalOutgoingPositiveLoopCollar
