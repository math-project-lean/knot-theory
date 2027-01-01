import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06IncomingOriginalCover
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001 SourceActualIncomingAttachment001 SourceActualIncomingUnknotCollar001 SourceOpenCollarGluing
open GG01 GG25Canonical GP01 GG13 GG17 GG13CoverNative GP02
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (n : ℕ) (hn : 0<n)
open KnotHolonomy.Family.KnotNormalTwoFrame (normalDirections)
def incomingParameterPoint (t : unknotPlane × E2) : E4 := unkJoin (t.1,coverMap n t.2)
theorem normalPower_cont : Continuous (coverMap n) := by
  have eq : coverMap n = fun z => normalProjection (normalUniformizingCoordinates n (normalInclusion z)) := by
    funext z; rw [normalProjection_normalUniformizingCoordinates,original_normalProjection_inclusion]
  rw [eq]
  exact normalProjection.continuous.comp ((normalUniformizingCoordinates_continuous n).comp normalInclusion.continuous)
theorem incomingParameterPoint_cont : Continuous (incomingParameterPoint n) := by
  exact (continuous_subtype_val.comp continuous_fst).add ((normalDirections unknotRepresentative 1).continuous.comp
    ((normalPower_cont n).comp continuous_snd))
def incomingParameterDomain : TopologicalSpace.Opens (unknotPlane × E2) :=
  ⟨(incomingParameterPoint n) ⁻¹' (incomingCapBall : Set E4),incomingCapBall.isOpen.preimage (incomingParameterPoint_cont n)⟩
def incomingNativeParameter : IncomingNative n ≃ₜ incomingParameterDomain n := by
  refine { toFun := ?_, invFun := ?_, left_inv := ?_, right_inv := ?_, continuous_toFun := ?_, continuous_invFun := ?_ }
  · intro r; exact ⟨(unkTang r.val.1.val,r.val.2),by
    change (r.val.1.val - normalDirections _ _ (unknotNormalReadout r.val.1.val)) +
      normalDirections _ _ (coverMap n r.val.2) ∈ (incomingCapBall : Set E4)
    rw [r.property,sub_add_cancel]; exact r.val.1.property⟩
  · intro t; exact ⟨(⟨incomingParameterPoint n t.val,t.property⟩,t.val.2),
    (unkJoin_normal (t.val.1,coverMap n t.val.2)).symm⟩
  · intro r
    apply Subtype.ext; apply Prod.ext
    · apply Subtype.ext
      change (r.val.1.val - normalDirections _ _ (unknotNormalReadout r.val.1.val)) +
        normalDirections _ _ (coverMap n r.val.2) = _
      rw [r.property,sub_add_cancel]
    · rfl
  · intro t
    apply Subtype.ext; apply Prod.ext
    · apply Subtype.ext
      change unkJoin (t.val.1,coverMap n t.val.2) - normalDirections _ _ (unknotNormalReadout (unkJoin _)) = _
      rw [unkJoin_normal]; exact add_sub_cancel_right _ _
    · rfl
  · exact ((unkTang_cont.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))).prodMk
    (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  · exact ((((incomingParameterPoint_cont n).comp continuous_subtype_val).subtype_mk _).prodMk
    (continuous_snd.comp continuous_subtype_val)).subtype_mk _
#print axioms incomingNativeParameter
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06
