import KnotHolonomy.ContractRevision20261109.SourceActualCapRadialCurtain

/-! Exact compact coordinates for the SAME actual radial curtain.
The parameter interval is scale(p)<=r<=1 and can degenerate on the boundary;
it is never replaced by a product surface times a full interval. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Function Topology Manifold Metric
open scoped Topology Manifold ContDiff InnerProductSpace unitInterval
namespace KnotHolonomy.ContractRevision20261109.SourceActualCurtainCoordinates
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapRadialCurtain
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

abbrev CurtainParameters := curtainParameterSet x d
abbrev CurtainSpace := sourceRadialCurtain x d

theorem curtainParameterSet_isCompact : IsCompact (curtainParameterSet x d) :=
  (isClosed_le ((capRadialScale_continuous x d).comp continuous_fst)
    (continuous_subtype_val.comp continuous_snd)).isCompact

def curtainParameterMap (p : CurtainParameters x d) : E4 := curtainPoint x d p.val

theorem curtainParameterMap_continuous : Continuous (curtainParameterMap x d) :=
  (curtainPoint_continuous x d).comp continuous_subtype_val

theorem curtainParameterMap_norm (p : CurtainParameters x d) :
    ‖curtainParameterMap x d p‖=(p.val.2:ℝ) :=
  SeifertRadialPushIn.norm_smul_sphere _
    ((capRadialScale_pos x d p.val.1).trans_le p.property) _

theorem curtainParameterMap_injective : Injective (curtainParameterMap x d) := by
  intro p q hpq
  have hr : p.val.2=q.val.2 := by
    apply Subtype.ext
    have hn := congrArg norm hpq
    rw [curtainParameterMap_norm,curtainParameterMap_norm] at hn
    exact hn
  have hF : sourceCapSphereEmbedding x d p.val.1=sourceCapSphereEmbedding x d q.val.1 := by
    apply Subtype.ext
    change (p.val.2:ℝ) • (sourceCapSphereEmbedding x d p.val.1:E4) =
      (q.val.2:ℝ) • (sourceCapSphereEmbedding x d q.val.1:E4) at hpq
    rw [←hr] at hpq
    have h := congrArg (fun y : E4 => (p.val.2:ℝ)⁻¹ • y) hpq
    simpa only [smul_smul,inv_mul_cancel₀
      ((capRadialScale_pos x d p.val.1).trans_le p.property).ne',one_smul] using h
  apply Subtype.ext
  exact Prod.ext ((sourceCapSphereEmbedding x d).isEmbedding.injective hF) hr

theorem curtainParameterMap_isClosedEmbedding : IsClosedEmbedding (curtainParameterMap x d) := by
  letI : CompactSpace (CurtainParameters x d) :=
    isCompact_iff_compactSpace.mp (curtainParameterSet_isCompact x d)
  exact (curtainParameterMap_continuous x d).isClosedEmbedding (curtainParameterMap_injective x d)

theorem curtainParameterMap_range : range (curtainParameterMap x d)=sourceRadialCurtain x d := by
  ext q
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨p.val,p.property,rfl⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨⟨p,hp⟩,rfl⟩

def curtainCoordinates : CurtainParameters x d ≃ₜ CurtainSpace x d :=
  (curtainParameterMap_isClosedEmbedding x d).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (curtainParameterMap_range x d))

theorem curtainCoordinates_value (p : CurtainParameters x d) :
    (curtainCoordinates x d p).val=curtainPoint x d p.val := rfl

theorem curtainCoordinates_inverse_value (q : CurtainSpace x d) :
    curtainPoint x d ((curtainCoordinates x d).symm q).val=q.val :=
  congrArg Subtype.val ((curtainCoordinates x d).apply_symm_apply q)

def curtainLowerParameter (p : CurtainSurface x) : CurtainParameters x d :=
  ⟨(p,⟨capRadialScale x d p,⟨(capRadialScale_pos x d p).le,(capRadialScale_bounds x d p).2⟩⟩),by
    change capRadialScale x d p≤capRadialScale x d p
    exact le_rfl⟩

theorem curtainLowerParameter_continuous : Continuous (curtainLowerParameter x d) :=
  (continuous_id.prodMk ((capRadialScale_continuous x d).subtype_mk _)).subtype_mk _

theorem curtainCoordinates_lower_value (p : CurtainSurface x) :
    (curtainCoordinates x d (curtainLowerParameter x d p)).val=(sourceCap x d).map p :=
  ((sourceCap x d).formula p).symm

#print axioms curtainParameterMap_isClosedEmbedding
#print axioms curtainCoordinates
#print axioms curtainCoordinates_inverse_value
#print axioms curtainCoordinates_lower_value
end KnotHolonomy.ContractRevision20261109.SourceActualCurtainCoordinates
