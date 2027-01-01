import CT01OutgoingCutShellReadback
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OutgoingClosedShell
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open SourceActualSeifertCap SourceActualIncomingUnknotCollar001
open SourceActualCapInteriorCollar SourceActualCapSphereCoordinates SourceActualCapSphereRegularity
open SourceActualCapSphereCollar SourceActualCapPairCollar
open KnotHolonomy.Geometry.SeifertRadialPushIn (ballDefiner)
open KnotHolonomy.Unknotting.KnotType
open GP031045V2 GP031049 GP031050 GP031053 GP031055 GP031058
open CT01CurrentOutgoingPhysicalProductCollar
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "F" => ct01_current_outgoing_physical_collar_model x d G

/-- The original native sphere/time posting, including clock zero, used only
as a compact image in the ambient vector space. -/
def outgoingClosedShellAmbient (δ : T) : Set E4 :=
  range (fun p : Circle × Icc (0 : ℝ) δ.val =>
    capSphereTimeMap x d (d.representative p.1,p.2.val))

def outgoingClosedShell (δ : T) : Set (outgoingParameterOpen x d) :=
  (fun u : outgoingParameterOpen x d => (sourceCap x d).map u.val) ⁻¹'
    outgoingClosedShellAmbient x d δ

theorem outgoingClosedShell_isClosed (δ : T) : IsClosed (outgoingClosedShell x d δ) := by
  have hc : Continuous (fun p : Circle × Icc (0 : ℝ) δ.val =>
      capSphereTimeMap x d (d.representative p.1,p.2.val)) :=
    (capSphereTimeMap_contMDiff x d).continuous.comp
      ((d.representative.isEmbedding.continuous.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
  have ha : IsClosed (outgoingClosedShellAmbient x d δ) := (isCompact_range hc).isClosed
  exact ha.preimage ((sourceCap x d).map.contMDiff.continuous.comp continuous_subtype_val)

private theorem outgoingPhysicalPost_nativeRead (p : Circle × T) :
    (sourceCap x d).map ((F p).val).val =
      capSphereTimeMap x d (d.representative p.1,p.2.val) := by
  exact congrArg Subtype.val (physicalOutgoingOverlapParam_point x d G p)

/-- The actual native compact-shell preimage consists exactly of collar
points of clock ≤δ; no point at clock zero is in the open cap. -/
theorem outgoingClosedShell_iff (δ : T) (u : outgoingParameterOpen x d) :
    u ∈ outgoingClosedShell x d δ ↔
      ∃ θ : Circle, ∃ s : T, s.val ≤ δ.val ∧ (F (θ,s)).val = u := by
  constructor
  · rintro ⟨p,hp⟩
    change capSphereTimeMap x d (d.representative p.1,p.2.val) = (sourceCap x d).map u.val at hp
    have ht : 0 < p.2.val := by
      have hs : (d.representative p.1,p.2.val) ∈ (capSphereCollar x d).source :=
        ⟨(neg_lt_zero.mpr (actualCapSphereFlowData x d).width_pos).trans_le p.2.property.1,
          (p.2.property.2.trans_lt δ.property.2).trans (capAttachmentWidth_lt x d)⟩
      have hb : ‖(sourceCap x d).map u.val‖ < 1 := by
        have hu := u.property
        change (sourceCap x d).map u.val ∈ Metric.ball (0 : E4) 1 at hu
        simpa only [Metric.mem_ball,dist_zero_right] using hu
      have hpos : 0 < ballDefiner ((sourceCap x d).map u.val) := by
        rw [ballDefiner,real_inner_self_eq_norm_sq]
        nlinarith [norm_nonneg ((sourceCap x d).map u.val)]
      rw [←hp,capSphereTimeMap_time x d _ hs] at hpos
      exact hpos
    let s : T := ⟨p.2.val,ht,p.2.property.2.trans_lt δ.property.2⟩
    refine ⟨p.1,s,p.2.property.2,Subtype.ext ((sourceCap x d).map.isEmbedding.injective ?_)⟩
    exact (outgoingPhysicalPost_nativeRead x d G (p.1,s)).trans hp
  · rintro ⟨θ,s,hs,he⟩
    rw [←he]
    exact ⟨(θ,⟨s.val,s.property.1.le,hs⟩),
      (outgoingPhysicalPost_nativeRead x d G (θ,s)).symm⟩

#print axioms outgoingClosedShell_isClosed
#print axioms outgoingClosedShell_iff
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OutgoingClosedShell
