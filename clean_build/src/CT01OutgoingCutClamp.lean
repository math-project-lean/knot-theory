import CT01OutgoingClosedShell
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OutgoingCutClamp
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open KnotHolonomy.Unknotting.KnotType
open GP031045V2 GP031049 GP031050 GP031053 GP031055 GP031058
open CT01CurrentOutgoingPhysicalProductCollar CT01OutgoingFixedClockCapAvoidance
open CT01OutgoingCutShellReadback CT01OutgoingClosedShell
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "O" => outgoingParameterOpen x d
local notation "U" => outgoingMeetsRetained x d G
local notation "F" => ct01_current_outgoing_physical_collar_model x d G
local notation "K" => outgoingAtCutCapDomain x d G

private def floorClock (t s : T) : T :=
  ⟨max s.val t.val, s.property.1.trans_le (le_max_left _ _),
    max_lt s.property.2 t.property.2⟩

private theorem floorClock_continuous (t : T) : Continuous (floorClock x d t) :=
  (continuous_subtype_val.max continuous_const).subtype_mk _

private def collarClamp (t : T) (u : U) : O :=
  (F (((F).symm u).1, floorClock x d t ((F).symm u).2)).val

private theorem collarClamp_continuous (t : T) : Continuous (collarClamp x d G t) :=
  continuous_subtype_val.comp ((F).continuous.comp
    ((continuous_fst.comp (F).symm.continuous).prodMk
      ((floorClock_continuous x d t).comp (continuous_snd.comp (F).symm.continuous))))

private theorem collarClamp_fixed (t : T) (u : U)
    (h : t.val ≤ ((F).symm u).2.val) : collarClamp x d G t u = u.val := by
  have he : floorClock x d t ((F).symm u).2 = ((F).symm u).2 :=
    Subtype.ext (max_eq_left h)
  unfold collarClamp
  rw [he]
  exact congrArg Subtype.val ((F).apply_symm_apply u)

private def clampValue (t : T) (u : O) : O := by
  classical
  exact if h : u ∈ U then collarClamp x d G t ⟨u,h⟩ else u

private theorem clampValue_continuous (t : T) : Continuous (clampValue x d G t) := by
  let δ : T := ⟨(t.val + capAttachmentWidth x d) / 2,
    by linarith [t.property.1,t.property.2], by linarith [t.property.2]⟩
  have hδ : t.val < δ.val := by change _ < (_ + _) / 2; linarith [t.property.2]
  have hU : ContinuousOn (clampValue x d G t) (U : Set O) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have he : (fun u : U => clampValue x d G t u.val) = collarClamp x d G t := by
      funext u
      simp only [clampValue,dite_eq_left u.property]
    change Continuous (fun u : U => clampValue x d G t u.val)
    rw [he]
    exact collarClamp_continuous x d G t
  have hB : IsOpen (outgoingClosedShell x d δ)ᶜ :=
    (outgoingClosedShell_isClosed x d δ).isOpen_compl
  have hVeq : ∀ u : O, u ∉ outgoingClosedShell x d δ → clampValue x d G t u = u := by
    intro u hb
    unfold clampValue
    split
    · rename_i hu
      apply collarClamp_fixed x d G
      by_contra! hlt
      apply hb
      let q := (F).symm (⟨u,hu⟩ : U)
      exact (outgoingClosedShell_iff x d G δ u).mpr
        ⟨q.1,q.2,(hlt.trans hδ).le,congrArg Subtype.val ((F).apply_symm_apply _)⟩
    · rfl
  have hV : ContinuousOn (clampValue x d G t) (outgoingClosedShell x d δ)ᶜ :=
    continuous_id.continuousOn.congr (fun u hu => hVeq u hu)
  apply continuous_iff_continuousAt.mpr
  intro u
  by_cases hb : u ∈ outgoingClosedShell x d δ
  · obtain ⟨θ,s,_,he⟩ := (outgoingClosedShell_iff x d G δ u).mp hb
    have hu : u ∈ U := by
      rw [←he]
      exact (F (θ,s)).property
    exact (hU u hu).continuousAt ((U).isOpen.mem_nhds hu)
  · exact (hV u hb).continuousAt (hB.mem_nhds hb)

private theorem clampValue_mem_core (t : T) (u : O) : clampValue x d G t u ∈ K t := by
  unfold clampValue
  split
  · rename_i hu
    let q := (F).symm (⟨u,hu⟩ : U)
    exact (outgoingAtCutCapDomain_collar_iff x d G q.1 (floorClock x d t q.2) t).mpr
      (le_max_right _ _)
  · rename_i hu
    by_contra hn
    obtain ⟨θ,s,_,he⟩ := (outgoingAtCutCapDomain_complement_eq_low_shell x d G t u).mp hn
    apply hu
    rw [←he]
    exact (F (θ,s)).property

/-- Surface-preserving, supply-clock retraction with the exact physical
compact support, constructed without radial motion in the ambient ball. -/
def outgoingCutClamp (t : T) : C(O,K t) :=
  ⟨fun u => ⟨clampValue x d G t u,clampValue_mem_core x d G t u⟩,
    (clampValue_continuous x d G t).subtype_mk _⟩

theorem outgoingCutClamp_fixed (t : T) (u : K t) :
    outgoingCutClamp x d G t u.val = u := by
  apply Subtype.ext
  change clampValue x d G t u.val = u.val
  unfold clampValue
  split
  · rename_i hu
    apply collarClamp_fixed x d G
    let q := (F).symm (⟨u.val,hu⟩ : U)
    apply (outgoingAtCutCapDomain_collar_iff x d G q.1 q.2 t).mp
    have he : (F (q.1,q.2)).val = u.val := congrArg Subtype.val ((F).apply_symm_apply _)
    rw [he]
    exact u.property
  · rfl

theorem outgoingCutClamp_preserves_literal_seam (t : T) (θ : Circle) :
    outgoingCutClamp x d G t (F (θ,t)).val = outgoingAtCutCapSeam x d G t θ := by
  exact outgoingCutClamp_fixed x d G t (outgoingAtCutCapSeam x d G t θ)

#print axioms outgoingCutClamp
#print axioms outgoingCutClamp_fixed
#print axioms outgoingCutClamp_preserves_literal_seam
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OutgoingCutClamp
