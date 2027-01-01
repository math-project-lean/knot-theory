import CT01OutgoingCutClamp
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OutgoingCutHomotopy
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
local notation "J" => unitInterval
open scoped unitInterval
open CT01OutgoingCutClamp

private def endpointClock (t s : T) : T :=
  ⟨max s.val t.val,s.property.1.trans_le (le_max_left _ _),max_lt s.property.2 t.property.2⟩

private def stepClock (t : T) (a : J) (s : T) : T := by
  let k := endpointClock x d t s
  refine ⟨(1-a.val)*s.val+a.val*k.val,?_⟩
  exact (convex_Ioo (0:ℝ) (capAttachmentWidth x d)) s.property k.property
    (sub_nonneg.mpr a.property.2) a.property.1 (by ring)

private theorem stepClock_continuous (t : T) :
    Continuous (fun q : J × T => stepClock x d t q.1 q.2) := by
  let hA : Continuous (fun q : J × T => q.1.val) := continuous_subtype_val.comp continuous_fst
  let hS : Continuous (fun q : J × T => q.2.val) := continuous_subtype_val.comp continuous_snd
  exact (((continuous_const.sub hA).mul hS).add
    (hA.mul (hS.max continuous_const))).subtype_mk _

private def collarStep (t : T) (a : J) (u : U) : O :=
  (F (((F).symm u).1, stepClock x d t a ((F).symm u).2)).val

private theorem collarStep_continuous (t : T) :
    Continuous (fun q : J × U => collarStep x d G t q.1 q.2) :=
  continuous_subtype_val.comp ((F).continuous.comp
    ((continuous_fst.comp ((F).symm.continuous.comp continuous_snd)).prodMk
      ((stepClock_continuous x d t).comp
        (continuous_fst.prodMk (continuous_snd.comp ((F).symm.continuous.comp continuous_snd))))))

private theorem collarStep_fixed (t : T) (a : J) (u : U)
    (h : t.val ≤ ((F).symm u).2.val) : collarStep x d G t a u = u.val := by
  have he : stepClock x d t a ((F).symm u).2 = ((F).symm u).2 := by
    apply Subtype.ext
    change (1-a.val)*((F).symm u).2.val+a.val*max ((F).symm u).2.val t.val = _
    rw [max_eq_left h]
    ring
  unfold collarStep
  rw [he]
  exact congrArg Subtype.val ((F).apply_symm_apply u)

private def stepValue (t : T) (q : J × O) : O := by
  classical
  exact if h : q.2 ∈ U then collarStep x d G t q.1 ⟨q.2,h⟩ else q.2

private theorem stepValue_continuous (t : T) : Continuous (stepValue x d G t) := by
  let δ : T := ⟨(t.val + capAttachmentWidth x d) / 2,
    by linarith [t.property.1,t.property.2], by linarith [t.property.2]⟩
  have hδ : t.val < δ.val := by change _ < (_ + _) / 2; linarith [t.property.2]
  let A : Set (J × O) := Prod.snd ⁻¹' (U : Set O)
  let B : Set (J × O) := Prod.snd ⁻¹' (outgoingClosedShell x d δ)ᶜ
  have hA : IsOpen A := (U).isOpen.preimage continuous_snd
  have hB : IsOpen B := (outgoingClosedShell_isClosed x d δ).isOpen_compl.preimage continuous_snd
  have hU : ContinuousOn (stepValue x d G t) A := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let h : A → J × U := fun u => (u.val.1,⟨u.val.2,u.property⟩)
    have hh : Continuous h := (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    have he : (fun u : A => stepValue x d G t u.val) =
        (fun q : J × U => collarStep x d G t q.1 q.2) ∘ h := by
      funext u
      have hu : u.val.2 ∈ U := u.property
      simp only [stepValue,dite_eq_left hu,Function.comp_apply,h]
    change Continuous (fun u : A => stepValue x d G t u.val)
    rw [he]
    exact (collarStep_continuous x d G t).comp hh
  have hVeq : ∀ q : J × O, q ∈ B → stepValue x d G t q = q.2 := by
    intro q hb
    unfold stepValue
    split
    · rename_i hu
      apply collarStep_fixed x d G
      by_contra! hlt
      apply hb
      let v := (F).symm (⟨q.2,hu⟩ : U)
      exact (outgoingClosedShell_iff x d G δ q.2).mpr
        ⟨v.1,v.2,(hlt.trans hδ).le,congrArg Subtype.val ((F).apply_symm_apply _)⟩
    · rfl
  have hV : ContinuousOn (stepValue x d G t) B :=
    continuous_snd.continuousOn.congr (fun q hq => hVeq q hq)
  apply continuous_iff_continuousAt.mpr
  intro q
  by_cases hb : q.2 ∈ outgoingClosedShell x d δ
  · obtain ⟨θ,s,_,he⟩ := (outgoingClosedShell_iff x d G δ q.2).mp hb
    have hu : q.2 ∈ U := by rw [←he]; exact (F (θ,s)).property
    exact (hU q hu).continuousAt (hA.mem_nhds hu)
  · have hq : q ∈ B := hb
    exact (hV q hq).continuousAt (hB.mem_nhds hq)

/-- Literal homotopy of the original 2D outgoing cap, not ambient radial motion. -/
def outgoingCutHomotopy (t : T) : C(J × O,O) :=
  ⟨stepValue x d G t,stepValue_continuous x d G t⟩

theorem outgoingCutHomotopy_zero (t : T) (u : O) :
    outgoingCutHomotopy x d G t (0,u) = u := by
  change stepValue x d G t (0,u) = u
  unfold stepValue
  split
  · rename_i hu
    let q := (F).symm (⟨u,hu⟩ : U)
    have he : stepClock x d t 0 q.2 = q.2 := by
      apply Subtype.ext
      change (1-(0:ℝ))*q.2.val+0*max q.2.val t.val = q.2.val
      ring
    change (F (q.1,stepClock x d t 0 q.2)).val = u
    rw [he]
    exact congrArg Subtype.val ((F).apply_symm_apply _)
  · rfl

theorem outgoingCutHomotopy_one (t : T) (u : O) :
    outgoingCutHomotopy x d G t (1,u) = (outgoingCutClamp x d G t u).val := by
  classical
  change stepValue x d G t (1,u) =
    (if h : u ∈ U then
      (F (((F).symm ⟨u,h⟩).1, endpointClock x d t ((F).symm ⟨u,h⟩).2)).val else u)
  by_cases hu : u ∈ U
  · simp only [stepValue,dite_eq_left hu]
    let q := (F).symm (⟨u,hu⟩ : U)
    have he : stepClock x d t 1 q.2 = endpointClock x d t q.2 := by
      apply Subtype.ext
      change (1-(1:ℝ))*q.2.val+1*max q.2.val t.val = _
      change _ = max q.2.val t.val
      ring
    change (F (q.1,stepClock x d t 1 q.2)).val = _
    rw [he]
  · simp only [stepValue,dite_eq_right hu]

theorem outgoingCutHomotopy_fixed (t : T) (a : J) (u : K t) :
    outgoingCutHomotopy x d G t (a,u.val) = u.val := by
  change stepValue x d G t (a,u.val) = u.val
  unfold stepValue
  split
  · rename_i hu
    apply collarStep_fixed x d G
    let q := (F).symm (⟨u.val,hu⟩ : U)
    apply (outgoingAtCutCapDomain_collar_iff x d G q.1 q.2 t).mp
    have he : (F (q.1,q.2)).val = u.val := congrArg Subtype.val ((F).apply_symm_apply _)
    rw [he]
    exact u.property
  · rfl

theorem outgoingCutHomotopy_fixes_seam (t : T) (a : J) (θ : Circle) :
    outgoingCutHomotopy x d G t (a,(F (θ,t)).val) = (F (θ,t)).val :=
  outgoingCutHomotopy_fixed x d G t a (outgoingAtCutCapSeam x d G t θ)

#print axioms outgoingCutHomotopy_zero
#print axioms outgoingCutHomotopy_one
#print axioms outgoingCutHomotopy_fixed
#print axioms outgoingCutHomotopy_fixes_seam
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OutgoingCutHomotopy
