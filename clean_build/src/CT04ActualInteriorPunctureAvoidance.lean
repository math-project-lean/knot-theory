import CT04ActualAmbientChainClosure
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualInteriorPunctureAvoidance
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualIncomingAttachment001 SourceOpenCollarGluing SourceTruncatedCollarGluing
open GP031045V2 GP031047 GP031048 GP031049 GP031050 GP031053 GP031055 GP031058
open CT01CurrentActualAmbientOpenCover CT01CurrentAmbientRetainedOpenSDR
open CT01OutgoingSameSeamSupportedChain CT01OutgoingCutSignedClosure
open CT01ActualIntegralWToClosedH2 CT09ActualPositiveCapEndpoint
open CategoryTheory.Limits
attribute [local instance] quotientTopology

open CT09SamePrismNaturality
open CT09ActualCapResidualBounds CT01LiteralRetainedW
open CT09SignedActualResidualPrism CT09ActualThetaClip CT09RetainedCappingBoundary
open CT09ActualPositiveCapEndpoint CT09ActualSignedSeamReadback CT09ActualBoundaryCancel
open CT09ExactHsCoreReadback CT01OriginalRetainedSignedSuppliers CT01OriginalRetainedCylinderRestriction
open CT01OriginalClockPrismLocalization CT01OriginalIncomingExactSeamFill
open EndpointIndexContracts

open CT09ActualPrismAbsoluteChain CT04ActualPositiveCapFilling
open CT01ActualOutgoingAbsCoordinate CT01LiteralIntegralRationalAbsolute
open KnotHolonomy.ContractRevision20261026 NativeActualOriginalSourceFundamentalCycle
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle
open KnotHolonomy.Handoff20261011.IntegralHurewiczCircle

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "X" => ActualTwoCapAttachment x d G
local notation "Y" => OriginalSigma x d G
local notation "V" => ambientCapsOpen x d G
local notation "U" => ambientRetainedOpen x d G
local notation "J" => AmbientBoundary d.disk
local notation "R" => originalSurfacePortion x d G
local notation "T" => capAttachmentTimeOpen x d
local notation "W" => GlobalBlowup d.disk
local notation "Out" => outgoingParameterOpen x d




open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
local notation "E" => ct01CurrentRetainedOpenChart x d G
local notation "M" => capAttachmentOriginalPiece x d G

private theorem collapse_core (q : W) :
    let := actualAmbientTopology x d G
    actual_CT01_retained_W_collapse x d G (actual_CT01_retained_W_inclusion x d G q) = q := by
  let := actualAmbientTopology x d G
  change actual_CT01_retained_W_collapse x d G
    (E ⟨ambientCore d.disk q,_⟩) = q
  simp only [actual_CT01_retained_W_collapse,ContinuousMap.comp_apply,
    ContinuousMap.coe_mk,Homeomorph.symm_apply_apply]
  rfl

/-- An unchanged genuine W interior point does not lie in the actual
two cap pieces, by the actual quotient overlap and native collapse. -/
theorem actual_CT04_caps_avoid_literal_interior_core (q : W)
    (hq : q ∉ (J : Set W)) :
    let := actualAmbientTopology x d G
    actualCT09WInX x d G q ∉ V := by
  let := actualAmbientTopology x d G
  let j := actualTwoCapOverlap x d G
  let E₀ := E
  let i := actual_CT01_retained_W_inclusion x d G
  let k := actual_CT01_retained_W_collapse x d G
  intro _ h
  obtain ⟨cap,eq⟩ := h
  have read : actualCT09WInX x d G q = rightInclusion j (E₀.symm (i q)) := by
    change (i q).val = (E₀ (E₀.symm (i q))).val
    rw [E₀.apply_symm_apply]
  rw [read] at eq
  obtain ⟨hs,he⟩ := (left_right_eq_iff j _ _).mp eq
  change cap ∈ j.source at hs
  have hS : cap ∈ range (actualTwoCapPoint x d) :=
    (actualTwoCapOverlap_source x d G) ▸ hs
  obtain ⟨p,rfl⟩ := hS
  have hr : E₀ (actualTwoCapOriginalPoint x d G p) = i q := by
    rw [← E₀.apply_symm_apply (i q)]
    apply congrArg E₀
    exact (actualTwoCapOverlap_on x d G p).symm.trans he
  have hq' : k (E₀ (actualTwoCapOriginalPoint x d G p)) = q :=
    (congrArg k hr).trans (collapse_core x d G q)
  rcases p with ⟨θ,t⟩ | ⟨θ,t⟩
  · have h₁ := (actual_CT01_W_two_arm_posted_seam x d G t θ).1
    exact hq ((h₁.symm.trans hq') ▸ (outerBoundary d.disk θ).property)
  · have h₁ := (actual_CT01_W_two_arm_posted_seam x d G t θ).2
    exact hq ((h₁.symm.trans hq') ▸ (innerBoundary d.disk θ).property)

/-- The very same literal θ trace, restricted to the original positive
selected boundary and posted to X, avoids every retained interior core
point. It factors continuously through that fixed puncture complement. -/
theorem actual_CT04_actual_boundary_restriction_avoids_literal_interior (t : T)
    (q : W) (hq : q ∉ (J : Set W)) :
    let := actualAmbientTopology x d G
    let aT := actualCT09PositiveRetainedBoundary x d G t
    let jU := singularSubspaceInclusion U
    let jW := actualCT09WInX x d G
    let jJ := singularSubspaceInclusion (J : Set W)
    ∃ (H : C(unitInterval × J,↥(({jW q} : Set X)ᶜ))),
      (∀ b,(H (0,b)).val = jU (aT b)) ∧
      (∀ b,(H (1,b)).val = jW (jJ b)) := by
  let := actualAmbientTopology x d G
  let aT := actualCT09PositiveRetainedBoundary x d G t
  let jU := singularSubspaceInclusion U
  let jW := actualCT09WInX x d G
  let jJ := singularSubspaceInclusion (J : Set W)
  let i := actual_CT01_retained_W_inclusion x d G
  let k := actual_CT01_retained_W_collapse x d G
  let E₀ := E
  obtain ⟨r,H,hr,h0,h1,hfix,htrace⟩ := actual_CT09_retained_W_common_theta_homotopy x d G
  have recover (u : unitInterval) (b : J) : k (H (u,aT b)) = b.val := by
    let s : EndTime := ⟨2+t.val,by
      change 0 ≤ (2:ℝ)+t.val
      linarith [t.property.1]⟩
    have hs : ambientEnd d.disk (b,s) ∈ (M : Set (Ambient d.disk)) := by
      change 2+t.val < (1+capAttachmentWidth x d)+1
      linarith [t.property.2]
    have eT : aT b = E₀ ⟨ambientEnd d.disk (b,s),hs⟩ := rfl
    let m := E₀.symm (H (u,aT b))
    let s' : EndTime := ⟨(1-u.val)*s.val,mul_nonneg (sub_nonneg.mpr u.property.2) s.property⟩
    have v : m.val = ambientEnd d.disk (b,s') := by
      change (E₀.symm (H (u,aT b))).val = _
      rw [eT]
      exact htrace u b s hs
    have hh : ambientEnd d.disk (b,s') ∈ (M : Set (Ambient d.disk)) := v ▸ m.property
    have ev : m = ⟨ambientEnd d.disk (b,s'),hh⟩ := Subtype.ext v
    have kk := actual_CT01_retained_W_end_model x d G b s' hh
    rw [← ev] at kk
    change k (E₀ (E₀.symm (H (u,aT b)))) = b.val at kk
    rwa [E₀.apply_symm_apply] at kk
  have eqEnd (b : J) : H (1,aT b) = i (jJ b) := by
    let s : EndTime := ⟨2+t.val,by
      change 0 ≤ (2:ℝ)+t.val
      linarith [t.property.1]⟩
    have hs : ambientEnd d.disk (b,s) ∈ (M : Set (Ambient d.disk)) := by
      change 2+t.val < (1+capAttachmentWidth x d)+1
      linarith [t.property.2]
    have eT : aT b = E₀ ⟨ambientEnd d.disk (b,s),hs⟩ := rfl
    apply E₀.symm.injective
    apply Subtype.ext
    rw [eT]
    have hh := htrace 1 b s hs
    change (E₀.symm (H (1,E₀ ⟨ambientEnd d.disk (b,s),hs⟩))).val =
      ambientEnd d.disk (b,⟨(1-(1:ℝ))*s.val,_⟩) at hh
    change _ = (E₀.symm (E₀ ⟨ambientCore d.disk b.val,_⟩)).val
    rw [E₀.symm_apply_apply,hh]
    have hz : (⟨(1-(1:ℝ))*s.val,by change 0 ≤ (1-(1:ℝ))*s.val; simp⟩ : EndTime) =
      endTimeZero := Subtype.ext (by change (1-(1:ℝ))*s.val=0; simp)
    rw [hz]
    exact (core_eq_end_zero (AmbientBoundary d.disk) b).symm
  let F : C(unitInterval × J,X) := (jU.comp H).comp
    (ContinuousMap.fst.prodMk (aT.comp ContinuousMap.snd))
  have hn (z : unitInterval × J) : F z ∈ ({jW q} : Set X)ᶜ := by
    intro eq
    have eq' : H (z.1,aT z.2) = i q := Subtype.ext eq
    have ee := congrArg k eq'
    rw [recover,collapse_core x d G] at ee
    exact hq (ee ▸ z.2.property)
  refine ⟨⟨fun z => ⟨F z,hn z⟩, F.continuous.subtype_mk hn⟩,?_,?_⟩
  · intro b
    exact congrArg jU (h0 (aT b))
  · intro b
    exact congrArg jU (eqEnd b)

#print axioms actual_CT04_caps_avoid_literal_interior_core
#print axioms actual_CT04_actual_boundary_restriction_avoids_literal_interior
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualInteriorPunctureAvoidance
