import CT04ActualInteriorPunctureAvoidance
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualPuncturedChainReadback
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

open CT04ActualInteriorPunctureAvoidance CT04ActualAmbientChainClosure

private theorem push_comp {A B Q : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace Q] (f : C(A,B)) (g : C(B,Q)) (i : ℕ) (z : (chains A).X i) :
    (push (g.comp f)).f i z = (push g).f i ((push f).f i z) :=
  ConcreteCategory.congr_hom (congrArg (fun k => k.f i) (integralSingularChainMap_comp f g)) z

private theorem push_d {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A,B)) (i j : ℕ) (z : (chains A).X i) :
    (chains B).d i j ((push f).f i z) = (push f).f j ((chains A).d i j z) :=
  ConcreteCategory.congr_hom ((push f).comm i j) z

/-- Use the actual same boundary chain and literal cap fill. Form the
canonical θ prism in the given puncture first, then post that same prism
to the true X. Consequently the two corrections vanish modulo the puncture. -/
theorem actual_CT04_signed_closure_punctured_corrections
    (D : EndpointIndexContracts.TopologyData d.disk)
    (hz : AmbientFundamentalCycle d.disk D.ambientCycle) (t : T)
    (q : W) (hq : q ∉ (J : Set W)) :
    let := actualAmbientTopology x d G
    let jW := actualCT09WInX x d G
    let Q := ({jW q} : Set X)ᶜ
    ∃ (e : (chains J).X 3) (c : C(J,↥V)) (B : (chains ↥V).X 4)
        (P Z : (chains X).X 4),
      (push (singularSubspaceInclusion (J : Set W))).f 3 e =
        (chains W).d 4 3 D.ambientCycle ∧
      (singularSubspaceInclusion V).comp c = actualCT09PositiveBoundaryInX x d G t ∧
      (chains ↥V).d 4 3 B = (push c).f 3 e ∧
      (chains X).d 4 3 P =
        (push (actualCT09PositiveBoundaryInX x d G t)).f 3 e -
          (push (jW.comp (singularSubspaceInclusion (J : Set W)))).f 3 e ∧
      Z = (push jW).f 4 D.ambientCycle + P - (push (singularSubspaceInclusion V)).f 4 B ∧
      (chains X).d 4 3 Z = 0 ∧
      SupportedIn 4 Q (Z - (push jW).f 4 D.ambientCycle) := by
  let := actualAmbientTopology x d G
  intro _ jW Q
  let j := singularSubspaceInclusion (J : Set W)
  let jV := singularSubspaceInclusion V
  let jQ := singularSubspaceInclusion Q
  let zp := actualCT09PositiveBoundaryInX x d G t
  let zm := jW.comp j
  obtain ⟨e,c,B,_,_,he,dE,hc,hB,_,_,_⟩ :=
    actual_CT04_original_ambient_four_chain_closes x d G D hz t
  obtain ⟨H,h0,h1⟩ := actual_CT04_actual_boundary_restriction_avoids_literal_interior x d G t q hq
  let f₀ : C(J,↥Q) := H.comp (ContinuousMap.prodMk (ContinuousMap.const J 0) (ContinuousMap.id J))
  let f₁ : C(J,↥Q) := H.comp (ContinuousMap.prodMk (ContinuousMap.const J 1) (ContinuousMap.id J))
  have hf0 : jQ.comp f₀ = zp := ContinuousMap.ext h0
  have hf1 : jQ.comp f₁ = zm := ContinuousMap.ext h1
  let F : TopCat.Homotopy (TopCat.ofHom f₀) (TopCat.ofHom f₁) :=
    { toContinuousMap := H
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl }
  let L := F.singularChainComplexFunctorObjMap (ModuleCat.of ℤ (ULift.{0} ℤ))
  have hh := L.comm 3
  rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel 3 2 from rfl),
    prevD_eq _ (show (ComplexShape.down ℕ).Rel 4 3 from rfl)] at hh
  have hP := ConcreteCategory.congr_hom hh e
  let p := (L.hom 3 4) e
  change (push f₀).f 3 e = (L.hom 2 3) ((chains J).d 3 2 e) +
    (chains ↥Q).d 4 3 p + (push f₁).f 3 e at hP
  rw [dE,map_zero,zero_add] at hP
  have pe : (chains ↥Q).d 4 3 p = (push f₀).f 3 e - (push f₁).f 3 e := by
    rw [hP]
    abel
  let P := (push jQ).f 4 p
  have hPP : (chains X).d 4 3 P = (push zp).f 3 e - (push zm).f 3 e := by
    rw [push_d jQ 4 3,pe]
    change ((push jQ).f 3).hom (_ - _) = _
    rw [map_sub]
    change (push jQ).f 3 ((push f₀).f 3 e) - (push jQ).f 3 ((push f₁).f 3 e) = _
    rw [← push_comp f₀ jQ,← push_comp f₁ jQ,hf0,hf1]
  let Z := (push jW).f 4 D.ambientCycle + P - (push jV).f 4 B
  refine ⟨e,c,B,P,Z,he,hc,hB,hPP,rfl,?_,?_⟩
  · change ((chains X).d 4 3).hom (_ + _ - _) = 0
    rw [map_sub,map_add]
    change (chains X).d 4 3 ((push jW).f 4 D.ambientCycle) + (chains X).d 4 3 P -
      (chains X).d 4 3 ((push jV).f 4 B) = 0
    rw [push_d jW 4 3,push_d jV 4 3,hPP,hB,← he,← push_comp j jW,← push_comp c jV]
    change (push zm).f 3 e + ((push zp).f 3 e - (push zm).f 3 e) -
      (push ((singularSubspaceInclusion V).comp c)).f 3 e = 0
    rw [hc]
    change (push zm).f 3 e + ((push zp).f 3 e - (push zm).f 3 e) - (push zp).f 3 e = 0
    abel
  · have vv : V ⊆ Q := by
      intro y hy eq
      apply actual_CT04_caps_avoid_literal_interior_core x d G q hq
      exact (show y = jW q from eq) ▸ hy
    let jVQ : C(↥V,↥Q) := ContinuousMap.inclusion vv
    refine ⟨p - (push jVQ).f 4 B,?_⟩
    change ((push jQ).f 4).hom (_ - _) = _
    rw [map_sub]
    change P - (push jQ).f 4 ((push jVQ).f 4 B) = Z - (push jW).f 4 D.ambientCycle
    rw [← push_comp jVQ jQ]
    have ex : jQ.comp jVQ = jV := rfl
    rw [ex]
    dsimp only [Z]
    abel

/-- Transport the precise original local comparison to the same actual X
puncture (hLocal can be the literal same signed cube from hz.2). The closed
chain is the corrected chain just constructed, not merely its W restriction. -/
theorem actual_CT04_signed_local_readback_transport
    (D : EndpointIndexContracts.TopologyData d.disk)
    (hz : AmbientFundamentalCycle d.disk D.ambientCycle) (t : T)
    (q : W) (hq : q ∉ (J : Set W)) (m : (chains W).X 4)
    (hLocal : HomologousModulo 4 ({q} : Set W)ᶜ D.ambientCycle m) :
    let := actualAmbientTopology x d G
    let jW := actualCT09WInX x d G
    ∃ Z : (chains X).X 4, (chains X).d 4 3 Z = 0 ∧
      HomologousModulo 4 ({jW q} : Set X)ᶜ Z ((push jW).f 4 m) := by
  let := actualAmbientTopology x d G
  intro _ jW
  let Q := ({jW q} : Set X)ᶜ
  let QW := ({q} : Set W)ᶜ
  let jQ := singularSubspaceInclusion Q
  let jQW := singularSubspaceInclusion QW
  let i := actual_CT01_retained_W_inclusion x d G
  let k := actual_CT01_retained_W_collapse x d G
  have kl (p : W) : k (i p) = p := by
    change actual_CT01_retained_W_collapse x d G (E ⟨ambientCore d.disk p,_⟩) = p
    simp only [actual_CT01_retained_W_collapse,ContinuousMap.comp_apply,
      ContinuousMap.coe_mk,Homeomorph.symm_apply_apply]
    rfl
  have inj : Function.Injective jW := by
    intro p p' hp
    have h : i p = i p' := Subtype.ext hp
    exact (kl p).symm.trans ((congrArg k h).trans (kl p'))
  have hx (p : ↥QW) : jW p.val ∈ Q := by
    intro e
    exact p.property (inj e)
  let g : C(↥QW,↥Q) := ⟨fun p => ⟨jW p.val,hx p⟩,
    (jW.continuous.comp continuous_subtype_val).subtype_mk hx⟩
  obtain ⟨_,_,_,_,Z,_,_,_,_,_,close,support⟩ :=
    actual_CT04_signed_closure_punctured_corrections x d G D hz t q hq
  obtain ⟨b,e⟩ := hLocal
  obtain ⟨u,hu⟩ := e
  obtain ⟨v,hv⟩ := support
  refine ⟨Z,close,(push jW).f 5 b,v + (push g).f 4 u,?_⟩
  change (push jQW).f 4 u = D.ambientCycle - m - (chains W).d 5 4 b at hu
  change (push jQ).f 4 v = Z - (push jW).f 4 D.ambientCycle at hv
  change ((push jQ).f 4).hom (_ + _) = _
  rw [map_add]
  change (push jQ).f 4 v + (push jQ).f 4 ((push g).f 4 u) =
    Z - (push jW).f 4 m - (chains X).d 5 4 ((push jW).f 5 b)
  have hm : jQ.comp g = jW.comp jQW := rfl
  rw [hv,← push_comp g jQ,hm,push_comp jQW jW,hu,push_d jW 5 4]
  change _ + ((push jW).f 4).hom (_ - _ - _) = _
  rw [map_sub,map_sub]
  abel

#print axioms actual_CT04_signed_closure_punctured_corrections
#print axioms actual_CT04_signed_local_readback_transport
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualPuncturedChainReadback
