import CT04NativeRelativePairBridge
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualXSamePointH4Injectivity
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

open CT04OriginalSignedCubeCallsite
open KnotHolonomy.Geometry.SurfaceLocalGeometry

open KnotHolonomy.ContractRevision20261029.ActualAmbientCoreTopology
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open CT01CurrentFixedClockSeamHomeomorph
open _root_.Topology









open _root_.Topology
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open CT01CurrentFixedClockSeamHomeomorph
open CT05CompactCutPair CT05OriginalWPairIso CT05ActualOpenRelativeSmall CT05NativeCompactChain CT05Packet
open CT04OriginalPointExcision CT04ActualCapAbsoluteDetection CT04CanonicalCapRelativeH4Excision
open CT04ActualOriginalWRegularPointInjection CT04ActualOriginalWAllPointInjection CT04NativeRelativePairBridge
open CT04ActualInteriorPunctureAvoidance

section OpenEmbedding
variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [CompactSpace A] [T2Space B]

/-- A continuous embedding of a compact space, restricted to the preimage
of any genuine open subset of its range, is an open embedding into the
unchanged ambient recipient. -/
theorem isOpenEmbedding_of_open_subset_of_range (f : C(A,B)) (hf : Injective f)
    (S : Set B) (ho : IsOpen S) (hS : S ⊆ range f) :
    IsOpenEmbedding (fun y : (f ⁻¹' S : Set A) => f y.val) := by
  let er := (f.continuous.isClosedEmbedding hf).isEmbedding.toHomeomorph
  let i : C(↥S,↥(range f)) :=
    ⟨fun z => ⟨z.val,hS z.property⟩,continuous_subtype_val.subtype_mk _⟩
  let r : C(↥S,A) := (er.symm : C(↥(range f),A)).comp i
  have hr (z : S) : f (r z) = z.val :=
    congrArg Subtype.val (er.apply_symm_apply (i z))
  have hrS (z : S) : r z ∈ (f ⁻¹' S : Set A) := by
    change f (r z) ∈ S
    rw [hr z]
    exact z.property
  let j : (f ⁻¹' S : Set A) ≃ₜ S :=
    { toFun := fun z => ⟨f z.val,z.property⟩
      invFun := fun z => ⟨r z,hrS z⟩
      left_inv := fun z => Subtype.ext (hf (hr ⟨f z.val,z.property⟩))
      right_inv := fun z => Subtype.ext (hr z)
      continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk
        (fun z : (f ⁻¹' S : Set A) => z.property)
      continuous_invFun := r.continuous.subtype_mk hrS }
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap
    (f.continuous.comp continuous_subtype_val) (hf.comp Subtype.val_injective)
    (ho.isOpenMap_subtype_val.comp j.isOpenMap)
end OpenEmbedding

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "X" => ActualTwoCapAttachment x d G
local notation "W" => GlobalBlowup d.disk
local notation "J" => AmbientBoundary d.disk
local notation "U" => ambientRetainedOpen x d G
local notation "V" => ambientCapsOpen x d G
local notation "P" => capAttachmentOriginalPiece x d G

/-- Exactly the existing canonical CT05 map on total spaces. -/
def actualCT04CanonicalPaddedPointMap (K : CT01Data x d G) :
    let := actualAmbientTopology x d G
    C(W,X) := by
  let := actualAmbientTopology x d G
  exact (TopPair.Hom.fst (actualCT05Data x d G K).relativeExcision).hom

private theorem actualPad_formula (K : CT01Data x d G) (p : W) :
    let := actualAmbientTopology x d G
    actualCT04CanonicalPaddedPointMap x d G K p =
      ((ct01CurrentRetainedOpenCoreInclusion x d G K.clock)
        (originalWPositiveCutHomeomorph x d G K.clock p)).val := by
  rfl

private theorem actualPad_maps_boundary (K : CT01Data x d G) :
    let := actualAmbientTopology x d G
    MapsTo (actualCT04CanonicalPaddedPointMap x d G K) J V := by
  let := actualAmbientTopology x d G
  change MapsTo (actualCT04CanonicalPaddedPointMap x d G K) J V
  intro z hz
  let F := (actualCT05Data x d G K).relativeExcision
  let v : ↥V := TopPair.Hom.snd F ⟨z,hz⟩
  have e : v.val = actualCT04CanonicalPaddedPointMap x d G K z :=
    TopPair.Hom.w_apply F ⟨z,hz⟩
  exact e ▸ v.property

private theorem actualPad_injective (K : CT01Data x d G) :
    let := actualAmbientTopology x d G
    Injective (actualCT04CanonicalPaddedPointMap x d G K) := by
  let := actualAmbientTopology x d G
  change Injective (actualCT04CanonicalPaddedPointMap x d G K)
  intro a b eq
  rw [actualPad_formula,actualPad_formula] at eq
  let e := originalWPositiveCutHomeomorph x d G K.clock
  let k := ct01CurrentRetainedOpenCoreInclusion x d G K.clock
  let c := ct01CurrentRetainedOpenChart x d G
  have h : k (e a) = k (e b) := Subtype.ext eq
  have ht (w : CT05Cut x d K.clock) : w.val ∈ (P : Set (Ambient d.disk)) := by
    have hw : actualAttachedTime d.disk w.val ≤ 2+K.clock.val := w.property
    exact hw.trans_lt (by linarith [K.clock.property.2])
  change c ⟨(e a).val,ht (e a)⟩ = c ⟨(e b).val,ht (e b)⟩ at h
  have hv : (e a).val = (e b).val :=
    congrArg (fun w : ↥(P : Set (Ambient d.disk)) => w.val) (c.injective h)
  exact e.injective (Subtype.ext hv)

/-- The original target jW(q) is held fixed. The canonical positive padding
need not fix the source q, so recover its unique genuine interior preimage. -/
theorem actual_CT04_canonical_padding_point_preimage (K : CT01Data x d G) (q : W) :
    let := actualAmbientTopology x d G
    ∃ q' : W, actualCT04CanonicalPaddedPointMap x d G K q' = actualCT09WInX x d G q := by
  let := actualAmbientTopology x d G
  dsimp only
  let e := originalWPositiveCutHomeomorph x d G K.clock
  let p : CT05Cut x d K.clock := ⟨ambientCore d.disk q,by
    change (0:ℝ) ≤ 2+K.clock.val
    linarith [K.clock.property.1]⟩
  refine ⟨e.symm p,?_⟩
  rw [actualPad_formula]
  change ((ct01CurrentRetainedOpenCoreInclusion x d G K.clock) (e (e.symm p))).val = _
  rw [e.apply_symm_apply]
  rfl

/-- Genuine same-point integral absolute H4 injectivity on the original
closed X. It preserves the unchanged target jW(q), the actual canonical
CT05 cap pair and clock, and all original relative coefficients. -/
theorem actual_CT04_X_same_point_H4_injective (K : CT01Data x d G) (q : W)
    (hq : q ∉ (J : Set W)) :
    let := actualAmbientTopology x d G
    Injective (integralAbsoluteToRelative 4 ({actualCT09WInX x d G q}:Set X)ᶜ) := by
  let := actualAmbientTopology x d G
  change Injective (integralAbsoluteToRelative 4 ({actualCT09WInX x d G q}:Set X)ᶜ)
  let : CompactSpace W := globalBlowup_compactSpace d.disk
  let : T2Space X := actualTwoCapAttachment_t2Space x d G
  let pad := actualCT04CanonicalPaddedPointMap x d G K
  have pinj : Injective pad := actualPad_injective x d G K
  obtain ⟨q',eq⟩ := actual_CT04_canonical_padding_point_preimage x d G K q
  have hq'V : pad q' ∉ V := by
    change actualCT04CanonicalPaddedPointMap x d G K q' ∉ V
    rw [eq]
    exact actual_CT04_caps_avoid_literal_interior_core x d G q hq
  have hb : MapsTo pad J V := actualPad_maps_boundary x d G K
  have hq' : q' ∉ J := fun h => hq'V (hb h)
  let A : Set X := ({pad q'}:Set X)ᶜ
  let hV : MapsTo (ContinuousMap.id X) V A := fun z hz h => hq'V (h ▸ hz)
  let hW := originalWBoundaryPointMaps d.disk q' hq'
  have hp : MapsTo pad ({q'}:Set W)ᶜ A := by
    intro z hz eq'
    exact hz (pinj eq')
  let core : Set X := range (fun z : ↥((J:Set W)ᶜ) => actualCT09WInX x d G z.val)
  have oc : IsOpen core := (actual_CT04_retained_W_interior_openEmbedding x d G).isOpen_range
  have sc : core ⊆ range pad := by
    rintro _ ⟨z,rfl⟩
    exact actual_CT04_canonical_padding_point_preimage x d G K z.val
  have qcore : pad q' ∈ core := by
    change actualCT04CanonicalPaddedPointMap x d G K q' ∈ core
    rw [eq]
    exact ⟨⟨q,hq⟩,rfl⟩
  let S : Set W := pad ⁻¹' core
  have hS : IsOpen S := oc.preimage pad.continuous
  let eOpen : IsOpenEmbedding (fun w : S => pad w.val) :=
    isOpenEmbedding_of_open_subset_of_range pad pinj core oc sc
  let e := pointGermOfOpenRestriction pad S hS eOpen q'
  have eQ : q' ∈ e.source := qcore
  have ep := actualPointMap_eq_germ 4 e pad q' eQ (fun _ _ => rfl) hp
  have jp : Injective (integralRelativeHomologyMap 4 pad hp) :=
    ep ▸ (integralLocalHomologyOpenPartialHomeomorphIso 4 e q' eQ).toLinearEquiv.injective
  let F := (actualCT05Data x d G K).relativeExcision
  have eqF : TopPair.ofSubsetMap (TopCat.ofHom pad) hb = F := by
    apply TopPair.hom_ext_of_fst
    rfl
  have hF : IsIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap (TopCat.ofHom pad) hb)
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 4) := by
    rw [eqF]
    exact actual_CT04_canonical_cap_relative_h4_excision x d G K
  let t := integralRelativeHomologyMap 4 pad hb
  let c := integralRelativeHomologyMap 4 (ContinuousMap.id X) hV
  let w := integralRelativeHomologyMap 4 (ContinuousMap.id W) hW
  let j := integralRelativeHomologyMap 4 pad hp
  have hSurj : Surjective t := (integralRelativeMap_bijective_of_TopPair_isIso 4 pad hb hF).surjective
  have hwj : Injective w :=
    actual_CT04_original_W_any_point_restriction_injective d.disk q' hq'
  have nat : c.comp t = j.comp w := by
    change (integralRelativeHomologyMap 4 (ContinuousMap.id X) hV).comp
      (integralRelativeHomologyMap 4 pad hb) =
      (integralRelativeHomologyMap 4 pad hp).comp
        (integralRelativeHomologyMap 4 (ContinuousMap.id W) hW)
    rw [← integralRelativeHomologyMap_comp,← integralRelativeHomologyMap_comp]
    rfl
  have hiC : Injective c := by
    intro u v huv
    obtain ⟨u',rfl⟩ := hSurj u
    obtain ⟨v',rfl⟩ := hSurj v
    have eqj : j (w u') = j (w v') :=
      (DFunLike.congr_fun nat u').symm.trans (huv.trans (DFunLike.congr_fun nat v'))
    exact congrArg t (hwj (jp eqj))
  have hA : Injective (integralAbsoluteToRelative 4 A) := by
    have f := integralAbsoluteToRelative_natural 4 (ContinuousMap.id X) hV
    rw [integralSingularHomologyMap_id, LinearMap.comp_id] at f
    rw [f]
    exact hiC.comp (actual_CT04_absolute_into_actual_caps_injective x d G)
  change Injective (integralAbsoluteToRelative 4 ({actualCT04CanonicalPaddedPointMap x d G K q'}:Set X)ᶜ) at hA
  rw [eq] at hA
  exact hA

#print axioms isOpenEmbedding_of_open_subset_of_range
#print axioms actual_CT04_canonical_padding_point_preimage
#print axioms actual_CT04_X_same_point_H4_injective
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualXSamePointH4Injectivity
