import CT04ActualOriginalXGP02CertifiedPositive
noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option quotPrecheck false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04FrozenWitnessExport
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





open KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass
open KnotHolonomy.ContractRevision20261027.NativeActualRelativeFourChainRepresentatives
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientInteriorCharts
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBall
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientClassNormalization
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientChartRegularComparison
open CT04PhysicalCubeCarrierTransport CT04ActualPhysicalFrozenCube
open CT04OriginalPointExcision CT04ActualXSamePointH4Injectivity CT04ActualSamePointAbsoluteCalibration
open CT04ActualOriginalWRegularPointInjection CT04ActualOriginalWAllPointInjection
open CT04OriginalCubeNativePrimitive CT04SharedLocalAndRelativePrimal
open CT05Packet CT06NativeCapHomology CT06OriginalCapNaturality CT06OriginalFrontCap24
open KnotHolonomy.Unknotting.KnotType


open CT04ActualPhysicalSamePrimal CT04OriginalAmbientAbsoluteLift CT04NativeRelativePairBridge
open KnotHolonomy.ContractRevision20261026.NativeActualBoundaryCapHomology

section Matching
variable {Y : Type} [TopologicalSpace Y]
private abbrev compare (A : Set Y) :=
    HomologicalComplex.homologyMap (exactIntegralSubsetPairChainComparison A).hom 4

private theorem compare_class_literal (A : Set Y) (z : (chains Y).X 4)
    (hz : SupportedIn 3 A ((chains Y).d 4 3 z))
    (u : TopRep ℤ (TopPair.ofSubset (X := TopCat.of Y) A)) (hu : u.val =
      ((TopPair.ofSubset (X := TopCat.of Y) A).singularChainComplexπ (coef ℤ)).f 4 z) :
    (compare A).hom (originalRelativeFourClass A z hz) =
      moduleHomologyClass (SCtop ℤ (TopPair.ofSubset (X := TopCat.of Y) A)) u := by
  let Q := integralRelativeChains A
  let R := (TopPair.ofSubset (X := TopCat.of Y) A).singularChainComplex (coef ℤ)
  let P : chains Y ⟶ Q := (integralRelativeChainSequence A).g
  let L := exactIntegralSubsetPairChainComparison A
  let H := HomologicalComplex.shortComplexFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 4
  let a : LinearMap.ker (Q.sc 4).g.hom :=
    ⟨(P.f 4).hom z, by
      have hp : (Q.d 4 3).hom ((P.f 4).hom z) =
          (P.f 3).hom ((chains Y).d 4 3 z) := ConcreteCategory.congr_hom (P.comm 4 3) z
      obtain ⟨w,ew⟩ := hz
      have hh : (P.f 3).hom ((push (singularSubspaceInclusion A)).f 3 w) = 0 :=
        ConcreteCategory.congr_hom
          (congrArg (fun k => HomologicalComplex.Hom.f k 3) (integralRelativeChainSequence A).zero) w
      change (Q.d 4 ((ComplexShape.down ℕ).next 4)).hom ((P.f 4).hom z)=0
      rw [ChainComplex.next_nat_succ 3]
      exact hp.trans ((congrArg (P.f 3).hom ew.symm).trans hh)⟩
  have eclass : moduleHomologyClass (Q.sc 4) a = originalRelativeFourClass A z hz := by
    rfl
  have e := moduleHomologyClass_map (H.map L.hom) a
  change (compare A).hom (moduleHomologyClass (Q.sc 4) a) =
    moduleHomologyClass (R.sc 4) (moduleCycleMap (H.map L.hom) a) at e
  rw [←eclass]
  refine e.trans (congrArg (moduleHomologyClass (R.sc 4)) ?_)
  apply Subtype.ext
  change (L.hom.f 4).hom ((P.f 4).hom z) = u.val
  exact (ConcreteCategory.congr_hom (congrArg
    (fun g => g.f 4) (exactIntegralSubsetPairChainComparison_proj A)) z).trans hu.symm

private theorem compare_map_commute {Z : Type} [TopologicalSpace Z]
    (f : C(Y,Z)) {A : Set Y} {B : Set Z} (hf : MapsTo f A B)
    (u : integralRelativeHomology 4 A) :
    (compare B).hom (integralRelativeHomologyMap 4 f hf u) =
      (topPush ℤ (TopPair.ofSubsetMap (TopCat.ofHom f) hf)).hom ((compare A).hom u) := by
  let H := HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 4
  have e := congrArg H.map (exactIntegralSubsetPairChainComparison_natural f hf)
  simp only [Functor.map_comp] at e
  exact ConcreteCategory.congr_hom e u

private theorem compare_injective (A : Set Y) : Function.Injective (compare A).hom :=
  ((HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 4).mapIso
    (exactIntegralSubsetPairChainComparison A)).toLinearEquiv.injective
end Matching

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "X" => ActualTwoCapAttachment x d G
local notation "W" => GlobalBlowup d.disk
local notation "V" => ambientCapsOpen x d G
local notation "J" => AmbientBoundary d.disk

open CT04ActualOriginalXGP02CertifiedPositive CT04ActualOriginalXGP02Positive
open CT04OriginalXComponentAnchor CT04ActualOriginalXNamedTop

/-- The existential is entered at the pre-erasure chain donor. These are
one and the same literal boundary, posting, base cap fill, prism and cycle. -/
def LiteralCT04Witnesses (K : CT01Data x d G) (D : EndpointIndexContracts.TopologyData d.disk) : Prop :=
    let := actualAmbientTopology x d G
    let := actualTwoCapAttachment_t2Space x d G
    let WP := originalWPair x d
    let XP := originalXCapsPair x d G
    ∃ (e : (chains J).X 3) (c : C(J,↥V)) (B : (chains ↥V).X 4)
      (P Z : (chains X).X 4) (hZ : (chains X).d 4 3 Z = 0) (w : TopRep ℤ WP) (u : TopRep ℤ XP),
      (push (singularSubspaceInclusion (J : Set W))).f 3 e = (chains W).d 4 3 D.ambientCycle ∧
      (singularSubspaceInclusion V).comp c = actualCT09PositiveBoundaryInX x d G K.clock ∧
      (chains ↥V).d 4 3 B = (push c).f 3 e ∧
      (chains X).d 4 3 P =
        (push (actualCT09PositiveBoundaryInX x d G K.clock)).f 3 e -
          (push ((actualCT09WInX x d G).comp (singularSubspaceInclusion (J : Set W)))).f 3 e ∧
      Z = (push (actualCT09WInX x d G)).f 4 D.ambientCycle + P -
        (push (singularSubspaceInclusion V)).f 4 B ∧
      w.val = (WP.singularChainComplexπ (coef ℤ)).f 4 D.ambientCycle ∧
      u.val = (XP.singularChainComplexπ (coef ℤ)).f 4 Z ∧
      (topPush ℤ (actualF x d G K)).hom (moduleHomologyClass (SCtop ℤ WP) w) =
        moduleHomologyClass (SCtop ℤ XP) u ∧
      actualClosedFourClass Z hZ = actual_CT04_original_ambient_absolute_lift x d G K ∧
      ∀ p : X, integralAbsoluteToRelative 4 ({p}:Set X)ᶜ (actualClosedFourClass Z hZ) =
        actualOriginalGP02PhysicalNativeMark x d G p

theorem actual_CT04_preserved_witnesses (K : CT01Data x d G)
    (D : EndpointIndexContracts.TopologyData d.disk) (hz : AmbientFundamentalCycle d.disk D.ambientCycle) :
    LiteralCT04Witnesses x d G K D := by
  let := actualAmbientTopology x d G
  let := actualTwoCapAttachment_t2Space x d G
  let p₀ : X := rightInclusion (actualTwoCapOverlap x d G)
    (capAttachmentOriginalPoint x d G (capAttachmentAnchor x d))
  obtain ⟨q,hq,_⟩ := actual_CT04_original_X_every_component_has_retained_interior x d G p₀
  have hb : q ∉ (J : Set W) :=
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint q).mp hq
  obtain ⟨a,r,g,_,_,_,_,hl⟩ := hz.2 q hq
  obtain ⟨e,c,B,P,Z,w,u,he,hc,hB,hP,hchain,hZ,hw,hu,_,hTop⟩ :=
    actual_CT04_one_primal_named_integral_hTop_and_local x d G K D hz q hb _ hl
  have hClose : SupportedIn 3 V ((chains X).d 4 3 Z) := by
    refine ⟨0,?_⟩
    rw [hZ]
    exact map_zero _
  have hD := actual_CT04_normalized_W_relative_class_eq_independent x d D hz q hq
  have hp := actual_CT04_literal_pad_maps_boundary x d G K
  have cw := compare_class_literal (J:Set W) D.ambientCycle hz.1 w hw
  have cu := compare_class_literal V Z hClose u hu
  have cn := compare_map_commute (actualCT04CanonicalPaddedPointMap x d G K) hp
    (actualOriginalAmbientRelativeFourClass d.disk)
  rw [← hD,cw,actual_CT04_literal_pad_pair_readback x d G K,hTop,← cu] at cn
  have c1 := compare_injective V cn
  rw [hD] at c1
  have hAbs := closed_class_point_readback V Z hZ hClose
  have hLift := (actual_CT04_original_ambient_absolute_lift_unique x d G K).2
    (actualClosedFourClass Z hZ) (hAbs.trans c1.symm)
  refine ⟨e,c,B,P,Z,hZ,w,u,he,hc,hB,hP,hchain,hw,hu,hTop,hLift,?_⟩
  intro p
  rw [hLift]
  exact actual_CT04_original_lift_certified_GP02_positive x d G K D hz p

/-- Same retained and prism chains, two literal fills of the actual cap
boundary. Their absolute classes agree by the actual support lemma. -/
theorem actual_CT04_preserved_literal_fill_independence :
    let := actualAmbientTopology x d G
    ∀ (F : (chains X).X 4) (B₀ B₁ : (chains ↥V).X 4)
      (h₀ : (chains X).d 4 3 (F - (push (singularSubspaceInclusion V)).f 4 B₀) = 0)
      (h₁ : (chains X).d 4 3 (F - (push (singularSubspaceInclusion V)).f 4 B₁) = 0),
      actualClosedFourClass (F - (push (singularSubspaceInclusion V)).f 4 B₀) h₀ =
        actualClosedFourClass (F - (push (singularSubspaceInclusion V)).f 4 B₁) h₁ := by
  let := actualAmbientTopology x d G
  dsimp only
  intro F B₀ B₁ h₀ h₁
  apply actual_CT04_fill_independence_in_actual_caps x d G
  refine ⟨B₁-B₀,?_⟩
  change ((push (singularSubspaceInclusion V)).f 4).hom (B₁-B₀) = _
  rw [map_sub]
  abel

/-- A new cap filling of the identical literal three-boundary automatically
gives a closed chain using the same retained/prism term; the two absolute
classes agree. No new closed-chain witness is requested from the caller. -/
theorem actual_CT04_replace_same_boundary_fill :
    let := actualAmbientTopology x d G
    ∀ (F : (chains X).X 4) (B₀ B₁ : (chains ↥V).X 4)
      (_hB : (chains ↥V).d 4 3 B₀ = (chains ↥V).d 4 3 B₁)
      (h₀ : (chains X).d 4 3 (F - (push (singularSubspaceInclusion V)).f 4 B₀) = 0),
      ∃ h₁ : (chains X).d 4 3 (F - (push (singularSubspaceInclusion V)).f 4 B₁) = 0,
        actualClosedFourClass (F - (push (singularSubspaceInclusion V)).f 4 B₀) h₀ =
          actualClosedFourClass (F - (push (singularSubspaceInclusion V)).f 4 B₁) h₁ := by
  let := actualAmbientTopology x d G
  dsimp only
  intro F B₀ B₁ hB h₀
  let j := push (singularSubspaceInclusion V)
  have hp₀ := ConcreteCategory.congr_hom (j.comm 4 3) B₀
  have hp₁ := ConcreteCategory.congr_hom (j.comm 4 3) B₁
  have equal : (chains X).d 4 3 (j.f 4 B₀) = (chains X).d 4 3 (j.f 4 B₁) :=
    hp₀.trans ((congrArg (j.f 3).hom hB).trans hp₁.symm)
  have h₁ : (chains X).d 4 3 (F - j.f 4 B₁) = 0 := by
    change ((chains X).d 4 3).hom (F - (j.f 4).hom B₁) = 0
    rw [map_sub,← equal,← map_sub]
    exact h₀
  exact ⟨h₁,actual_CT04_preserved_literal_fill_independence x d G F B₀ B₁ h₀ h₁⟩

/-- Proposed original row packet. On the exact given completion, its clock is
the canonical CT01 clock and its distinguished class is the original independent
absolute lift. No free homology label or additional orientation assumption. -/
structure CT04Data : Prop where
  witnesses : ∀ (D : EndpointIndexContracts.TopologyData d.disk),
    D.Conditions → LiteralCT04Witnesses x d G (actual_CT01Data x d G) D
  uniquePhysical : ∀ (D : EndpointIndexContracts.TopologyData d.disk), D.Conditions →
    let := actualAmbientTopology x d G
    let := actualTwoCapAttachment_t2Space x d G
    ∃! u : integralSingularHomology 4 X,
      ∀ p : X, integralAbsoluteToRelative 4 ({p}:Set X)ᶜ u =
        actualOriginalGP02PhysicalNativeMark x d G p
  fillIndependent :
    let := actualAmbientTopology x d G
    ∀ (F : (chains X).X 4) (B₀ B₁ : (chains ↥V).X 4)
      (h₀ : (chains X).d 4 3 (F - (push (singularSubspaceInclusion V)).f 4 B₀) = 0)
      (h₁ : (chains X).d 4 3 (F - (push (singularSubspaceInclusion V)).f 4 B₁) = 0),
      actualClosedFourClass (F - (push (singularSubspaceInclusion V)).f 4 B₀) h₀ =
        actualClosedFourClass (F - (push (singularSubspaceInclusion V)).f 4 B₁) h₁

theorem actual_CT04Data : CT04Data x d G where
  witnesses D hD :=
    actual_CT04_preserved_witnesses x d G (actual_CT01Data x d G) D hD.1
  uniquePhysical D hD :=
    actual_CT04_original_GP02_certified_fundamental_unique x d G (actual_CT01Data x d G) D hD.1
  fillIndependent := actual_CT04_preserved_literal_fill_independence x d G

#print axioms actual_CT04_preserved_witnesses
#print axioms actual_CT04_preserved_literal_fill_independence
#print axioms actual_CT04_replace_same_boundary_fill
#print axioms actual_CT04Data
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04FrozenWitnessExport

