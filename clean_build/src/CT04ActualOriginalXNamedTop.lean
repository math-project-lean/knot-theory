import CT04ActualPhysicalSamePrimal
import CT04OriginalAmbientAbsoluteLift
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualOriginalXNamedTop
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

/-- Any literal integral hTop on the same Z compares with the independent
original X lift; this step sees the actual native projections of D and Z. -/
theorem actual_CT04_same_primal_eq_independent_lift
    (K : CT01Data x d G) (D : EndpointIndexContracts.TopologyData d.disk)
    (hz : AmbientFundamentalCycle d.disk D.ambientCycle)
    (q : W) (hq : (𝓡∂ 4).IsInteriorPoint q) :
    let := actualAmbientTopology x d G
    let WP := originalWPair x d
    let XP := originalXCapsPair x d G
    ∃ (Z : (chains X).X 4) (hZ : (chains X).d 4 3 Z = 0) (w : TopRep ℤ WP) (u : TopRep ℤ XP),
      w.val = (WP.singularChainComplexπ (coef ℤ)).f 4 D.ambientCycle ∧
      u.val = (XP.singularChainComplexπ (coef ℤ)).f 4 Z ∧
      (topPush ℤ (actualF x d G K)).hom (moduleHomologyClass (SCtop ℤ WP) w) =
        moduleHomologyClass (SCtop ℤ XP) u ∧
      actualClosedFourClass Z hZ = actual_CT04_original_ambient_absolute_lift x d G K ∧
      integralAbsoluteToRelative 4 ({actualCT09WInX x d G q}:Set X)ᶜ
          (actualClosedFourClass Z hZ) = actualRetainedPositivePointMark x d G q hq := by
  let := actualAmbientTopology x d G
  obtain ⟨Z,hZ,w,u,hw,hu,hTop,hPoint,_⟩ :=
    actual_CT04_same_primal_has_original_positive_point_mark x d G K D hz q hq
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
  exact ⟨Z,hZ,w,u,hw,hu,hTop,hLift,hPoint⟩

/-- The independent X lift has the original physical positive point mark
at every true W interior point, including unchanged exceptional points. -/
theorem actual_CT04_independent_lift_positive_at_every_retained_point
    (K : CT01Data x d G) (D : EndpointIndexContracts.TopologyData d.disk)
    (hz : AmbientFundamentalCycle d.disk D.ambientCycle) :
    let := actualAmbientTopology x d G
    ∀ (q : W) (hq : (𝓡∂ 4).IsInteriorPoint q),
      integralAbsoluteToRelative 4 ({actualCT09WInX x d G q}:Set X)ᶜ
        (actual_CT04_original_ambient_absolute_lift x d G K) =
          actualRetainedPositivePointMark x d G q hq := by
  let := actualAmbientTopology x d G
  dsimp only
  intro q hq
  obtain ⟨_,_,_,_,_,_,_,eq,mark⟩ :=
    actual_CT04_same_primal_eq_independent_lift x d G K D hz q hq
  rw [←eq]
  exact mark



open CT04ActualCapAbsoluteDetection

/-- Different actual cap fillings yield the same absolute class whenever
their literal closed chains differ by a chain in the actual cap union.
This uses H4 of those caps, not a statement about rational dimension. -/
theorem actual_CT04_fill_independence_in_actual_caps :
    let := actualAmbientTopology x d G
    ∀ (Z Z' : (chains X).X 4) (hZ : (chains X).d 4 3 Z = 0)
      (hZ' : (chains X).d 4 3 Z' = 0), SupportedIn 4 V (Z-Z') →
      actualClosedFourClass Z hZ = actualClosedFourClass Z' hZ' := by
  let := actualAmbientTopology x d G
  dsimp only
  intro Z Z' hZ hZ' hs
  obtain ⟨v,hv⟩ := hs
  have hm : HomologousModulo 4 V Z Z' := by
    refine ⟨0,v,?_⟩
    change (push (singularSubspaceInclusion V)).f 4 v = Z-Z'-(chains X).d 5 4 0
    rw [map_zero,sub_zero]
    exact hv
  have hZV : SupportedIn 3 V ((chains X).d 4 3 Z) := by
    refine ⟨0,?_⟩
    rw [hZ]
    exact map_zero _
  have hZV' : SupportedIn 3 V ((chains X).d 4 3 Z') := by
    refine ⟨0,?_⟩
    rw [hZ']
    exact map_zero _
  apply actual_CT04_absolute_into_actual_caps_injective x d G
  rw [closed_class_point_readback V Z hZ hZV, closed_class_point_readback V Z' hZ' hZV']
  exact (originalRelativeFourClass_eq_iff V Z Z' hZV hZV').mpr hm

#print axioms actual_CT04_same_primal_eq_independent_lift
#print axioms actual_CT04_independent_lift_positive_at_every_retained_point
#print axioms actual_CT04_fill_independence_in_actual_caps
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualOriginalXNamedTop
