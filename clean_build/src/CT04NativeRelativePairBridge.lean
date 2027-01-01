import CT04ActualOriginalWAllPointInjection
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04NativeRelativePairBridge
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








open TauCeti
section Pair
variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
private abbrev CZ := ModuleCat.of ℤ (ULift.{0} ℤ)
private abbrev subPair (S : Set Y) := TopPair.ofSubset (X:=TopCat.of Y) S
private abbrev pCat (S : Set Y) := (subPair S).singularChainComplexπ CZ
private abbrev incChain (S : Set Y) := integralSingularChainMap (singularSubspaceInclusion S)
private abbrev pNat (S : Set Y) := (integralRelativeChainSequence S).g

private def toCat (S : Set Y) :
    integralRelativeChains S ⟶ (subPair S).singularChainComplex CZ :=
  cokernel.desc (incChain S) (pCat S) ((subPair S).cokernelCoforkSingularChainComplex CZ).condition

private theorem toCat_proj (S : Set Y) :
    pNat S ≫ toCat S = pCat S := cokernel.π_desc _ _ _

private def fromCat (S : Set Y) :
    (subPair S).singularChainComplex CZ ⟶ integralRelativeChains S :=
  ((subPair S).isColimitCokernelCoforkSingularChainComplex CZ).desc
    (CokernelCofork.ofπ (pNat S) (integralRelativeChainSequence S).zero)

private theorem fromCat_proj (S : Set Y) :
    pCat S ≫ fromCat S = pNat S :=
  ((subPair S).isColimitCokernelCoforkSingularChainComplex CZ).fac _ WalkingParallelPair.one

/-- Exact comparison of the two native integral singular pair quotients.
The comparison fixes the same projection of every actual integral simplex. -/
def exactIntegralSubsetPairChainComparison (S : Set Y) :
    integralRelativeChains S ≅ (subPair S).singularChainComplex CZ where
  hom := toCat S
  inv := fromCat S
  hom_inv_id := by
    apply (cancel_epi (cokernel.π (incChain S))).mp
    change pNat S ≫ (toCat S ≫ fromCat S) = pNat S ≫ 𝟙 _
    rw [← Category.assoc,toCat_proj,fromCat_proj,Category.comp_id]
  inv_hom_id := by
    apply Cofork.IsColimit.hom_ext ((subPair S).isColimitCokernelCoforkSingularChainComplex CZ)
    change pCat S ≫ (fromCat S ≫ toCat S) = pCat S ≫ 𝟙 _
    rw [← Category.assoc,fromCat_proj,toCat_proj,Category.comp_id]

theorem exactIntegralSubsetPairChainComparison_proj (S : Set Y) :
    pNat S ≫ (exactIntegralSubsetPairChainComparison S).hom = pCat S := toCat_proj S

/-- Naturality is proved before homology, without comparing generic ranks. -/
theorem exactIntegralSubsetPairChainComparison_natural
    (f : C(Y,Z)) {S : Set Y} {T : Set Z} (hf : MapsTo f S T) :
    integralRelativeChainMap f hf ≫ (exactIntegralSubsetPairChainComparison T).hom =
      (exactIntegralSubsetPairChainComparison S).hom ≫
        TopPair.singularChainComplexMap (TopPair.ofSubsetMap (TopCat.ofHom f) hf) CZ := by
  let G := TopPair.ofSubsetMap (TopCat.ofHom f) hf
  let m := integralSingularChainMap f
  have e : pNat S ≫ integralRelativeChainMap f hf = m ≫ pNat T := by
    simp only [integralRelativeChainSequence,integralRelativeChainMap,cokernel.map]
    exact cokernel.π_desc _ _ _
  have s : pCat S ≫ TopPair.singularChainComplexMap G CZ = m ≫ pCat T :=
    (TopPair.singularChainComplexπ_pair_naturality G CZ).symm
  apply (cancel_epi (cokernel.π (incChain S))).mp
  change pNat S ≫ (integralRelativeChainMap f hf ≫ toCat T) =
    pNat S ≫ (toCat S ≫ TopPair.singularChainComplexMap G CZ)
  calc
    _ = (m ≫ pNat T) ≫ toCat T := by rw [← Category.assoc,e]
    _ = m ≫ pCat T := by rw [Category.assoc,toCat_proj]
    _ = _ := by rw [← Category.assoc,toCat_proj,s]

/-- Exact integral CT05 isomorphisms may now be consumed in the same
native singular homology that carries the actual absolute restriction. -/
theorem integralRelativeMap_bijective_of_TopPair_isIso (n : ℕ)
    (f : C(Y,Z)) {S : Set Y} {T : Set Z} (hf : MapsTo f S T)
    (h : IsIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap (TopCat.ofHom f) hf) CZ n)) :
    Bijective (integralRelativeHomologyMap n f hf) := by
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n
  let B := (H.mapIso (exactIntegralSubsetPairChainComparison S)).toLinearEquiv
  let C := (H.mapIso (exactIntegralSubsetPairChainComparison T)).toLinearEquiv
  let k := TopPair.singularHomologyMap (TopPair.ofSubsetMap (TopCat.ofHom f) hf) CZ n
  let : IsIso k := h
  let D := (asIso k).toLinearEquiv
  have eq := congrArg H.map (exactIntegralSubsetPairChainComparison_natural f hf)
  simp only [Functor.map_comp] at eq
  have step (x : integralRelativeHomology n S) :
      C (integralRelativeHomologyMap n f hf x) = D (B x) :=
    ConcreteCategory.congr_hom eq x
  have main : integralRelativeHomologyMap n f hf = (B.trans (D.trans C.symm)).toLinearMap := by
    ext x
    apply C.injective
    exact (step x).trans (C.apply_symm_apply (D (B x))).symm
  rw [main]
  exact (B.trans (D.trans C.symm)).bijective

#print axioms exactIntegralSubsetPairChainComparison_proj
#print axioms exactIntegralSubsetPairChainComparison_natural
#print axioms integralRelativeMap_bijective_of_TopPair_isIso
end Pair
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04NativeRelativePairBridge
