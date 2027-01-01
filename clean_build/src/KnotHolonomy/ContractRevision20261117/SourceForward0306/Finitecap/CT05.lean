import CT05OriginalWPairIso
import CT05NativeCompactChain
import CT05NativeRetainedQuotient
import CT05ActualOpenRelativeInverse

set_option maxHeartbeats 8000000
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open CT05ActualOpenRelativeSmall CT05ActualSmallCochainInverse CT05BooleanOpenPushout
open CT05NativeRetainedQuotient CT05OriginalWPairIso CT05NativeCompactChain CT05ActualOpenRelativeInverse

namespace CT05Packet
private abbrev nativeChain := (TopPair.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj Z
private abbrev sf := (SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj Z

section Generic
variable {X : TopCat.{0}} (U V : Set X)
private abbrev capP := TopPair.ofSubset (X := X) V
private abbrev smallInto := SSet.chainComplexMap (X.smallSingularSubcomplex (boolSet U V)).ι Z
private abbrev capπ := (capP (X := X) V).singularChainComplexπ Z

private theorem caps_read :
    jSC U V ≫ smallInto U V =
      SSet.chainComplexMap (TopPair.toSSetPair.obj (capP (X := X) V)).hom Z := by
  change sf.map _ ≫ sf.map _ = sf.map _
  rw [← Functor.map_comp,TopCat.toSmallSingularSubcomplex_ι]
  rfl

private def smallNativeIncl : cokernel (jSC U V) ⟶ (capP (X := X) V).singularChainComplex Z :=
  cokernel.desc _ (smallInto U V ≫ capπ (X := X) V) (by
    rw [← Category.assoc,caps_read]
    exact ((capP (X := X) V).cokernelCoforkSingularChainComplex Z).condition)

private theorem small_native_literal :
    (nativeRetainedQuotientIso U V).inv ≫ smallNativeIncl U V =
      TopPair.singularChainComplexMap (TopPair.excisionMap (X := X) U V) Z := by
  have : Epi (qL U V) := ⟨fun _ _ h =>
    Cofork.IsColimit.hom_ext ((pL U V).isColimitCokernelCoforkSingularChainComplex Z) h⟩
  apply (cancel_epi (qL U V)).mp
  rw [← Category.assoc,nativeRetainedQuotientIso_projection,Category.assoc]
  unfold smallNativeIncl
  rw [cokernel.π_desc]
  change (sf.map (leftSC U V) ≫ sf.map (X.smallSingularSubcomplex (boolSet U V)).ι) ≫ _ = _
  rw [← Functor.map_comp,TopCat.toSmallSingularSubcomplex_ι]
  exact TopPair.singularChainComplexπ_pair_naturality (TopPair.excisionMap (X := X) U V) Z

end Generic

open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceOpenCollarGluing GP031045V2 CT01CurrentActualAmbientOpenCover
open KnotHolonomy.Dots.Development.ImmersedCobordism
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
private abbrev XX := TopCat.of (ActualTwoCapAttachment x d G)
private abbrev U : Set (XX x d G) := ambientRetainedOpen x d G
private abbrev V : Set (XX x d G) := ambientCapsOpen x d G
abbrev originalWPair := TopPair.ofSubset (X := TopCat.of (GlobalBlowup d.disk)) (AmbientBoundary d.disk)
abbrev originalXCapsPair := TopPair.ofSubset (X := XX x d G) (V x d G)

def actualWToXCapsPair (K : CT01Data x d G) :
    originalWPair x d ⟶ originalXCapsPair x d G :=
  (originalWPositiveSeamPairIso x d G K.clock).hom ≫
    actualCT05CompactPairInclusion x d G K.clock ≫ TopPair.excisionMap (U x d G) (V x d G)

private def openCochain (K : CT01Data x d G) :=
  (actualCT05RelativeCochainInverse x d G K).trans
    (HomotopyEquiv.ofIso (IntegralCochainsOf.mapIso (actualCT05NativeRelativeQuotientIso x d G).symm.op))

private theorem openCochain_hom (K : CT01Data x d G) :
    (openCochain x d G K).hom =
      IntegralCochainsOf.map (TopPair.singularChainComplexMap
        (TopPair.excisionMap (U x d G) (V x d G)) Z).op := by
  have h : (actualCT05RelativeCochainInverse x d G K).hom =
      IntegralCochainsOf.map (smallNativeIncl (U x d G) (V x d G)).op := rfl
  change (actualCT05RelativeCochainInverse x d G K).hom ≫
    IntegralCochainsOf.map (actualCT05NativeRelativeQuotientIso x d G).inv.op = _
  rw [h, ← IntegralCochainsOf.map_comp, ← op_comp]
  exact congrArg (fun f => IntegralCochainsOf.map f.op) (small_native_literal (U x d G) (V x d G))

def completeCochain (K : CT01Data x d G) :=
  ((openCochain x d G K).trans (actualCT05CompactRelativeCochainEquiv x d G K.clock)).trans
    (HomotopyEquiv.ofIso (IntegralCochainsOf.mapIso
      (nativeChain.mapIso (originalWPositiveSeamPairIso x d G K.clock)).op))

theorem completeCochain_hom (K : CT01Data x d G) :
    (completeCochain x d G K).hom =
      IntegralCochainsOf.map (TopPair.singularChainComplexMap (actualWToXCapsPair x d G K) Z).op := by
  change ((openCochain x d G K).hom ≫ (actualCT05CompactRelativeCochainEquiv x d G K.clock).hom) ≫
    IntegralCochainsOf.map (nativeChain.map (originalWPositiveSeamPairIso x d G K.clock).hom).op =
    IntegralCochainsOf.map (nativeChain.map (actualWToXCapsPair x d G K)).op
  rw [openCochain_hom,actualCT05CompactCochainForward]
  change (IntegralCochainsOf.map (nativeChain.map (TopPair.excisionMap (U x d G) (V x d G))).op ≫
      IntegralCochainsOf.map (nativeChain.map (actualCT05CompactPairInclusion x d G K.clock)).op) ≫ _ = _
  rw [← IntegralCochainsOf.map_comp, ← IntegralCochainsOf.map_comp, ← op_comp, ← op_comp,
    ← nativeChain.map_comp, ← nativeChain.map_comp]
  rfl
end CT05Packet

open CT05Packet
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceOpenCollarGluing GP031045V2 CT01CurrentActualAmbientOpenCover
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
private abbrev Cochain := CochainComplex (ModuleCat.{0} ℤ) ℕ
private abbrev CPair (P : TopPair.{0}) : Cochain := IntegralCochainsOf.obj (op (P.singularChainComplex Z))

/-- Integral physical CT05, with actual small-chain quotient comparison and
cochain homotopy inverse, and the single positive-clock relative excision. -/
structure CT05Data (K : CT01Data x d G) where
  actualSmallPairIso :
    cokernel (jSC (X := TopCat.of (ActualTwoCapAttachment x d G))
      (ambientRetainedOpen x d G) (ambientCapsOpen x d G)) ≅
    (TopPair.interPair (X := TopCat.of (ActualTwoCapAttachment x d G))
      (ambientRetainedOpen x d G) (ambientCapsOpen x d G)).singularChainComplex Z
  relativeSmallCochainInverse :
    HomotopyEquiv (CPair (originalXCapsPair x d G))
      (IntegralCochainsOf.obj (op (cokernel (jSC (X := TopCat.of (ActualTwoCapAttachment x d G))
        (ambientRetainedOpen x d G) (ambientCapsOpen x d G)))))
  relativeSmallCochain_literal :
    relativeSmallCochainInverse.hom = IntegralCochainsOf.map
      (CT05Packet.smallNativeIncl (X := TopCat.of (ActualTwoCapAttachment x d G))
        (ambientRetainedOpen x d G) (ambientCapsOpen x d G)).op
  relativeExcision : originalWPair x d ⟶ originalXCapsPair x d G
  e : HomotopyEquiv (CPair (originalXCapsPair x d G)) (CPair (originalWPair x d))
  exact_excision : relativeExcision = actualWToXCapsPair x d G K
  e_pullback : e.hom = IntegralCochainsOf.map (TopPair.singularChainComplexMap relativeExcision Z).op

def actualCT05Data (K : CT01Data x d G) : CT05Data x d G K where
  actualSmallPairIso := actualCT05NativeRelativeQuotientIso x d G
  relativeSmallCochainInverse := actualCT05RelativeCochainInverse x d G K
  relativeSmallCochain_literal := rfl
  relativeExcision := actualWToXCapsPair x d G K
  e := completeCochain x d G K
  exact_excision := rfl
  e_pullback := completeCochain_hom x d G K

theorem actualCT05Data_literal_excision (K : CT01Data x d G) :
    (actualCT05Data x d G K).e.hom =
      IntegralCochainsOf.map (TopPair.singularChainComplexMap
        ((originalWPositiveSeamPairIso x d G K.clock).hom ≫
        actualCT05CompactPairInclusion x d G K.clock ≫
        TopPair.excisionMap (X := TopCat.of (ActualTwoCapAttachment x d G))
          (ambientRetainedOpen x d G) (ambientCapsOpen x d G)) Z).op :=
  (actualCT05Data x d G K).e_pullback

#print axioms actualCT05Data
#print axioms actualCT05Data_literal_excision
end KnotHolonomy.ContractRevision20261117.SourceForward0306
