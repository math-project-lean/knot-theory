import P040ReuseSphere754ExcisionReadback
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Sphere754
open DifferentialGeometry.Topology
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Handoff20261011.IntegralHurewiczSphereEquator
open KnotHolonomy.Handoff20261011.TargetLinkingGaussMap
open KnotHolonomy.Topology.CircleFundamentalGroup
abbrev manuscriptA : Set Sphere2 := {standardNorthPoleZ}ᶜ
abbrev manuscriptB : Set Sphere2 := {-standardNorthPoleZ}ᶜ
local instance : ContractibleSpace manuscriptA := spherePuncture_contractible standardNorthPoleZ
local instance : ContractibleSpace manuscriptB := spherePuncture_contractible (-standardNorthPoleZ)

def manuscriptExcision := integralRelativeOpenExcisionIso 2 manuscriptA manuscriptB
  isOpen_compl_singleton isOpen_compl_singleton (spherePunctures_cover standardNorthPoleZ)

def originalNativeRelativeGenerator : integralRelativeHomology 2 (subspaceIntersection manuscriptA manuscriptB) :=
  manuscriptExcision.inv ((integralAbsoluteToRelativeIsoOfContractible 0 manuscriptA).hom sphere2EquatorGeneratorZ)

def originalNorthGenerator : ↑((originalPair (subspaceIntersection manuscriptA manuscriptB)).singularHomology (C:=ModuleCat ℤ) integerCoefficient 2) :=
  (nativePairHomologyIso (subspaceIntersection manuscriptA manuscriptB) 2).hom originalNativeRelativeGenerator

/-- ORIGINAL absolute generator transported through ORIGINAL native excision
is read back to the exact original local projection, not a new relative basis. -/
theorem originalNorthGenerator_local :
    TopPair.singularHomologyMap (TopPair.excisionMap (X:=TopCat.of Sphere2) manuscriptB manuscriptA)
      integerCoefficient 2 originalNorthGenerator =
    (originalPair manuscriptA).singularHomologyπ integerCoefficient 2 sphere2EquatorGeneratorZ := by
  have h := congrArg (fun f => f originalNativeRelativeGenerator)
    (nativeOpenExcision_readback manuscriptA manuscriptB isOpen_compl_singleton
      isOpen_compl_singleton (spherePunctures_cover standardNorthPoleZ) 2)
  change (nativePairHomologyIso manuscriptA 2).hom (manuscriptExcision.hom originalNativeRelativeGenerator) = _ at h
  have hx : manuscriptExcision.hom originalNativeRelativeGenerator =
      (integralAbsoluteToRelativeIsoOfContractible 0 manuscriptA).hom sphere2EquatorGeneratorZ := by
    exact manuscriptExcision.toLinearEquiv.apply_symm_apply _
  rw [hx] at h
  exact h.symm.trans originalEquatorGenerator_native_local

def originalEquatorRetraction : C(subspaceIntersection manuscriptA manuscriptB,Circle) :=
  northEquatorCircleHomeomorphZ.symm.toHomotopyEquiv.toFun.comp
    (spherePoleIntersectionHomotopyEquiv standardNorthPoleZ).toFun

/-- ORIGINAL absolute sphere generator, through actual cover/excision and actual
circle retraction, has the original POSITIVE integral loop boundary. -/
theorem originalNorthGenerator_positive_boundary :
    ((HnFunctorZ 1).map (TopCat.ofHom originalEquatorRetraction)).hom
      ((originalPair (subspaceIntersection manuscriptA manuscriptB)).singularHomologyδ integerCoefficient 2 1 rfl
        originalNorthGenerator) = loopClassZ positiveLoop := by
  have hd := congrArg (fun f => f originalNativeRelativeGenerator)
    (nativePair_delta (subspaceIntersection manuscriptA manuscriptB))
  have hp : integralSingularHomologyMap 1 originalEquatorRetraction
      ((integralRelativeChainSequence_shortExact (subspaceIntersection manuscriptA manuscriptB)).δ 2 1 rfl
        originalNativeRelativeGenerator) = loopClassZ positiveLoop := by
    rw [originalEquatorRetraction,integralSingularHomologyMap_comp]
    exact sphere2EquatorGeneratorZ_boundary
  exact (congrArg (fun z => ((HnFunctorZ 1).map (TopCat.ofHom originalEquatorRetraction)).hom z) hd).symm.trans hp
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Sphere754
