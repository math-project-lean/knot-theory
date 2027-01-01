import SC30NativeSignedSmallCycle
import SC30NamedMembraneStrips
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Topology CategoryTheory
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08.NativeCut
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261109
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass KnotHolonomy.Topology.SingularLoopNaturality
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapSlitContraction SourceActualCapCyclicCover SourceCapBranchedCarrier
open SourceActualCapIntrinsicCollar
open CurrentSphereGeometry CurrentSphereCycle CurrentLoopCircle


open SourceActualCapInteriorModel SourceCapFilledChartedSpace GC01 CurrentCoefficients
open scoped ContDiff Manifold
open SourceActualCapRadialCurtain SourceCapBranchedTopology
open SC30OwnedSquareSubdivision SC30OwnedMembraneSplit SC30NativeSignedSmallCycle
open CategoryTheory.Limits AlgebraicTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (V : Set (CapFilledCarrier x d n)) (a : unitInterval) (ha : a.val<1)
  (hV : CapTerminalCondition x d n hn V a)

def capMiddleDifferenceCycle (e f : Fin n) {p : CapSurface x}
    (gamma : Path p p) :
    rationalCoefficient ⟶ (chainComplexQ ↥(slitOpenPart x d n ∩ V)).cycles 1 :=
  loopCycle (gamma.map (capMiddleMap x d n hn f V a ha hV).continuous)-
    loopCycle (gamma.map (capMiddleMap x d n hn e V a ha hV).continuous)

theorem capLowerDifference_boundary (e f : Fin n) {p : CapSurface x}
    (gamma : Path p p) :
    (capLowerMembrane x d n hn f gamma a ha-capLowerMembrane x d n hn e gamma a ha) ≫
      (chainComplexQ (slitOpenPart x d n)).d 2 1=
      capMiddleDifferenceCycle x d n hn V a ha hV e f gamma ≫
        (chainComplexQ ↥(slitOpenPart x d n ∩ V)).iCycles 1 ≫
        (intersectionLeft (X:=TopCat.of (CapFilledCarrier x d n)) (slitOpenPart x d n) V).f 1 := by
  rw [Preadditive.sub_comp,capLowerMembrane_boundary x d n hn f gamma V a ha hV,
    capLowerMembrane_boundary x d n hn e gamma V a ha hV]
  simp only [capMiddleDifferenceCycle,Preadditive.sub_comp,←Category.assoc,loopCycle_iCycles,intersectionLeft]

theorem capUpperDifference_boundary (haxis : ∀ p,capBranchInclusion x d n p∈V)
    (e f : Fin n) {p : CapSurface x} (gamma : Path p p) :
    (capUpperStrip x d n hn f gamma V a hV-capUpperStrip x d n hn e gamma V a hV) ≫
      (chainComplexQ V).d 2 1=
      -(capMiddleDifferenceCycle x d n hn V a ha hV e f gamma ≫
        (chainComplexQ ↥(slitOpenPart x d n ∩ V)).iCycles 1 ≫
        (intersectionRight (X:=TopCat.of (CapFilledCarrier x d n)) (slitOpenPart x d n) V).f 1) := by
  rw [Preadditive.sub_comp,capUpperStrip_boundary x d n hn f gamma V haxis a ha hV,
    capUpperStrip_boundary x d n hn e gamma V haxis a ha hV]
  simp only [capMiddleDifferenceCycle,Preadditive.sub_comp,←Category.assoc,loopCycle_iCycles,intersectionRight]
  abel

def capSmallMembraneCycle (haxis : ∀ p,capBranchInclusion x d n p∈V)
    (e f : Fin n) {p : CapSurface x} (gamma : Path p p) :
    rationalCoefficient ⟶ (actualSmallComplex (X:=TopCat.of (CapFilledCarrier x d n))
      (slitOpenPart x d n) V).cycles 2 :=
  actualMVSmallCycle (X:=TopCat.of (CapFilledCarrier x d n)) (slitOpenPart x d n) V
    (capLowerMembrane x d n hn f gamma a ha-capLowerMembrane x d n hn e gamma a ha)
    (capUpperStrip x d n hn f gamma V a hV-capUpperStrip x d n hn e gamma V a hV)
    (capMiddleDifferenceCycle x d n hn V a ha hV e f gamma)
    (capLowerDifference_boundary x d n hn V a ha hV e f gamma)
    (capUpperDifference_boundary x d n hn V a ha hV haxis e f gamma)

theorem capSplitDifference_from_subspaces
    (e f : Fin n) {p : CapSurface x} (gamma : Path p p) :
    (capLowerMembrane x d n hn f gamma a ha-capLowerMembrane x d n hn e gamma a ha) ≫
        (chainMap (ContinuousMap.subtypeVal (slitOpenPart x d n))).f 2+
      (capUpperStrip x d n hn f gamma V a hV-capUpperStrip x d n hn e gamma V a hV) ≫
        (chainMap (ContinuousMap.subtypeVal V)).f 2=
      splitMembraneDifference (capLoopRadialSquare x d n hn e gamma)
        (capLoopRadialSquare x d n hn f gamma)
        (capCoverInclusion x d n (currentNumberedRadialSheet x d n hn e).val) (capCoverInclusion x d n (currentNumberedRadialSheet x d n hn f).val) a := by
  rw [Preadditive.sub_comp,Preadditive.sub_comp]
  have he := capSplitMembrane_actual x d n hn e gamma V a ha hV
  have hf := capSplitMembrane_actual x d n hn f gamma V a ha hV
  unfold splitMembraneDifference
  rw [←he,←hf]
  abel

theorem capSmallMembraneCycle_original_class (haxis : ∀ p,capBranchInclusion x d n p∈V)
    (e f : Fin n) {p : CapSurface x} (gamma : Path p p) :
    capSmallMembraneCycle x d n hn V a ha hV haxis e f gamma ≫
      (actualSmallComplex (X:=TopCat.of (CapFilledCarrier x d n)) (slitOpenPart x d n) V).homologyπ 2 ≫
      SSet.homologyMap (actualSmallSet (X:=TopCat.of (CapFilledCarrier x d n))
        (slitOpenPart x d n) V).ι rationalCoefficient 2=
      capMembraneDifferenceClass x d n hn e f gamma := by
  change capSmallMembraneCycle x d n hn V a ha hV haxis e f gamma ≫
      (actualSmallComplex (X:=TopCat.of (CapFilledCarrier x d n)) (slitOpenPart x d n) V).homologyπ 2 ≫
      HomologicalComplex.homologyMap (actualSmallInclusionChain
        (X:=TopCat.of (CapFilledCarrier x d n)) (slitOpenPart x d n) V) 2=_
  rw [HomologicalComplex.homologyπ_naturality,←Category.assoc]
  apply homology_eq_of_cycle_difference_boundary (X:=CapFilledCarrier x d n) _ _
    (squareSubdivisionChain (capLoopRadialSquare x d n hn f gamma) a-
      squareSubdivisionChain (capLoopRadialSquare x d n hn e gamma) a)
  rw [Category.assoc,capSmallMembraneCycle,actualMVSmallCycle_ambient,
    capMembraneDifferenceCycle_iCycles,capSplitDifference_from_subspaces]
  exact splitMembraneDifference_sub_original _ _
    (capLoopRadialSquare_side x d n hn e gamma) (capLoopRadialSquare_side x d n hn f gamma)
    (capCoverInclusion x d n (currentNumberedRadialSheet x d n hn e).val) (capCoverInclusion x d n (currentNumberedRadialSheet x d n hn f).val) a

theorem namedCut_condition : CapTerminalCondition x d n hn (originalWholeV x d n) originalCutTime :=
  fun j a t h => namedRayUpperInV x d n hn j a t h

theorem middleDifference_actual_boundary (e f : Fin n) {base : CapSurface x} (g : Path base base) :
    capMembraneDifferenceClass x d n hn e f g ≫ originalWholeCoverδ x d n =
    loopClassMap (g.map (originalRadialMiddle x d n hn f).continuous) -
    loopClassMap (g.map (originalRadialMiddle x d n hn e).continuous) := by
  let W := originalWholeV x d n
  let a := originalCutTime
  have ha : a.val < 1 := by norm_num [a,originalCutTime]
  let cond := namedCut_condition x d n hn
  let axi := originalWholeV_contains_axis x d n
  rw [←capSmallMembraneCycle_original_class x d n hn W a ha cond axi e f g, Category.assoc, Category.assoc]
  have cmp : SSet.homologyMap (actualSmallSet (X:=TopCat.of (CapFilledCarrier x d n)) (slitOpenPart x d n) W).ι rationalCoefficient 2 =
    (originalSmallH2Iso x d n).hom := by
    symm
    apply TauCeti.smallSingularHomologyIso_hom
  rw [cmp,originalSmall_inclusion_delta]
  change (capSmallMembraneCycle x d n hn W a ha cond axi e f g ≫
    (actualSmallComplex (X:=TopCat.of (CapFilledCarrier x d n)) (slitOpenPart x d n) W).homologyπ 2 ≫ _) = _
  rw [capSmallMembraneCycle,actualMVSmallCycle_boundary]
  simp only [capMiddleDifferenceCycle,Preadditive.sub_comp,loopClassMap]
  rfl
#print axioms middleDifference_actual_boundary
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08.NativeCut
