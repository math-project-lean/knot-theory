import KnotHolonomy.ContractRevision20261109.SourceActualCapOpenMembrane
import KnotHolonomy.ContractRevision20261109.SourceRationalMayerVietorisAmbient

/-! The actual Mayer--Vietoris boundary of the SAME original physical
membrane difference is next-sheet minus previous-sheet middle loop.
An actual open cover is required here and is not inferred from the
axis-neighborhood condition alone. Its existence/retractions remain
geometric obligations outside this local caller. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory Limits AlgebraicTopology Topology
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261109.SourceActualCapMayerVietorisBoundary
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.SingularLoopNaturality
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapCyclicCover SourceActualCapSlitSheets SourceCapBranchedCarrier
open SourceCapBranchedTopology SourceCapRadialFilledExtension SourceActualCapMembraneCycle
open SourceCapFilledSlitHomology SourceCapRadialTerminalTube SourceFreeLoopMembrane
open SourceSingularSquareSubdivision SourceSingularMembraneSplit SourceActualCapOpenMembrane
open SourceRationalMayerVietoris SourceRationalMayerVietorisCycle
open SourceRationalMayerVietorisSplit SourceRationalMayerVietorisAmbient

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (V : Set (CapFilledCarrier x d n)) (a : unitInterval) (ha : a.val<1)
  (hV : CapTerminalCondition x d n hn V a)

def capMiddleDifferenceCycle (e f : CapSlitCoverFiber x d n) {p : CapSurface x}
    (gamma : Path p p) :
    rationalCoefficient ⟶ (chainComplexQ ↥(capFilledSlitSet x d n ∩ V)).cycles 1 :=
  loopCycle (gamma.map (capMiddleMap x d n hn f V a ha hV).continuous)-
    loopCycle (gamma.map (capMiddleMap x d n hn e V a ha hV).continuous)

theorem capLowerDifference_boundary (e f : CapSlitCoverFiber x d n) {p : CapSurface x}
    (gamma : Path p p) :
    (capLowerMembrane x d n hn f gamma a ha-capLowerMembrane x d n hn e gamma a ha) ≫
      (chainComplexQ (capFilledSlitSet x d n)).d 2 1=
      capMiddleDifferenceCycle x d n hn V a ha hV e f gamma ≫
        (chainComplexQ ↥(capFilledSlitSet x d n ∩ V)).iCycles 1 ≫
        (intersectionLeft (X:=TopCat.of (CapFilledCarrier x d n)) (capFilledSlitSet x d n) V).f 1 := by
  rw [Preadditive.sub_comp,capLowerMembrane_boundary x d n hn f gamma V a ha hV,
    capLowerMembrane_boundary x d n hn e gamma V a ha hV]
  simp only [capMiddleDifferenceCycle,Preadditive.sub_comp,←Category.assoc,loopCycle_iCycles,intersectionLeft]

theorem capUpperDifference_boundary (haxis : ∀ p,capBranchInclusion x d n p∈V)
    (e f : CapSlitCoverFiber x d n) {p : CapSurface x} (gamma : Path p p) :
    (capUpperStrip x d n hn f gamma V a hV-capUpperStrip x d n hn e gamma V a hV) ≫
      (chainComplexQ V).d 2 1=
      -(capMiddleDifferenceCycle x d n hn V a ha hV e f gamma ≫
        (chainComplexQ ↥(capFilledSlitSet x d n ∩ V)).iCycles 1 ≫
        (intersectionRight (X:=TopCat.of (CapFilledCarrier x d n)) (capFilledSlitSet x d n) V).f 1) := by
  rw [Preadditive.sub_comp,capUpperStrip_boundary x d n hn f gamma V haxis a ha hV,
    capUpperStrip_boundary x d n hn e gamma V haxis a ha hV]
  simp only [capMiddleDifferenceCycle,Preadditive.sub_comp,←Category.assoc,loopCycle_iCycles,intersectionRight]
  abel

def capSmallMembraneCycle (haxis : ∀ p,capBranchInclusion x d n p∈V)
    (e f : CapSlitCoverFiber x d n) {p : CapSurface x} (gamma : Path p p) :
    rationalCoefficient ⟶ (actualSmallComplex (X:=TopCat.of (CapFilledCarrier x d n))
      (capFilledSlitSet x d n) V).cycles 2 :=
  actualMVSmallCycle (X:=TopCat.of (CapFilledCarrier x d n)) (capFilledSlitSet x d n) V
    (capLowerMembrane x d n hn f gamma a ha-capLowerMembrane x d n hn e gamma a ha)
    (capUpperStrip x d n hn f gamma V a hV-capUpperStrip x d n hn e gamma V a hV)
    (capMiddleDifferenceCycle x d n hn V a ha hV e f gamma)
    (capLowerDifference_boundary x d n hn V a ha hV e f gamma)
    (capUpperDifference_boundary x d n hn V a ha hV haxis e f gamma)

theorem capSplitDifference_from_subspaces
    (e f : CapSlitCoverFiber x d n) {p : CapSurface x} (gamma : Path p p) :
    (capLowerMembrane x d n hn f gamma a ha-capLowerMembrane x d n hn e gamma a ha) ≫
        (chainMap (ContinuousMap.subtypeVal (capFilledSlitSet x d n))).f 2+
      (capUpperStrip x d n hn f gamma V a hV-capUpperStrip x d n hn e gamma V a hV) ≫
        (chainMap (ContinuousMap.subtypeVal V)).f 2=
      splitMembraneDifference (capLoopRadialSquare x d n hn e gamma)
        (capLoopRadialSquare x d n hn f gamma)
        (capCoverInclusion x d n e.val) (capCoverInclusion x d n f.val) a := by
  rw [Preadditive.sub_comp,Preadditive.sub_comp]
  have he := capSplitMembrane_actual x d n hn e gamma V a ha hV
  have hf := capSplitMembrane_actual x d n hn f gamma V a ha hV
  unfold splitMembraneDifference
  rw [←he,←hf]
  abel

theorem capSmallMembraneCycle_original_class (haxis : ∀ p,capBranchInclusion x d n p∈V)
    (e f : CapSlitCoverFiber x d n) {p : CapSurface x} (gamma : Path p p) :
    capSmallMembraneCycle x d n hn V a ha hV haxis e f gamma ≫
      (actualSmallComplex (X:=TopCat.of (CapFilledCarrier x d n)) (capFilledSlitSet x d n) V).homologyπ 2 ≫
      SSet.homologyMap (actualSmallSet (X:=TopCat.of (CapFilledCarrier x d n))
        (capFilledSlitSet x d n) V).ι rationalCoefficient 2=
      capMembraneDifferenceClass x d n hn e f gamma := by
  change capSmallMembraneCycle x d n hn V a ha hV haxis e f gamma ≫
      (actualSmallComplex (X:=TopCat.of (CapFilledCarrier x d n)) (capFilledSlitSet x d n) V).homologyπ 2 ≫
      HomologicalComplex.homologyMap (actualSmallInclusionChain
        (X:=TopCat.of (CapFilledCarrier x d n)) (capFilledSlitSet x d n) V) 2=_
  rw [HomologicalComplex.homologyπ_naturality,←Category.assoc]
  apply homology_eq_of_cycle_difference_boundary (X:=CapFilledCarrier x d n) _ _
    (squareSubdivisionChain (capLoopRadialSquare x d n hn f gamma) a-
      squareSubdivisionChain (capLoopRadialSquare x d n hn e gamma) a)
  rw [Category.assoc,capSmallMembraneCycle,actualMVSmallCycle_ambient,
    capMembraneDifferenceCycle_iCycles,capSplitDifference_from_subspaces]
  exact splitMembraneDifference_sub_original _ _
    (capLoopRadialSquare_side x d n hn e gamma) (capLoopRadialSquare_side x d n hn f gamma)
    (capCoverInclusion x d n e.val) (capCoverInclusion x d n f.val) a

theorem capMembraneDifference_actual_boundary (hOpen : IsOpen V)
    (hCover : capFilledSlitSet x d n ∪ V=univ)
    (haxis : ∀ p,capBranchInclusion x d n p∈V)
    (e f : CapSlitCoverFiber x d n) {p : CapSurface x} (gamma : Path p p) :
    capMembraneDifferenceClass x d n hn e f gamma ≫
      rationalBoundary (X:=TopCat.of (CapFilledCarrier x d n)) (capFilledSlitSet_isOpen x d n) hOpen hCover=
      loopClassMap (gamma.map (capMiddleMap x d n hn f V a ha hV).continuous)-
      loopClassMap (gamma.map (capMiddleMap x d n hn e V a ha hV).continuous) := by
  rw [←capSmallMembraneCycle_original_class x d n hn V a ha hV haxis e f gamma]
  rw [Category.assoc,Category.assoc]
  change (capSmallMembraneCycle x d n hn V a ha hV haxis e f gamma ≫
    (actualSmallComplex (X:=TopCat.of (CapFilledCarrier x d n)) (capFilledSlitSet x d n) V).homologyπ 2 ≫
    SSet.homologyMap (actualSmallSet (X:=TopCat.of (CapFilledCarrier x d n))
      (capFilledSlitSet x d n) V).ι rationalCoefficient 2 ≫
    rationalBoundary (X:=TopCat.of (CapFilledCarrier x d n)) (capFilledSlitSet_isOpen x d n) hOpen hCover)=_
  rw [capSmallMembraneCycle,actualMVSmallCycle_boundary]
  simp only [capMiddleDifferenceCycle,Preadditive.sub_comp,loopClassMap]

#print axioms capSmallMembraneCycle_original_class
#print axioms capMembraneDifference_actual_boundary
end KnotHolonomy.ContractRevision20261109.SourceActualCapMayerVietorisBoundary
