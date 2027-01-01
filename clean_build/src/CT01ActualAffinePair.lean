import CT01ActualSquarePlaneAffine
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualAffinePair
open CT01ActualSquarePlaneAffine CT01ActualPlaneCubeMark CT01NativeSquareRadial CT01ActualLocalSquareNative CT01NativeSquareBoundaryLift
open CT01OutgoingSameSeamSupportedChain
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261026 NativeActualSourceLocalSquare NativeActualOriginalCubeChainTransport NativeActualRelativeTwoChainRepresentatives
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => unitInterval × unitInterval
local notation "A" => (({(0:E)} : Set E)ᶜ)

theorem planeSquareAffine_zero_iff (p : Q) : planeSquareAffine p = 0 ↔ p = CT01NativeSquareRadial.center := by
  constructor
  · intro h
    have a := congrArg (fun v : E => v 0) h
    have b := congrArg (fun v : E => v 1) h
    have a' : 2*p.1.val - 1 = 0 := by simpa [planeSquareAffine] using a
    have b' : 2*p.2.val - 1 = 0 := by simpa [planeSquareAffine] using b
    exact Prod.ext (Subtype.ext (by change p.1.val = 1/2; linarith)) (Subtype.ext (by change p.2.val = 1/2; linarith))
  · rintro rfl
    norm_num [planeSquareAffine,CT01NativeSquareRadial.center,mid]

theorem affineSquareMapsPuncture : MapsTo planeSquareAffine puncture A :=
  fun p hp h => hp ((planeSquareAffine_zero_iff p).mp h)

private theorem natπ {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] (f : C(X,Z))
    {A₀ : Set X} {B : Set Z} (h : MapsTo f A₀ B) :
    (integralRelativeChainSequence A₀).g ≫ integralRelativeChainMap f h =
      integralSingularChainMap f ≫ (integralRelativeChainSequence B).g := by
  simp only [integralRelativeChainSequence,integralRelativeChainMap,cokernel.map]
  exact cokernel.π_desc _ _ _

theorem affineSquare_localClass_eq_originalCube :
    integralRelativeHomologyMap 2 planeSquareAffine affineSquareMapsPuncture
      (squareRelative2ClassZ CT01NativeSquareRadial.center center_interior) = literalPlaneTwo := by
  let D := (integralRelativeChains puncture).sc 2
  let S := (integralRelativeChains A).sc 2
  let f := integralRelativeChainMap planeSquareAffine affineSquareMapsPuncture
  let SCF := HomologicalComplex.shortComplexFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 2
  let cyc := squareRelative2CycleZ CT01NativeSquareRadial.center center_interior (ULift.up (1:ℤ))
  let m : LinearMap.ker D.g.hom := D.moduleCatCyclesIso.hom cyc
  have minv : D.moduleCatCyclesIso.inv m = cyc :=
    ConcreteCategory.congr_hom D.moduleCatCyclesIso.hom_inv_id cyc
  have mc : moduleHomologyClass D m = squareRelative2ClassZ CT01NativeSquareRadial.center center_interior := by
    change D.homologyπ (D.moduleCatCyclesIso.inv m) = _
    exact congrArg D.homologyπ.hom minv
  let v := square2ChainZ (ULift.up (1:ℤ))
  have mv : m.val = (integralRelativeChainSequence puncture).g.f 2 v :=
    (ConcreteCategory.congr_hom D.moduleCatCyclesIso_hom_i cyc).trans
      (ConcreteCategory.congr_hom (squareRelative2CycleZ_iCycles CT01NativeSquareRadial.center center_interior) (ULift.up (1:ℤ)))
  let mF := moduleCycleMap (SCF.map f) m
  have pushV : (integralSingularChainMap planeSquareAffine).f 2 v =
      cubeChain 2 (originalPlaneCubeSimplex 0 1) :=
    (native_square_posts_as_rectangle planeSquareAffine).trans exact_native_rectangle_is_ordered_plane_cube
  have valF : mF.val = (integralRelativeChainSequence A).g.f 2 (cubeChain 2 (originalPlaneCubeSimplex 0 1)) := by
    change f.f 2 m.val = _
    have read := ConcreteCategory.congr_hom
      (congrArg (fun g => g.f 2) (natπ planeSquareAffine affineSquareMapsPuncture)) v
    exact (congrArg (f.f 2).hom mv).trans
      (read.trans (congrArg ((integralRelativeChainSequence A).g.f 2).hom pushV))
  have b : integralRelativeHomologyMap 2 planeSquareAffine affineSquareMapsPuncture (moduleHomologyClass D m) =
      moduleHomologyClass S mF := moduleHomologyClass_map (SCF.map f) m
  rw [←mc,b]
  unfold literalPlaneTwo originalRelativeTwoClass
  congr 1
  apply Subtype.ext
  exact valF

#print axioms planeSquareAffine_zero_iff
#print axioms affineSquare_localClass_eq_originalCube
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualAffinePair
