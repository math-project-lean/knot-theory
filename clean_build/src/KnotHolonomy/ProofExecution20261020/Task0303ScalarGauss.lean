import KnotHolonomy.ProofExecution20261020.Task0303TorusH1Bimap
import KnotHolonomy.ProofExecution20261020.Task0303WholeSurfaceGauss
import KnotHolonomy.ProofContracts20261013.ClassicalPairing
import Mathlib.Algebra.Module.Equiv.Basic

/-! The physical fixed-base Gauss form and its positive loop evaluation.
The integer conversions preserve the original bimap values. The scalar map
uses the actual whole-surface Gauss map and the original sphere coordinate. -/
noncomputable section
open CategoryTheory Set
open scoped Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261020.Task0303ScalarGauss
open KnotHolonomy.Handoff20261011
open IntegralSingularLoopClass IntegralTorusGaussCycle IntegralHurewiczSphereEquator
open KnotHolonomy.ProofContracts20261013.Classical
open KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
open TargetLinkingGaussMap
open Task0303TorusFirstConcat Task0303TorusH1Bimap
open Task0303ActualPairing Task0303WholeSurfaceGauss

private def moduleAwareIntLinearMap {A B : Type}
    [AddCommGroup A] [AddCommGroup B]
    [modA : Module ℤ A] [modB : Module ℤ B]
    (f : A →+ B) : A →ₗ[ℤ] B where
  toFun := f
  map_add' := f.map_add
  map_smul' n x := by
    convert! f.map_zsmul n x using 1
    · exact congrArg f (int_smul_eq_zsmul modA n x)
    · exact int_smul_eq_zsmul modB n (f x)

private def linearizedTorusBimap
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] [PathConnectedSpace Y] (a : X) (b : Y) :
    H1Z X →ₗ[ℤ] H1Z Y →ₗ[ℤ] HnZ 2 (X × Y) := by
  let f : H1Z X →+ (H1Z Y →ₗ[ℤ] HnZ 2 (X × Y)) :=
    { toFun x := moduleAwareIntLinearMap (h1TorusBimap a b x)
      map_zero' := by
        ext y
        exact congrArg (fun k : H1Z Y →+ HnZ 2 (X × Y) => k y)
          (h1TorusBimap a b).map_zero
      map_add' x x' := by
        ext y
        exact congrArg (fun k : H1Z Y →+ HnZ 2 (X × Y) => k y)
          ((h1TorusBimap a b).map_add x x') }
  exact moduleAwareIntLinearMap f

private def postcompose {A B C : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [modA : Module ℤ A] [modB : Module ℤ B] [modC : Module ℤ C]
    (L : B →ₗ[ℤ] C) : (A →ₗ[ℤ] B) →ₗ[ℤ] (A →ₗ[ℤ] C) :=
  moduleAwareIntLinearMap
    ({ toFun f := L.comp f
       map_zero' := by
         ext x
         exact L.map_zero
       map_add' f g := by
         ext x
         exact L.map_add (f x) (g x) } :
      (A →ₗ[ℤ] B) →+ (A →ₗ[ℤ] C))

private theorem homology_map_mapped_torus
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(Torus, X)) (g : C(X, Y)) :
    ((HnFunctorZ 2).map (TopCat.ofHom g)).hom (mappedTorus2ClassZ f) =
      mappedTorus2ClassZ (g.comp f) := by
  have hmap :
      (HnFunctorZ 2).map (TopCat.ofHom f) ≫
          (HnFunctorZ 2).map (TopCat.ofHom g) =
        (HnFunctorZ 2).map (TopCat.ofHom (g.comp f)) :=
    ((HnFunctorZ 2).map_comp (TopCat.ofHom f) (TopCat.ofHom g)).symm
  rw [← torus2ClassZ_naturality f, ← torus2ClassZ_naturality (g.comp f)]
  change (((HnFunctorZ 2).map (TopCat.ofHom f) ≫
      (HnFunctorZ 2).map (TopCat.ofHom g)).hom torus2ClassZ) =
    ((HnFunctorZ 2).map (TopCat.ofHom (g.comp f))).hom torus2ClassZ
  exact congrArg (fun k : HnObjectZ 2 Torus ⟶ HnObjectZ 2 Y =>
    k.hom torus2ClassZ) hmap

private def wholeGaussLinear (m : ℕ) (hm : 0 < m) (eps : ℝ)
    (heps : eps ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) :
    HnZ 2 (PositiveCarrier m hm × PositiveCarrier m hm) →ₗ[ℤ] ℤ :=
  sphere2EquatorCoordinatesZ.toLinearMap.comp
    (((HnFunctorZ 2).map (TopCat.ofHom (wholeSurfaceGaussMap m hm eps heps))).hom)

/-- The physical scalar Gauss form at the two original fixed basepoints. -/
def fixedBaseGaussForm (m : ℕ) (hm : 0 < m) (eps : ℝ)
    (heps : eps ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm))
    (a b : PositiveCarrier m hm) :
    TargetSurfaceH1Z m hm →ₗ[ℤ] TargetSurfaceH1Z m hm →ₗ[ℤ] ℤ := by
  let _ : PathConnectedSpace (PositiveCarrier m hm) :=
    positiveCarrier_pathConnectedSpace m hm
  exact (postcompose (A := H1Z (PositiveCarrier m hm))
    (wholeGaussLinear m hm eps heps)).comp (linearizedTorusBimap a b)

/-- The value on every pair of original loops is the original positive coordinate. -/
theorem fixedBaseGaussForm_loop (m : ℕ) (hm : 0 < m) (eps : ℝ)
    (heps : eps ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm))
    (a b : PositiveCarrier m hm) (alpha : Path a a) (beta : Path b b) :
    fixedBaseGaussForm m hm eps heps a b (loopClassZ alpha) (loopClassZ beta) =
      gaussCoordinate (actualLoopGaussMap m hm alpha beta eps heps) := by
  let _ : PathConnectedSpace (PositiveCarrier m hm) :=
    positiveCarrier_pathConnectedSpace m hm
  change wholeGaussLinear m hm eps heps
    (h1TorusBimap a b (loopClassZ alpha) (loopClassZ beta)) = _
  rw [h1TorusBimap_loop]
  change sphere2EquatorCoordinatesZ
    (((HnFunctorZ 2).map (TopCat.ofHom (wholeSurfaceGaussMap m hm eps heps))).hom
      (mappedTorus2ClassZ (loopPairMap alpha beta))) = _
  rw [homology_map_mapped_torus]
  rw [actualLoopGaussMap_eq_wholeSurface_comp, gaussCoordinate,
    torus2ClassZ_naturality]

end KnotHolonomy.ProofExecution20261020.Task0303ScalarGauss
