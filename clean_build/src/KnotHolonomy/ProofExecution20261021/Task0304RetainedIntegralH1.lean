import KnotHolonomy.ProofExecution20261021.Task0304OriginalSurfaceRetainedHomotopyEquivalence
import KnotHolonomy.ProofExecution20261021.Task0304IntegralRationalH1Comparison
import KnotHolonomy.Geometry.SurfaceGenusUniverse
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.Algebra.Module.Equiv.Basic

noncomputable section
open CategoryTheory Function
open scoped TensorProduct Manifold ContDiff Topology
open KnotHolonomy.Geometry SurfaceLocalGeometry SurfaceGenus SurfaceHomology
open SurfaceRelativeMorse SurfaceNativeDiskRecognition SurfaceOuterCollar
open KnotHolonomy.Handoff20261011
open IntegralSingularLoopClass IntegralHurewiczBackward IntegralHurewiczLeftInverse
set_option autoImplicit false
universe u w

namespace KnotHolonomy.ProofExecution20261021.Task0304RetainedIntegralH1

open Task0304IntegralRationalH1Comparison SurfaceGenusUniverse
open KnotHolonomy.Topology.SingularLoopClass

private theorem pathConnectedULift (X : Type) [TopologicalSpace X] [PathConnectedSpace X] :
    PathConnectedSpace (ULift.{u} X) :=
  (show Surjective (ULift.up : X → ULift.{u} X) from fun x => ⟨x.down, rfl⟩).pathConnectedSpace
    continuous_uliftUp

/-- Actual down/up, not a relabelled homology certificate. -/
private def fundamentalGroupULiftEquiv {X : Type} [TopologicalSpace X] (x : X) :
    FundamentalGroup (ULift.{u} X) (ULift.up x) ≃* FundamentalGroup X x where
  toFun := FundamentalGroup.map ⟨ULift.down, continuous_uliftDown⟩ (ULift.up x)
  invFun := FundamentalGroup.map ⟨ULift.up, continuous_uliftUp⟩ x
  left_inv g := by
    refine Quotient.inductionOn g ?_
    intro gamma
    rfl
  right_inv g := by
    refine Quotient.inductionOn g ?_
    intro gamma
    rfl
  map_mul' a b := (FundamentalGroup.map ⟨ULift.down, continuous_uliftDown⟩
    (ULift.up x)).map_mul a b

private def abelianLoopULiftEquiv {X : Type} [TopologicalSpace X] (x : X) :
    AbelianLoopModuleZ (ULift.up x : ULift.{u} X) ≃ₗ[ℤ] AbelianLoopModuleZ x :=
  (fundamentalGroupULiftEquiv x).abelianizationCongr.toAdditive.toIntLinearEquiv

/-- Integral singular H1 under the actual universe lift, with an explicit basepoint. -/
def integralH1ULiftEquiv {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    (x : X) : H1Z (ULift.{u} X) ≃ₗ[ℤ] H1Z X := by
  letI : PathConnectedSpace (ULift.{u} X) := pathConnectedULift X
  exact ((IntegralHurewiczEquiv.degreeOneHurewiczZ (ULift.up x)).symm.trans
    (abelianLoopULiftEquiv x)).trans (IntegralHurewiczEquiv.degreeOneHurewiczZ x)

private theorem integralH1ULiftEquiv_loop {X : Type} [TopologicalSpace X]
    [PathConnectedSpace X] (x : X)
    (gamma : Path (ULift.up x : ULift.{u} X) (ULift.up x)) :
    integralH1ULiftEquiv x (loopClassZ gamma) =
      loopClassZ (gamma.map continuous_uliftDown) := by
  letI : PathConnectedSpace (ULift.{u} X) := pathConnectedULift X
  change IntegralHurewiczEquiv.degreeOneHurewiczZ x
    (abelianLoopULiftEquiv x (backwardAbelianZ (ULift.up x) (loopClassZ gamma))) = _
  rw [backwardAbelianZ_loop]
  change IntegralHurewiczEquiv.degreeOneHurewiczZ x
    (Additive.ofMul ((fundamentalGroupULiftEquiv x).abelianizationCongr
      (Abelianization.of (FundamentalGroup.fromPath ⟦gamma⟧)))) = _
  rw [abelianizationCongr_of]
  change forwardAbelianZ x
    (Additive.ofMul (Abelianization.of
      (FundamentalGroup.fromPath ⟦gamma.map continuous_uliftDown⟧))) = _
  exact forwardAbelianZ_loop x (gamma.map continuous_uliftDown)

private theorem comparison_tmul_loop {Y : Type w} [TopologicalSpace Y]
    [PathConnectedSpace Y] (y : Y) (a : ℚ) (gamma : Path y y) :
    integralRationalH1Equiv y (a ⊗ₜ[ℤ] loopClassZ gamma) = a •
      KnotHolonomy.Topology.SingularLoopClass.loopClass gamma := by
  have hn := (Task0304IntegralRationalH1Comparison.actual_integral_rational_h1_comparison_bundle.{w}).1
    Y y gamma
  calc
    integralRationalH1Equiv y (a ⊗ₜ[ℤ] loopClassZ gamma) =
        integralRationalH1Equiv y (a • ((1 : ℚ) ⊗ₜ[ℤ] loopClassZ gamma)) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    _ = a • integralRationalH1Equiv y ((1 : ℚ) ⊗ₜ[ℤ] loopClassZ gamma) := by rw [map_smul]
    _ = _ := by rw [hn]

private theorem integral_loop_representative {Y : Type w} [TopologicalSpace Y]
    [PathConnectedSpace Y] (y : Y) (z : H1Z Y) :
    ∃ gamma : Path y y, loopClassZ gamma = z := by
  obtain ⟨a, ha⟩ := (IntegralHurewiczEquiv.degreeOneHurewiczZ y).surjective z
  have hab : ∃ gamma : Path y y,
      Abelianization.of (FundamentalGroup.fromPath ⟦gamma⟧) = Additive.toMul a := by
    refine QuotientGroup.induction_on (Additive.toMul a) ?_
    intro g
    change ∃ gamma : Path y y,
      Abelianization.of (FundamentalGroup.fromPath ⟦gamma⟧) =
        Abelianization.of (FundamentalGroup.fromPath (FundamentalGroup.toPath g))
    exact Quotient.inductionOn (FundamentalGroup.toPath g) (fun gamma => ⟨gamma, rfl⟩)
  obtain ⟨gamma, hgamma⟩ := hab
  have ha' : Additive.ofMul (Abelianization.of (FundamentalGroup.fromPath ⟦gamma⟧)) = a :=
    congrArg Additive.ofMul hgamma
  refine ⟨gamma, ?_⟩
  calc
    loopClassZ gamma = IntegralHurewiczEquiv.degreeOneHurewiczZ y
        (Additive.ofMul (Abelianization.of (FundamentalGroup.fromPath ⟦gamma⟧))) :=
      (forwardAbelianZ_loop y gamma).symm
    _ = IntegralHurewiczEquiv.degreeOneHurewiczZ y a :=
      congrArg (IntegralHurewiczEquiv.degreeOneHurewiczZ y) ha'
    _ = z := ha

set_option backward.isDefEq.respectTransparency false in
private theorem rationalULift_loop
    (X : Type) [TopologicalSpace X] (x : X)
    (gamma : Path (ULift.up x : ULift.{u} X) (ULift.up x)) :
    SurfaceGenusUniverse.h1ULiftLinearEquiv X (loopClass gamma) =
      loopClass (gamma.map continuous_uliftDown) := by
  let F := ModuleCat.uliftFunctor.{u, 0} ℚ
  let C0 := actualSingularComplex X
  let CU := actualSingularComplex (ULift.{u} X)
  let CL := liftedSmallComplex.{u} X
  let c : CU ≅ CL := smallChainComparison X
  let gd : Path x x := gamma.map continuous_uliftDown
  let cycIso := (C0.sc 1).mapCyclesIso F
  let homIso := (C0.sc 1).mapHomologyIso F
  have hs : (singularIndexLiftEquiv X 1 (pathSimplex gamma)).down = pathSimplex gd := by
    apply (TopCat.toSSetObjEquiv (TopCat.of X) _).injective
    ext z
    rfl
  have hchain : pathChain gamma ≫ c.hom.f 1 =
      rationalCoefficientLiftIso.hom ≫ F.map (pathChain gd) := by
    change singularι (ULift.{u} X) (pathSimplex gamma) ≫ (smallChainDegreeIso X 1).hom =
      rationalCoefficientLiftIso.hom ≫ F.map (singularι X (pathSimplex gd))
    simpa only [hs, F] using
      (smallChainDegreeIso_generator X (pathSimplex gamma))
  have hi : cycIso.inv ≫ CL.iCycles 1 = F.map (C0.iCycles 1) := by
    change cycIso.inv ≫ ((C0.sc 1).map F).iCycles = F.map (C0.sc 1).iCycles
    rw [← ShortComplex.mapCyclesIso_hom_iCycles (C0.sc 1) F]
    simp only [cycIso, Category.assoc, Iso.inv_hom_id_assoc]
  have hcycles : loopCycle gamma ≫ HomologicalComplex.cyclesMap c.hom 1 ≫ cycIso.hom =
      rationalCoefficientLiftIso.hom ≫ F.map (loopCycle gd) := by
    apply (cancel_mono (cycIso.inv ≫ CL.iCycles 1)).1
    calc
      (loopCycle gamma ≫ HomologicalComplex.cyclesMap c.hom 1 ≫ cycIso.hom) ≫
          (cycIso.inv ≫ CL.iCycles 1) = pathChain gamma ≫ c.hom.f 1 := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
        rw [HomologicalComplex.cyclesMap_i]
        rw [← Category.assoc]
        change (loopCycle gamma ≫ (chainComplexQ (ULift.{u} X)).iCycles 1) ≫ c.hom.f 1 = _
        rw [loopCycle_iCycles]
      _ = rationalCoefficientLiftIso.hom ≫ F.map (pathChain gd) := hchain
      _ = (rationalCoefficientLiftIso.hom ≫ F.map (loopCycle gd)) ≫
          (cycIso.inv ≫ CL.iCycles 1) := by
        rw [hi]
        simp only [Category.assoc, ← F.map_comp]
        change _ = rationalCoefficientLiftIso.hom ≫ F.map (loopCycle gd ≫ (chainComplexQ X).iCycles 1)
        rw [loopCycle_iCycles]
  have hpi : CL.homologyπ 1 ≫ homIso.hom =
      cycIso.hom ≫ F.map (C0.homologyπ 1) := by
    change ((C0.sc 1).map F).homologyπ ≫ homIso.hom = cycIso.hom ≫ F.map (C0.sc 1).homologyπ
    dsimp only [homIso, cycIso]
    rw [(C0.sc 1).homologyData.left.mapCyclesIso_eq F,
      (C0.sc 1).homologyData.left.mapHomologyIso_eq F]
    simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc,
      ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom_assoc]
    change ((C0.sc 1).homologyData.left.map F).cyclesIso.hom ≫
        F.map (C0.sc 1).homologyData.left.π ≫ F.map (C0.sc 1).homologyData.left.homologyIso.inv =
      ((C0.sc 1).homologyData.left.map F).cyclesIso.hom ≫
        F.map (C0.sc 1).homologyData.left.cyclesIso.inv ≫ F.map (C0.sc 1).homologyπ
    rw [← F.map_comp, (C0.sc 1).homologyData.left.π_comp_homologyIso_inv, F.map_comp]
  have hclasses : loopClassMap gamma ≫ HomologicalComplex.homologyMap c.hom 1 ≫ homIso.hom =
      rationalCoefficientLiftIso.hom ≫ F.map (loopClassMap gd) := by
    calc
      loopClassMap gamma ≫ HomologicalComplex.homologyMap c.hom 1 ≫ homIso.hom =
          loopCycle gamma ≫ HomologicalComplex.cyclesMap c.hom 1 ≫
            CL.homologyπ 1 ≫ homIso.hom := by
        simp only [loopClassMap, Category.assoc,
          HomologicalComplex.homologyπ_naturality_assoc]
      _ = loopCycle gamma ≫ HomologicalComplex.cyclesMap c.hom 1 ≫
          cycIso.hom ≫ F.map (C0.homologyπ 1) := by rw [hpi]
      _ = rationalCoefficientLiftIso.hom ≫ F.map (loopClassMap gd) := by
        have hc := congrArg (fun k => k ≫ F.map (C0.homologyπ 1)) hcycles
        change _ = rationalCoefficientLiftIso.hom ≫ F.map (loopCycle gd ≫ (chainComplexQ X).homologyπ 1) at hc
        simpa only [Category.assoc, ← F.map_comp, loopClassMap] using hc
  have heval := congrArg
    (fun h : rationalCoefficient.{u} ⟶ F.obj (H1Object X) =>
      (h.hom (ULift.up (1 : ℚ))).down) hclasses
  change (homIso.hom.hom ((HomologicalComplex.homologyMap c.hom 1).hom (loopClass gamma))).down = loopClass gd
  change (homIso.hom.hom ((HomologicalComplex.homologyMap c.hom 1).hom
      ((loopClassMap gamma).hom (ULift.up (1 : ℚ))))).down =
    (loopClassMap gd).hom (ULift.up (1 : ℚ)) at heval
  exact heval


private theorem coefficientULift_square (X : Type) [TopologicalSpace X]
    [PathConnectedSpace X] [PathConnectedSpace (ULift.{u} X)]
    (x : X) (z : ℚ ⊗[ℤ] H1Z (ULift.{u} X)) :
    integralRationalH1Equiv x
        ((integralH1ULiftEquiv x : H1Z (ULift.{u} X) ≃ₗ[ℤ] H1Z X).toLinearMap.baseChange ℚ z) =
      SurfaceGenusUniverse.h1ULiftLinearEquiv X
        (integralRationalH1Equiv (ULift.up x : ULift.{u} X) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a z =>
      obtain ⟨gamma, rfl⟩ := integral_loop_representative (ULift.up x : ULift.{u} X) z
      have hmap : (integralH1ULiftEquiv x : H1Z (ULift.{u} X) ≃ₗ[ℤ] H1Z X).toLinearMap
          (loopClassZ gamma) = loopClassZ (gamma.map continuous_uliftDown) := by
        exact integralH1ULiftEquiv_loop x gamma
      rw [LinearMap.baseChange_tmul, hmap, comparison_tmul_loop,
        comparison_tmul_loop, map_smul, rationalULift_loop]
  | add z z' hz hz' => simp only [map_add, hz, hz']

/-- Original retained inclusion, including its actual universe-lifted integer H1.
The rational square uses the existing chain-based h1ULiftLinearEquiv exactly. -/
theorem original_retained_integral_h1_bundle (S : CompactOrientedSurface.{0}) :
    let f := initialRelativeFunction (S := S.core.carrier)
    let bc := core_boundary_conditions S.core
    let eps := collarWidth f bc
    ∃ hS : PathConnectedSpace S.core.carrier,
      letI : PathConnectedSpace S.core.carrier := hS
      ∀ (a : ℝ), 0 < a → a < eps →
        let R := ↥{p : S.core.carrier | f p ≤ 1 - a}
        ∃ hR : PathConnectedSpace R,
          letI : PathConnectedSpace R := hR
          ∃ hUR : PathConnectedSpace (ULift.{u} R),
            letI : PathConnectedSpace (ULift.{u} R) := hUR
            ∃ EZ0 : H1Z R ≃ₗ[ℤ] H1Z S.core.carrier,
              let i0 : C(R, S.core.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
              EZ0.toLinearMap = (H1ZFunctor.map (TopCat.ofHom i0)).hom ∧
              (∀ (x : R) (gamma : Path x x),
                EZ0 (loopClassZ gamma) = loopClassZ (gamma.map continuous_subtype_val)) ∧
              (∀ x : R,
                ∃ EZ : H1Z (ULift.{u} R) ≃ₗ[ℤ] H1Z S.core.carrier,
                  EZ = (integralH1ULiftEquiv x : H1Z (ULift.{u} R) ≃ₗ[ℤ] H1Z R).trans EZ0 ∧
                  (∀ gamma : Path (ULift.up x : ULift.{u} R) (ULift.up x),
                    EZ (loopClassZ gamma) =
                      loopClassZ (gamma.map (continuous_subtype_val.comp continuous_uliftDown))) ∧
                  (∀ z : ℚ ⊗[ℤ] H1Z (ULift.{u} R),
                    integralRationalH1Equiv (i0 x) (EZ.toLinearMap.baseChange ℚ z) =
                      (H1Functor.map (TopCat.ofHom i0)).hom
                        (SurfaceGenusUniverse.h1ULiftLinearEquiv R
                          (integralRationalH1Equiv (ULift.up x : ULift.{u} R) z)))) := by
  letI : LocallyPathConnectedSpace S.core.carrier :=
    ChartedSpace.locallyPathConnectedSpace HalfPlane S.core.carrier
  have hS : PathConnectedSpace S.core.carrier := PathConnectedSpace.of_locallyPathConnectedSpace
  refine ⟨hS, ?_⟩
  letI : PathConnectedSpace S.core.carrier := hS
  intro a ha hae
  dsimp only
  let f := initialRelativeFunction (S := S.core.carrier)
  let R := ↥{p : S.core.carrier | f p ≤ 1 - a}
  let i0 : C(R, S.core.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨r, H, _hfix, hr, e, _hefun, heinv, _LQ, _hLQ, _hfin, _hgenus⟩ :=
    Task0304OriginalSurfaceRetainedHomotopyEquivalence.original_surface_retained_homotopy_equivalence
      S a ha hae
  have hsurj : Surjective r := fun p => ⟨p.val, hr p⟩
  have hR : PathConnectedSpace R := hsurj.pathConnectedSpace r.continuous
  refine ⟨hR, ?_⟩
  letI : PathConnectedSpace R := hR
  have hUR : PathConnectedSpace (ULift.{u} R) := pathConnectedULift R
  refine ⟨hUR, ?_⟩
  letI : PathConnectedSpace (ULift.{u} R) := hUR
  let EZ0 : H1Z R ≃ₗ[ℤ] H1Z S.core.carrier := homotopyEquivHnZLinearEquiv 1 e.symm
  have hEZ0 : EZ0.toLinearMap = (H1ZFunctor.map (TopCat.ofHom i0)).hom := by
    change ((HnFunctorZ 1).map (TopCat.ofHom e.invFun)).hom = _
    rw [heinv]
  refine ⟨EZ0, hEZ0, ?_, ?_⟩
  · intro x gamma
    change EZ0.toLinearMap (loopClassZ gamma) = _
    rw [hEZ0, loopClassZ_map]
  · intro x
    refine ⟨(integralH1ULiftEquiv x : H1Z (ULift.{u} R) ≃ₗ[ℤ] H1Z R).trans EZ0, rfl, ?_, ?_⟩
    · intro gamma
      change EZ0 (integralH1ULiftEquiv x (loopClassZ gamma)) = _
      rw [integralH1ULiftEquiv_loop]
      change EZ0.toLinearMap (loopClassZ (gamma.map continuous_uliftDown)) = _
      rw [hEZ0, loopClassZ_map]
      congr 1
    · intro z
      change integralRationalH1Equiv (i0 x)
        (((EZ0.toLinearMap.comp
          (integralH1ULiftEquiv x : H1Z (ULift.{u} R) ≃ₗ[ℤ] H1Z R).toLinearMap).baseChange ℚ) z) = _
      rw [LinearMap.baseChange_comp, LinearMap.comp_apply, hEZ0]
      rw [(Task0304IntegralRationalH1Comparison.actual_integral_rational_h1_comparison_bundle.{0}).2.1
        R S.core.carrier i0 x]
      exact congrArg (fun y => (H1Functor.map (TopCat.ofHom i0)).hom y)
        (coefficientULift_square R x z)

end KnotHolonomy.ProofExecution20261021.Task0304RetainedIntegralH1
