import KnotHolonomy.Handoff20261011.IntegralHurewiczEquiv
import KnotHolonomy.Topology.RationalHurewiczEquiv
import KnotHolonomy.Topology.SingularLoopNaturality
import KnotHolonomy.Handoff20261011.IntegralHurewiczPhysicalBasis
import Mathlib.LinearAlgebra.TensorProduct.Tower

noncomputable section
open CategoryTheory
open scoped TensorProduct
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Handoff20261011
open IntegralSingularLoopClass IntegralHurewiczPhysicalBasis
open KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
set_option autoImplicit false
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304IntegralRationalH1Comparison

/-- Actual integral singular H1, extended to Q, compared with actual rational
singular H1.  The only ingredients are the two existing Hurewicz equivalences. -/
def integralRationalH1Equiv {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]
    (x : X) : (ℚ ⊗[ℤ] H1Z X) ≃ₗ[ℚ] H1Q X :=
  ((IntegralHurewiczEquiv.degreeOneHurewiczZ x).symm.baseChange
    ℤ ℚ (H1Z X) (IntegralHurewiczBackward.AbelianLoopModuleZ x)).trans
      (KnotHolonomy.Topology.RationalHurewicz.degreeOneHurewiczQ x)

private theorem comparison_tmul_loop {X : Type u} [TopologicalSpace X]
    [PathConnectedSpace X] (x : X) (a : ℚ) (gamma : Path x x) :
    integralRationalH1Equiv x (a ⊗ₜ[ℤ] loopClassZ gamma) = a • loopClass gamma := by
  change KnotHolonomy.Topology.RationalHurewicz.forwardTensor x
    (((IntegralHurewiczEquiv.degreeOneHurewiczZ x).symm.baseChange
      ℤ ℚ (H1Z X) (IntegralHurewiczBackward.AbelianLoopModuleZ x))
        (a ⊗ₜ[ℤ] loopClassZ gamma)) = _
  rw [LinearEquiv.baseChange_tmul]
  change KnotHolonomy.Topology.RationalHurewicz.forwardTensor x
    (a ⊗ₜ[ℤ] IntegralHurewiczLeftInverse.backwardAbelianZ x (loopClassZ gamma)) = _
  rw [IntegralHurewiczLeftInverse.backwardAbelianZ_loop]
  exact KnotHolonomy.Topology.RationalHurewicz.forwardTensor_loop x a gamma

/-- Only quotient representatives are unpacked here; integral Hurewicz is reused. -/
private theorem integral_loop_representative {X : Type u} [TopologicalSpace X]
    [PathConnectedSpace X] (x : X) (v : H1Z X) :
    ∃ gamma : Path x x, loopClassZ gamma = v := by
  obtain ⟨a, ha⟩ := (IntegralHurewiczEquiv.degreeOneHurewiczZ x).surjective v
  have hab : ∃ gamma : Path x x,
      Abelianization.of (FundamentalGroup.fromPath ⟦gamma⟧) = Additive.toMul a := by
    refine QuotientGroup.induction_on (Additive.toMul a) ?_
    intro g
    change ∃ gamma : Path x x,
      Abelianization.of (FundamentalGroup.fromPath ⟦gamma⟧) =
        Abelianization.of (FundamentalGroup.fromPath (FundamentalGroup.toPath g))
    exact Quotient.inductionOn (FundamentalGroup.toPath g) (fun gamma => ⟨gamma, rfl⟩)
  obtain ⟨gamma, hgamma⟩ := hab
  have ha' : Additive.ofMul (Abelianization.of (FundamentalGroup.fromPath ⟦gamma⟧)) = a :=
    congrArg Additive.ofMul hgamma
  refine ⟨gamma, ?_⟩
  calc
    loopClassZ gamma = IntegralHurewiczEquiv.degreeOneHurewiczZ x
        (Additive.ofMul (Abelianization.of (FundamentalGroup.fromPath ⟦gamma⟧))) :=
      (IntegralHurewiczLeftInverse.forwardAbelianZ_loop x gamma).symm
    _ = IntegralHurewiczEquiv.degreeOneHurewiczZ x a :=
      congrArg (IntegralHurewiczEquiv.degreeOneHurewiczZ x) ha'
    _ = v := ha

private theorem comparison_natural {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] [PathConnectedSpace Y]
    (f : C(X, Y)) (x : X) (v : ℚ ⊗[ℤ] H1Z X) :
    integralRationalH1Equiv (f x)
        (((H1ZFunctor.map (TopCat.ofHom f)).hom.baseChange ℚ) v) =
      (H1Functor.map (TopCat.ofHom f)).hom (integralRationalH1Equiv x v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a z =>
      obtain ⟨gamma, rfl⟩ := integral_loop_representative x z
      rw [LinearMap.baseChange_tmul, loopClassZ_map, comparison_tmul_loop,
        comparison_tmul_loop, map_smul,
        KnotHolonomy.Topology.SingularLoopNaturality.loopClass_map]
  | add v w hv hw =>
      simp only [map_add, hv, hw]

/-- One connected coefficient-comparison result, retaining actual spaces, actual
continuous maps, basepoints, integral physical basis loops and their singular classes.
It does not produce an integral kernel or a bounding W. -/
theorem actual_integral_rational_h1_comparison_bundle :
    (∀ (X : Type u) [TopologicalSpace X] [PathConnectedSpace X]
      (x : X) (gamma : Path x x),
      integralRationalH1Equiv x ((1 : ℚ) ⊗ₜ[ℤ] loopClassZ gamma) = loopClass gamma) ∧
    (∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
      [PathConnectedSpace X] [PathConnectedSpace Y]
      (f : C(X, Y)) (x : X) (v : ℚ ⊗[ℤ] H1Z X),
      integralRationalH1Equiv (f x)
          (((H1ZFunctor.map (TopCat.ofHom f)).hom.baseChange ℚ) v) =
        (H1Functor.map (TopCat.ofHom f)).hom (integralRationalH1Equiv x v)) ∧
    (∀ (m : ℕ) (hm : 0 < m),
      letI : PathConnectedSpace (PositiveCarrier m hm) := actualCarrier_pathConnectedSpace m hm
      ∀ i : Fin 2,
        integralRationalH1Equiv.{0} ((TargetSeifertPairing.carrierLoop m hm i) 0)
          ((1 : ℚ) ⊗ₜ[ℤ] targetCarrierIntegralBasis m hm i) =
            loopClass (TargetSeifertPairing.carrierLoop m hm i)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X _ _ x gamma
    simpa only [one_smul] using comparison_tmul_loop x 1 gamma
  · intro X Y _ _ _ _ f x v
    exact comparison_natural f x v
  · intro m hm
    letI : PathConnectedSpace (PositiveCarrier m hm) := actualCarrier_pathConnectedSpace m hm
    intro i
    rw [targetCarrierIntegralBasis_loopClass]
    simpa only [one_smul, Path.source] using
      comparison_tmul_loop _ 1 (TargetSeifertPairing.carrierLoop m hm i)

end KnotHolonomy.ProofExecution20261021.Task0304IntegralRationalH1Comparison
