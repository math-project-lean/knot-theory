import KnotHolonomy.ProofExecution20261021.Task0304ActualBasedLoopPositiveMultiple
import KnotHolonomy.Topology.CircleFundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Topology.Homeomorph.Lemmas

/-!
Actual rational H1 of the universe-lifted multiplicative complex unit circle.
The winding coordinate is built from the actual fundamental-group map of
ULift.down. Rational Hurewicz then uses the unchanged rank-one coefficient.
This is a source draft; no sphere subdivision or Mayer--Vietoris conclusion
is asserted here.
-/
noncomputable section
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualCircleH1QGenerator

open CategoryTheory AlgebraicTopology
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.RationalHurewicz
open KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.ProofExecution20261021.Task0304ActualBasedLoopPositiveMultiple
open scoped TensorProduct

set_option autoImplicit false

/-- This is the actual down-map on fundamental groups, followed by winding. -/
private def liftedCircleWindingEquiv :
    FundamentalGroup (ULift.{u} Circle) (ULift.up (1 : Circle)) ≃*
      Multiplicative ℤ :=
  by
    let e : FundamentalGroupoid (ULift.{u} Circle) ≌ FundamentalGroupoid Circle :=
      FundamentalGroupoidFunctor.equivOfHomotopyEquiv
        (Homeomorph.ulift : ULift.{u} Circle ≃ₜ Circle).toHomotopyEquiv
    let ep : FundamentalGroup (ULift.{u} Circle) (ULift.up (1 : Circle)) ≃*
        FundamentalGroup Circle (1 : Circle) :=
      e.fullyFaithfulFunctor.mulEquivEnd
        (FundamentalGroupoid.mk (ULift.up (1 : Circle) : ULift.{u} Circle))
    exact ep.trans circlePi1EquivInt

/-- Abelianization is performed on the lifted circle, without changing H1 coefficients. -/
private def liftedCircleAbelianCoordinatesZ :
    AbelianLoopModule (ULift.up (1 : Circle) : ULift.{u} Circle) ≃ₗ[ℤ] ℤ :=
  (liftedCircleWindingEquiv.abelianizationCongr.trans
    (Abelianization.equivOfComm (H := Multiplicative ℤ)).symm).toAdditiveLeft.toIntLinearEquiv

private theorem liftedCircleAbelianCoordinatesZ_of
    (p : FundamentalGroup (ULift.{u} Circle) (ULift.up (1 : Circle))) :
    liftedCircleAbelianCoordinatesZ (Additive.ofMul (Abelianization.of p)) =
      Multiplicative.toAdd (liftedCircleWindingEquiv p) := by
  change Multiplicative.toAdd
      ((Abelianization.equivOfComm (H := Multiplicative ℤ)).symm
        (liftedCircleWindingEquiv.abelianizationCongr (Abelianization.of p))) = _
  rw [abelianizationCongr_of]
  rfl

/-- Genuine rational Hurewicz followed by the tensor extension of winding. -/
private def liftedCircleH1QCoordinates :
    H1Q (ULift.{u} Circle) ≃ₗ[ℚ] ℚ := by
  letI : PathConnectedSpace (ULift.{u} Circle) :=
    (Homeomorph.ulift : ULift.{u} Circle ≃ₜ Circle).symm.pathConnectedSpace
  exact (degreeOneHurewiczQ (ULift.up (1 : Circle) : ULift.{u} Circle)).symm.trans
    ((liftedCircleAbelianCoordinatesZ.baseChange ℤ ℚ
        (AbelianLoopModule (ULift.up (1 : Circle) : ULift.{u} Circle)) ℤ).trans
      (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ))

/-- The coordinate of an actual rational singular loop is its actual winding integer. -/
private theorem liftedCircleH1QCoordinates_loop
    (γ : Path (ULift.up (1 : Circle) : ULift.{u} Circle) (ULift.up (1 : Circle))) :
    liftedCircleH1QCoordinates (loopClass γ) =
      ((Multiplicative.toAdd
        (liftedCircleWindingEquiv (FundamentalGroup.fromPath ⟦γ⟧)) : ℤ) : ℚ) := by
  letI : PathConnectedSpace (ULift.{u} Circle) :=
    (Homeomorph.ulift : ULift.{u} Circle ≃ₜ Circle).symm.pathConnectedSpace
  let x : ULift.{u} Circle := ULift.up (1 : Circle)
  let A := AbelianLoopModule x
  let B : A ≃ₗ[ℤ] ℤ := liftedCircleAbelianCoordinatesZ
  let E := degreeOneHurewiczQ x
  let a : A := Additive.ofMul (Abelianization.of (FundamentalGroup.fromPath ⟦γ⟧))
  have hE : E ((1 : ℚ) ⊗ₜ[ℤ] a) = loopClass γ := by
    simpa only [one_smul] using (degreeOneHurewiczQ_loop x (1 : ℚ) γ)
  have hback : E.symm (loopClass γ) = (1 : ℚ) ⊗ₜ[ℤ] a := by
    rw [← hE]
    exact E.symm_apply_apply _
  have hBa : B a = Multiplicative.toAdd
      (liftedCircleWindingEquiv (FundamentalGroup.fromPath ⟦γ⟧)) :=
    liftedCircleAbelianCoordinatesZ_of _
  calc
    liftedCircleH1QCoordinates (loopClass γ) = (B a : ℚ) := by
      change TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ
        ((B.baseChange ℤ ℚ A ℤ) (E.symm (loopClass γ))) = _
      rw [hback]
      change (B a) • (1 : ℚ) = (B a : ℚ)
      simp only [zsmul_eq_mul, mul_one]
    _ = _ := congrArg (fun n : ℤ => (n : ℚ)) hBa

/-- A nonzero generator for the literal singular H1 object with the same lifted Q coefficient. -/
theorem actual_circle_h1q_generator :
    let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
    let H : ModuleCat.{u} ℚ :=
      ((singularHomologyFunctor (ModuleCat.{u} ℚ) 1).obj R).obj
        (TopCat.of (ULift.{u} Circle))
    ∃ g : H, g ≠ 0 ∧ ∀ z : H, ∃ q : ℚ, z = q • g := by
  change ∃ g : H1Q (ULift.{u} Circle),
    g ≠ 0 ∧ ∀ z : H1Q (ULift.{u} Circle), ∃ q : ℚ, z = q • g
  letI : PathConnectedSpace (ULift.{u} Circle) :=
    (Homeomorph.ulift : ULift.{u} Circle ≃ₜ Circle).symm.pathConnectedSpace
  let x : ULift.{u} Circle := ULift.up (1 : Circle)
  let C : H1Q (ULift.{u} Circle) ≃ₗ[ℚ] ℚ := liftedCircleH1QCoordinates
  let g : H1Q (ULift.{u} Circle) := C.symm 1
  have hCg : C g = 1 := C.apply_symm_apply 1
  have hg : g ≠ 0 := by
    intro h
    have h1 := congrArg C h
    rw [hCg, map_zero] at h1
    exact one_ne_zero h1
  refine ⟨g, hg, ?_⟩
  intro z
  obtain ⟨n, hn, γ, hγ⟩ := actual_h1q_positive_multiple_based_loop x z
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hcoord : C (loopClass γ) =
      ((Multiplicative.toAdd
        (liftedCircleWindingEquiv (FundamentalGroup.fromPath ⟦γ⟧)) : ℤ) : ℚ) :=
    liftedCircleH1QCoordinates_loop γ
  let q : ℚ := (n : ℚ)⁻¹ *
    ((Multiplicative.toAdd
      (liftedCircleWindingEquiv (FundamentalGroup.fromPath ⟦γ⟧)) : ℤ) : ℚ)
  refine ⟨q, C.injective ?_⟩
  calc
    C z = (n : ℚ)⁻¹ * ((n : ℚ) * C z) := by
      rw [← mul_assoc, inv_mul_cancel₀ hnQ, one_mul]
    _ = (n : ℚ)⁻¹ * C (loopClass γ) := by
      rw [hγ, map_smul, smul_eq_mul]
    _ = q := by
      rw [hcoord]
    _ = C (q • g) := by
      rw [map_smul, hCg, smul_eq_mul, mul_one]

end KnotHolonomy.ProofExecution20261021.Task0304ActualCircleH1QGenerator
