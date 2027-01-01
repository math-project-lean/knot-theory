import KnotHolonomy.ContractRevision20261020.NativeCoverCartanCalculus
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Local finite-coordinate rules for the same cover connection. These
rules are used with the actual coordinate derivatives of coverBaseExtension
and the actual lifts of Dref along fixed-chart fields. -/
noncomputable section
open Set Function Bundle Manifold Filter
open scoped Topology Manifold ContDiff BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ContractRevision20261020.NativeCoverDirectionAlgebra
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open NativeCoverCoefficientCurvature NativeCoverCartanCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

theorem coverDirection_congr (B : CoverCoefficients)
    (f g : Model 4 → AdjointModel) (v z : Model 4)
    (hfg : f =ᶠ[𝓝 z] g) : coverDirection B f v z = coverDirection B g v z := by
  unfold coverDirection
  rw [hfg.fderiv_eq, hfg.eq_of_nhds]

theorem coverDirection_smul (B : CoverCoefficients) (c : Model 4 → ℝ)
    (g : Model 4 → AdjointModel) (v z : Model 4)
    (hc : DifferentiableAt ℝ c z) (hg : DifferentiableAt ℝ g z) :
    coverDirection B (fun x => c x • g x) v z =
      fderiv ℝ c z v • g z + c z • coverDirection B g v z := by
  have h := hc.hasFDerivAt.smul hg.hasFDerivAt
  change fderiv ℝ (c • g) z v + B z v (c z • g z) = _
  rw [h.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, map_smul, coverDirection, smul_add]
  abel

theorem coverDirection_sum {r : ℕ} (B : CoverCoefficients)
    (g : Fin r → Model 4 → AdjointModel) (v z : Model 4)
    (hg : ∀ j, DifferentiableAt ℝ (g j) z) :
    coverDirection B (fun x => ∑ j : Fin r, g j x) v z =
      ∑ j : Fin r, coverDirection B (g j) v z := by
  unfold coverDirection
  rw [fderiv_fun_sum (fun j _ => hg j)]
  simp only [ContinuousLinearMap.sum_apply, map_sum, Finset.sum_add_distrib]

def gradientCoefficient {r : ℕ} (y : Model 4 → Model r)
    (w : Model 4) (j : Fin r) (z : Model 4) : ℝ := fderiv ℝ y z w j

theorem gradientCoefficient_hasFDerivAt {r : ℕ} (y : Model 4 → Model r)
    (w : Model 4) (j : Fin r) (z : Model 4) (hy : ContDiffAt ℝ ∞ y z) :
    HasFDerivAt (gradientCoefficient y w j)
      (((EuclideanSpace.proj j).comp (ContinuousLinearMap.apply ℝ (Model r) w)).comp
        (fderiv ℝ (fderiv ℝ y) z)) z := by
  exact ((EuclideanSpace.proj j).comp (ContinuousLinearMap.apply ℝ (Model r) w)).hasFDerivAt.comp z
    ((hy.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt

theorem gradientCoefficient_fderiv {r : ℕ} (y : Model 4 → Model r)
    (w : Model 4) (j : Fin r) (z v : Model 4) (hy : ContDiffAt ℝ ∞ y z) :
    fderiv ℝ (gradientCoefficient y w j) z v =
      fderiv ℝ (fderiv ℝ y) z v w j := by
  rw [(gradientCoefficient_hasFDerivAt y w j z hy).fderiv]
  rfl

/-- Commuting the pulled-back first derivative cancels the second
derivatives of the SAME actual coordinate map y. This is the finite local
calculus step in curvature naturality, before native Cartan substitution. -/
theorem coverOperatorCurvature_of_gradient_relation {r : ℕ}
    (B : CoverCoefficients) (f : Model 4 → AdjointModel)
    (g : Fin r → Model 4 → AdjointModel) (y : Model 4 → Model r)
    (z v w : Model 4) (hf : ContDiffAt ℝ ∞ f z)
    (hg : ∀ j, ContDiffAt ℝ ∞ (g j) z) (hy : ContDiffAt ℝ ∞ y z)
    (hB : DifferentiableAt ℝ B z)
    (hpull : ∀ ξ : Model 4, coverDirection B f ξ =ᶠ[𝓝 z]
      (fun x => ∑ j : Fin r, gradientCoefficient y ξ j x • g j x)) :
    coverOperatorCurvature B z v w (f z) =
      ∑ j : Fin r, (gradientCoefficient y w j z • coverDirection B (g j) v z -
        gradientCoefficient y v j z • coverDirection B (g j) w z) := by
  have hcoeff (ξ : Model 4) (j : Fin r) :=
    (gradientCoefficient_hasFDerivAt y ξ j z hy).differentiableAt
  have hgs (j : Fin r) := (hg j).differentiableAt (by simp)
  have hsum (ξ : Model 4) (j : Fin r) :
      DifferentiableAt ℝ (fun x => gradientCoefficient y ξ j x • g j x) z :=
    (hcoeff ξ j).smul (hgs j)
  rw [← coverDirection_Cartan B f z v w hf hB,
    coverDirection_congr B _ _ v z (hpull w),
    coverDirection_congr B _ _ w z (hpull v),
    coverDirection_sum B _ v z (hsum w),
    coverDirection_sum B _ w z (hsum v), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [coverDirection_smul B _ _ v z (hcoeff w j) (hgs j),
    coverDirection_smul B _ _ w z (hcoeff v j) (hgs j),
    gradientCoefficient_fderiv y w j z v hy,
    gradientCoefficient_fderiv y v j z w hy,
    (hy.isSymmSndFDerivAt (by simp)).eq v w]
  abel

#print axioms coverOperatorCurvature_of_gradient_relation

end KnotHolonomy.ContractRevision20261020.NativeCoverDirectionAlgebra
