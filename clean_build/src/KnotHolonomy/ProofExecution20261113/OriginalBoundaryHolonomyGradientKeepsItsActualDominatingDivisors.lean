import KnotHolonomy.FullContracts20261013.CobordismPerturbationData
import KnotHolonomy.FullContracts20261013.FloerPerturbations
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
The original physical gradient transports across dominating divisors on the same generators.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 450000

open Set Function Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientKeepsItsActualDominatingDivisors

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

def ExpectedWholeB2560 : Prop :=
  ∀ (K : Representative) (ν : ℕ) (P Q : WeightedFamily K),
    Q.generator = P.generator → (∀ i, P.weight i ≤ Q.weight i) →
    ∀ V : SmoothGradientOutput ν P,
    ∃ T : Perturbation →L[ℝ] Perturbation,
      ‖T‖ ≤ 1 ∧
      (∀ p i, T p i = p i * (P.weight i / Q.weight i)) ∧
      (∀ p i, coefficient P (T p) i = coefficient Q p i) ∧
      (∀ p A i, seriesTerm P (T p) A i = seriesTerm Q p A i) ∧
      (∀ p A, seriesValue P (T p) A = seriesValue Q p A) ∧
      (∀ (p : Perturbation) (A B : SmoothConnection K),
        (fun t : ℝ => seriesValue P (T p) (affineLine A B t)) =
          (fun t : ℝ => seriesValue Q p (affineLine A B t))) ∧
      (∀ i : ℕ, T (lp.single 1 i (Q.weight i)) = lp.single 1 i (P.weight i)) ∧
      (∀ (p : Perturbation) (m : ℕ),
        T (∑ i ∈ Finset.range m, (lp.single 1 i (p i) : Perturbation)) =
          ∑ i ∈ Finset.range m, (lp.single 1 i (T p i) : Perturbation)) ∧
      (∀ (p c : Perturbation) (m : ℕ),
        (∀ i, c i = if i < m then p i else 0) →
        ∀ i, T c i = if i < m then T p i else 0) ∧
      ∃ VQ : SmoothGradientOutput ν Q,
        (∀ p A, VQ.gradient p A = V.gradient (T p) A) ∧
        (∀ (p : Perturbation) (A : SmoothConnection K) (x : Complement K) (i : Fin 3),
          (VQ.gradient p A).val x (patchedConeFrame K (ν : ℝ) 1 x i) =
            (V.gradient (T p) A).val x (patchedConeFrame K (ν : ℝ) 1 x i)) ∧
        (∀ (j : ℕ) (A : SmoothConnection K),
          VQ.gradient (lp.single 1 j (Q.weight j)) A =
            V.gradient (lp.single 1 j (P.weight j)) A) ∧
        (∀ (j : ℕ) (A : SmoothConnection K) (x : Complement K) (i : Fin 3),
          (VQ.gradient (lp.single 1 j (Q.weight j)) A).val x
              (patchedConeFrame K (ν : ℝ) 1 x i) =
            (V.gradient (lp.single 1 j (P.weight j)) A).val x
              (patchedConeFrame K (ν : ℝ) 1 x i)) ∧
        (∀ (p : Perturbation) (A B : SmoothConnection K) (x : Complement K),
          tracePairingDensity ν (VQ.gradient p A) B x =
            -(1 / 2 : ℝ) * ∑ i : Fin 3,
              (Matrix.trace ((V.gradient (T p) A).val x
                (patchedConeFrame K (ν : ℝ) 1 x i) *
                  B.val x (patchedConeFrame K (ν : ℝ) 1 x i))).re) ∧
        ∀ (p : Perturbation) (A B : SmoothConnection K),
          HasCompactSupport (testNormSquare ν B) →
          Integrable (tracePairingDensity ν (VQ.gradient p A) B) (patchedConeMeasure K (ν : ℝ)) ∧
          (∫ x, tracePairingDensity ν (VQ.gradient p A) B x ∂patchedConeMeasure K (ν : ℝ)) =
            (∫ x, tracePairingDensity ν (V.gradient (T p) A) B x ∂patchedConeMeasure K (ν : ℝ)) ∧
          HasDerivAt (fun t : ℝ => seriesValue Q p (affineLine A B t))
            (∫ x, tracePairingDensity ν (V.gradient (T p) A) B x ∂patchedConeMeasure K (ν : ℝ)) 0

variable {K : Representative}

private theorem ratio_mul_coord_norm_le
    (P Q : WeightedFamily K) (hWeight : ∀ i, P.weight i ≤ Q.weight i)
    (p : Perturbation) (i : ℕ) : ‖p i * (P.weight i / Q.weight i)‖ ≤ ‖p i‖ := by
  have hRatio : P.weight i / Q.weight i ≤ 1 :=
    (div_le_one (Q.weight_pos i)).2 (hWeight i)
  rw [norm_mul, Real.norm_eq_abs (P.weight i / Q.weight i),
    abs_of_nonneg (div_nonneg (P.weight_pos i).le (Q.weight_pos i).le)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hRatio (norm_nonneg (p i))

private def divisorTransferLinear
    (P Q : WeightedFamily K) (hWeight : ∀ i, P.weight i ≤ Q.weight i) :
    Perturbation →ₗ[ℝ] Perturbation where
  toFun p := ⟨fun i => p i * (P.weight i / Q.weight i),
    (lp.memℓp p).mono' (ratio_mul_coord_norm_le P Q hWeight p)⟩
  map_add' p q := by
    apply lp.ext
    funext i
    change (p i + q i) * (P.weight i / Q.weight i) =
      p i * (P.weight i / Q.weight i) + q i * (P.weight i / Q.weight i)
    exact add_mul _ _ _
  map_smul' a p := by
    apply lp.ext
    funext i
    change (a * p i) * (P.weight i / Q.weight i) = a * (p i * (P.weight i / Q.weight i))
    exact mul_assoc _ _ _

private theorem divisorTransferLinear_bound
    (P Q : WeightedFamily K) (hWeight : ∀ i, P.weight i ≤ Q.weight i) (p : Perturbation) :
    ‖divisorTransferLinear P Q hWeight p‖ ≤ 1 * ‖p‖ := by
  rw [one_mul]
  exact lp.norm_mono (by norm_num) (ratio_mul_coord_norm_le P Q hWeight p)

/-- Transfer rescaled ℓ¹ coordinates from the dominating weights to the given smaller ones. -/
def divisorTransfer (P Q : WeightedFamily K) (hWeight : ∀ i, P.weight i ≤ Q.weight i) :
    Perturbation →L[ℝ] Perturbation :=
  (divisorTransferLinear P Q hWeight).mkContinuous 1 (divisorTransferLinear_bound P Q hWeight)

private theorem divisorTransfer_apply
    (P Q : WeightedFamily K) (hWeight : ∀ i, P.weight i ≤ Q.weight i)
    (p : Perturbation) (i : ℕ) :
    divisorTransfer P Q hWeight p i = p i * (P.weight i / Q.weight i) :=
  rfl

private theorem coefficient_divisorTransfer
    (P Q : WeightedFamily K) (hWeight : ∀ i, P.weight i ≤ Q.weight i)
    (p : Perturbation) (i : ℕ) :
    coefficient P (divisorTransfer P Q hWeight p) i = coefficient Q p i := by
  simp only [coefficient, divisorTransfer_apply]
  field_simp [(P.weight_pos i).ne', (Q.weight_pos i).ne']

private theorem seriesTerm_divisorTransfer
    (P Q : WeightedFamily K) (hGen : Q.generator = P.generator)
    (hWeight : ∀ i, P.weight i ≤ Q.weight i) (p : Perturbation) (A : SmoothConnection K)
    (i : ℕ) :
    seriesTerm P (divisorTransfer P Q hWeight p) A i = seriesTerm Q p A i := by
  simp only [seriesTerm, coefficient_divisorTransfer, hGen]

private theorem seriesValue_divisorTransfer
    (P Q : WeightedFamily K) (hGen : Q.generator = P.generator)
    (hWeight : ∀ i, P.weight i ≤ Q.weight i) (p : Perturbation) (A : SmoothConnection K) :
    seriesValue P (divisorTransfer P Q hWeight p) A = seriesValue Q p A := by
  unfold seriesValue
  exact tsum_congr (seriesTerm_divisorTransfer P Q hGen hWeight p A)

private theorem affineSeries_divisorTransfer
    (P Q : WeightedFamily K) (hGen : Q.generator = P.generator)
    (hWeight : ∀ i, P.weight i ≤ Q.weight i) (p : Perturbation) (A B : SmoothConnection K) :
    (fun t : ℝ => seriesValue P (divisorTransfer P Q hWeight p) (affineLine A B t)) =
      (fun t : ℝ => seriesValue Q p (affineLine A B t)) :=
  funext fun t => seriesValue_divisorTransfer P Q hGen hWeight p (affineLine A B t)

private theorem divisorTransfer_single
    (P Q : WeightedFamily K) (hWeight : ∀ i, P.weight i ≤ Q.weight i)
    (i : ℕ) (a : ℝ) :
    divisorTransfer P Q hWeight (lp.single 1 i a) =
      lp.single 1 i (a * (P.weight i / Q.weight i)) := by
  apply lp.ext
  funext j
  change divisorTransfer P Q hWeight (lp.single 1 i a) j =
    (lp.single 1 i (a * (P.weight i / Q.weight i)) : Perturbation) j
  rw [divisorTransfer_apply]
  by_cases hj : j = i
  · subst j
    rw [lp.single_apply_self, lp.single_apply_self]
  · rw [lp.single_apply_ne (E := fun _ : ℕ => ℝ) 1 i a hj,
      lp.single_apply_ne (E := fun _ : ℕ => ℝ) 1 i (a * (P.weight i / Q.weight i)) hj,
      zero_mul]

private theorem divisorTransfer_weighted_atom
    (P Q : WeightedFamily K) (hWeight : ∀ i, P.weight i ≤ Q.weight i) (i : ℕ) :
    divisorTransfer P Q hWeight (lp.single 1 i (Q.weight i)) = lp.single 1 i (P.weight i) := by
  rw [divisorTransfer_single]
  have h : Q.weight i * (P.weight i / Q.weight i) = P.weight i := by
    field_simp [(Q.weight_pos i).ne']
  rw [h]

/-- The native output on the exact dominating family is evaluated using the same incoming
gradient, the same compact test and the same physical pairing. -/
def gradientAtDominatingDivisors (ν : ℕ) (P Q : WeightedFamily K)
    (hGen : Q.generator = P.generator) (hWeight : ∀ i, P.weight i ≤ Q.weight i)
    (V : SmoothGradientOutput ν P) : SmoothGradientOutput ν Q where
  gradient p A := V.gradient (divisorTransfer P Q hWeight p) A
  integrable p A B hB := V.integrable (divisorTransfer P Q hWeight p) A B hB
  derivative p A B hB := by
    rw [← affineSeries_divisorTransfer P Q hGen hWeight p A B]
    exact V.derivative (divisorTransfer P Q hWeight p) A B hB

/-- The exact original gradient transports to the supplied dominating family of the same
generators and carries the original series, singleton perturbations, cuts, and physical tests. -/
theorem the_same_boundary_holonomy_gradient_keeps_its_actual_dominating_divisors :
    ExpectedWholeB2560 := by
  intro K ν P Q hGen hWeight V
  let T := divisorTransfer P Q hWeight
  let VQ := gradientAtDominatingDivisors ν P Q hGen hWeight V
  have hNorm : ‖T‖ ≤ 1 :=
    (divisorTransferLinear P Q hWeight).mkContinuous_norm_le zero_le_one
      (divisorTransferLinear_bound P Q hWeight)
  have hCoord := divisorTransfer_apply P Q hWeight
  have hAtom := divisorTransfer_weighted_atom P Q hWeight
  have hGradient (p : Perturbation) (A : SmoothConnection K) :
      VQ.gradient p A = V.gradient (T p) A := rfl
  have hAtomGradient (i : ℕ) (A : SmoothConnection K) :
      VQ.gradient (lp.single 1 i (Q.weight i)) A =
        V.gradient (lp.single 1 i (P.weight i)) A := by
    rw [hGradient, hAtom i]
  refine ⟨T, hNorm, hCoord, coefficient_divisorTransfer P Q hWeight,
    seriesTerm_divisorTransfer P Q hGen hWeight, seriesValue_divisorTransfer P Q hGen hWeight,
    affineSeries_divisorTransfer P Q hGen hWeight, hAtom, ?_, ?_, ?_⟩
  · intro p m
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact (divisorTransfer_single P Q hWeight i (p i)).trans
      (congrArg (lp.single 1 i) (hCoord p i).symm)
  · intro p c m hCut i
    rw [hCoord c i, hCoord p i, hCut i]
    split
    · rfl
    · rw [zero_mul]
  · refine ⟨VQ, hGradient, ?_, hAtomGradient, ?_, ?_, ?_⟩
    · intro p A x i
      rw [hGradient]
    · intro j A x i
      rw [hAtomGradient]
    · intro p A B x
      rfl
    · intro p A B hB
      exact ⟨VQ.integrable p A B hB, rfl, VQ.derivative p A B hB⟩

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientKeepsItsActualDominatingDivisors

