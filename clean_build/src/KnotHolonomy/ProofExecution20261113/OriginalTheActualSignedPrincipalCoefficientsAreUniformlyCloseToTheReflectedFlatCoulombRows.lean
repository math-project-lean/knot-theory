import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import KnotHolonomy.ProofExecution20261113.OriginalCoulombCompactCoreHasItsActualP3GradientEstimate
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators Matrix
open KnotHolonomy.ProofExecution20261113
open OriginalCoulombCompactCoreHasItsActualP3GradientEstimate
set_option maxHeartbeats 40000000
set_option maxRecDepth 24000
set_option synthInstance.maxSize 4096
open KnotHolonomy.FullContracts20261013
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (signedRaw signedPrincipal G4 pair3)
open scoped Matrix.Norms.Elementwise
set_option maxHeartbeats 55000000
set_option maxRecDepth 26000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualSignedPrincipalCoefficientsAreUniformlyCloseToTheReflectedFlatCoulombRows

open ASDGeometry (pairFirst pairSecond complementaryPair)
open private smooth_inverse smooth_hodge from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix

/-- At the identity the Hodge part samples just the ordered complementary pair.
Keep the two antisymmetric entries separate until evaluating their coordinates. -/
private theorem signed_one_succ (ε : ℝ) (r : Fin 3) (j i : Fin 4) :
    let D := fun p : Fin 6 =>
      (if j = pairFirst p ∧ i = pairSecond p then (1 : ℝ) else 0) -
      (if j = pairSecond p ∧ i = pairFirst p then (1 : ℝ) else 0)
    signedRaw 1 ε r.succ j i =
      D (pair3 r) + ε * D (complementaryPair (pair3 r)) := by
  intro D
  have star (p q : Fin 6) :
      FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient (1 : G4) p q =
        if q = complementaryPair p then 1 else 0 :=
    FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient_exact.2.1 p q
  change (∑ p : Fin 6, ((if p = pair3 r then (1 : ℝ) else 0) +
    ε * FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient 1 (pair3 r) p) * D p) = _
  calc
    _ = (∑ p : Fin 6, (if p = pair3 r then (1 : ℝ) else 0) * D p) +
        ε * ∑ p : Fin 6, FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient 1 (pair3 r) p * D p := by
      simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    _ = _ := by simp [star, ite_mul]

/-- Reflection in the zeroth coordinate acts on both derivative and input
indices. The trace has the opposite sign regardless of the orientation. -/
private theorem reflected_rows (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    let σ := fun i : Fin 4 => if i = 0 then ε else (1 : ℝ)
    let ρ := fun k : Fin 4 => if k = 0 then (-1 : ℝ) else ε
    ∀ k j i, σ j * σ i * coulombSymbol (Pi.single j (1 : ℝ)) k i =
      ρ k * signedRaw 1 ε k j i := by
  intro σ ρ k
  have hsq : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  refine Fin.cases ?_ (fun r => ?_) k
  · intro j i
    change σ j * σ i * coulombSymbol (Pi.single j (1 : ℝ)) 0 i =
      (-1 : ℝ) * ((1 : G4)⁻¹ j i)
    fin_cases j <;> fin_cases i <;>
      norm_num [σ, hsq, inv_one, Matrix.one_apply, coulombSymbol,
        Pi.single, Function.update_apply, Fin.mk.injEq]
  · intro j i
    rw [signed_one_succ]
    fin_cases r <;> fin_cases j <;> fin_cases i <;>
      norm_num [σ, ρ, pair3, Fin.castLE, pairFirst, pairSecond, complementaryPair,
        coulombSymbol, Pi.single, Function.update_apply, Fin.mk.injEq,
        mul_neg, hsq]

/-- Continuity here is on the ambient matrix space. In particular the small
perturbation estimate does not require positivity of the perturbed matrix. -/
private theorem continuous_signed_one (ε : ℝ) (k j i : Fin 4) :
    ContinuousAt (fun g : G4 => signedRaw g ε k j i) 1 := by
  refine Fin.cases ?_ (fun r => ?_) k
  · have hReal : ContinuousAt (Ring.inverse : ℝ → ℝ) 1 := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ one_ne_zero
    have hInverse : ContinuousAt (Inv.inv : G4 → G4) 1 :=
      continuousAt_matrix_inv 1 (by simpa only [Matrix.det_one] using hReal)
    have hEval : Continuous (fun g : G4 => g j i) := continuous_id.matrix_elem j i
    exact hEval.continuousAt.comp hInverse
  · have hStar (p : Fin 6) :
        ContinuousAt (fun g : G4 => FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient g (pair3 r) p) 1 := by
      have hEval : Continuous (fun h : Matrix (Fin 6) (Fin 6) ℝ => h (pair3 r) p) :=
        continuous_id.matrix_elem _ _
      exact hEval.continuousAt.comp
        FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient_exact.2.2
    simp only [signedRaw, Fin.cases_succ]
    apply tendsto_finsetSum Finset.univ
    intro p _
    exact (continuousAt_const.add (continuousAt_const.mul (hStar p))).mul continuousAt_const

/-- One neighbourhood works for every row and every array, even when the
array has large entries. Only the coefficient errors are bounded by δ. -/
private theorem summed_perturbation (ε δ : ℝ) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ g : G4, ‖g - 1‖ ≤ η →
      ∀ (k : Fin 4) (z : Fin 4 → Fin 4 → ℝ),
        |∑ j, ∑ i, signedRaw 1 ε k j i * z j i| ≤
          |∑ j, ∑ i, signedRaw g ε k j i * z j i| + δ * (∑ j, ∑ i, |z j i|) := by
  have hEach (k j i : Fin 4) :
      ∀ᶠ g : G4 in 𝓝 1, |signedRaw 1 ε k j i - signedRaw g ε k j i| ≤ δ := by
    obtain ⟨r, hr, hdist⟩ :=
      Metric.continuousAt_iff.mp (continuous_signed_one ε k j i) δ hδ
    filter_upwards [Metric.ball_mem_nhds (1 : G4) hr] with g hg
    rw [← Real.dist_eq, dist_comm]
    exact (hdist (Metric.mem_ball.mp hg)).le
  have hAll : ∀ᶠ g : G4 in 𝓝 1,
      ∀ k j i, |signedRaw 1 ε k j i - signedRaw g ε k j i| ≤ δ :=
    eventually_all.mpr fun k =>
      eventually_all.mpr fun j => eventually_all.mpr (hEach k j)
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp hAll
  refine ⟨r / 2, half_pos hr, ?_⟩
  intro g hg k z
  have hInside : g ∈ Metric.ball (1 : G4) r := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hg.trans_lt (half_lt_self hr)
  let e := fun j i => (signedRaw 1 ε k j i - signedRaw g ε k j i) * z j i
  have hEntry (j i : Fin 4) : |e j i| ≤ δ * |z j i| := by
    unfold e
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hBall hInside k j i) (abs_nonneg _)
  have hRow (j : Fin 4) : |∑ i, e j i| ≤ δ * ∑ i, |z j i| := by
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => hEntry j i)
  have hErr : |∑ j, ∑ i, e j i| ≤ δ * ∑ j, ∑ i, |z j i| := by
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => hRow j)
  have hSplit :
      (∑ j, ∑ i, signedRaw 1 ε k j i * z j i) =
      (∑ j, ∑ i, signedRaw g ε k j i * z j i) + ∑ j, ∑ i, e j i := by
    simp only [e, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [hSplit]
  exact (abs_add_le _ _).trans (add_le_add le_rfl hErr)

/-- Package the 64 scalar functions in a single finite product. Its sup norm
controls both the individual values and their two-point differences, including
on convex compact sets with empty interior. -/
private theorem compact_coefficients
    (f : E4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (K : Set E4)
    (hf : ∀ k j i, ContDiffOn ℝ ∞ (fun x => f x k j i) K)
    (hK : IsCompact K) (hConv : Convex ℝ K) :
    ∃ L : ℝ, 0 < L ∧ ∀ k j i, ∀ x ∈ K,
      |f x k j i| ≤ L ∧ ∀ y ∈ K, |f x k j i - f y k j i| ≤ L * ‖x - y‖ := by
  have hProduct : ContDiffOn ℝ ∞ f K := by
    apply contDiffOn_pi.mpr
    intro k
    apply contDiffOn_pi.mpr
    intro j
    apply contDiffOn_pi.mpr
    exact hf k j
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hProduct.continuousOn
  obtain ⟨C, hC⟩ := hProduct.exists_lipschitzOnWith (by simp) hConv hK
  let L := max 1 (max B (C : ℝ))
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hBL : B ≤ L := (le_max_left B (C : ℝ)).trans (le_max_right _ _)
  have hCL : (C : ℝ) ≤ L := (le_max_right B (C : ℝ)).trans (le_max_right _ _)
  refine ⟨L, hL, ?_⟩
  intro k j i x hx
  have hProj (a : Fin 4 → Fin 4 → Fin 4 → ℝ) : |a k j i| ≤ ‖a‖ := by
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ‖a k j‖ := norm_le_pi_norm (a k j) i
      _ ≤ ‖a k‖ := norm_le_pi_norm (a k) j
      _ ≤ ‖a‖ := norm_le_pi_norm a k
  constructor
  · exact (hProj (f x)).trans ((hB x hx).trans hBL)
  · intro y hy
    have hDist := hC.dist_le_mul x hx y hy
    rw [dist_eq_norm, dist_eq_norm] at hDist
    calc
      _ ≤ ‖f x - f y‖ := hProj (f x - f y)
      _ ≤ (C : ℝ) * ‖x - y‖ := hDist
      _ ≤ L * ‖x - y‖ := mul_le_mul_of_nonneg_right hCL (norm_nonneg _)

theorem the_actual_trace_and_both_hodge_signs_give_the_reflected_flat_estimate_and_smooth_local_coefficients :
  ∀ (ε : ℝ), (ε = 1 ∨ ε = -1) →
    let σ := fun i : Fin 4 => if i = 0 then ε else (1 : ℝ)
    let ρ := fun k : Fin 4 => if k = 0 then (-1 : ℝ) else ε
    let A := fun k j i : Fin 4 =>
      σ j * σ i * coulombSymbol (Pi.single j (1 : ℝ)) k i
    (∀ k j i, A k j i = ρ k * signedRaw 1 ε k j i) ∧
    (∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧
      ∀ g : G4, ‖g - 1‖ ≤ η → ∀ (k : Fin 4) (z : Fin 4 → Fin 4 → ℝ),
        |∑ j, ∑ i, A k j i * z j i| ≤
          |∑ j, ∑ i, signedRaw g ε k j i * z j i| + δ * (∑ j, ∑ i, |z j i|)) ∧
    ∀ (Ω : Set E4) (g : E4 → G4), ContDiffOn ℝ ∞ g Ω → (∀ x ∈ Ω, (g x).PosDef) →
      (∀ k j i, ContDiffOn ℝ ∞ (fun x => signedRaw (g x) ε k j i) Ω) ∧
      ∀ K : Set E4, IsCompact K → K ⊆ Ω → Convex ℝ K →
        ∃ L : ℝ, 0 < L ∧ ∀ k j i, ∀ x ∈ K,
          |signedRaw (g x) ε k j i| ≤ L ∧
          ∀ y ∈ K, |signedRaw (g x) ε k j i - signedRaw (g y) ε k j i| ≤ L * ‖x - y‖ := by
  intro ε hε σ ρ A
  have hA : ∀ k j i, A k j i = ρ k * signedRaw 1 ε k j i :=
    reflected_rows ε hε
  have hρ (k : Fin 4) : |ρ k| = 1 := by
    by_cases hk : k = 0
    · simp [ρ, hk]
    · have hAbs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
      simpa only [ρ, ite_eq_right hk] using hAbs
  refine ⟨hA, ?_, ?_⟩
  · intro δ hδ
    obtain ⟨η, hη, hPerturb⟩ := summed_perturbation ε δ hδ
    refine ⟨η, hη, ?_⟩
    intro g hg k z
    have hFactor :
        (∑ j, ∑ i, A k j i * z j i) =
        ρ k * ∑ j, ∑ i, signedRaw 1 ε k j i * z j i := by
      simp only [hA, mul_assoc, Finset.mul_sum]
    rw [hFactor, abs_mul, hρ, one_mul]
    exact hPerturb g hg k z
  · intro Ω g hg hPos
    have hSmooth (k j i : Fin 4) :
        ContDiffOn ℝ ∞ (fun x => signedRaw (g x) ε k j i) Ω := by
      dsimp only [signedRaw]
      refine Fin.cases ?_ (fun q => ?_) k
      · exact contDiffOn_pi.mp (contDiffOn_pi.mp (smooth_inverse hg hPos) j) i
      · simp only [Fin.cases_succ]
        apply ContDiffOn.sum
        intro p _
        have hStar := smooth_hodge hg hPos (pair3 q) p
        exact (contDiffOn_const.add (contDiffOn_const.mul hStar)).mul contDiffOn_const
    refine ⟨hSmooth, ?_⟩
    intro K hK hSub hConv
    exact compact_coefficients (fun x => signedRaw (g x) ε) K
      (fun k j i => (hSmooth k j i).mono hSub) hK hConv

end KnotHolonomy.ProofExecution20261113.OriginalTheActualSignedPrincipalCoefficientsAreUniformlyCloseToTheReflectedFlatCoulombRows
