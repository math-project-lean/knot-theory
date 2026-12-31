import KnotHolonomy.ProofExecution20261113.OriginalTheActualSignedPrincipalCoefficientsAreUniformlyCloseToTheReflectedFlatCoulombRows
import KnotHolonomy.ProofExecution20261113.OriginalCoordinateReflectionsPreserveTheWeakCoulombEstimateForEverySignOfTheFlatPrincipalPart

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
open OriginalTheActualSignedPrincipalCoefficientsAreUniformlyCloseToTheReflectedFlatCoulombRows
open OriginalCoordinateReflectionsPreserveTheWeakCoulombEstimateForEverySignOfTheFlatPrincipalPart
set_option maxHeartbeats 65000000

namespace KnotHolonomy.ProofExecution20261113.OriginalBothSignedMetricSystemsGiveTheirSameWeakSixthPowerGradientEstimateOnTheSupport

/-- The flat row is a sum with fixed real coefficients. Its measurability
does not rely on any regularity of the metric used to dominate it. -/
private theorem fixed_row_mem
    (μ : Measure E4)
    (J : Fin 4 → Fin 4 → E4 → ℝ)
    (hJ : ∀ j i, MemLp (J j i) 6 μ)
    (a : Fin 4 → Fin 4 → ℝ) :
    MemLp (fun x => ∑ j, ∑ i, a j i * J j i x) 6 μ := by
  let v := fun (j i : Fin 4) (x : E4) => a j i * J j i x
  have hv (j i : Fin 4) : MemLp (v j i) 6 μ :=
    (hJ j i).const_mul (a j i)
  have hInner (j : Fin 4) :
      MemLp (fun x => ∑ i, v j i x) 6 μ :=
    memLp_finsetSum Finset.univ (f := v j) fun i _ => hv j i
  exact memLp_finsetSum Finset.univ
    (f := fun j x => ∑ i, v j i x) fun j _ => hInner j

/-- Take the triangle inequality first over the component index and then
over the derivative direction. Taking absolute values costs no factor. -/
private theorem absolute_gradient_sum
    (μ : Measure E4)
    (J : Fin 4 → Fin 4 → E4 → ℝ)
    (hJ : ∀ j i, MemLp (J j i) 6 μ) :
    let S := fun x => ∑ j, ∑ i, |J j i x|
    MemLp S 6 μ ∧ (eLpNorm S 6 μ).toReal ≤ ∑ j, ∑ i, (eLpNorm (J j i) 6 μ).toReal := by
  intro S
  let v := fun (j i : Fin 4) (x : E4) => |J j i x|
  let w := fun j => ∑ i, v j i
  have hp : (1 : ℝ≥0∞) ≤ 6 := by norm_num
  have hv (j i : Fin 4) : MemLp (v j i) 6 μ := by
    simpa only [v, Real.norm_eq_abs] using (hJ j i).norm
  have hw (j : Fin 4) : MemLp (w j) 6 μ :=
    memLp_finsetSum' Finset.univ (f := v j) fun i _ => hv j i
  have hTriangle (b : Fin 4 → E4 → ℝ) (hb : ∀ i, MemLp (b i) 6 μ) :
      (eLpNorm (∑ i, b i) 6 μ).toReal ≤ ∑ i, (eLpNorm (b i) 6 μ).toReal := by
    have hFin (i : Fin 4) (_ : i ∈ (Finset.univ : Finset (Fin 4))) :
        eLpNorm (b i) 6 μ ≠ (⊤ : ℝ≥0∞) := (hb i).eLpNorm_ne_top
    have hBound : eLpNorm (∑ i, b i) 6 μ ≤ ∑ i, eLpNorm (b i) 6 μ :=
      eLpNorm_sum_le hp
    have hReal := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hFin) hBound
    rw [ENNReal.toReal_sum hFin] at hReal
    exact hReal
  have hAbs (j i : Fin 4) : (eLpNorm (v j i) 6 μ).toReal = (eLpNorm (J j i) 6 μ).toReal :=
    by
      have heq : eLpNorm (fun x => ‖J j i x‖) 6 μ = eLpNorm (J j i) 6 μ :=
        eLpNorm_norm _ (hJ j i).aestronglyMeasurable
      simp only [Real.norm_eq_abs] at heq
      exact congrArg ENNReal.toReal heq
  have hInner (j : Fin 4) :
      (eLpNorm (w j) 6 μ).toReal ≤ ∑ i, (eLpNorm (J j i) 6 μ).toReal := by
    calc
      _ ≤ ∑ i, (eLpNorm (v j i) 6 μ).toReal :=
        hTriangle (v j) (hv j)
      _ = _ := Finset.sum_congr rfl (fun i _ => hAbs j i)
  have hSum : S = ∑ j, w j := by
    funext x
    simp only [S, w, v, Finset.sum_apply]
  rw [hSum]
  constructor
  · exact memLp_finsetSum' Finset.univ (f := w) fun j _ => hw j
  · calc
      _ ≤ ∑ j, (eLpNorm (w j) 6 μ).toReal :=
        hTriangle w hw
      _ ≤ _ := Finset.sum_le_sum fun j _ => hInner j

/-- Retain the coefficient δ from the weak estimate exactly. F is measured
only once, independently of the number of gradient entries. -/
private theorem majorant_norm
    (μ : Measure E4)
    (J : Fin 4 → Fin 4 → E4 → ℝ)
    (hJ : ∀ j i, MemLp (J j i) 6 μ)
    (δ : ℝ) (hδ : 0 < δ)
    (F : E4 → ℝ) (hF : MemLp F 6 μ) :
    let H := fun x => F x + δ * (∑ j, ∑ i, |J j i x|)
    MemLp H 6 μ ∧
      (eLpNorm H 6 μ).toReal ≤ (eLpNorm F 6 μ).toReal + δ * (∑ j, ∑ i, (eLpNorm (J j i) 6 μ).toReal) := by
  intro H
  let S := fun x => ∑ j, ∑ i, |J j i x|
  have hs : MemLp S 6 μ ∧
      (eLpNorm S 6 μ).toReal ≤ ∑ j, ∑ i, (eLpNorm (J j i) 6 μ).toReal :=
    absolute_gradient_sum μ J hJ
  have hScaled : MemLp (δ • S) 6 μ := hs.1.const_mul δ
  have hScale : (eLpNorm (δ • S) 6 μ).toReal = δ * (eLpNorm S 6 μ).toReal := by
    rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm,
      Real.norm_eq_abs, abs_of_pos hδ]
  refine ⟨hF.add hScaled, ?_⟩
  change (eLpNorm (F + δ • S) 6 μ).toReal ≤ _
  calc
    _ ≤ (eLpNorm F 6 μ).toReal + (eLpNorm (δ • S) 6 μ).toReal :=
      by
        have hAdd : eLpNorm (F + δ • S) 6 μ ≤
            eLpNorm F 6 μ + eLpNorm (δ • S) 6 μ :=
          eLpNorm_add_le (by norm_num)
        have hFin := ENNReal.add_ne_top.mpr ⟨hF.eLpNorm_ne_top, hScaled.eLpNorm_ne_top⟩
        have hReal := ENNReal.toReal_mono hFin hAdd
        rw [ENNReal.toReal_add hF.eLpNorm_ne_top hScaled.eLpNorm_ne_top] at hReal
        exact hReal
    _ = (eLpNorm F 6 μ).toReal + δ * (eLpNorm S 6 μ).toReal := by rw [hScale]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hδ.le)

/-- On the common zero set both contractions vanish. The bound on the
curved row still supplies the required nonnegativity of the forcing there. -/
private theorem supported_comparison
    (μ : Measure E4)
    (J : Fin 4 → Fin 4 → E4 → ℝ)
    (g : E4 → G4) (ε δ η : ℝ)
    (a : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hSmall : ∀ b : G4, ‖b - 1‖ ≤ η →
      ∀ (k : Fin 4) (z : Fin 4 → Fin 4 → ℝ),
        |∑ j, ∑ i, a k j i * z j i| ≤
          |∑ j, ∑ i, signedRaw b ε k j i * z j i| + δ * (∑ j, ∑ i, |z j i|))
    (F : E4 → ℝ)
    (hSupport : ∀ᵐ x ∂μ, (∀ j i, J j i x = 0) ∨ ‖g x - 1‖ ≤ η)
    (hForce : ∀ᵐ x ∂μ, ∀ k,
      |∑ j, ∑ i, signedRaw (g x) ε k j i * J j i x| ≤ F x)
    (k : Fin 4) :
    ∀ᵐ x ∂μ, ‖∑ j, ∑ i, a k j i * J j i x‖ ≤
      F x + δ * (∑ j, ∑ i, |J j i x|) := by
  filter_upwards [hSupport, hForce] with x hx hFx
  rw [Real.norm_eq_abs]
  rcases hx with hZero | hNear
  · simpa [hZero] using hFx k
  · have hAt := hSmall (g x) hNear k (fun j i => J j i x)
    exact hAt.trans (add_le_add (hFx k) le_rfl)

/-- Compare each fixed row in the measurable L6 space. The intermediate
majorant is finite, so passage from the extended norm to reals is monotone. -/
private theorem sixth_norm_comparison
    (μ : Measure E4)
    (J : Fin 4 → Fin 4 → E4 → ℝ)
    (hJ : ∀ j i, MemLp (J j i) 6 μ)
    (δ : ℝ) (hδ : 0 < δ)
    (F : E4 → ℝ) (hF : MemLp F 6 μ)
    (a : Fin 4 → Fin 4 → ℝ)
    (hComparison : ∀ᵐ x ∂μ, ‖∑ j, ∑ i, a j i * J j i x‖ ≤
      F x + δ * (∑ j, ∑ i, |J j i x|)) :
    let N := fun v : E4 → ℝ => (eLpNorm v 6 μ).toReal
    N (fun x => ∑ j, ∑ i, a j i * J j i x) ≤
      N F + δ * (∑ j, ∑ i, N (J j i)) := by
  intro N
  let row := fun x => ∑ j, ∑ i, a j i * J j i x
  let H := fun x => F x + δ * (∑ j, ∑ i, |J j i x|)
  have hRow : MemLp row 6 μ := fixed_row_mem μ J hJ a
  have hH : MemLp H 6 μ ∧
      (eLpNorm H 6 μ).toReal ≤ (eLpNorm F 6 μ).toReal + δ * (∑ j, ∑ i, (eLpNorm (J j i) 6 μ).toReal) :=
    majorant_norm μ J hJ δ hδ F hF
  have hExtended : eLpNorm row 6 μ ≤ eLpNorm H 6 μ :=
    eLpNorm_mono_ae_real hRow.aestronglyMeasurable hComparison
  have hReal : N row ≤ N H :=
    ENNReal.toReal_mono hH.1.eLpNorm_ne_top hExtended
  exact hReal.trans hH.2

theorem each_actual_sign_gives_a_weak_gradient_estimate_from_the_whole_row_majorant_and_local_coefficient_bounds :
  ∀ (ε : ℝ), (ε = 1 ∨ ε = -1) →
    let μ : Measure E4 := volume
    let N := fun v : E4 → ℝ => (eLpNorm v 6 μ).toReal
    (∃ η C : ℝ, 0 < η ∧ 0 < C ∧
    ∀ (u : Fin 4 → E4 → ℝ) (J : Fin 4 → Fin 4 → E4 → ℝ),
      (∀ i, MemLp (u i) 4 μ) →
      (∀ j i, MemLp (J j i) 2 μ ∧ MemLp (J j i) 6 μ) →
      (∀ (i j : Fin 4) (φ : E4 → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        Integrable (fun x => J j i x * φ x) μ ∧
        Integrable (fun x => u i x * derivativeRead φ j x) μ ∧
        (∫ x, J j i x * φ x ∂μ) = -(∫ x, u i x * derivativeRead φ j x ∂μ)) →
      ∀ (g : E4 → G4) (F : E4 → ℝ), MemLp F 6 μ →
        (∀ᵐ x ∂μ, (∀ j i, J j i x = 0) ∨ ‖g x - 1‖ ≤ η) →
        (∀ᵐ x ∂μ, ∀ k, |∑ j, ∑ i, signedRaw (g x) ε k j i * J j i x| ≤ F x) →
        ∑ j, ∑ i, N (J j i) ≤ C * N F) ∧
    ∀ (Ω : Set E4) (g : E4 → G4), ContDiffOn ℝ ∞ g Ω → (∀ x ∈ Ω, (g x).PosDef) →
      (∀ k j i, ContDiffOn ℝ ∞ (fun x => signedRaw (g x) ε k j i) Ω) ∧
      ∀ K : Set E4, IsCompact K → K ⊆ Ω → Convex ℝ K →
        ∃ L : ℝ, 0 < L ∧ ∀ k j i, ∀ x ∈ K,
          |signedRaw (g x) ε k j i| ≤ L ∧
          ∀ y ∈ K, |signedRaw (g x) ε k j i - signedRaw (g y) ε k j i| ≤ L * ‖x - y‖ := by
  intro ε hε μ N
  obtain ⟨δ, C, hδ, hC, hWeak⟩ :=
    the_same_two_constants_apply_to_all_coordinate_signs_in_the_real_weak_coulomb_equations
  let σ := fun i : Fin 4 => if i = 0 then ε else (1 : ℝ)
  have hσ (i : Fin 4) : |σ i| = 1 := by
    have hAbs : |ε| = 1 := by
      rcases hε with rfl | rfl <;> norm_num
    by_cases hi : i = 0 <;> simp [σ, hi, hAbs]
  let a := fun k j i : Fin 4 =>
    σ j * σ i * coulombSymbol (Pi.single j (1 : ℝ)) k i
  have hMetric :=
    the_actual_trace_and_both_hodge_signs_give_the_reflected_flat_estimate_and_smooth_local_coefficients
      ε hε
  refine ⟨?_, hMetric.2.2⟩
  obtain ⟨η, hη, hSmall⟩ := hMetric.2.1 δ hδ
  refine ⟨η, C, hη, hC, ?_⟩
  intro u J hu hJ hEquation g F hF hSupport hForce
  have hSix (j i : Fin 4) : MemLp (J j i) 6 μ := (hJ j i).2
  have hNonneg : 0 ≤ N F := ENNReal.toReal_nonneg
  refine hWeak u J hu hJ hEquation σ hσ (N F) hNonneg ?_
  intro k
  have hPointwise :=
    supported_comparison μ J g ε δ η a hSmall F hSupport hForce k
  exact sixth_norm_comparison μ J hSix δ hδ F hF (a k) hPointwise

end KnotHolonomy.ProofExecution20261113.OriginalBothSignedMetricSystemsGiveTheirSameWeakSixthPowerGradientEstimateOnTheSupport
