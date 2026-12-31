import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientKeepsItsActualFiniteLinearity
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic

/-!
The physical pairing of the same gradient with each fixed compact test is a
continuous linear functional of the original l1 perturbation. The two pointwise
limits use the original series and its derivative along the original affine line.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 400000

open Set Filter MeasureTheory Manifold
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
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientKeepsItsActualFiniteLinearity

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientHasItsActualContinuousWeakPairing

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

def ExpectedWholeB2545 : Prop :=
  ∀ {K : Representative} (P : WeightedFamily K), SeriesAnalyticGoal P →
    ∀ {ν : ℕ}, (ν : ℝ) ≠ 0 →
    ∀ (V : SmoothGradientOutput ν P) (A B : SmoothConnection K),
      HasCompactSupport (testNormSquare ν B) →
      let Q : Perturbation → ℝ := fun π =>
        ∫ p, tracePairingDensity ν (V.gradient π A) B p ∂patchedConeMeasure K (ν : ℝ)
      ∃ D : Perturbation →L[ℝ] ℝ,
        (∀ π, D π = Q π) ∧
        (∀ π, HasDerivAt (fun t : ℝ => seriesValue P π (affineLine A B t)) (D π) 0) ∧
        (∀ π : Perturbation,
          HasSum (fun i : ℕ => Q (lp.single 1 i (π i))) (Q π) ∧
          (∀ i : ℕ, ‖Q (lp.single 1 i (π i))‖ ≤ ‖D‖ * ‖π i‖) ∧
          Summable (fun i : ℕ => ‖Q (lp.single 1 i (π i))‖) ∧
          (∑' i : ℕ, ‖Q (lp.single 1 i (π i))‖) ≤ ‖D‖ * ‖π‖) ∧
        (∀ (π : Perturbation) (n : ℕ) (cut : Perturbation),
          (∀ i : ℕ, cut i = if i < n then π i else 0) →
          Q cut = ∑ i ∈ Finset.range n, Q (lp.single 1 i (π i))) ∧
        (∀ (π : Perturbation) (cut : ℕ → Perturbation),
          (∀ n i : ℕ, cut n i = if i < n then π i else 0) →
          Tendsto (fun n => Q (cut n)) atTop (𝓝 (Q π))) ∧
        (∀ (π : Perturbation) (seq : ℕ → Perturbation),
          Tendsto seq atTop (𝓝 π) → Tendsto (fun n => Q (seq n)) atTop (𝓝 (Q π)))

private theorem existsCLM_of_pointwiseLimit (g : ℕ → Perturbation →L[ℝ] ℝ)
    (f : Perturbation → ℝ) (h : ∀ π, Tendsto (fun n => g n π) atTop (𝓝 (f π))) :
    ∃ D : Perturbation →L[ℝ] ℝ, ∀ π, D π = f π := by
  have hPointwiseBound (π : Perturbation) : ∃ C : ℝ, ∀ n, ‖g n π‖ ≤ C := by
    obtain ⟨C, hC⟩ := (h π).norm.bddAbove_range
    exact ⟨C, fun n => hC (Set.mem_range_self n)⟩
  obtain ⟨C, hC⟩ := banach_steinhaus hPointwiseBound
  have hRange : Bornology.IsBounded (Set.range g) :=
    isBounded_iff_forall_norm_le.mpr ⟨C, fun _ ⟨n, hn⟩ => hn ▸ hC n⟩
  exact ⟨ContinuousLinearMap.ofTendstoOfBoundedRange f g (tendsto_pi_nhds.mpr h) hRange,
    fun _ => rfl⟩

private def finiteSeriesCLM {K : Representative} (P : WeightedFamily K)
    (A : SmoothConnection K) (n : ℕ) : Perturbation →L[ℝ] ℝ :=
  ∑ i ∈ Finset.range n,
    (intrinsicValue (P.generator i) A / P.weight i) • lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 i

private theorem finiteSeriesCLM_apply {K : Representative} (P : WeightedFamily K)
    (A : SmoothConnection K) (n : ℕ) (π : Perturbation) :
    finiteSeriesCLM P A n π = ∑ i ∈ Finset.range n, seriesTerm P π A i := by
  unfold finiteSeriesCLM
  rw [_root_.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change (intrinsicValue (P.generator i) A / P.weight i) * π i = seriesTerm P π A i
  simp only [seriesTerm, coefficient, div_eq_mul_inv]
  ring

private theorem seriesValue_existsCLM {K : Representative} (P : WeightedFamily K)
    (hP : SeriesAnalyticGoal P) (A : SmoothConnection K) :
    ∃ F : Perturbation →L[ℝ] ℝ, ∀ π, F π = seriesValue P π A := by
  apply existsCLM_of_pointwiseLimit (finiteSeriesCLM P A)
  intro π
  simpa only [finiteSeriesCLM_apply, seriesValue] using (hP.2.2.1 π A).hasSum.tendsto_sum_nat

private theorem affineLine_at_zero {K : Representative} (A B : SmoothConnection K) :
    affineLine A B 0 = A := by
  apply Subtype.ext
  funext p
  apply ContinuousLinearMap.ext
  intro u
  change affineTangentForm (𝓡 3) A.val (fun _ : Fin 1 => B.val) (fun _ => 0) p u = _
  simp only [affineTangentForm_apply, zero_smul, Finset.sum_const_zero, add_zero]

private def gradientPairing {K : Representative} {P : WeightedFamily K} {ν : ℕ}
    (V : SmoothGradientOutput ν P) (A B : SmoothConnection K) (π : Perturbation) : ℝ :=
  ∫ p, tracePairingDensity ν (V.gradient π A) B p ∂patchedConeMeasure K (ν : ℝ)

private theorem pairing_existsCLM {K : Representative} (P : WeightedFamily K)
    (hP : SeriesAnalyticGoal P) {ν : ℕ} (V : SmoothGradientOutput ν P) (A B : SmoothConnection K)
    (hB : HasCompactSupport (testNormSquare ν B)) :
    ∃ D : Perturbation →L[ℝ] ℝ, ∀ π, D π = gradientPairing V A B π := by
  choose F hF using (fun A' : SmoothConnection K => seriesValue_existsCLM P hP A')
  let t (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have ht : Tendsto t atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall ?_⟩
    · simpa only [t, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · intro n
      change t n ≠ 0
      dsimp [t]
      positivity
  let slopes (n : ℕ) : Perturbation →L[ℝ] ℝ :=
    (t n)⁻¹ • (F (affineLine A B (t n)) - F A)
  apply existsCLM_of_pointwiseLimit slopes
  intro π
  have hSlope := (V.derivative π A B hB).tendsto_slope.comp ht
  apply hSlope.congr
  intro n
  change slope (fun r : ℝ => seriesValue P π (affineLine A B r)) 0 (t n) = slopes n π
  rw [slope_def_module, sub_zero, affineLine_at_zero]
  change (t n)⁻¹ • (seriesValue P π (affineLine A B (t n)) - seriesValue P π A) =
    (t n)⁻¹ • (F (affineLine A B (t n)) π - F A π)
  rw [hF, hF]

private theorem hasSum_absolute_atoms (D : Perturbation →L[ℝ] ℝ) (π : Perturbation) :
    (∀ i : ℕ, ‖D (lp.single 1 i (π i))‖ ≤ ‖D‖ * ‖π i‖) ∧
    Summable (fun i : ℕ => ‖D (lp.single 1 i (π i))‖) ∧
    (∑' i : ℕ, ‖D (lp.single 1 i (π i))‖) ≤ ‖D‖ * ‖π‖ := by
  have hπ : HasSum (fun i : ℕ => ‖π i‖) ‖π‖ := by
    simpa only [ENNReal.toReal_one, Real.rpow_one] using
      (lp.hasSum_norm (by simp : 0 < (1 : ENNReal).toReal) π)
  have hMajor := hπ.mul_left ‖D‖
  have hDom (i : ℕ) : ‖D (lp.single 1 i (π i))‖ ≤ ‖D‖ * ‖π i‖ := by
    simpa only [lp.norm_single zero_lt_one] using D.le_opNorm (lp.single 1 i (π i))
  have hAbs := Summable.of_nonneg_of_le (fun i => norm_nonneg (D (lp.single 1 i (π i))))
    hDom hMajor.summable
  refine ⟨hDom, hAbs, ?_⟩
  calc
    _ ≤ ∑' i : ℕ, ‖D‖ * ‖π i‖ := hAbs.tsum_le_tsum hDom hMajor.summable
    _ = _ := hMajor.tsum_eq

/-- Actual weak continuity, exact atom series and convergence of the original cuts. -/
theorem actualGradientHasItsContinuousWeakPairing : ExpectedWholeB2545 := by
  intro K P hP ν hν V A B hB
  let Q := gradientPairing V A B
  obtain ⟨D, hD⟩ := pairing_existsCLM P hP V A B hB
  have hAtom (π : Perturbation) : HasSum (fun i : ℕ => Q (lp.single 1 i (π i))) (Q π) := by
    have h := (lp.hasSum_single (p := 1) ENNReal.one_ne_top π).map D D.continuous
    simpa only [Function.comp_def, hD, Q] using h
  have hCut (π : Perturbation) (n : ℕ) (cut : Perturbation)
      (hcut : ∀ i : ℕ, cut i = if i < n then π i else 0) :
      Q cut = ∑ i ∈ Finset.range n, Q (lp.single 1 i (π i)) := by
    obtain ⟨hLp, _⟩ := (actualGradientKeepsItsActualFiniteLinearity.{0} P hP hν V A).2.2.2.2 n π cut hcut
    change gradientPairing V A B cut = ∑ i ∈ Finset.range n, gradientPairing V A B (lp.single 1 i (π i))
    rw [← hD cut, hLp, map_sum]
    simp only [hD]
  refine ⟨D, hD, ?_, ?_, hCut, ?_, ?_⟩
  · intro π
    rw [hD]
    exact V.derivative π A B hB
  · intro π
    exact ⟨hAtom π, by simpa only [hD, gradientPairing] using hasSum_absolute_atoms D π⟩
  · intro π cut hcut
    exact (hAtom π).tendsto_sum_nat.congr (fun n => (hCut π n (cut n) (hcut n)).symm)
  · intro π seq hseq
    simpa only [Function.comp_def, hD, gradientPairing] using (D.continuous.tendsto π).comp hseq

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientHasItsActualContinuousWeakPairing
