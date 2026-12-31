import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFiniteGradientHasItsActualCompactSupport

/-!
The original smooth holonomy gradient is linear in its actual perturbation.
The proof uses the original series on each affine test line and the physical
trace pairing on the original complement.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1500000

open Set MeasureTheory Manifold
open scoped Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFiniteGradientHasItsActualCompactSupport

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientKeepsItsActualFiniteLinearity

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

universe u

def ExpectedWholeB2537 : Prop :=
  ∀ {K : Representative} (P : WeightedFamily K), SeriesAnalyticGoal P →
    ∀ {ν : ℕ}, (ν : ℝ) ≠ 0 →
    ∀ (V : SmoothGradientOutput ν P) (A : SmoothConnection K),
      (V.gradient 0 A).val = 0 ∧
      (∀ π ρ : Perturbation,
        (V.gradient (π + ρ) A).val = (V.gradient π A).val + (V.gradient ρ A).val) ∧
      (∀ (c : ℝ) (π : Perturbation),
        (V.gradient (c • π) A).val = c • (V.gradient π A).val) ∧
      (∀ {ι : Type u} (s : Finset ι) (p : ι → Perturbation),
        (V.gradient (∑ i ∈ s, p i) A).val = ∑ i ∈ s, (V.gradient (p i) A).val) ∧
      (∀ (n : ℕ) (π πn : Perturbation),
        (∀ i : ℕ, πn i = if i < n then π i else 0) →
        πn = ∑ i ∈ Finset.range n, (lp.single 1 i (π i) : Perturbation) ∧
        (V.gradient πn A).val =
          ∑ i ∈ Finset.range n, (V.gradient (lp.single 1 i (π i)) A).val)

private theorem seriesValue_zero {K : Representative}
    (P : WeightedFamily K) (D : SmoothConnection K) : seriesValue P 0 D = 0 := by
  simp [seriesValue, seriesTerm, coefficient]

private theorem seriesValue_add {K : Representative}
    (P : WeightedFamily K) (hP : SeriesAnalyticGoal P) (π ρ : Perturbation)
    (D : SmoothConnection K) :
    seriesValue P (π + ρ) D = seriesValue P π D + seriesValue P ρ D := by
  unfold seriesValue
  calc
    (∑' i, seriesTerm P (π + ρ) D i)
        = ∑' i, (seriesTerm P π D i + seriesTerm P ρ D i) := by
      apply tsum_congr
      intro i
      simp only [seriesTerm, coefficient, lp.coeFn_add, Pi.add_apply, add_div, add_mul]
    _ = _ := (hP.2.2.1 π D).tsum_add (hP.2.2.1 ρ D)

private theorem seriesValue_smul {K : Representative}
    (P : WeightedFamily K) (hP : SeriesAnalyticGoal P) (c : ℝ) (π : Perturbation)
    (D : SmoothConnection K) :
    seriesValue P (c • π) D = c * seriesValue P π D := by
  unfold seriesValue
  calc
    (∑' i, seriesTerm P (c • π) D i) = ∑' i, c * seriesTerm P π D i := by
      apply tsum_congr
      intro i
      simp only [seriesTerm, coefficient, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, mul_div_assoc, mul_assoc]
    _ = _ := (hP.2.2.1 π D).tsum_mul_left c

private def tracePairingIntegral {K : Representative} (ν : ℕ)
    (G B : SmoothConnection K) : ℝ :=
  ∫ p, tracePairingDensity ν G B p ∂patchedConeMeasure K (ν : ℝ)

private theorem tracePairingIntegral_gradientLaws {K : Representative}
    (P : WeightedFamily K) (hP : SeriesAnalyticGoal P) {ν : ℕ}
    (V : SmoothGradientOutput ν P) (A B : SmoothConnection K)
    (hB : HasCompactSupport (testNormSquare ν B)) :
    tracePairingIntegral ν (V.gradient 0 A) B = 0 ∧
    (∀ π ρ : Perturbation,
      tracePairingIntegral ν (V.gradient (π + ρ) A) B =
        tracePairingIntegral ν (V.gradient π A) B + tracePairingIntegral ν (V.gradient ρ A) B) ∧
    (∀ (c : ℝ) (π : Perturbation),
      tracePairingIntegral ν (V.gradient (c • π) A) B =
        c * tracePairingIntegral ν (V.gradient π A) B) := by
  refine ⟨?_, ?_, ?_⟩
  · have hDerivative := V.derivative 0 A B hB
    have hPath : (fun t : ℝ => seriesValue P 0 (affineLine A B t)) = (fun _ : ℝ => 0) :=
      funext (fun t => seriesValue_zero P (affineLine A B t))
    rw [hPath] at hDerivative
    exact hDerivative.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  · intro π ρ
    have hDerivative := V.derivative (π + ρ) A B hB
    have hPath :
        (fun t : ℝ => seriesValue P (π + ρ) (affineLine A B t)) =
          (fun t : ℝ => seriesValue P π (affineLine A B t) +
            seriesValue P ρ (affineLine A B t)) :=
      funext (fun t => seriesValue_add P hP π ρ (affineLine A B t))
    rw [hPath] at hDerivative
    exact hDerivative.unique ((V.derivative π A B hB).add (V.derivative ρ A B hB))
  · intro c π
    have hDerivative := V.derivative (c • π) A B hB
    have hPath :
        (fun t : ℝ => seriesValue P (c • π) (affineLine A B t)) =
          (fun t : ℝ => c * seriesValue P π (affineLine A B t)) :=
      funext (fun t => seriesValue_smul P hP c π (affineLine A B t))
    rw [hPath] at hDerivative
    exact hDerivative.unique ((V.derivative π A B hB).const_mul c)

private theorem affineLine_eval {K : Representative} (A B : SmoothConnection K) (c : ℝ)
    (p : Complement K) (v : TangentSpace (𝓡 3) p) :
    (affineLine A B c).val p v = A.val p v + c • B.val p v := by
  change affineTangentForm (𝓡 3) A.val (fun _ : Fin 1 => B.val) (fun _ => c) p v = _
  simp only [affineTangentForm_apply, Fin.sum_univ_one]

private theorem tracePairingDensity_affineLine {K : Representative}
    (ν : ℕ) (G D B : SmoothConnection K) (c : ℝ) (p : Complement K) :
    tracePairingDensity ν (affineLine G D c) B p =
      tracePairingDensity ν G B p + c * tracePairingDensity ν D B p := by
  simp only [tracePairingDensity, affineLine_eval, add_mul, smul_mul_assoc,
    Matrix.trace_add, Matrix.trace_smul, Complex.add_re, Complex.smul_re,
    smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private theorem tracePairingIntegral_affineLine {K : Representative}
    (ν : ℕ) (G D B : SmoothConnection K) (c : ℝ)
    (hG : Integrable (tracePairingDensity ν G B) (patchedConeMeasure K (ν : ℝ)))
    (hD : Integrable (tracePairingDensity ν D B) (patchedConeMeasure K (ν : ℝ))) :
    Integrable (tracePairingDensity ν (affineLine G D c) B) (patchedConeMeasure K (ν : ℝ)) ∧
    tracePairingIntegral ν (affineLine G D c) B =
      tracePairingIntegral ν G B + c * tracePairingIntegral ν D B := by
  have hDensity : tracePairingDensity ν (affineLine G D c) B =
      fun p => tracePairingDensity ν G B p + c * tracePairingDensity ν D B p :=
    funext (tracePairingDensity_affineLine ν G D B c)
  unfold tracePairingIntegral
  rw [hDensity]
  exact ⟨hG.add (hD.const_mul c), by rw [integral_add hG (hD.const_mul c), integral_const_mul]⟩

private theorem eval_zero_of_traceTests {K : Representative}
    {ν : ℕ} (hν : (ν : ℝ) ≠ 0) (G : SmoothConnection K)
    (hTests : ∀ B : SmoothConnection K, HasCompactSupport (testNormSquare ν B) →
      tracePairingIntegral ν G B = 0) (p : Complement K) (v : TangentSpace (𝓡 3) p) :
    G.val p v = 0 :=
  smoothForm_eval_zero_of_compact_tracePairings (ν := ν) hν G Set.univ isOpen_univ
    (fun B hB _ => hTests B hB) p (mem_univ p) v

private theorem gradient_basicLaws {K : Representative}
    (P : WeightedFamily K) (hP : SeriesAnalyticGoal P)
    {ν : ℕ} (hν : (ν : ℝ) ≠ 0) (V : SmoothGradientOutput ν P) (A : SmoothConnection K) :
    (V.gradient 0 A).val = 0 ∧
    (∀ π ρ : Perturbation,
      (V.gradient (π + ρ) A).val = (V.gradient π A).val + (V.gradient ρ A).val) ∧
    (∀ (c : ℝ) (π : Perturbation),
      (V.gradient (c • π) A).val = c • (V.gradient π A).val) := by
  refine ⟨?_, ?_, ?_⟩
  · funext p
    apply ContinuousLinearMap.ext
    intro v
    exact eval_zero_of_traceTests hν (V.gradient 0 A)
      (fun B hB => (tracePairingIntegral_gradientLaws P hP V A B hB).1) p v
  · intro π ρ
    let G := affineLine (affineLine (V.gradient (π + ρ) A) (V.gradient π A) (-1))
      (V.gradient ρ A) (-1)
    have hTests (B : SmoothConnection K) (hB : HasCompactSupport (testNormSquare ν B)) :
        tracePairingIntegral ν G B = 0 := by
      have hFirst := tracePairingIntegral_affineLine ν (V.gradient (π + ρ) A)
        (V.gradient π A) B (-1) (V.integrable (π + ρ) A B hB) (V.integrable π A B hB)
      have hSecond := tracePairingIntegral_affineLine ν _ (V.gradient ρ A) B (-1)
        hFirst.1 (V.integrable ρ A B hB)
      change tracePairingIntegral ν
        (affineLine (affineLine (V.gradient (π + ρ) A) (V.gradient π A) (-1))
          (V.gradient ρ A) (-1)) B = 0
      rw [hSecond.2, hFirst.2, (tracePairingIntegral_gradientLaws P hP V A B hB).2.1 π ρ]
      ring
    funext p
    apply ContinuousLinearMap.ext
    intro v
    have h := eval_zero_of_traceTests hν G hTests p v
    change (V.gradient (π + ρ) A).val p v =
      (V.gradient π A).val p v + (V.gradient ρ A).val p v
    apply sub_eq_zero.mp
    simpa only [G, affineLine_eval, neg_smul, one_smul, ← sub_eq_add_neg, sub_sub] using h
  · intro c π
    let G := affineLine (V.gradient (c • π) A) (V.gradient π A) (-c)
    have hTests (B : SmoothConnection K) (hB : HasCompactSupport (testNormSquare ν B)) :
        tracePairingIntegral ν G B = 0 := by
      have h := tracePairingIntegral_affineLine ν (V.gradient (c • π) A)
        (V.gradient π A) B (-c) (V.integrable (c • π) A B hB) (V.integrable π A B hB)
      change tracePairingIntegral ν (affineLine (V.gradient (c • π) A)
        (V.gradient π A) (-c)) B = 0
      rw [h.2, (tracePairingIntegral_gradientLaws P hP V A B hB).2.2 c π]
      ring
    funext p
    apply ContinuousLinearMap.ext
    intro v
    have h := eval_zero_of_traceTests hν G hTests p v
    change (V.gradient (c • π) A).val p v = c • (V.gradient π A).val p v
    apply sub_eq_zero.mp
    simpa only [G, affineLine_eval, neg_smul, ← sub_eq_add_neg] using h

private theorem finiteCoordinate_eq_sum (n : ℕ) (π πn : Perturbation)
    (hπn : ∀ i : ℕ, πn i = if i < n then π i else 0) :
    πn = ∑ i ∈ Finset.range n, (lp.single 1 i (π i) : Perturbation) := by
  apply lp.ext
  funext i
  rw [lp.coeFn_sum, Finset.sum_apply, hπn]
  by_cases hi : i < n
  · rw [ite_eq_left hi, Finset.sum_eq_single i]
    · exact (lp.single_apply_self (E := fun _ : ℕ => ℝ) 1 i (π i)).symm
    · intro j _ hji
      exact lp.single_apply_ne (E := fun _ : ℕ => ℝ) 1 j (π j) (Ne.symm hji)
    · exact fun h => (h (Finset.mem_range.mpr hi)).elim
  · rw [ite_eq_right hi]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    apply lp.single_apply_ne
    intro hij
    exact hi (hij.symm ▸ Finset.mem_range.mp hj)

private theorem gradient_finsetSum {K : Representative} {ν : ℕ} {P : WeightedFamily K}
    (V : SmoothGradientOutput ν P) (A : SmoothConnection K)
    (hZero : (V.gradient 0 A).val = 0)
    (hAdd : ∀ π ρ : Perturbation,
      (V.gradient (π + ρ) A).val = (V.gradient π A).val + (V.gradient ρ A).val)
    {ι : Type u} (s : Finset ι) (p : ι → Perturbation) :
    (V.gradient (∑ i ∈ s, p i) A).val = ∑ i ∈ s, (V.gradient (p i) A).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using hZero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, hAdd, ih]

/-- Exact zero, addition, real scalars, finite sums, and the literal finite coordinate cut. -/
theorem actualGradientKeepsItsActualFiniteLinearity : ExpectedWholeB2537.{u} := by
  intro K P hP ν hν V A
  obtain ⟨hZero, hAdd, hSMul⟩ := gradient_basicLaws P hP hν V A
  refine ⟨hZero, hAdd, hSMul, fun s p => gradient_finsetSum V A hZero hAdd s p, ?_⟩
  intro n π πn hπn
  have hCut := finiteCoordinate_eq_sum n π πn hπn
  refine ⟨hCut, ?_⟩
  rw [hCut]
  exact gradient_finsetSum V A hZero hAdd (Finset.range n) (fun i => lp.single 1 i (π i))

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientKeepsItsActualFiniteLinearity
