import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientsHaveTheirActualStrongPhysicalL2AffineLipschitz
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientHasItsActualContinuousWeakPairing
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientKeepsItsActualDominatingDivisors
import KnotHolonomy.ProofExecution20261113.OriginalChosenBoundarySeriesIsItsActualNativeGradient
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 9000000

open Set Filter Function MeasureTheory Manifold Bundle
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise BigOperators ENNReal NNReal Topology
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomHasItsActualPhysicalMixedL2Hessian
open KnotHolonomy.ProofExecution20261113.B2825ActualDiskDirectionMassPhysicalL2
open KnotHolonomy.ProofExecution20261113.B2828NativeSU2SelfTraceControlsPhysicalEntryNorm
open KnotHolonomy.ProofExecution20261113.OriginalChosenBoundarySeriesIsItsActualNativeGradient

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyL1GradientsHaveTheirActualStrongPhysicalSecants
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

open private affineLine_eval tracePairingIntegral tracePairingIntegral_affineLine from
    KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientKeepsItsActualFiniteLinearity
open private scaleConnection scaleConnection_apply from
    KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFiniteGradientHasItsActualCompactSupport
open private testNormSquare_support_of_zero_off from
    KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomsKeepTheirActualPhysicalGradients
open private original_native_atom_rows_have_their_uniform_actual_scalar_secants nativeActualPairedRow from
    KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientsHaveTheirActualStrongPhysicalL2AffineLipschitz

/-- The very gradient difference in the physical, unconjugated chart. Its L²
norm does not stand for an abstract limit or a zero-extended representative. -/
def originalNativeGradientSecant {K : Representative} {ν : ℕ} {P : WeightedFamily K}
    (V : SmoothGradientOutput ν P) (p : Perturbation) (A H : SmoothConnection K)
    (s t : ℝ) : SmoothConnection K :=
  affineLine (V.gradient p (affineLine A H t)) (V.gradient p (affineLine A H s)) (-1)

def originalPhysicalL2Finite {K : Representative} (ν : ℕ) (D : SmoothConnection K) : Prop :=
  MemLp (physicalOriginalTestMagnitude ν D) 2 (patchedConeMeasure K (ν : ℝ))

/-- Single reweighting for the countable *fixed* genuine affine catalogue, with
the same generator family and same paired gradient. All L² assertions are about
the smooth fields returned by the original gradient, not new abstract sections. -/
def ExpectedWholeB2830 : Prop :=
  ∀ (K : Representative) (ν : ℕ), 0 < (ν : ℝ) →
  ∀ (P : WeightedFamily K), SeriesAnalyticGoal P →
  ∀ (V : SmoothGradientOutput ν P) (A H : ℕ → SmoothConnection K),
    (∀ j, HasCompactSupport (testNormSquare ν (H j))) →
    ∃ (Q : WeightedFamily K) (T : Perturbation →L[ℝ] Perturbation)
      (VQ : SmoothGradientOutput ν Q) (L : ℕ → ℕ → ℝ) (M : ℕ → ℝ),
      Q.generator = P.generator ∧ SeriesAnalyticGoal Q ∧
      (∀ i, P.weight i ≤ Q.weight i ∧ 1 ≤ Q.weight i) ∧
      ‖T‖ ≤ 1 ∧ (∀ p i, T p i = p i * (P.weight i / Q.weight i)) ∧
      (∀ p i, coefficient P (T p) i = coefficient Q p i) ∧
      (∀ p D, seriesValue P (T p) D = seriesValue Q p D) ∧
      (∀ p D, VQ.gradient p D = V.gradient (T p) D) ∧
      (∀ i D, VQ.gradient (lp.single 1 i (Q.weight i)) D =
        V.gradient (lp.single 1 i (P.weight i)) D) ∧
      (∀ j i, 0 ≤ L j i ∧ L j i ≤ M j * Q.weight i) ∧
      (∀ j, 1 ≤ M j) ∧
      (∀ j i s, s ∈ Icc (0 : ℝ) 1 → ∀ t, t ∈ Icc (0 : ℝ) 1 →
        actualPhysicalTestL2 ν (originalNativeGradientSecant V
          (lp.single 1 i (P.weight i)) (A j) (H j) s t) ≤
          L j i * actualPhysicalTestL2 ν (H j) * |t-s|) ∧
      ∀ (j : ℕ) (p : Perturbation) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
        ∀ (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
        let D := originalNativeGradientSecant VQ p (A j) (H j) s t
        let Dm := fun m : ℕ => originalNativeGradientSecant VQ
          (originalCoefficientPrefix p m) (A j) (H j) s t
        let rate := M j * actualPhysicalTestL2 ν (H j) * |t-s|
        originalPhysicalL2Finite ν D ∧
        actualPhysicalTestL2 ν D ≤ rate * ‖p‖ ∧
        (∀ W : SmoothConnection K, HasCompactSupport (testNormSquare ν W) →
          |tracePairingIntegral ν D W| ≤ rate * ‖p‖ * actualPhysicalTestL2 ν W) ∧
        (∀ m, originalPhysicalL2Finite ν (affineLine D (Dm m) (-1)) ∧
          actualPhysicalTestL2 ν (affineLine D (Dm m) (-1)) ≤
            rate * ‖p - originalCoefficientPrefix p m‖) ∧
        Tendsto (fun m => actualPhysicalTestL2 ν (affineLine D (Dm m) (-1))) atTop (𝓝 0)

private theorem exact_param_hasSum_norm (p : Perturbation) :
    HasSum (fun i : ℕ => ‖p i‖) ‖p‖ := by
  simpa only [ENNReal.toReal_one, Real.rpow_one] using
    lp.hasSum_norm (p := (1 : ENNReal)) (by simp) p

private theorem transport_original_analytic_family {K : Representative}
    (P Q : WeightedFamily K) (hP : SeriesAnalyticGoal P)
    (hgen : Q.generator = P.generator) (T : Perturbation →L[ℝ] Perturbation)
    (hterm : ∀ p A i, seriesTerm P (T p) A i = seriesTerm Q p A i)
    (hval : ∀ p A, seriesValue P (T p) A = seriesValue Q p A) :
    SeriesAnalyticGoal Q := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hgen] using hP.1
  · intro p
    rw [← (exact_param_hasSum_norm p).tsum_eq]
    apply tsum_congr
    intro i
    rw [Real.norm_eq_abs, coefficient, abs_div, abs_of_pos (Q.weight_pos i),
      div_mul_cancel₀ _ (Q.weight_pos i).ne']
  · intro p A
    have hh : seriesTerm P (T p) A = seriesTerm Q p A := funext (hterm p A)
    rw [← hh]
    exact hP.2.2.1 (T p) A
  · intro p g A
    simpa only [hval] using hP.2.2.2.1 (T p) g A
  · intro p m A B
    simpa only [hval] using hP.2.2.2.2 (T p) m A B

private theorem weighted_single_eq_coeff_smul {K : Representative} (P : WeightedFamily K)
    (p : Perturbation) (i : ℕ) :
    (lp.single 1 i (p i) : Perturbation) =
      coefficient P p i • (lp.single 1 i (P.weight i) : Perturbation) := by
  apply lp.ext
  funext j
  by_cases hj : j = i
  · subst j
    simp [coefficient, div_mul_cancel₀ _ (P.weight_pos i).ne']
  · simp [hj]

private theorem original_exact_l1_pairing_bound {K : Representative} (ν : ℕ)
    (hν : 0 < (ν : ℝ)) (Q : WeightedFamily K) (hQ : SeriesAnalyticGoal Q)
    (VQ : SmoothGradientOutput ν Q) (A H : SmoothConnection K) (p : Perturbation)
    (s t : ℝ) (L : ℕ → ℝ) (M : ℝ) (_hM : 0 ≤ M)
    (hL : ∀ i, L i ≤ M * Q.weight i)
    (hAtom : ∀ i (W : SmoothConnection K), HasCompactSupport (testNormSquare ν W) →
      let a : Perturbation := lp.single 1 i (Q.weight i)
      |nativeActualPairedRow ν VQ a A H W t - nativeActualPairedRow ν VQ a A H W s| ≤
        L i * actualPhysicalTestL2 ν H * actualPhysicalTestL2 ν W * |t-s|)
    (W : SmoothConnection K) (hW : HasCompactSupport (testNormSquare ν W)) :
    |tracePairingIntegral ν (originalNativeGradientSecant VQ p A H s t) W| ≤
      (M * actualPhysicalTestL2 ν H * |t-s|) * ‖p‖ * actualPhysicalTestL2 ν W := by
  let u := actualPhysicalTestL2 ν H
  let v := actualPhysicalTestL2 ν W
  let k := |t-s|
  have hu : 0 ≤ u := ENNReal.toReal_nonneg
  have hv : 0 ≤ v := ENNReal.toReal_nonneg
  have hk : 0 ≤ k := abs_nonneg _
  let Φ := fun x q => tracePairingIntegral ν (VQ.gradient q (affineLine A H x)) W
  have hCont (x : ℝ) := 
    OriginalBoundaryHolonomyGradientHasItsActualContinuousWeakPairing.actualGradientHasItsContinuousWeakPairing
      Q hQ hν.ne' VQ (affineLine A H x) W hW
  obtain ⟨Ft, hFt, _, ht, _, _, _⟩ := hCont t
  obtain ⟨Fs, hFs, _, hs, _, _, _⟩ := hCont s
  have htF : ∀ q, Ft q = Φ t q := hFt
  have hsF : ∀ q, Fs q = Φ s q := hFs
  have htS : HasSum (fun i : ℕ => Φ t (lp.single 1 i (p i))) (Φ t p) := (ht p).1
  have hsS : HasSum (fun i : ℕ => Φ s (lp.single 1 i (p i))) (Φ s p) := (hs p).1
  have hSum := htS.sub hsS
  let C : ℝ := M*u*v*k
  have hDom (i : ℕ) :
      ‖Φ t (lp.single 1 i (p i)) - Φ s (lp.single 1 i (p i))‖ ≤ C * ‖p i‖ := by
    let a : Perturbation := lp.single 1 i (Q.weight i)
    let c : ℝ := coefficient Q p i
    have he : (lp.single 1 i (p i) : Perturbation) = c • a :=
      weighted_single_eq_coeff_smul Q p i
    have hst : |Φ t a - Φ s a| ≤ L i * u * v * k := hAtom i W hW
    rw [he, ← htF, ← hsF, map_smul, map_smul]
    change ‖c * Ft a - c * Fs a‖ ≤ _
    rw [← mul_sub, norm_mul, htF, hsF, Real.norm_eq_abs, Real.norm_eq_abs (Φ t a - Φ s a)]
    calc
      |c| * |Φ t a - Φ s a| ≤ |c| * (L i*u*v*k) :=
        mul_le_mul_of_nonneg_left hst (abs_nonneg _)
      _ ≤ |c| * ((M*Q.weight i)*u*v*k) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hL i) hu) hv) hk) (abs_nonneg _)
      _ = C * ‖p i‖ := by
        have hc : |c| * Q.weight i = ‖p i‖ := by
          change |p i / Q.weight i| * Q.weight i = ‖p i‖
          rw [abs_div, abs_of_pos (Q.weight_pos i), div_mul_cancel₀ _ (Q.weight_pos i).ne',
            Real.norm_eq_abs]
        rw [← hc]
        dsimp [C]
        ring
  have hBound : ‖Φ t p - Φ s p‖ ≤ C * ‖p‖ :=
    hSum.norm_le_of_bounded ((exact_param_hasSum_norm p).mul_left C) hDom
  have hIntegral := (tracePairingIntegral_affineLine ν
    (VQ.gradient p (affineLine A H t)) (VQ.gradient p (affineLine A H s))
    W (-1) (VQ.integrable p _ W hW) (VQ.integrable p _ W hW)).2
  have hEq : tracePairingIntegral ν (originalNativeGradientSecant VQ p A H s t) W =
      Φ t p - Φ s p := by
    simpa only [originalNativeGradientSecant, Φ, neg_mul, one_mul, sub_eq_add_neg] using hIntegral
  rw [hEq, ← Real.norm_eq_abs]
  convert hBound using 1
  dsimp [C, u, v, k]
  ring

private theorem physical_square_nonneg {K : Representative} (ν : ℕ)
    (D : SmoothConnection K) (p : Complement K) : 0 ≤ testNormSquare ν D p :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem physical_square_is_continuous {K : Representative} (ν : ℕ)
    (hν : 0 < (ν : ℝ)) (D : SmoothConnection K) : Continuous (testNormSquare ν D) := by
  unfold testNormSquare
  exact continuous_finsetSum _ fun i _ =>
    (((D.2.2.continuous).comp (patchedConeFrame_contMDiff K hν.ne' 1 i).continuous).norm.pow 2)

private theorem physical_square_is_integrable_of_compact {K : Representative} (ν : ℕ)
    (hν : 0 < (ν : ℝ)) (D : SmoothConnection K)
    (hD : HasCompactSupport (testNormSquare ν D)) :
    Integrable (testNormSquare ν D) (patchedConeMeasure K (ν : ℝ)) := by
  let f := physicalOriginalTestMagnitude ν D
  have hf : MemLp f 2 (patchedConeMeasure K (ν : ℝ)) :=
    physical_testMagnitude_memLp ν hν D hD
  apply (hf.integrable_mul hf).congr (Filter.Eventually.of_forall ?_)
  intro p
  change f p * f p = testNormSquare ν D p
  rw [← pow_two]
  exact Real.sq_sqrt (physical_square_nonneg ν D p)

private theorem scalar_cutoff_controls_actual_test_square {K : Representative} (ν : ℕ)
    (D : SmoothConnection K) (χ : Complement K → ℝ)
    (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ) (x : Complement K) (hx : 0 ≤ χ x) :
    testNormSquare ν (scaleConnection χ hχ D) x = (χ x)^2 * testNormSquare ν D x := by
  simp only [testNormSquare, scaleConnection_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hx, mul_pow, Finset.mul_sum]

private theorem physical_localized_self_test_l2_bound {K : Representative} (ν : ℕ)
    (hν : 0 < (ν : ℝ)) (D : SmoothConnection K) (B : ℝ) (hB : 0 ≤ B)
    (hPair : ∀ W : SmoothConnection K, HasCompactSupport (testNormSquare ν W) →
      Integrable (tracePairingDensity ν D W) (patchedConeMeasure K (ν : ℝ)) ∧
      |tracePairingIntegral ν D W| ≤ B * actualPhysicalTestL2 ν W)
    (S : Set (Complement K)) (hS : IsCompact S)
    (χ : Complement K → ℝ) (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ)
    (hzero : ∀ x ∉ S, χ x = 0) (hnχ : ∀ x, 0 ≤ χ x) (h1χ : ∀ x, χ x ≤ 1) :
    eLpNorm (physicalOriginalTestMagnitude ν (scaleConnection χ hχ D)) 2
      (patchedConeMeasure K (ν : ℝ)) ≤ ENNReal.ofReal B := by
  let C := scaleConnection χ hχ D
  let W := scaleConnection χ hχ C
  let μ := patchedConeMeasure K (ν : ℝ)
  have hC : HasCompactSupport (testNormSquare ν C) :=
    (testNormSquare_support_of_zero_off ν C hS (fun x hx u => by
      rw [show C.val x u = χ x • D.val x u from rfl, hzero x hx, zero_smul])).1
  have hW : HasCompactSupport (testNormSquare ν W) :=
    (testNormSquare_support_of_zero_off ν W hS (fun x hx u => by
      rw [show W.val x u = χ x • C.val x u from rfl, hzero x hx, zero_smul])).1
  have hCDens : tracePairingDensity ν C C = tracePairingDensity ν D W := by
    funext x
    simp only [tracePairingDensity, C, W, scaleConnection_apply, smul_mul_assoc,
      mul_smul_comm, smul_smul]
  have hCi : Integrable (testNormSquare ν C) μ := physical_square_is_integrable_of_compact ν hν C hC
  have hWi : Integrable (testNormSquare ν W) μ := physical_square_is_integrable_of_compact ν hν W hW
  have hLow : (actualPhysicalTestL2 ν C)^2 ≤ tracePairingIntegral ν D W := by
    rw [the_same_original_physical_test_L2_square_is_its_native_integral K ν hν C hC]
    change _ ≤ ∫ x, tracePairingDensity ν D W x ∂μ
    exact integral_mono hCi (hPair W hW).1 (fun x => by
      rw [← hCDens]
      exact the_actual_physical_self_trace_pairing_dominates_its_same_native_test_square K ν C x)
  have hWC : (actualPhysicalTestL2 ν W)^2 ≤ (actualPhysicalTestL2 ν C)^2 := by
    rw [the_same_original_physical_test_L2_square_is_its_native_integral K ν hν W hW,
      the_same_original_physical_test_L2_square_is_its_native_integral K ν hν C hC]
    exact integral_mono hWi hCi (fun x => by
      rw [show testNormSquare ν W x = (χ x)^2 * testNormSquare ν C x from
        scalar_cutoff_controls_actual_test_square ν C χ hχ x (hnχ x)]
      exact mul_le_of_le_one_left (physical_square_nonneg ν C x)
        (by have h := mul_le_mul (h1χ x) (h1χ x) (hnχ x) zero_le_one; simpa [pow_two] using h))
  have hW0 : 0 ≤ actualPhysicalTestL2 ν W := ENNReal.toReal_nonneg
  have hC0 : 0 ≤ actualPhysicalTestL2 ν C := ENNReal.toReal_nonneg
  have hWle : actualPhysicalTestL2 ν W ≤ actualPhysicalTestL2 ν C := (sq_le_sq₀ hW0 hC0).1 hWC
  let c := actualPhysicalTestL2 ν C
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  have hC2 : c^2 ≤ B*c :=
    hLow.trans ((le_abs_self _).trans
      ((hPair W hW).2.trans (mul_le_mul_of_nonneg_left hWle hB)))
  have hcB : c ≤ B := by
    by_cases hz : c = 0
    · simpa only [hz] using hB
    · have hp : 0 < c := lt_of_le_of_ne hc (Ne.symm hz)
      rw [pow_two] at hC2
      exact le_of_mul_le_mul_right hC2 hp
  have hMem := physical_testMagnitude_memLp ν hν C hC
  rw [← ENNReal.ofReal_toReal hMem.eLpNorm_ne_top]
  exact ENNReal.ofReal_le_ofReal hcB

private theorem physical_ennreal_sq_eq_true_lintegral {K : Representative} (ν : ℕ)
    (hν : 0 < (ν : ℝ)) (D : SmoothConnection K) :
    eLpNorm (physicalOriginalTestMagnitude ν D) 2 (patchedConeMeasure K (ν : ℝ)) ^ (2 : ℝ) =
      ∫⁻ x, ENNReal.ofReal (testNormSquare ν D x) ∂patchedConeMeasure K (ν : ℝ) := by
  let f := physicalOriginalTestMagnitude ν D
  have hf : Continuous f := Real.continuous_sqrt.comp (physical_square_is_continuous ν hν D)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hf.aestronglyMeasurable,
    ← ENNReal.rpow_mul]
  norm_num
  apply lintegral_congr
  intro x
  have hn : 0 ≤ f x := Real.sqrt_nonneg _
  simp only [pow_two, Real.enorm_eq_ofReal hn, ← ENNReal.ofReal_mul hn]
  congr 1
  rw [← pow_two]
  exact Real.sq_sqrt (physical_square_nonneg ν D x)

private theorem actual_global_physical_L2_of_original_compact_pairings {K : Representative}
    (ν : ℕ) (hν : 0 < (ν : ℝ)) (D : SmoothConnection K) (B : ℝ) (hB : 0 ≤ B)
    (hPair : ∀ W : SmoothConnection K, HasCompactSupport (testNormSquare ν W) →
      Integrable (tracePairingDensity ν D W) (patchedConeMeasure K (ν : ℝ)) ∧
      |tracePairingIntegral ν D W| ≤ B * actualPhysicalTestL2 ν W) :
    originalPhysicalL2Finite ν D ∧ actualPhysicalTestL2 ν D ≤ B := by
  letI : LocallyCompactSpace (Complement K) :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) (Complement K)
  letI : SigmaCompactSpace (Complement K) := sigmaCompactSpace_of_locallyCompact_secondCountable
  let C := CompactExhaustion.choice (Complement K)
  let μ := patchedConeMeasure K (ν : ℝ)
  let f := fun x : Complement K => ENNReal.ofReal (testNormSquare ν D x)
  let E := fun n : ℕ => (C n).indicator f
  have hf : Measurable f :=
    (physical_square_is_continuous ν hν D).measurable.ennreal_ofReal
  have hm (n : ℕ) : Measurable (E n) := hf.indicator (C.isCompact n).isClosed.measurableSet
  have hE : Monotone E := by
    intro m n hmn x
    by_cases h : x ∈ C m
    · have hn := C.subset hmn h
      simp only [E, Set.indicator_of_mem h, Set.indicator_of_mem hn, le_refl]
    · simp only [E, Set.indicator_of_notMem h, zero_le]
  have hCover : f = fun x => ⨆ n, E n x := by
    funext x
    apply le_antisymm
    · obtain ⟨n,hn⟩ := C.exists_mem x
      exact (show f x = E n x by simp only [E, Set.indicator_of_mem hn]).le.trans (le_iSup (fun m : ℕ => E m x) n)
    · exact iSup_le fun n => by
        by_cases hn : x ∈ C n <;> simp [E, hn]
  have hCap (n : ℕ) : (∫⁻ x, E n x ∂μ) ≤ ENNReal.ofReal B ^ (2 : ℝ) := by
    obtain ⟨χ,hOne,hOff,hRange⟩ :=
      exists_contMDiffMap_one_nhds_of_subset_interior (I := 𝓡 3) (n := (⊤ : ℕ∞))
        (C.isCompact n).isClosed (C.subset_interior_succ n)
    have hn (x : Complement K) : 0 ≤ χ x := (hRange x).1
    have h1 (x : Complement K) : χ x ≤ 1 := (hRange x).2
    let Dχ := scaleConnection χ χ.contMDiff D
    have hLocal := physical_localized_self_test_l2_bound ν hν D B hB hPair (C (n+1))
      (C.isCompact (n+1)) χ χ.contMDiff hOff hn h1
    have hEnergy := physical_ennreal_sq_eq_true_lintegral ν hν Dχ
    change eLpNorm (physicalOriginalTestMagnitude ν Dχ) 2 μ ≤ ENNReal.ofReal B at hLocal
    calc
      (∫⁻ x, E n x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (testNormSquare ν Dχ x) ∂μ := by
        apply lintegral_mono
        intro x
        by_cases hx : x ∈ C n
        · rw [show E n x = f x from Set.indicator_of_mem hx _]
          have hX : χ x = 1 := hOne.self_of_nhdsSet x hx
          change ENNReal.ofReal (testNormSquare ν D x) ≤ ENNReal.ofReal (testNormSquare ν Dχ x)
          rw [show testNormSquare ν Dχ x = (χ x)^2 * testNormSquare ν D x from
            scalar_cutoff_controls_actual_test_square ν D χ χ.contMDiff x (hn x), hX, one_pow, one_mul]
        · simp [E, hx]
      _ = eLpNorm (physicalOriginalTestMagnitude ν Dχ) 2 μ ^ (2 : ℝ) := hEnergy.symm
      _ ≤ _ := ENNReal.rpow_le_rpow hLocal (by norm_num)
  have hWhole : (∫⁻ x, f x ∂μ) ≤ ENNReal.ofReal B ^ (2 : ℝ) := by
    rw [hCover, lintegral_iSup hm hE]
    exact iSup_le hCap
  have he : eLpNorm (physicalOriginalTestMagnitude ν D) 2 μ ≤ ENNReal.ofReal B := by
    apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < 2)).1
    rw [physical_ennreal_sq_eq_true_lintegral ν hν D]
    exact hWhole
  refine ⟨he.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hB)

private theorem actual_gradient_secant_subtraction {K : Representative} (ν : ℕ)
    (hν : 0 < (ν : ℝ)) (Q : WeightedFamily K) (hQ : SeriesAnalyticGoal Q)
    (VQ : SmoothGradientOutput ν Q) (A H : SmoothConnection K)
    (p q : Perturbation) (s t : ℝ) :
    affineLine (originalNativeGradientSecant VQ p A H s t)
        (originalNativeGradientSecant VQ q A H s t) (-1) =
      originalNativeGradientSecant VQ (p-q) A H s t := by
  have hAdd (x : ℝ) (z : Complement K) (u : TangentSpace (𝓡 3) z) :
      (VQ.gradient p (affineLine A H x)).val z u =
        (VQ.gradient (p-q) (affineLine A H x)).val z u +
          (VQ.gradient q (affineLine A H x)).val z u := by
    have h := (OriginalBoundaryHolonomyGradientKeepsItsActualFiniteLinearity.actualGradientKeepsItsActualFiniteLinearity.{0}
      Q hQ hν.ne' VQ (affineLine A H x)).2.1 (p-q) q
    rw [sub_add_cancel] at h
    exact congrArg (fun f => f z u) h
  apply Subtype.ext
  funext z
  apply ContinuousLinearMap.ext
  intro u
  simp only [originalNativeGradientSecant, affineLine_eval, neg_smul, one_smul, hAdd t z u, hAdd s z u]
  abel

private theorem prefix_converges_in_the_original_parameter (p : Perturbation) :
    Tendsto (originalCoefficientPrefix p) atTop (𝓝 p) := by
  unfold originalCoefficientPrefix
  exact (lp.hasSum_single (p := (1 : ENNReal)) ENNReal.one_ne_top p).tendsto_sum_nat

theorem the_same_original_l1_boundary_gradients_have_their_strong_physical_secants_on_the_fixed_catalogue :
    ExpectedWholeB2830 := by
  classical
  intro K ν hν P hP V A H hH
  have hPublic (j : ℕ) :=
    OriginalBoundaryHolonomyGradientsHaveTheirActualStrongPhysicalL2AffineLipschitz.the_same_native_boundary_holonomy_atom_and_finite_gradient_are_strongly_L2_Lipschitz_on_their_affine_line
      K ν hν P V (A j) (H j) (hH j)
  choose L₁ hL₁ using hPublic
  have hScalar (j i : ℕ) :=
    original_native_atom_rows_have_their_uniform_actual_scalar_secants
      K ν hν P V (A j) (H j) (hH j) i
  choose L₂ hL₂ using hScalar
  let L : ℕ → ℕ → ℝ := fun j i => L₁ j i + L₂ j i
  have hL (j i : ℕ) : 0 ≤ L j i := add_nonneg ((hL₁ j).1 i) ((hL₂ j i).1)
  have hDom₁ (j i : ℕ) : L₁ j i ≤ L j i := le_add_of_nonneg_right ((hL₂ j i).1)
  have hDom₂ (j i : ℕ) : L₂ j i ≤ L j i := le_add_of_nonneg_left ((hL₁ j).1 i)
  let U : ℕ → ℝ := fun i => 1 + ∑ j ∈ Finset.range (i+1), L j i
  have hU (i : ℕ) : 1 ≤ U i := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hL j i)
  let Q : WeightedFamily K := ⟨P.generator, fun i => max (P.weight i) (U i),
    fun i => (P.weight_pos i).trans_le (le_max_left _ _)⟩
  have hgen : Q.generator = P.generator := rfl
  have hDom (i : ℕ) : P.weight i ≤ Q.weight i ∧ 1 ≤ Q.weight i :=
    ⟨le_max_left _ _, (hU i).trans (le_max_right _ _)⟩
  let M : ℕ → ℝ := fun j => 1 + ∑ i ∈ Finset.range j, L j i
  have hM (j : ℕ) : 1 ≤ M j := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hL j i)
  have hLM (j i : ℕ) : L j i ≤ M j * Q.weight i := by
    by_cases h : j ≤ i
    · calc
        L j i ≤ ∑ k ∈ Finset.range (i+1), L k i :=
          Finset.single_le_sum (fun k _ => hL k i) (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
        _ ≤ U i := le_add_of_nonneg_left zero_le_one
        _ ≤ Q.weight i := le_max_right _ _
        _ ≤ M j * Q.weight i := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (hM j) (Q.weight_pos i).le
    · calc
        L j i ≤ ∑ k ∈ Finset.range j, L j k :=
          Finset.single_le_sum (fun k _ => hL j k) (Finset.mem_range.mpr (lt_of_not_ge h))
        _ ≤ M j := le_add_of_nonneg_left zero_le_one
        _ ≤ M j * Q.weight i := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (hDom i).2 (zero_le_one.trans (hM j))
  obtain ⟨T,hT,hTcoord,hCoeff,hTerm,hValue,_,_,_,_,VQ,hGrad,_,hAtom,_,_,_⟩ :=
    OriginalBoundaryHolonomyGradientKeepsItsActualDominatingDivisors.the_same_boundary_holonomy_gradient_keeps_its_actual_dominating_divisors
      K ν P Q hgen (fun i => (hDom i).1) V
  have hQ := transport_original_analytic_family P Q hP hgen T hTerm hValue
  refine ⟨Q,T,VQ,L,M,hgen,hQ,hDom,hT,hTcoord,hCoeff,hValue,hGrad,hAtom,
    fun j i => ⟨hL j i,hLM j i⟩,hM,?_,?_⟩
  · intro j i s hs t ht
    have hb := ((hL₁ j).2.1 i s hs t ht).2
    exact hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hDom₁ j i) ENNReal.toReal_nonneg) (abs_nonneg _))
  · intro j p s hs t ht D Dm rate
    have hr : 0 ≤ rate := mul_nonneg
      (mul_nonneg (zero_le_one.trans (hM j)) ENNReal.toReal_nonneg) (abs_nonneg _)
    have hBound (q : Perturbation) (W : SmoothConnection K)
        (hW : HasCompactSupport (testNormSquare ν W)) :
        |tracePairingIntegral ν (originalNativeGradientSecant VQ q (A j) (H j) s t) W| ≤
          rate * ‖q‖ * actualPhysicalTestL2 ν W := by
      apply original_exact_l1_pairing_bound ν hν Q hQ VQ (A j) (H j) q s t
        (L j) (M j) (zero_le_one.trans (hM j)) (hLM j) ?_ W hW
      intro i G hG a
      have hb := (hL₂ j i).2 G hG s hs t ht
      have ha : VQ.gradient a (affineLine (A j) (H j) t) =
          V.gradient (lp.single 1 i (P.weight i)) (affineLine (A j) (H j) t) := hAtom i _
      have ha' : VQ.gradient a (affineLine (A j) (H j) s) =
          V.gradient (lp.single 1 i (P.weight i)) (affineLine (A j) (H j) s) := hAtom i _
      unfold nativeActualPairedRow at hb ⊢
      rw [ha,ha']
      exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hDom₂ j i) ENNReal.toReal_nonneg)
        ENNReal.toReal_nonneg) (abs_nonneg _))
    have hGlobal (q : Perturbation) :
        originalPhysicalL2Finite ν (originalNativeGradientSecant VQ q (A j) (H j) s t) ∧
        actualPhysicalTestL2 ν (originalNativeGradientSecant VQ q (A j) (H j) s t) ≤
          rate * ‖q‖ := by
      apply actual_global_physical_L2_of_original_compact_pairings ν hν _ _
        (mul_nonneg hr (norm_nonneg q))
      intro W hW
      have hh := tracePairingIntegral_affineLine ν
        (VQ.gradient q (affineLine (A j) (H j) t)) (VQ.gradient q (affineLine (A j) (H j) s))
        W (-1) (VQ.integrable q _ W hW) (VQ.integrable q _ W hW)
      exact ⟨hh.1,hBound q W hW⟩
    have hTail (m : ℕ) :
        originalPhysicalL2Finite ν (affineLine D (Dm m) (-1)) ∧
        actualPhysicalTestL2 ν (affineLine D (Dm m) (-1)) ≤
          rate * ‖p - originalCoefficientPrefix p m‖ := by
      dsimp only [D,Dm]
      rw [actual_gradient_secant_subtraction ν hν Q hQ VQ (A j) (H j)]
      exact hGlobal _
    refine ⟨(hGlobal p).1,(hGlobal p).2,hBound p,hTail,?_⟩
    have hp0 : Tendsto (fun _ : ℕ => p) atTop (𝓝 p) := tendsto_const_nhds
    have hT₁ : Tendsto (fun m : ℕ => p - originalCoefficientPrefix p m) atTop (𝓝 0) := by
      simpa only [sub_self] using hp0.sub (prefix_converges_in_the_original_parameter p)
    have hr0 : Tendsto (fun _ : ℕ => rate) atTop (𝓝 rate) := tendsto_const_nhds
    have hT₂ : Tendsto (fun m : ℕ => rate * ‖p - originalCoefficientPrefix p m‖) atTop (𝓝 0) := by
      simpa only [norm_zero, mul_zero] using hr0.mul hT₁.norm
    exact squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun m => (hTail m).2) hT₂

example :
  ∀ (K : Representative) (ν : ℕ), 0 < (ν : ℝ) →
  ∀ (P : WeightedFamily K), SeriesAnalyticGoal P →
  ∀ (V : SmoothGradientOutput ν P) (A H : ℕ → SmoothConnection K),
    (∀ j, HasCompactSupport (testNormSquare ν (H j))) →
    ∃ (Q : WeightedFamily K) (T : Perturbation →L[ℝ] Perturbation)
      (VQ : SmoothGradientOutput ν Q) (L : ℕ → ℕ → ℝ) (M : ℕ → ℝ),
      Q.generator = P.generator ∧ SeriesAnalyticGoal Q ∧
      (∀ i, P.weight i ≤ Q.weight i ∧ 1 ≤ Q.weight i) ∧
      ‖T‖ ≤ 1 ∧ (∀ p i, T p i = p i * (P.weight i / Q.weight i)) ∧
      (∀ p i, coefficient P (T p) i = coefficient Q p i) ∧
      (∀ p D, seriesValue P (T p) D = seriesValue Q p D) ∧
      (∀ p D, VQ.gradient p D = V.gradient (T p) D) ∧
      (∀ i D, VQ.gradient (lp.single 1 i (Q.weight i)) D =
        V.gradient (lp.single 1 i (P.weight i)) D) ∧
      (∀ j i, 0 ≤ L j i ∧ L j i ≤ M j * Q.weight i) ∧
      (∀ j, 1 ≤ M j) ∧
      (∀ j i s, s ∈ Icc (0 : ℝ) 1 → ∀ t, t ∈ Icc (0 : ℝ) 1 →
        actualPhysicalTestL2 ν (originalNativeGradientSecant V
          (lp.single 1 i (P.weight i)) (A j) (H j) s t) ≤
          L j i * actualPhysicalTestL2 ν (H j) * |t-s|) ∧
      ∀ (j : ℕ) (p : Perturbation) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
        ∀ (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
        let D := originalNativeGradientSecant VQ p (A j) (H j) s t
        let Dm := fun m : ℕ => originalNativeGradientSecant VQ
          (originalCoefficientPrefix p m) (A j) (H j) s t
        let rate := M j * actualPhysicalTestL2 ν (H j) * |t-s|
        originalPhysicalL2Finite ν D ∧
        actualPhysicalTestL2 ν D ≤ rate * ‖p‖ ∧
        (∀ W : SmoothConnection K, HasCompactSupport (testNormSquare ν W) →
          |∫ x, tracePairingDensity ν D W x ∂patchedConeMeasure K (ν : ℝ)| ≤ rate * ‖p‖ * actualPhysicalTestL2 ν W) ∧
        (∀ m, originalPhysicalL2Finite ν (affineLine D (Dm m) (-1)) ∧
          actualPhysicalTestL2 ν (affineLine D (Dm m) (-1)) ≤
            rate * ‖p - originalCoefficientPrefix p m‖) ∧
        Tendsto (fun m => actualPhysicalTestL2 ν (affineLine D (Dm m) (-1))) atTop (𝓝 0) :=
  the_same_original_l1_boundary_gradients_have_their_strong_physical_secants_on_the_fixed_catalogue

open Lean Elab Command in
run_cmd
  let env ← getEnv
  let rows : List (String × Name × Name × Nat) := [
    ("ORIGINAL_B2828_SAME_NATIVE_PUBLIC_STRONG_ATOMS", ``the_same_original_l1_boundary_gradients_have_their_strong_physical_secants_on_the_fixed_catalogue,
      ``KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientsHaveTheirActualStrongPhysicalL2AffineLipschitz.the_same_native_boundary_holonomy_atom_and_finite_gradient_are_strongly_L2_Lipschitz_on_their_affine_line, 8),
    ("ORIGINAL_B2828_SAME_NATIVE_TESTED_ATOM_SECANTS", ``the_same_original_l1_boundary_gradients_have_their_strong_physical_secants_on_the_fixed_catalogue,
      ``original_native_atom_rows_have_their_uniform_actual_scalar_secants, 9),
    ("ORIGINAL_B2560_SAME_GENERATORS_DIVISOR_TRANSPORT", ``the_same_original_l1_boundary_gradients_have_their_strong_physical_secants_on_the_fixed_catalogue,
      ``KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientKeepsItsActualDominatingDivisors.the_same_boundary_holonomy_gradient_keeps_its_actual_dominating_divisors, 7),
    ("ORIGINAL_B2545_EXACT_PHYSICAL_TESTED_ENDPOINT_PAIRING", ``original_exact_l1_pairing_bound,
      ``KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientHasItsActualContinuousWeakPairing.actualGradientHasItsContinuousWeakPairing, 9),
    ("ORIGINAL_B2537_ACTUAL_COEFFICIENT_SUBTRACTION", ``actual_gradient_secant_subtraction,
      ``KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientKeepsItsActualFiniteLinearity.actualGradientKeepsItsActualFiniteLinearity, 7),
    ("ORIGINAL_B2536_PHYSICAL_SMOOTH_TEST_CUTOFF", ``physical_localized_self_test_l2_bound, ``scaleConnection, 4),
    ("ORIGINAL_B2828_ACTUAL_POSITIVE_NATIVE_SELF_TRACE", ``physical_localized_self_test_l2_bound,
      ``the_actual_physical_self_trace_pairing_dominates_its_same_native_test_square, 4),
    ("ORIGINAL_B2828_ACTUAL_NATIVE_NORM_SQUARE", ``physical_localized_self_test_l2_bound,
      ``the_same_original_physical_test_L2_square_is_its_native_integral, 5),
    ("BORROWED_B2537_PHYSICAL_SIGNED_PAIRING_MINUS", ``original_exact_l1_pairing_bound,
      ``tracePairingIntegral_affineLine, 8)]
  for (role, t, p, argc) in rows do
    let some (.thmInfo th) := env.find? t | throwError m!"B2830 checked declaration missing {t}"
    let some use := th.value.find? (fun e => e.isApp && e.getAppFn.isConstOf p && e.getAppNumArgs == argc)
      | throwError m!"B2830 missing native kernel application {role}: {t} to {p} with argc={argc}"
    logInfo m!"B2830_ORIGINAL_PHYSICAL_L1_ACTUAL_CALL|{role}|{p}|argc={use.getAppNumArgs}"


  let t := ``actual_global_physical_L2_of_original_compact_pairings
  let some (.thmInfo th) := env.find? t | throwError m!"B2830 global native closure missing {t}"
  for (role,p) in [
      ("PINNED_MATHLIB_ACTUAL_ORIGINAL_SMOOTH_CUTON", ``exists_contMDiffMap_one_nhds_of_subset_interior),
      ("PINNED_MATHLIB_ACTUAL_NATIVE_MONOTONE_INTEGRAL", ``MeasureTheory.lintegral_iSup)] do
    let some use := th.value.find? (fun e => e.isApp && e.getAppFn.isConstOf p)
      | throwError m!"B2830 infeasible missing actual global behavior {role}: {p}"
    logInfo m!"B2830_ORIGINAL_PHYSICAL_L1_ACTUAL_CALL|{role}|{p}|argc={use.getAppNumArgs}"
  logInfo "B2830_ORIGINAL_FIXED_FULL_BARE_LITERAL_AND_ACTUAL_CALLS_CHECKED"

#print axioms the_same_original_l1_boundary_gradients_have_their_strong_physical_secants_on_the_fixed_catalogue

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyL1GradientsHaveTheirActualStrongPhysicalSecants
