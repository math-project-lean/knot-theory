import KnotHolonomy.ProofExecution20261113.OriginalLocalPhysicalTestsAndAlmostEverywhereBoundsControlTheSameAlignedSpatialVelocity
import KnotHolonomy.ProofExecution20261113.OriginalDominatedBoundaryGradientsHaveAnActualPhysicalPointwiseBound

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise BigOperators ENNReal NNReal _root_.Topology
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.ProofExecution20261113
open OriginalBoundaryHolonomyAtomHasItsActualPhysicalMixedL2Hessian
open B2825ActualDiskDirectionMassPhysicalL2
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 6000000
open B2828NativeSU2SelfTraceControlsPhysicalEntryNorm
open OriginalFullPerturbedBodyHasItsActualEnergyControl (formRows)
open OriginalRetainedAnchorsHaveTheirUniformPhysicalGradient
open OriginalPhysicalLOneTestsBoundTheActualSmoothGradientPointwise
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open OriginalFullPerturbedBodyHasItsActualEnergyControl (traceRows)

open OriginalBoundaryCompactTestsHaveTheirActualFirstPhysicalVariation
open OriginalDominatedBoundaryGradientsHaveAnActualPhysicalPointwiseBound
open OriginalLocalPhysicalTestsAndAlmostEverywhereBoundsControlTheSameAlignedSpatialVelocity
set_option maxRecDepth 26000
set_option maxHeartbeats 54000000
set_option synthInstance.maxHeartbeats 860000
set_option synthInstance.maxSize 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryDominatedSeriesHasAlignedSpatialLimitsFromItsActualSingleGenerators

private theorem simultaneous_column_budgets
    (K : Representative) (ν : ℕ) (hν : 0 < (ν : ℝ)) :
    ∃ D : IntrinsicGenerator K → ℝ, (∀ g, 0 ≤ D g) ∧
      ∀ P : WeightedFamily K, (∀ i, D (P.generator i) ≤ P.weight i) →
        ActualOriginalCompactFirstBudget ν P ∧
        ∀ (V : SmoothGradientOutput ν P) (p : Perturbation) (A : SmoothConnection K),
          ∀ᵐ x ∂(patchedConeMeasure K (ν : ℝ)),
            ‖formRows ν (V.gradient p A) x‖ ≤ 2 * ‖p‖ := by
  obtain ⟨B, hB, hphysical, _⟩ :=
    the_same_weighted_boundary_family_has_its_actual_physical_pointwise_gradient_estimate
      K ν hν
  choose E hE using atomCost K ν hν
  let D : IntrinsicGenerator K → ℝ := fun g => max (B g) (E g)
  have hleft (g : IntrinsicGenerator K) : B g ≤ D g :=
    le_max_left _ _
  have hright (g : IntrinsicGenerator K) : E g ≤ D g :=
    le_max_right _ _
  have hD (g : IntrinsicGenerator K) : 0 ≤ D g :=
    (hB g).trans (hleft g)
  refine ⟨D, hD, ?_⟩
  intro P hw
  have hb (i : ℕ) : B (P.generator i) ≤ P.weight i :=
    (hleft _).trans (hw i)
  have he (i : ℕ) : E (P.generator i) ≤ P.weight i :=
    (hright _).trans (hw i)
  constructor
  · refine ⟨?_, ?_⟩
    · intro i A
      exact ((hE (P.generator i)).2.1 A).trans (he i)
    · intro i A W hW s t
      have hsec := (hE (P.generator i)).2.2.1 A W hW s t
      have hl2 : 0 ≤ actualPhysicalTestL2 ν W := ENNReal.toReal_nonneg
      have hrate := mul_le_mul_of_nonneg_right (he i) hl2
      exact hsec.trans (mul_le_mul_of_nonneg_right hrate (abs_nonneg _))
  · intro V p A
    exact (hphysical P hb V p A).2

private theorem aligned_reading_linear
    {K : Representative} {ν : ℕ} (hν : 0 < (ν : ℝ))
    {P : WeightedFamily K} (hQ : ActualOriginalCompactFirstBudget ν P)
    (V : SmoothGradientOutput ν P) (A : ℕ → SmoothConnection K)
    (y : Complement K) (v : TangentSpace (𝓡 3) y) (U : ℕ → SU2) :
    let read := fun (p : Perturbation) (n : ℕ) =>
      (U n : Matrix2) * (V.gradient p (A n)).val y v * star (U n : Matrix2)
    ∀ (p q : Perturbation) (s t : ℝ) (n : ℕ),
      read (s • p + t • q) n = s • read p n + t • read q n := by
  intro read p q s t n
  let M : Matrix2 := U n
  let F : Perturbation → Matrix2 := fun r => (V.gradient r (A n)).val y v
  have he : F (s • p + t • q) = s • F p + t • F q := by
    have h := trueLinear hν hQ V (A n) p q s t
    have hy := congrFun h y
    exact congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] Matrix2 => L v) hy
  have hleft : M * F (s • p + t • q) = s • (M * F p) + t • (M * F q) := by
    rw [he, mul_add, mul_smul_comm, mul_smul_comm]
  change M * F (s • p + t • q) * star M =
    s • (M * F p * star M) + t • (M * F q * star M)
  rw [hleft, add_mul, smul_mul_assoc, smul_mul_assoc]

private theorem finite_readings_cauchy
    {K : Representative} (P : WeightedFamily K)
    (read : Perturbation → ℕ → Matrix2)
    (hlin : ∀ (p q : Perturbation) (s t : ℝ) (n : ℕ),
      read (s • p + t • q) n = s • read p n + t • read q n)
    (hsingle : ∀ i : ℕ, CauchySeq (read (lp.single 1 i (P.weight i))))
    (p : Perturbation) :
    ∀ N : ℕ, CauchySeq (read (∑ i ∈ Finset.range N, lp.single 1 i (p i))) := by
  let basis : ℕ → Perturbation := fun i => lp.single 1 i (P.weight i)
  let a : ℕ → ℝ := fun i => p i / P.weight i
  let term : ℕ → Perturbation := fun i => lp.single 1 i (p i)
  have he (i : ℕ) : term i = a i • basis i := by
    have hcancel : a i • P.weight i = p i := by
      change p i / P.weight i * P.weight i = p i
      exact div_mul_cancel₀ _ (P.weight_pos i).ne'
    calc
      term i = lp.single 1 i (a i • P.weight i) := by rw [hcancel]
      _ = a i • basis i := lp.single_smul (E := fun _ : ℕ => ℝ) 1 i (a i) (P.weight i)
  let partialSum : ℕ → Perturbation := fun N => ∑ i ∈ Finset.range N, term i
  have hzero : read 0 = fun _ => (0 : Matrix2) := by
    funext n
    simpa only [zero_smul, add_zero] using hlin 0 0 0 0 n
  have hsucc (N : ℕ) : read (partialSum (N + 1)) =
      fun n => read (partialSum N) n + a N • read (basis N) n := by
    have hstep : partialSum (N + 1) = partialSum N + a N • basis N := by
      unfold partialSum
      rw [Finset.sum_range_succ, he N]
    funext n
    rw [hstep]
    simpa only [one_smul] using hlin (partialSum N) (basis N) 1 (a N) n
  change ∀ N, CauchySeq (read (partialSum N))
  intro N
  induction N with
  | zero =>
    have he0 : partialSum 0 = 0 := by simp [partialSum]
    rw [he0, hzero]
    exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : Matrix2)) atTop (𝓝 0)).cauchySeq
  | succ N ih =>
    obtain ⟨X, hX⟩ := cauchySeq_tendsto_of_complete ih
    have hb : CauchySeq (read (basis N)) := hsingle N
    obtain ⟨Y, hY⟩ := cauchySeq_tendsto_of_complete hb
    have ht : Tendsto (fun n => read (partialSum N) n + a N • read (basis N) n)
        atTop (𝓝 (X + a N • Y)) :=
      hX.add (hY.const_smul (a N))
    rw [hsucc N]
    exact ht.cauchySeq

private theorem uniform_reading_extension
    (read : Perturbation → ℕ → Matrix2)
    (hlin : ∀ (p q : Perturbation) (s t : ℝ) (n : ℕ),
      read (s • p + t • q) n = s • read p n + t • read q n)
    (C : ℝ) (hC : 0 < C)
    (hbound : ∀ (p : Perturbation) (n : ℕ), ‖read p n‖ ≤ C * ‖p‖)
    (p : Perturbation)
    (hfinite : ∀ N : ℕ,
      CauchySeq (read (∑ i ∈ Finset.range N, lp.single 1 i (p i)))) :
    CauchySeq (read p) := by
  let q : ℕ → Perturbation := fun N => ∑ i ∈ Finset.range N, lp.single 1 i (p i)
  have hsum : Tendsto q atTop (𝓝 p) :=
    (lp.hasSum_single (p := (1 : ENNReal)) ENNReal.one_ne_top p).tendsto_sum_nat
  have hsub (r : Perturbation) (n : ℕ) :
      read (r - p) n = read r n - read p n := by
    simpa only [one_smul, neg_smul, sub_eq_add_neg] using hlin r p 1 (-1) n
  have hdist (N n : ℕ) :
      dist (read (q N) n) (read p n) ≤ C * dist (q N) p := by
    rw [dist_eq_norm, dist_eq_norm, ← hsub]
    exact hbound _ _
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  let δ := ε / 3
  have hδ : 0 < δ := div_pos hε (by norm_num)
  have hsmall : ∀ᶠ N in atTop, dist (q N) p < δ / C :=
    (Metric.tendsto_nhds.mp hsum) (δ / C) (div_pos hδ hC)
  obtain ⟨N, hN⟩ := hsmall.exists
  have htail (n : ℕ) : dist (read (q N) n) (read p n) < δ := by
    calc
      dist (read (q N) n) (read p n) ≤ C * dist (q N) p := hdist N n
      _ < C * (δ / C) := mul_lt_mul_of_pos_left hN hC
      _ = δ := mul_div_cancel₀ _ hC.ne'
  have hc : CauchySeq (read (q N)) := hfinite N
  obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp hc δ hδ
  refine ⟨M, ?_⟩
  intro m hm n hn
  have hfirst : dist (read p m) (read (q N) m) < δ := by
    rw [dist_comm]
    exact htail m
  have hmid : dist (read (q N) m) (read (q N) n) < δ := hM m hm n hn
  have hlast : dist (read (q N) n) (read p n) < δ := htail n
  have hright : dist (read (q N) m) (read p n) < δ + δ :=
    (dist_triangle _ (read (q N) n) _).trans_lt (add_lt_add hmid hlast)
  calc
    dist (read p m) (read p n) ≤
        dist (read p m) (read (q N) m) + dist (read (q N) m) (read p n) :=
      dist_triangle _ _ _
    _ < δ + (δ + δ) := add_lt_add hfirst hright
    _ = ε := by unfold δ; ring

private theorem actual_uniform_aligned_estimate
    {K : Representative} {ν : ℕ} (hν : 0 < (ν : ℝ))
    {P : WeightedFamily K}
    (V : SmoothGradientOutput ν P)
    (hrows : ∀ (p : Perturbation) (B : SmoothConnection K),
      ∀ᵐ x ∂(patchedConeMeasure K (ν : ℝ)),
        ‖formRows ν (V.gradient p B) x‖ ≤ 2 * ‖p‖)
    (A : ℕ → SmoothConnection K)
    (y : Complement K) (v : TangentSpace (𝓡 3) y) (U : ℕ → SU2) :
    let read := fun (p : Perturbation) (n : ℕ) =>
      (U n : Matrix2) * (V.gradient p (A n)).val y v * star (U n : Matrix2)
    ∃ C : ℝ, 0 < C ∧ ∀ (p : Perturbation) (n : ℕ), ‖read p n‖ ≤ C * ‖p‖ := by
  intro read
  obtain ⟨C, hC, hvelocity⟩ :=
    the_same_velocity_constant_controls_aligned_evaluations_from_physical_rows_and_local_tests
      K ν hν y v
  refine ⟨C, hC, ?_⟩
  intro p n
  let D := V.gradient p (A n)
  have hae : ∀ᵐ x ∂(patchedConeMeasure K (ν : ℝ)), ‖formRows ν D x‖ ≤ 2 * ‖p‖ :=
    hrows p (A n)
  have hpoint : ∀ W : SU2,
      ‖(W : Matrix2) * D.val y v * star (W : Matrix2)‖ ≤ C * ‖p‖ :=
    (hvelocity D ‖p‖ (norm_nonneg p)).1 hae
  exact hpoint (U n)

theorem all_actual_weighted_gradient_readings_are_cauchy_as_soon_as_each_single_generator_is :
  ∀ (K : Representative) (ν : ℕ), 0 < (ν : ℝ) →
    ∃ D : IntrinsicGenerator K → ℝ, (∀ g, 0 ≤ D g) ∧
      ∀ (P : WeightedFamily K), (∀ i, D (P.generator i) ≤ P.weight i) →
        ∀ (V : SmoothGradientOutput ν P) (A : ℕ → SmoothConnection K)
          (y : Complement K) (v : TangentSpace (𝓡 3) y) (U : ℕ → SU2),
          let read := fun (p : Perturbation) (n : ℕ) =>
            (U n : Matrix2) * (V.gradient p (A n)).val y v * star (U n : Matrix2)
          (∀ i : ℕ, CauchySeq (read (lp.single 1 i (P.weight i)))) →
          ∀ p : Perturbation, CauchySeq (read p) := by
  intro K ν hν
  obtain ⟨D, hD, hpair⟩ := simultaneous_column_budgets K ν hν
  refine ⟨D, hD, ?_⟩
  intro P hw V A y v U read hsingle p
  obtain ⟨hQ, hrows⟩ := hpair P hw
  have hlin : ∀ (r s : Perturbation) (a b : ℝ) (n : ℕ),
      read (a • r + b • s) n = a • read r n + b • read s n :=
    aligned_reading_linear hν hQ V A y v U
  obtain ⟨C, hC, hbound⟩ :=
    actual_uniform_aligned_estimate hν V (hrows V) A y v U
  have hfinite : ∀ N : ℕ,
      CauchySeq (read (∑ i ∈ Finset.range N, lp.single 1 i (p i))) :=
    finite_readings_cauchy P read hlin hsingle p
  exact uniform_reading_extension read hlin C hC hbound p hfinite

end KnotHolonomy.ProofExecution20261113.OriginalEveryDominatedSeriesHasAlignedSpatialLimitsFromItsActualSingleGenerators
