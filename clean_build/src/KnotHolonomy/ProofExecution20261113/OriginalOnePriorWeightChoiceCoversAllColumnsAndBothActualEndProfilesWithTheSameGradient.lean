import KnotHolonomy.ProofExecution20261113.OriginalEveryDominatedSeriesHasAlignedSpatialLimitsFromItsActualSingleGenerators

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
open OriginalBoundaryHolonomyGradientKeepsItsActualDominatingDivisors
open private simultaneous_column_budgets aligned_reading_linear actual_uniform_aligned_estimate
  from KnotHolonomy.ProofExecution20261113.OriginalEveryDominatedSeriesHasAlignedSpatialLimitsFromItsActualSingleGenerators
set_option maxHeartbeats 547000000
set_option maxRecDepth 125000
set_option synthInstance.maxHeartbeats 4200000
set_option synthInstance.maxSize 5600

namespace KnotHolonomy.ProofExecution20261113.OriginalOnePriorWeightChoiceCoversAllColumnsAndBothActualEndProfilesWithTheSameGradient

open private exact_param_hasSum_norm from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyL1GradientsHaveTheirActualStrongPhysicalSecants

private theorem normalize_part (a d : ℝ) (h : |a| ≤ d) :
    |a / d| ≤ 1 ∧ d * (a / d) = a := by
  have hd := (abs_nonneg a).trans h
  rcases hd.eq_or_lt with hz | hp
  · have ha : a = 0 := abs_eq_zero.mp (le_antisymm (h.trans_eq hz.symm) (abs_nonneg _))
    simp [ha]
  · rw [abs_div, abs_of_pos hp]
    exact ⟨(div_le_one hp).mpr h, mul_div_cancel₀ _ hp.ne'⟩

private theorem weighted_abs {K : Representative} (Q : WeightedFamily K)
    (p : Perturbation) (i : ℕ) : |coefficient Q p i| * Q.weight i = ‖p i‖ := by
  rw [coefficient, abs_div, abs_of_pos (Q.weight_pos i),
    div_mul_cancel₀ _ (Q.weight_pos i).ne', Real.norm_eq_abs]

private theorem one_direction {K : Representative} {ν : ℕ} (hν : 0 < (ν : ℝ))
    {Q : WeightedFamily K} (hQ : ActualOriginalCompactFirstBudget ν Q)
    (V : SmoothGradientOutput ν Q)
    (hrows : ∀ (p : Perturbation) (B : SmoothConnection K),
      ∀ᵐ x ∂(patchedConeMeasure K (ν : ℝ)),
        ‖formRows ν (V.gradient p B) x‖ ≤ 2 * ‖p‖)
    (A : SmoothConnection K) (y : Complement K) (g : SU2) (w : TangentSpace (𝓡 3) y) :
    ∃ L : Perturbation →L[ℝ] Matrix2, ∀ p,
      L p = (g : Matrix2) * (V.gradient p A).val y w * star (g : Matrix2) := by
  let R := fun p : Perturbation =>
    (g : Matrix2) * (V.gradient p A).val y w * star (g : Matrix2)
  have hl (p q : Perturbation) (s t : ℝ) :
      R (s • p + t • q) = s • R p + t • R q :=
    aligned_reading_linear hν hQ V (fun _ => A) y w (fun _ => g) p q s t 0
  let L : Perturbation →ₗ[ℝ] Matrix2 :=
    { toFun := R
      map_add' := fun p q => by simpa only [one_smul] using hl p q 1 1
      map_smul' := fun s p => by
        simpa only [RingHom.id_apply, zero_smul, add_zero] using hl p p s 0 }
  obtain ⟨C, _, hC⟩ :=
    actual_uniform_aligned_estimate hν V hrows (fun _ => A) y w (fun _ => g)
  exact ⟨L.mkContinuous C (fun p => hC p 0), fun _ => rfl⟩

private theorem signed_series {K : Representative} (Q : WeightedFamily K)
    (p q : Perturbation) (c u v : ℕ → ℝ)
    (hu : ∀ i, c i * u i = coefficient Q p i)
    (hv : ∀ i, c i * v i = coefficient Q q i)
    (s t : ℝ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Perturbation →L[ℝ] F) :
    HasSum (fun i => c i • ((s * u i + t * v i) • L (lp.single 1 i (Q.weight i))))
      (L (s • p + t • q)) := by
  let r : Perturbation := s • p + t • q
  have he (i : ℕ) : c i * (s * u i + t * v i) = r i / Q.weight i := by
    calc
      _ = s * (c i * u i) + t * (c i * v i) := by ring
      _ = r i / Q.weight i := by
        rw [hu, hv]
        change s * (p i / Q.weight i) + t * (q i / Q.weight i) =
          (s * p i + t * q i) / Q.weight i
        rw [add_div, mul_div_assoc, mul_div_assoc]
  have hf : (fun i => c i • ((s * u i + t * v i) • L (lp.single 1 i (Q.weight i)))) =
      (fun i : ℕ => L (lp.single 1 i (r i))) := by
    funext i
    rw [smul_smul, he, ← map_smul, ← lp.single_smul, smul_eq_mul,
      div_mul_cancel₀ _ (Q.weight_pos i).ne']
  rw [hf]
  exact (lp.hasSum_single (p := (1 : ENNReal)) ENNReal.one_ne_top r).mapL L


theorem the_two_true_profiles_have_a_single_absolutely_budgeted_atom_expansion_in_every_corrected_frame :
  ∀ (K : Representative) (ν : ℕ), 0 < (ν : ℝ) →
    ∀ (P : WeightedFamily K) (VP : SmoothGradientOutput ν P)
      (old : IntrinsicGenerator K → ℝ) (cost : ℕ → ℕ → ℝ≥0),
      ∃ (Q : WeightedFamily K) (T : Perturbation →L[ℝ] Perturbation) (VQ : SmoothGradientOutput ν Q),
        Q.generator = P.generator ∧
        (∀ i, P.weight i ≤ Q.weight i ∧ old (Q.generator i) ≤ Q.weight i) ∧
        ‖T‖ ≤ 1 ∧
        (∀ p i, coefficient P (T p) i = coefficient Q p i) ∧
        (∀ p A, seriesValue P (T p) A = seriesValue Q p A) ∧
        (∀ p A, VQ.gradient p A = VP.gradient (T p) A) ∧
        (∀ (i : ℕ) (A : SmoothConnection K), VQ.gradient (lp.single 1 i (Q.weight i)) A =
          VP.gradient (lp.single 1 i (P.weight i)) A) ∧
        (∀ i j, j ≤ i → (cost i j : ℝ) ≤ Q.weight i) ∧
        ∀ p q : Perturbation,
        ∃ c u v : ℕ → ℝ, (∀ i, 0 ≤ c i ∧ |u i| ≤ 1 ∧ |v i| ≤ 1 ∧
          c i * u i = coefficient Q p i ∧ c i * v i = coefficient Q q i) ∧
          Summable (fun i => ‖c i‖ * Q.weight i) ∧
          (∀ j, Summable (fun i => ‖c i‖ * (cost i j : ℝ))) ∧
          ∀ (V : SmoothGradientOutput ν Q) (A : SmoothConnection K)
            (y : Complement K) (g : SU2) (s t : ℝ),
          ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
            (J : Matrix2 →L[ℝ] F) (b : Fin 3 → ℝ),
          let read := fun π₀ : Perturbation =>
            J (∑ k : Fin 3, b k • ((g : Matrix2) *
                (V.gradient π₀ A).val y (patchedConeFrame K (ν : ℝ) 1 y k) * star (g : Matrix2)))
          HasSum (fun i => c i • ((s * u i + t * v i) • read (lp.single 1 i (Q.weight i))))
            (read (s • p + t • q)) := by
  intro K ν hν P VP old cost
  obtain ⟨D, _, hD⟩ := simultaneous_column_budgets K ν hν
  let total := fun i : ℕ => ∑ j ∈ Finset.range (i + 1), (cost i j : ℝ)
  let Q : WeightedFamily K :=
    { generator := P.generator
      weight := fun i => max (P.weight i)
        (max (old (P.generator i)) (max (D (P.generator i)) (total i)))
      weight_pos := fun i => (P.weight_pos i).trans_le (le_max_left _ _) }
  have hPQ (i : ℕ) : P.weight i ≤ Q.weight i := le_max_left _ _
  have hrest (i : ℕ) : max (old (Q.generator i)) (max (D (Q.generator i)) (total i))
      ≤ Q.weight i := le_max_right _ _
  have htail (i : ℕ) := (max_le_iff.mp (max_le_iff.mp (hrest i)).2)
  obtain ⟨hQ, hrows⟩ := hD Q (fun i => (htail i).1)
  have hcost (i j : ℕ) (hji : j ≤ i) : (cost i j : ℝ) ≤ Q.weight i := by
    apply le_trans _ (htail i).2
    exact Finset.single_le_sum (f := fun k => (cost i k : ℝ))
      (fun k _ => (cost i k).property)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hji))
  obtain ⟨T, hT, _, hcoeff, _, hval, _, _, _, _, VQ, hgrad, _, hatom, _⟩ :=
    the_same_boundary_holonomy_gradient_keeps_its_actual_dominating_divisors K ν P Q rfl hPQ VP
  refine ⟨Q, T, VQ, rfl, fun i => ⟨hPQ i, (max_le_iff.mp (hrest i)).1⟩,
    hT, hcoeff, hval, hgrad, hatom, hcost, ?_⟩
  intro p q
  let c := fun i => |coefficient Q p i| + |coefficient Q q i|
  let u := fun i => coefficient Q p i / c i
  let v := fun i => coefficient Q q i / c i
  have hc (i : ℕ) : 0 ≤ c i := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hu (i : ℕ) : |u i| ≤ 1 ∧ c i * u i = coefficient Q p i :=
    normalize_part _ (c i) (le_add_of_nonneg_right (abs_nonneg _))
  have hv (i : ℕ) : |v i| ≤ 1 ∧ c i * v i = coefficient Q q i :=
    normalize_part _ (c i) (le_add_of_nonneg_left (abs_nonneg _))
  have hs : Summable (fun i => ‖c i‖ * Q.weight i) := by
    have he : (fun i => ‖c i‖ * Q.weight i) = (fun i => ‖p i‖ + ‖q i‖) := by
      funext i
      rw [Real.norm_eq_abs, abs_of_nonneg (hc i)]
      unfold c
      rw [add_mul, weighted_abs, weighted_abs]
    rw [he]
    exact (exact_param_hasSum_norm p).summable.add (exact_param_hasSum_norm q).summable
  refine ⟨c, u, v, fun i => ⟨hc i, (hu i).1, (hv i).1, (hu i).2, (hv i).2⟩, hs, ?_, ?_⟩
  · intro j
    apply Summable.of_norm_bounded_eventually_nat hs
    filter_upwards [eventually_ge_atTop j] with i hi
    have hn : 0 ≤ (cost i j : ℝ) := (cost i j).property
    have hprod : 0 ≤ ‖c i‖ * (cost i j : ℝ) := mul_nonneg (norm_nonneg (c i)) hn
    calc
      ‖‖c i‖ * (cost i j : ℝ)‖ = ‖c i‖ * (cost i j : ℝ) :=
        (Real.norm_eq_abs _).trans (abs_of_nonneg hprod)
      _ ≤ ‖c i‖ * Q.weight i := mul_le_mul_of_nonneg_left (hcost i j hi) (norm_nonneg (c i))
  · intro V A y g s t F instF instR J b read
    choose L hL using fun k : Fin 3 =>
      one_direction hν hQ V (hrows V) A y g (patchedConeFrame K (ν : ℝ) 1 y k)
    let R : Perturbation →L[ℝ] F := J.comp (∑ k : Fin 3, b k • L k)
    have hr : read = ⇑R := by
      funext z
      simp only [R, ContinuousLinearMap.comp_apply, _root_.sum_apply,
        _root_.smul_apply, hL, read]
    rw [hr]
    exact signed_series Q p q c u v (fun i => (hu i).2) (fun i => (hv i).2) s t R

end KnotHolonomy.ProofExecution20261113.OriginalOnePriorWeightChoiceCoversAllColumnsAndBothActualEndProfilesWithTheSameGradient
