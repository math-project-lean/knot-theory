import KnotHolonomy.ProofExecution20261113.OriginalOnePriorWeightChoiceCoversAllColumnsAndBothActualEndProfilesWithTheSameGradient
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
open OriginalBoundaryHolonomyGradientKeepsItsActualDominatingDivisors

open OriginalOnePriorWeightChoiceCoversAllColumnsAndBothActualEndProfilesWithTheSameGradient
set_option maxHeartbeats 587000000
set_option maxRecDepth 135000
set_option synthInstance.maxHeartbeats 4800000
set_option synthInstance.maxSize 6200

namespace KnotHolonomy.ProofExecution20261113.OriginalOneChoiceOfWeightsAlsoDominatesAllActualEndApproximationsAtEveryFixedPoint

private theorem weighted_read_bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (J : Matrix2 →L[ℝ] F) (b C : Fin 3 → ℝ) (w : ℝ) (x : Fin 3 → Matrix2)
    (hx : ∀ k, ‖x k‖ ≤ C k * w) :
    ‖J (∑ k : Fin 3, b k • x k)‖ ≤ (‖J‖ * ∑ k : Fin 3, ‖b k‖ * C k) * w := by
  rw [mul_assoc, Finset.sum_mul]
  refine (J.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hx k) (norm_nonneg _)

private theorem two_scalars_bound (s t u v : ℝ) (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    ‖s * u + t * v‖ ≤ |s| + |t| := by
  rw [Real.norm_eq_abs]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hu
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hv

theorem the_same_profile_expansion_supplies_pointwise_summable_majorants_uniform_in_every_connection_and_gauge :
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
          ∀ (y : Complement K) (s t : ℝ)
            {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
            (J : Matrix2 →L[ℝ] F) (b : Fin 3 → ℝ),
          ∃ d : ℕ → ℝ, Summable d ∧
          ∀ (V : SmoothGradientOutput ν Q) (A : SmoothConnection K) (g : SU2),
          let read := fun π₀ : Perturbation =>
            J (∑ k : Fin 3, b k • ((g : Matrix2) *
                (V.gradient π₀ A).val y (patchedConeFrame K (ν : ℝ) 1 y k) * star (g : Matrix2)))
          let entry := fun i => (s * u i + t * v i) • read (lp.single 1 i (Q.weight i))
          (∀ i, ‖c i • entry i‖ ≤ d i) ∧
          HasSum (fun i => c i • entry i) (read (s • p + t • q)) := by
  intro K ν hν P VP old cost
  obtain ⟨B, _, hB, _⟩ :=
    the_same_weighted_boundary_family_has_its_actual_physical_pointwise_gradient_estimate K ν hν
  obtain ⟨Q, T, VQ, hgen, hw, hT, hcoeff, hval, hgrad, hatom, hcost, hexp⟩ :=
    the_two_true_profiles_have_a_single_absolutely_budgeted_atom_expansion_in_every_corrected_frame
      K ν hν P VP (fun a => max (old a) (B a)) cost
  have hphys (i : ℕ) : B (Q.generator i) ≤ Q.weight i :=
    (max_le_iff.mp (hw i).2).2
  refine ⟨Q, T, VQ, hgen, fun i => ⟨(hw i).1, (max_le_iff.mp (hw i).2).1⟩,
    hT, hcoeff, hval, hgrad, hatom, hcost, ?_⟩
  intro p q
  obtain ⟨c, u, v, hc, hs, hcols, hsum⟩ := hexp p q
  refine ⟨c, u, v, hc, hs, hcols, ?_⟩
  intro y s t F instF instR J b
  have hframe (k : Fin 3) : ∃ L : ℝ,
      ∀ (V : SmoothGradientOutput ν Q) (A : SmoothConnection K) (g : SU2) (z : Perturbation),
        ‖(g : Matrix2) * (V.gradient z A).val y (patchedConeFrame K (ν : ℝ) 1 y k) *
          star (g : Matrix2)‖ ≤ L * ‖z‖ := by
    obtain ⟨L, _, hL⟩ :=
      the_same_velocity_constant_controls_aligned_evaluations_from_physical_rows_and_local_tests
        K ν hν y (patchedConeFrame K (ν : ℝ) 1 y k)
    exact ⟨L, fun V A g z =>
      (hL (V.gradient z A) ‖z‖ (norm_nonneg z)).1 (hB Q hphys V z A).2 g⟩
  choose C hC using hframe
  let R := ‖J‖ * ∑ k : Fin 3, ‖b k‖ * C k
  refine ⟨fun i => (‖c i‖ * Q.weight i) * ((|s| + |t|) * R),
    hs.mul_right ((|s| + |t|) * R), ?_⟩
  intro V A g read entry
  refine ⟨?_, hsum V A y g s t J b⟩
  intro i
  let z : Perturbation := lp.single 1 i (Q.weight i)
  have hz : ‖z‖ = Q.weight i :=
    (lp.norm_single (E := fun _ : ℕ => ℝ) (p := 1) zero_lt_one i (Q.weight i)).trans
      ((Real.norm_eq_abs _).trans (abs_of_pos (Q.weight_pos i)))
  have hread : ‖read z‖ ≤ R * Q.weight i := by
    refine weighted_read_bound J b C (Q.weight i)
      (fun k => (g : Matrix2) * (V.gradient z A).val y (patchedConeFrame K (ν : ℝ) 1 y k) *
        star (g : Matrix2)) ?_
    intro k
    exact (hC k V A g z).trans_eq (congrArg (C k * ·) hz)
  change ‖c i • ((s * u i + t * v i) • read z)‖ ≤ _
  rw [norm_smul, norm_smul]
  calc
    _ ≤ ‖c i‖ * ((|s| + |t|) * (R * Q.weight i)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (two_scalars_bound s t _ _ (hc i).2.1 (hc i).2.2.1)
          hread (norm_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))) (norm_nonneg _)
    _ = _ := by ac_rfl

end KnotHolonomy.ProofExecution20261113.OriginalOneChoiceOfWeightsAlsoDominatesAllActualEndApproximationsAtEveryFixedPoint
