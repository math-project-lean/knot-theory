import KnotHolonomy.ProofExecution20261113.OriginalOneChoiceOfWeightsAlsoDominatesAllActualEndApproximationsAtEveryFixedPoint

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
open OriginalOneChoiceOfWeightsAlsoDominatesAllActualEndApproximationsAtEveryFixedPoint
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open OriginalFullPerturbedBodyHasItsActualEnergyControl (FamilyAt)
set_option maxHeartbeats 610000000
set_option maxRecDepth 133000

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSummableSequenceOfCoefficientsRepresentsBothActualEndsForTheEntirePhysicalAtlas

private theorem common_ratio {a d : ℝ} (ha : 0 ≤ a) (h : a ≤ d) :
    |a / d| ≤ 1 ∧ d * (a / d) = a := by
  rcases (ha.trans h).eq_or_lt with hz | hp
  · have ha0 : a = 0 := le_antisymm (h.trans_eq hz.symm) ha
    simp [ha0]
  · rw [abs_div, abs_of_pos hp, abs_of_nonneg ha]
    exact ⟨(div_le_one hp).mpr h, mul_div_cancel₀ _ hp.ne'⟩

private theorem shrink_profile {r x : ℝ} (hr : |r| ≤ 1) (hx : |x| ≤ 1) :
    |r * x| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hx).trans hr

private theorem same_term {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {d r a : ℝ} (h : d * r = a) (s t u v : ℝ) (x : F) :
    d • ((s * (r * u) + t * (r * v)) • x) = a • ((s * u + t * v) • x) := by
  rw [smul_smul, smul_smul, ← h]
  congr 1
  ring

theorem one_common_cost_and_one_sequence_of_coefficients_suffice_on_both_ends_for_all_approximants :
  ∀ (Knot : Representative) (ν : ℕ), 0 < (ν : ℝ) →
    ∀ (old : ∀ e : Bool, IntrinsicGenerator (ASDGeometry.endKnot (K := Knot) e) → ℝ)
      (P₀ : FamilyAt Knot) (VP : ∀ e, SmoothGradientOutput ν (P₀ e))
      (cost : ℕ → ℕ → ℝ≥0),
      ∃ (Q : FamilyAt Knot) (T₀ : Bool → Perturbation →L[ℝ] Perturbation)
        (VQ : ∀ e, SmoothGradientOutput ν (Q e)),
      (∀ e : Bool, let P := P₀ e
        let R := Q e
        let T := T₀ e
        R.generator = P.generator ∧
        (∀ i, P.weight i ≤ R.weight i ∧ old e (R.generator i) ≤ R.weight i) ∧
        ‖T‖ ≤ 1 ∧
        (∀ p i, coefficient P (T p) i = coefficient R p i) ∧
        (∀ p A, seriesValue P (T p) A = seriesValue R p A) ∧
        (∀ p A, (VQ e).gradient p A = (VP e).gradient (T p) A) ∧
        (∀ (i : ℕ) (A : SmoothConnection (ASDGeometry.endKnot (K := Knot) e)),
          (VQ e).gradient (lp.single 1 i (R.weight i)) A =
            (VP e).gradient (lp.single 1 i (P.weight i)) A) ∧
        ∀ i j, j ≤ i → (cost i j : ℝ) ≤ R.weight i) ∧
      ∀ p q : Bool → Perturbation,
      ∃ (c : ℕ → ℝ) (u v : Bool → ℕ → ℝ),
        (∀ i, 0 ≤ c i) ∧
        (∀ j, Summable (fun i => ‖c i‖ * (cost i j : ℝ))) ∧
        ∀ e : Bool,
          (∀ i, |u e i| ≤ 1 ∧ |v e i| ≤ 1 ∧
            c i * u e i = coefficient (Q e) (p e) i ∧ c i * v e i = coefficient (Q e) (q e) i) ∧
          let K := ASDGeometry.endKnot (K := Knot) e
          ∀ (y : Complement K) (s t : ℝ)
            {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
            (J : Matrix2 →L[ℝ] F) (b : Fin 3 → ℝ),
          ∃ d : ℕ → ℝ, Summable d ∧
          ∀ (V : SmoothGradientOutput ν (Q e)) (A : SmoothConnection K) (g : SU2),
          let read := fun π₀ : Perturbation =>
            J (∑ k : Fin 3, b k • ((g : Matrix2) *
                (V.gradient π₀ A).val y (patchedConeFrame K (ν : ℝ) 1 y k) * star (g : Matrix2)))
          let entry := fun i => (s * u e i + t * v e i) • read (lp.single 1 i ((Q e).weight i))
          (∀ i, ‖c i • entry i‖ ≤ d i) ∧
          HasSum (fun i => c i • entry i) (read (s • p e + t • q e)) := by
  intro Knot ν hν old P₀ VP cost
  choose Q T₀ VQ h using fun e : Bool =>
    the_same_profile_expansion_supplies_pointwise_summable_majorants_uniform_in_every_connection_and_gauge
      (ASDGeometry.endKnot (K := Knot) e) ν hν (P₀ e) (VP e) (old e) cost
  refine ⟨Q, T₀, VQ, ?_, ?_⟩
  · intro e
    obtain ⟨hgen, hw, hT, hcoeff, hval, hgrad, hatom, hcost, _⟩ := h e
    exact ⟨hgen, hw, hT, hcoeff, hval, hgrad, hatom, hcost⟩
  intro p q
  choose a u v ha using fun e : Bool => (h e).2.2.2.2.2.2.2.2 (p e) (q e)
  let c := fun i => a false i + a true i
  let r := fun e i => a e i / c i
  have hpos (e : Bool) (i : ℕ) : 0 ≤ a e i := ((ha e).1 i).1
  have hc (i : ℕ) : 0 ≤ c i := add_nonneg (hpos false i) (hpos true i)
  have hr (e : Bool) (i : ℕ) : |r e i| ≤ 1 ∧ c i * r e i = a e i := by
    apply common_ratio (hpos e i)
    cases e
    · exact le_add_of_nonneg_right (hpos true i)
    · exact le_add_of_nonneg_left (hpos false i)
  refine ⟨c, fun e i => r e i * u e i, fun e i => r e i * v e i, hc, ?_, ?_⟩
  · intro j
    have he : (fun i => ‖c i‖ * (cost i j : ℝ)) =
        (fun i => ‖a false i‖ * (cost i j : ℝ) + ‖a true i‖ * (cost i j : ℝ)) := by
      funext i
      simp only [Real.norm_eq_abs, abs_of_nonneg (hc i), abs_of_nonneg (hpos false i),
        abs_of_nonneg (hpos true i)]
      exact add_mul _ _ _
    rw [he]
    exact ((ha false).2.2.1 j).add ((ha true).2.2.1 j)
  intro e
  obtain ⟨hparts, _, _, hsum⟩ := ha e
  constructor
  · intro i
    obtain ⟨_, hu, hv, hp, hq⟩ := hparts i
    exact ⟨shrink_profile (hr e i).1 hu, shrink_profile (hr e i).1 hv,
      by rw [← mul_assoc, (hr e i).2, hp], by rw [← mul_assoc, (hr e i).2, hq]⟩
  intro K y s t F instF instR J b
  obtain ⟨d, hd, hb⟩ := hsum y s t J b
  refine ⟨d, hd, ?_⟩
  intro V A g read entry
  have he (i : ℕ) : c i • entry i =
      a e i • ((s * u e i + t * v e i) • read (lp.single 1 i ((Q e).weight i))) :=
    same_term (hr e i).2 s t (u e i) (v e i) _
  obtain ⟨hbound, hseries⟩ := hb V A g
  constructor
  · intro i
    rw [he i]
    exact hbound i
  · rw [show (fun i => c i • entry i) = _ from funext he]
    exact hseries

end KnotHolonomy.ProofExecution20261113.OriginalOneSummableSequenceOfCoefficientsRepresentsBothActualEndsForTheEntirePhysicalAtlas
