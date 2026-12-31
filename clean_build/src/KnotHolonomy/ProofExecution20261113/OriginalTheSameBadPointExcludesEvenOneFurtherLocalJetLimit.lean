import KnotHolonomy.ProofExecution20261113.OriginalOneBadPointSurvivesEveryFurtherLocalCauchyExtraction

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical

set_option maxHeartbeats 1070000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.Family.KnotComplement
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest (Measured)
open OriginalASDActualEndPlateausLocalizeTheNativeConnection
open OriginalOneBadPointSurvivesEveryFurtherLocalCauchyExtraction

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameBadPointExcludesEvenOneFurtherLocalJetLimit

universe u

private theorem slotIntegral {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (a : Lp V 2 μ) :
    (∫ p, ‖a p‖ ^ 2 ∂μ) = ‖a‖ ^ 2 := by
  calc
    _ = ∫ p, inner ℝ (a p) (a p) ∂μ := by simp only [real_inner_self_eq_norm_sq]
    _ = inner ℝ a a := (L2.inner_def a a).symm
    _ = _ := real_inner_self_eq_norm_sq a

private theorem boundedSlot {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (f : ℕ → P → V) (hf : ∀ n, MemLp (f n) 2 μ)
    (N : ℕ) (h : ∀ n ≥ N, eLpNorm (fun p => f n p - f N p) 2 μ < ENNReal.ofReal 1) :
    ∃ B : ℝ, ∀ n ≥ N, (∫ p, ‖f n p‖ ^ 2 ∂μ) ≤ B := by
  let a : ℕ → Lp V 2 μ := fun n => (hf n).toLp (f n)
  have ha (n : ℕ) : ⇑(a n) =ᵐ[μ] f n := (hf n).coeFn_toLp
  refine ⟨(1 + ‖a N‖) ^ 2, ?_⟩
  intro n hn
  have he : ⇑(a n - a N) =ᵐ[μ] (fun p => f n p - f N p) := by
    filter_upwards [Lp.coeFn_sub (a n) (a N), ha n, ha N] with p hs h₁ h₂
    rw [hs, Pi.sub_apply, h₁, h₂]
  have hd : ‖a n - a N‖ ≤ 1 := by
    rw [Lp.norm_def, eLpNorm_congr_ae he]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (h n hn).le).trans
      (le_of_eq (ENNReal.toReal_ofReal zero_le_one))
  have hu : ‖a n‖ ≤ 1 + ‖a N‖ :=
    (norm_le_norm_sub_add (a n) (a N)).trans (add_le_add hd le_rfl)
  calc
    _ = ∫ p, ‖a n p‖ ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [ha n] with p h₁
      rw [h₁]
    _ = ‖a n‖ ^ 2 := slotIntegral (a n)
    _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) hu 2

theorem the_same_bad_point_excludes_even_one_further_local_jet_limit :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.ambientSecondCountable
    let M := Completion.Ambient disk
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let μ := S.measure
    let k := S.order - 1
    let h := fun p : P => actualCompletedHeight disk p.val
    let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    let W := fun (e : Bool) (t l : ℕ) =>
      {p : P | p.val ∈ Set.range (Emap e) ∧ ((t-l : ℕ) : ℝ) ≤ h p ∧ h p < ((t+l+1 : ℕ) : ℝ)}
    let F := fun (z : S.Configuration) (p : P) => ∑ j, ‖z.val j p‖ ^ 2
    S.GeometryConditions → Measured S →
    ∀ (e : Bool) (v : ℕ → S.Configuration),
      Tendsto (fun n => ∫ p in W e 3 0, F (v n) p ∂μ) atTop atTop →
      ∃ (x : M) (σ : ℕ → ℕ),
        x ∈ Set.range (Emap e) ∧ actualCompletedHeight disk x ∈ Set.Icc 3 4 ∧
        StrictMono σ ∧
        ∀ τ : ℕ → ℕ, StrictMono τ →
          ∀ Z : Set M, x ∈ interior Z →
            ¬ (∀ j : Fin (k+1), ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
              N ≤ m → N ≤ n →
              eLpNorm (fun p => (v (σ (τ m))).val j p - (v (σ (τ n))).val j p)
                2 (μ.restrict ((fun p : P => p.val) ⁻¹' Z)) < ENNReal.ofReal ε) := by
  classical
  intro K disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientSecondCountable
  intro M P
  let _ : MeasurableSpace P := borel P
  intro μ k h Emap W F hGeom hMeasured e v hd
  obtain ⟨x, σ, hx, ht, hσ, hdiv⟩ :=
    one_bad_point_survives_every_further_local_cauchy_extraction S hGeom hMeasured e v hd
  refine ⟨x, σ, hx, ht, hσ, ?_⟩
  intro τ hτ Z hz hC
  let U := (fun p : P => p.val) ⁻¹' Z
  let w := fun n => v (σ (τ n))
  have diverges : Tendsto (fun n => ∫ p in U, F (w n) p ∂μ) atTop atTop :=
    (hdiv Z hz).comp hτ.tendsto_atTop
  have slot (j : Fin (k+1)) :
      ∃ (B : ℝ) (N : ℕ), ∀ n ≥ N, (∫ p in U, ‖(w n).val j p‖ ^ 2 ∂μ) ≤ B := by
    obtain ⟨N, hN⟩ := hC j 1 zero_lt_one
    obtain ⟨B, hB⟩ := boundedSlot (μ := μ.restrict U)
      (fun n p => (w n).val j p)
      (fun n => (Lp.memLp ((w n).val j)).mono_measure Measure.restrict_le_self)
      N (fun n hn => hN n N hn le_rfl)
    exact ⟨B, N, hB⟩
  choose B N hB using slot
  have hsum (n : ℕ) : (∫ p in U, F (w n) p ∂μ) =
      ∑ j : Fin (k+1), ∫ p in U, ‖(w n).val j p‖ ^ 2 ∂μ :=
    integral_finsetSum Finset.univ fun j _ =>
      (Lp.memLp ((w n).val j)).norm.integrable_sq.integrableOn
  have late := diverges.eventually (eventually_gt_atTop (∑ j, B j))
  obtain ⟨n, hgt, hn⟩ :=
    (late.and (eventually_ge_atTop (Finset.univ.sup N))).exists
  apply hgt.not_ge
  rw [hsum]
  exact Finset.sum_le_sum fun j hj =>
    hB j n ((Finset.le_sup (f := N) hj).trans hn)

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.ambientSecondCountable
    let M := Completion.Ambient disk
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let μ := S.measure
    let k := S.order - 1
    let h := fun p : P => actualCompletedHeight disk p.val
    let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    let W := fun (e : Bool) (t l : ℕ) =>
      {p : P | p.val ∈ Set.range (Emap e) ∧ ((t-l : ℕ) : ℝ) ≤ h p ∧ h p < ((t+l+1 : ℕ) : ℝ)}
    let F := fun (z : S.Configuration) (p : P) => ∑ j, ‖z.val j p‖ ^ 2
    S.GeometryConditions → Measured S →
    ∀ (e : Bool) (v : ℕ → S.Configuration),
      Tendsto (fun n => ∫ p in W e 3 0, F (v n) p ∂μ) atTop atTop →
      ∃ (x : M) (σ : ℕ → ℕ),
        x ∈ Set.range (Emap e) ∧ actualCompletedHeight disk x ∈ Set.Icc 3 4 ∧
        StrictMono σ ∧
        ∀ τ : ℕ → ℕ, StrictMono τ →
          ∀ Z : Set M, x ∈ interior Z →
            ¬ (∀ j : Fin (k+1), ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
              N ≤ m → N ≤ n →
              eLpNorm (fun p => (v (σ (τ m))).val j p - (v (σ (τ n))).val j p)
                2 (μ.restrict ((fun p : P => p.val) ⁻¹' Z)) < ENNReal.ofReal ε) := the_same_bad_point_excludes_even_one_further_local_jet_limit.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameBadPointExcludesEvenOneFurtherLocalJetLimit
