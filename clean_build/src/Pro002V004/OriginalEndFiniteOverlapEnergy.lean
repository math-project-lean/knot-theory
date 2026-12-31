import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators
import KnotHolonomy.ProofExecution20261113.OriginalASDTranslatedEndStripsHaveTheirSameNativeJetEnergyBound
import Mathlib.Topology.Algebra.InfiniteSum.Ring

noncomputable section
open Set Function Filter MeasureTheory Manifold
open scoped Topology ENNReal BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open private l2_energy from
  KnotHolonomy.ProofExecution20261113.OriginalASDTranslatedEndStripsHaveTheirSameNativeJetEnergyBound

namespace Pro002V004.OriginalEndFiniteOverlapEnergy
universe u v w

/-- Integration of the pointwise finite-multiplicity count in the original
measure. The cardinal bound is chosen before any L2 input. -/
private theorem same_measurable_finite_overlap_l2_energy
    {P : Type u} {F : Type v} {A : Type w}
    [MeasurableSpace P] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (μ : Measure P) (patch : A → Set P)
    (hMeas : ∀ a, MeasurableSet (patch a)) (overlap : ℕ)
    (hOverlap : ∀ (q : P) (indices : Finset A),
      (∀ a ∈ indices, q ∈ patch a) → indices.card ≤ overlap)
    (f : Lp F 2 μ) :
    (Summable fun a => ∫ q in patch a, ‖f q‖ ^ 2 ∂μ) ∧
      (∑' a, ∫ q in patch a, ‖f q‖ ^ 2 ∂μ) ≤
        (overlap : ℝ) * ‖f‖ ^ 2 := by
  classical
  let energy (q : P) : ℝ := ‖f q‖ ^ 2
  have hInt : Integrable energy μ := by
    simpa only [energy, real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ) f f
  have hIntInd (a : A) : Integrable ((patch a).indicator energy) μ :=
    hInt.indicator (hMeas a)
  have hPoint (indices : Finset A) (q : P) :
      (∑ a ∈ indices, (patch a).indicator energy q) ≤
        (overlap : ℝ) * energy q := by
    let active := indices.filter (fun a => q ∈ patch a)
    have hCard : active.card ≤ overlap :=
      hOverlap q active (fun a ha => (Finset.mem_filter.mp ha).2)
    have hCardReal : (active.card : ℝ) ≤ (overlap : ℝ) := by
      exact_mod_cast hCard
    calc
      (∑ a ∈ indices, (patch a).indicator energy q) =
          ∑ a ∈ active, energy q := by
        simp only [active, Finset.sum_filter, Set.indicator_apply]
      _ = (active.card : ℝ) * energy q := by simp [nsmul_eq_mul]
      _ ≤ (overlap : ℝ) * energy q :=
        mul_le_mul_of_nonneg_right hCardReal (sq_nonneg _)
  have hFinite (indices : Finset A) :
      (∑ a ∈ indices, ∫ q in patch a, ‖f q‖ ^ 2 ∂μ) ≤
        (overlap : ℝ) * ‖f‖ ^ 2 := by
    calc
      (∑ a ∈ indices, ∫ q in patch a, ‖f q‖ ^ 2 ∂μ) =
          ∫ q, ∑ a ∈ indices, (patch a).indicator energy q ∂μ := by
        rw [integral_finsetSum _ (fun a _ => hIntInd a)]
        apply Finset.sum_congr rfl
        intro a _
        exact (integral_indicator (hMeas a)).symm
      _ ≤ ∫ q, (overlap : ℝ) * energy q ∂μ :=
        integral_mono (integrable_finsetSum _ (fun a _ => hIntInd a))
          (hInt.const_mul _) (hPoint indices)
      _ = (overlap : ℝ) * ‖f‖ ^ 2 := by
        rw [integral_const_mul]
        congr 1
        exact (l2_energy f).symm
  have hSummable : Summable fun a => ∫ q in patch a, ‖f q‖ ^ 2 ∂μ :=
    summable_of_sum_le (fun a => integral_nonneg (fun q => sq_nonneg _)) hFinite
  exact ⟨hSummable, hSummable.tsum_le_of_sum_le hFinite⟩

/-- The actual finite native jet norm controls the sum of all local strip
energies. This uses each original L2 slot, with no replacement coordinate
space and no restriction on the tensor rank. -/
theorem same_finite_overlap_patches_have_summable_all_rank_native_energy
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ∀ (A : Type v) (patch : A → Set P),
      (∀ a, MeasurableSet (patch a)) →
      ∀ (overlap : ℕ),
      (∀ (q : P) (indices : Finset A), (∀ a ∈ indices, q ∈ patch a) →
        indices.card ≤ overlap) →
    ∀ (p k : ℕ) (x : ASDDomains.JetSpace S.measure p k),
      (Summable fun a => ∑ j : Fin (k+1),
        ∫ q in patch a, ‖x j q‖ ^ 2 ∂S.measure) ∧
      (∑' a, ∑ j : Fin (k+1), ∫ q in patch a, ‖x j q‖ ^ 2 ∂S.measure) ≤
        (overlap : ℝ) * ‖x‖ ^ 2 := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro P
  letI : MeasurableSpace P := borel P
  intro A patch hMeas overlap hOverlap p k x
  have hEach (j : Fin (k+1)) :=
    same_measurable_finite_overlap_l2_energy S.measure patch hMeas overlap hOverlap (x j)
  have hSumEnergy (j : Fin (k+1)) :
      Summable fun a => ∫ q in patch a, ‖x j q‖ ^ 2 ∂S.measure :=
    (hEach j).1
  refine ⟨summable_sum (fun j (_ : j ∈ Finset.univ) => hSumEnergy j),?_⟩
  rw [Summable.tsum_finsetSum (fun j (_ : j ∈ Finset.univ) => hSumEnergy j)]
  calc
    (∑ j : Fin (k+1), ∑' a, ∫ q in patch a, ‖x j q‖ ^ 2 ∂S.measure) ≤
        ∑ j : Fin (k+1), (overlap : ℝ) * ‖x j‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      exact (hEach j).2
    _ = (overlap : ℝ) * ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2,Finset.mul_sum]

/-- A single estimate before the strip index is chosen makes the genuine
high native returns square summable. Its majorant consists of the original
solution and the rank-zero/rank-two native reference forcing. -/
theorem same_three_finite_overlap_native_energy_bounds_make_the_high_returns_square_summable
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ∀ (A : Type v) (patch : A → Set P),
      (∀ a, MeasurableSet (patch a)) →
      ∀ (overlap : ℕ),
      (∀ (q : P) (indices : Finset A), (∀ a ∈ indices, q ∈ patch a) →
        indices.card ≤ overlap) →
    ∀ (k : ℕ) (old : ASDDomains.JetSpace S.measure 1 k)
      (f0 : ASDDomains.JetSpace S.measure 0 k)
      (f2 : ASDDomains.JetSpace S.measure 2 k)
      (H : Type w) [NormedAddCommGroup H] (pieces : A → H) (C : ℝ),
      (∀ a, ‖pieces a‖ ^ 2 ≤ C ^ 2 *
        ((∑ j : Fin (k+1), ∫ q in patch a, ‖old j q‖ ^ 2 ∂S.measure) +
          (∑ j : Fin (k+1), ∫ q in patch a, ‖f0 j q‖ ^ 2 ∂S.measure) +
          (∑ j : Fin (k+1), ∫ q in patch a, ‖f2 j q‖ ^ 2 ∂S.measure))) →
      (Summable fun a => ‖pieces a‖ ^ 2) ∧
      (∑' a, ‖pieces a‖ ^ 2) ≤
        (overlap : ℝ) * C ^ 2 * (‖old‖ ^ 2 + ‖f0‖ ^ 2 + ‖f2‖ ^ 2) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro P
  letI : MeasurableSpace P := borel P
  intro A patch hMeas overlap hOverlap k old f0 f2 H inst pieces C hBound
  let E (p : ℕ) (x : ASDDomains.JetSpace S.measure p k) (a : A) : ℝ :=
    ∑ j : Fin (k+1), ∫ q in patch a, ‖x j q‖ ^ 2 ∂S.measure
  obtain ⟨hOld,hOldTotal⟩ :=
    same_finite_overlap_patches_have_summable_all_rank_native_energy
      S A patch hMeas overlap hOverlap 1 k old
  obtain ⟨hZero,hZeroTotal⟩ :=
    same_finite_overlap_patches_have_summable_all_rank_native_energy
      S A patch hMeas overlap hOverlap 0 k f0
  obtain ⟨hTwo,hTwoTotal⟩ :=
    same_finite_overlap_patches_have_summable_all_rank_native_energy
      S A patch hMeas overlap hOverlap 2 k f2
  have hAll : Summable fun a => E 1 old a + E 0 f0 a + E 2 f2 a :=
    (hOld.add hZero).add hTwo
  have hMajorant : Summable fun a => C ^ 2 *
      (E 1 old a + E 0 f0 a + E 2 f2 a) := hAll.mul_left (C ^ 2)
  have hPieces : Summable fun a => ‖pieces a‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun a => sq_nonneg _) hBound hMajorant
  refine ⟨hPieces,?_⟩
  calc
    (∑' a, ‖pieces a‖ ^ 2) ≤
        ∑' a, C ^ 2 * (E 1 old a + E 0 f0 a + E 2 f2 a) :=
      hPieces.tsum_le_tsum hBound hMajorant
    _ = C ^ 2 * ((∑' a, E 1 old a) + (∑' a, E 0 f0 a) +
        (∑' a, E 2 f2 a)) := by
      rw [hAll.tsum_mul_left,(hOld.add hZero).tsum_add hTwo,hOld.tsum_add hZero]
    _ ≤ C ^ 2 * ((overlap : ℝ) * ‖old‖ ^ 2 + (overlap : ℝ) * ‖f0‖ ^ 2 + (overlap : ℝ) * ‖f2‖ ^ 2) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add hOldTotal hZeroTotal) hTwoTotal) (sq_nonneg C)
    _ = (overlap : ℝ) * C ^ 2 * (‖old‖ ^ 2 + ‖f0‖ ^ 2 + ‖f2‖ ^ 2) := by ring

end Pro002V004.OriginalEndFiniteOverlapEnergy
end
