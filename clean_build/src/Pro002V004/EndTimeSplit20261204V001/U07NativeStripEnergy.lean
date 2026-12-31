import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators
import KnotHolonomy.ProofExecution20261113.OriginalASDTranslatedEndStripsHaveTheirSameNativeJetEnergyBound
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/- Uncompiled EndTime split candidate; canonical source SHA cc0ddebea1a8eb09c2c57bbd113f91508bdb5865497fb62d546e33cb498ba9d4.
   Literal body lines 1232--1364; declarations and proofs below are unchanged. -/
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

open private restrict_strip_slots l2_energy from
  KnotHolonomy.ProofExecution20261113.OriginalASDTranslatedEndStripsHaveTheirSameNativeJetEnergyBound

namespace Pro002V004.OriginalEndNativeStripEnergy
universe u v w

/-- The actual finite native jet norm controls the sum of all local strip
energies. This uses each original L2 slot, with no replacement coordinate
space and no restriction on the tensor rank. -/
theorem same_bounded_overlap_strips_have_summable_all_rank_native_energy
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ∀ (A : Type v) (patch : A → Set P),
      (∀ a, MeasurableSet (patch a)) →
      (∀ (q : P) (indices : Finset A), (∀ a ∈ indices, q ∈ patch a) →
        indices.card ≤ 2) →
    ∀ (p k : ℕ) (x : ASDDomains.JetSpace S.measure p k),
      (Summable fun a => ∑ j : Fin (k+1),
        ∫ q in patch a, ‖x j q‖ ^ 2 ∂S.measure) ∧
      (∑' a, ∑ j : Fin (k+1), ∫ q in patch a, ‖x j q‖ ^ 2 ∂S.measure) ≤
        2 * ‖x‖ ^ 2 := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro P
  letI : MeasurableSpace P := borel P
  intro A patch hMeas hOverlap p k x
  choose slots hRead hFinite hSummable hTotal using
    fun j : Fin (k+1) =>
      restrict_strip_slots S.measure patch hMeas hOverlap (x j)
  have hEnergy (j : Fin (k+1)) (a : A) :
      (∫ q in patch a, ‖x j q‖ ^ 2 ∂S.measure) = ‖slots j a‖ ^ 2 := by
    rw [l2_energy]
    apply integral_congr_ae
    filter_upwards [hRead j a] with q hq
    rw [hq]
  have hSumEnergy (j : Fin (k+1)) :
      Summable fun a => ∫ q in patch a, ‖x j q‖ ^ 2 ∂S.measure := by
    exact (hSummable j).congr fun a => (hEnergy j a).symm
  refine ⟨summable_sum (fun j (_ : j ∈ Finset.univ) => hSumEnergy j),?_⟩
  rw [Summable.tsum_finsetSum (fun j (_ : j ∈ Finset.univ) => hSumEnergy j)]
  calc
    (∑ j : Fin (k+1), ∑' a, ∫ q in patch a, ‖x j q‖ ^ 2 ∂S.measure) ≤
        ∑ j : Fin (k+1), 2 * ‖x j‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [hEnergy] using hTotal j
    _ = 2 * ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2,Finset.mul_sum]

/-- A single estimate before the strip index is chosen makes the genuine
high native returns square summable. Its majorant consists of the original
solution and the rank-zero/rank-two native reference forcing. -/
theorem same_three_native_strip_energy_bounds_make_the_high_returns_square_summable
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ∀ (A : Type v) (patch : A → Set P),
      (∀ a, MeasurableSet (patch a)) →
      (∀ (q : P) (indices : Finset A), (∀ a ∈ indices, q ∈ patch a) →
        indices.card ≤ 2) →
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
        2 * C ^ 2 * (‖old‖ ^ 2 + ‖f0‖ ^ 2 + ‖f2‖ ^ 2) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro P
  letI : MeasurableSpace P := borel P
  intro A patch hMeas hOverlap k old f0 f2 H inst pieces C hBound
  let E (p : ℕ) (x : ASDDomains.JetSpace S.measure p k) (a : A) : ℝ :=
    ∑ j : Fin (k+1), ∫ q in patch a, ‖x j q‖ ^ 2 ∂S.measure
  obtain ⟨hOld,hOldTotal⟩ :=
    same_bounded_overlap_strips_have_summable_all_rank_native_energy
      S A patch hMeas hOverlap 1 k old
  obtain ⟨hZero,hZeroTotal⟩ :=
    same_bounded_overlap_strips_have_summable_all_rank_native_energy
      S A patch hMeas hOverlap 0 k f0
  obtain ⟨hTwo,hTwoTotal⟩ :=
    same_bounded_overlap_strips_have_summable_all_rank_native_energy
      S A patch hMeas hOverlap 2 k f2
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
    _ ≤ C ^ 2 * (2 * ‖old‖ ^ 2 + 2 * ‖f0‖ ^ 2 + 2 * ‖f2‖ ^ 2) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add hOldTotal hZeroTotal) hTwoTotal) (sq_nonneg C)
    _ = 2 * C ^ 2 * (‖old‖ ^ 2 + ‖f0‖ ^ 2 + ‖f2‖ ^ 2) := by ring

end Pro002V004.OriginalEndNativeStripEnergy
end

