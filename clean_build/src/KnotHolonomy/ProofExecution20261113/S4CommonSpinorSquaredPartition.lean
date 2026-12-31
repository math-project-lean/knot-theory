import KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace KnotHolonomy.ProofExecution20261113.S4CommonSpinorSquaredPartition

open Manifold Module Set Function Bundle KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped Manifold ContDiff BigOperators Topology


universe u

run_cmd Lean.logInfo "B229: original charts and smooth partition imports loaded"

private abbrev S4 := S4StereographicMetric.S4

private theorem finite_common_cover (E : ASDSectors.NativeSU2Bundle.{u} S4) :
    ∃ (n : ℕ) (a : Fin n → S4),
      (Set.univ : Set S4) ⊆ ⋃ i, S4LocalTwistedCharts.plusBase E (a i) (a i) ∩
        S4LocalTwistedCharts.minusBase E (a i) (a i) := by
  classical
  let U (a : S4) : Set S4 :=
    S4LocalTwistedCharts.plusBase E a a ∩ S4LocalTwistedCharts.minusBase E a a
  have hOpen (a : S4) : IsOpen (U a) :=
    (S4LocalTwistedCharts.plus_base_open E a a).inter
      (S4LocalTwistedCharts.minus_base_open E a a)
  have hCover : (Set.univ : Set S4) ⊆ ⋃ a, U a := by
    intro p _
    exact Set.mem_iUnion.mpr ⟨p, S4LocalTwistedCharts.plus_base_cover E p,
      S4LocalTwistedCharts.minus_base_cover E p⟩
  obtain ⟨s, hFinite⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set S4)).elim_finite_subcover U hOpen hCover
  let a (i : Fin s.card) : S4 := (s.equivFin.symm i).val
  refine ⟨s.card, a, ?_⟩
  change (Set.univ : Set S4) ⊆ ⋃ i, U (a i)
  intro p hp
  obtain ⟨b, hb⟩ := Set.mem_iUnion.mp (hFinite hp)
  obtain ⟨hbs, hbp⟩ := Set.mem_iUnion.mp hb
  let t : (↑s : Set S4) := ⟨b, hbs⟩
  refine Set.mem_iUnion.mpr ⟨s.equivFin t, ?_⟩
  change p ∈ U (s.equivFin.symm (s.equivFin t)).val
  simpa only [Equiv.symm_apply_apply] using hbp

run_cmd Lean.logInfo "B229: compact finite common chart cover"

theorem exists_common_spinor_squared_partition :
    ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4),
    ∃ (n : ℕ) (a : Fin n → S4StereographicMetric.S4)
      (ρ : Fin n → S4StereographicMetric.S4 → ℝ),
      (∀ i : Fin n, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (ρ i)) ∧
      (∀ i : Fin n, tsupport (ρ i) ⊆
        S4LocalTwistedCharts.plusBase E (a i) (a i) ∩ S4LocalTwistedCharts.minusBase E (a i) (a i)) ∧
      (∀ (i : Fin n) (p : S4StereographicMetric.S4), 0 ≤ ρ i p) ∧
      (∀ p : S4StereographicMetric.S4, (∑ i : Fin n, (ρ i p) ^ 2) = 1) := by
  intro E
  classical
  obtain ⟨n, a, hCover⟩ := finite_common_cover E
  let W (i : Fin n) : Set S4 :=
    S4LocalTwistedCharts.plusBase E (a i) (a i) ∩
      S4LocalTwistedCharts.minusBase E (a i) (a i)
  have hOpen (i : Fin n) : IsOpen (W i) :=
    (S4LocalTwistedCharts.plus_base_open E (a i) (a i)).inter
      (S4LocalTwistedCharts.minus_base_open E (a i) (a i))
  obtain ⟨φ, hφ⟩ : ∃ φ : SmoothPartitionOfUnity (Fin n) (𝓡 4) S4 Set.univ,
      φ.IsSubordinate W :=
    SmoothPartitionOfUnity.exists_isSubordinate (𝓡 4) isClosed_univ W hOpen hCover
  let Q : S4 → ℝ := fun p => ∑ i : Fin n, (φ i p) ^ 2
  have hQpos (p : S4) : 0 < Q p := by
    obtain ⟨i, hi⟩ := φ.exists_pos_of_mem (Set.mem_univ p)
    exact Finset.sum_pos' (fun j _ => sq_nonneg (φ j p))
      ⟨i, Finset.mem_univ i, pow_pos hi 2⟩
  have hQ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ Q :=
    ContMDiff.sum (t := Finset.univ) (fun i _ => (φ i).contMDiff.pow 2)
  let d : S4 → ℝ := fun p => Real.sqrt (Q p)
  have hdpos (p : S4) : 0 < d p := Real.sqrt_pos.2 (hQpos p)
  have hd : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ d := by
    intro p
    have hSqrt : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ Real.sqrt (Q p) :=
      (Real.contDiffAt_sqrt (ne_of_gt (hQpos p))).contMDiffAt
    exact hSqrt.comp p hQ.contMDiffAt
  let ρ (i : Fin n) (p : S4) : ℝ := φ i p / d p
  refine ⟨n, a, ρ, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (φ i).contMDiff.div₀ hd (fun p => ne_of_gt (hdpos p))
  · intro i
    have hSupport : Function.support (ρ i) ⊆ Function.support (φ i) := by
      intro p hp
      change ρ i p ≠ 0 at hp
      change φ i p ≠ 0
      intro hzero
      exact hp (by simp [ρ, hzero])
    exact (closure_mono hSupport).trans (hφ i)
  · intro i p
    exact div_nonneg (φ.nonneg i p) (hdpos p).le
  · intro p
    have hDenomSquare : (d p) ^ 2 = Q p := Real.sq_sqrt (hQpos p).le
    calc
      (∑ i : Fin n, (ρ i p) ^ 2) = Q p / (d p) ^ 2 := by
        simp only [ρ, div_pow, Finset.sum_div, Q]
      _ = 1 := by rw [hDenomSquare, div_self (ne_of_gt (hQpos p))]

run_cmd Lean.logInfo "B229: positive square-root normalization and exact conclusions"

end KnotHolonomy.ProofExecution20261113.S4CommonSpinorSquaredPartition
