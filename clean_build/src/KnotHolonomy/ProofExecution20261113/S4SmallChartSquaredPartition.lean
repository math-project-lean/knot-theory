import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open Manifold Set Function
open scoped Manifold ContDiff BigOperators _root_.Topology

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace KnotHolonomy.ProofExecution20261113.S4SmallChartSquaredPartition

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B308:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_cabbbddc692e_B308_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B308" then
    IO.FS.withFile "B308_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private theorem finite_neighborhood_cover (U : S4 → Set S4)
    (hOpen : ∀ p : S4, IsOpen (U p)) (hMem : ∀ p : S4, p ∈ U p) :
    ∃ (n : ℕ) (a : Fin n → S4), (Set.univ : Set S4) ⊆ ⋃ i, U (a i) := by
  classical
  have hCover : (Set.univ : Set S4) ⊆ ⋃ p, U p := by
    intro p _
    exact Set.mem_iUnion.mpr ⟨p, hMem p⟩
  obtain ⟨s, hFinite⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set S4)).elim_finite_subcover U hOpen hCover
  let a (i : Fin s.card) : S4 := (s.equivFin.symm i).val
  refine ⟨s.card, a, ?_⟩
  intro p hp
  obtain ⟨b, hb⟩ := Set.mem_iUnion.mp (hFinite hp)
  obtain ⟨hbs, hbp⟩ := Set.mem_iUnion.mp hb
  let t : (↑s : Set S4) := ⟨b, hbs⟩
  refine Set.mem_iUnion.mpr ⟨s.equivFin t, ?_⟩
  change p ∈ U (s.equivFin.symm (s.equivFin t)).val
  simpa only [Equiv.symm_apply_apply] using hbp

run_cmd recordBoundary "ACTUAL_OPEN_NEIGHBORHOOD_FINITE_SUBCOVER_END"

private theorem mvfderiv_finite_sum {ι : Type} (s : Finset ι) (f : ι → S4 → ℝ)
    (hSmooth : ∀ i, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (f i)) (p : S4)
    (v : TangentSpace (𝓡 4) p) :
    mvfderiv (𝓡 4) (fun q => ∑ i ∈ s, f i q) p v =
      ∑ i ∈ s, mvfderiv (𝓡 4) (f i) p v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, mvfderiv_const, _root_.zero_apply]
  | @insert i s hi ih =>
    have hSum : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun q => ∑ j ∈ s, f j q) :=
      ContMDiff.sum (t := s) (fun j _ => hSmooth j)
    have hSplit : (fun q : S4 => ∑ j ∈ insert i s, f j q) =
        f i + (fun q : S4 => ∑ j ∈ s, f j q) := by
      funext q
      simp only [Finset.sum_insert hi, Pi.add_apply]
    rw [hSplit, mvfderiv_add ((hSmooth i).mdifferentiableAt (by simp))
      (hSum.mdifferentiableAt (by simp)), _root_.add_apply, ih, Finset.sum_insert hi]

private theorem exact_partition_derivative {n : ℕ} (f : Fin n → S4 → ℝ)
    (hSmooth : ∀ i, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (f i))
    (hPartition : ∀ p, ∑ i, (f i p) ^ 2 = 1)
    (p : S4) (v : TangentSpace (𝓡 4) p) :
    (∑ i, 2 * f i p * mvfderiv (𝓡 4) (f i) p v) = 0 := by
  have hDerivative (i : Fin n) :
      mvfderiv (𝓡 4) (fun q => (f i q) ^ 2) p v =
        2 * f i p * mvfderiv (𝓡 4) (f i) p v := by
    have hi : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (f i) p :=
      (hSmooth i).mdifferentiableAt (by simp)
    simp only [pow_two]
    change mvfderiv (𝓡 4) (f i * f i) p v = _
    rw [mvfderiv_mul hi hi]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  have hConstant : (fun q : S4 => ∑ i, (f i q) ^ 2) = fun _ => (1 : ℝ) :=
    funext hPartition
  calc
    (∑ i, 2 * f i p * mvfderiv (𝓡 4) (f i) p v) =
        ∑ i, mvfderiv (𝓡 4) (fun q => (f i q) ^ 2) p v := by simp only [hDerivative]
    _ = mvfderiv (𝓡 4) (fun q => ∑ i, (f i q) ^ 2) p v :=
      (mvfderiv_finite_sum Finset.univ (fun i q => (f i q) ^ 2)
        (fun i => (hSmooth i).pow 2) p v).symm
    _ = 0 := by rw [hConstant, mvfderiv_const, _root_.zero_apply]

run_cmd recordBoundary "ACTUAL_FINITE_SQUARE_SUM_DERIVATIVE_END"

theorem exists_squared_partition_subordinate_to_actual_neighborhoods :
  ∀ U : S4 → Set S4, (∀ p : S4, IsOpen (U p)) → (∀ p : S4, p ∈ U p) →
    ∃ (n : ℕ) (a : Fin n → S4) (ψ : Fin n → S4 → ℝ),
      (∀ i : Fin n, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (ψ i)) ∧
      (∀ i : Fin n, tsupport (ψ i) ⊆ U (a i)) ∧
      (∀ (i : Fin n) (p : S4), 0 ≤ ψ i p) ∧
      (∀ p : S4, (∑ i : Fin n, (ψ i p) ^ 2) = 1) ∧
      (∀ (p : S4) (v : TangentSpace (𝓡 4) p),
        (∑ i : Fin n, 2 * ψ i p * mvfderiv (𝓡 4) (ψ i) p v) = 0) := by
  intro U hOpen hMem
  classical
  obtain ⟨n, a, hCover⟩ := finite_neighborhood_cover U hOpen hMem
  let W (i : Fin n) : Set S4 := U (a i)
  obtain ⟨φ, hφ⟩ : ∃ φ : SmoothPartitionOfUnity (Fin n) (𝓡 4) S4 Set.univ,
      φ.IsSubordinate W :=
    SmoothPartitionOfUnity.exists_isSubordinate (𝓡 4) isClosed_univ W
      (fun i => hOpen (a i)) hCover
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
  let ψ (i : Fin n) (p : S4) : ℝ := φ i p / d p
  have hSmooth (i : Fin n) : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (ψ i) :=
    (φ i).contMDiff.div₀ hd (fun p => ne_of_gt (hdpos p))
  have hPartition (p : S4) : (∑ i : Fin n, (ψ i p) ^ 2) = 1 := by
    have hDenomSquare : (d p) ^ 2 = Q p := Real.sq_sqrt (hQpos p).le
    calc
      (∑ i : Fin n, (ψ i p) ^ 2) = Q p / (d p) ^ 2 := by
        simp only [ψ, div_pow, Finset.sum_div, Q]
      _ = 1 := by rw [hDenomSquare, div_self (ne_of_gt (hQpos p))]
  refine ⟨n, a, ψ, hSmooth, ?_, ?_, hPartition,
    exact_partition_derivative ψ hSmooth hPartition⟩
  · intro i
    have hSupport : Function.support (ψ i) ⊆ Function.support (φ i) := by
      intro p hp
      change ψ i p ≠ 0 at hp
      change φ i p ≠ 0
      intro hzero
      exact hp (by simp [ψ, hzero])
    exact (closure_mono hSupport).trans (hφ i)
  · intro i p
    exact div_nonneg (φ.nonneg i p) (hdpos p).le

run_cmd recordBoundary "ACTUAL_MATHLIB_SUBORDINATE_AND_POSITIVE_SQUARED_NORMALIZATION_END"

end KnotHolonomy.ProofExecution20261113.S4SmallChartSquaredPartition

run_cmd IO.eprintln "B308:SOURCE_EOF:NOT_PASS"
