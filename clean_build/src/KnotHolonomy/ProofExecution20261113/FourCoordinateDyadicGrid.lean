import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Int.DivMod

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateDyadicGrid

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open Set
open scoped Topology

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B327:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_75330d27ecf5_B327_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B327" then
    IO.FS.withFile "B327_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"


private def cell (j : ℤ) (k : Fin 4 → ℤ) : Set E4 :=
  {x : E4 | ∀ i : Fin 4, (k i : ℝ) * (2 : ℝ) ^ j ≤ x i ∧
    x i < ((k i : ℝ) + 1) * (2 : ℝ) ^ j}

private theorem integer_cell_iff_floor (t : ℝ) (k : ℤ) :
    ((k : ℝ) ≤ t ∧ t < (k : ℝ) + 1) ↔ ⌊t⌋ = k := by
  constructor
  · rintro ⟨hLower, hUpper⟩
    have hLower' : k ≤ ⌊t⌋ := Int.le_floor.mpr hLower
    have hUpper' : ⌊t⌋ < k + 1 := Int.floor_lt.mpr (by
      simpa only [Int.cast_add, Int.cast_one] using hUpper)
    omega
  · intro h
    subst k
    refine ⟨Int.floor_le t, ?_⟩
    have hStrict : ⌊t⌋ < ⌊t⌋ + 1 := by omega
    simpa only [Int.cast_add, Int.cast_one] using (Int.floor_lt (a := t)).mp hStrict

private theorem mem_cell_iff_floor (j : ℤ) (k : Fin 4 → ℤ) (x : E4) :
    x ∈ cell j k ↔ ∀ i : Fin 4, ⌊x i / (2 : ℝ) ^ j⌋ = k i := by
  have hSide : 0 < (2 : ℝ) ^ j := zpow_pos (by norm_num) j
  change (∀ i : Fin 4, (k i : ℝ) * (2 : ℝ) ^ j ≤ x i ∧
    x i < ((k i : ℝ) + 1) * (2 : ℝ) ^ j) ↔ _
  constructor
  · intro h i
    exact (integer_cell_iff_floor _ _).mp
      ⟨(le_div_iff₀ hSide).mpr (h i).1, (div_lt_iff₀ hSide).mpr (h i).2⟩
  · intro h i
    obtain ⟨hLower, hUpper⟩ := (integer_cell_iff_floor _ _).mpr (h i)
    exact ⟨(le_div_iff₀ hSide).mp hLower, (div_lt_iff₀ hSide).mp hUpper⟩

private theorem cell_of_common_point {j : ℤ} {k m : Fin 4 → ℤ} {x : E4}
    (hk : x ∈ cell j k) (hm : x ∈ cell j m) : k = m := by
  funext i
  exact ((mem_cell_iff_floor j k x).mp hk i).symm.trans ((mem_cell_iff_floor j m x).mp hm i)

private theorem cell_unique (j : ℤ) (x : E4) : ∃! k : Fin 4 → ℤ, x ∈ cell j k := by
  let k : Fin 4 → ℤ := fun i => ⌊x i / (2 : ℝ) ^ j⌋
  have hk : x ∈ cell j k := (mem_cell_iff_floor j k x).mpr fun _ => rfl
  exact ⟨k, hk, fun _ hm => cell_of_common_point hm hk⟩

private theorem cell_pairwise (j : ℤ) :
    Pairwise (fun k m : Fin 4 → ℤ => Disjoint (cell j k) (cell j m)) := by
  intro k m hne
  exact Set.disjoint_left.mpr fun _ hk hm => hne (cell_of_common_point hk hm)

run_cmd recordBoundary "HALF_OPEN_UNIQUE_FLOOR_AND_DISJOINT_END"

private theorem integer_ancestor_bounds (k : ℤ) (n : ℕ) :
    let N := (2 : ℤ) ^ n;
    (k / N) * N ≤ k ∧ k + 1 ≤ (k / N + 1) * N := by
  let N : ℤ := (2 : ℤ) ^ n
  change (k / N) * N ≤ k ∧ k + 1 ≤ (k / N + 1) * N
  have hN : 0 < N := pow_pos (by norm_num) n
  have hRemNonneg : 0 ≤ k % N := Int.emod_nonneg k hN.ne'
  have hRemUpper : k % N < N := Int.emod_lt_of_pos k hN
  have hDiv : (k / N) * N + k % N = k := by
    simpa only [mul_comm N (k / N)] using Int.mul_ediv_add_emod k N
  constructor
  · omega
  · rw [add_mul, one_mul]
    omega

private theorem cell_ancestor (j : ℤ) (k : Fin 4 → ℤ) (n : ℕ) :
    cell j k ⊆ cell (j + (n : ℤ)) (fun i => k i / ((2 : ℤ) ^ n)) := by
  intro x hx i
  let s : ℝ := (2 : ℝ) ^ j
  let N : ℤ := (2 : ℤ) ^ n
  let q : ℤ := k i / N
  have hs : 0 < s := zpow_pos (by norm_num) j
  have hScale : (2 : ℝ) ^ (j + (n : ℤ)) = s * (N : ℝ) := by
    change (2 : ℝ) ^ (j + (n : ℤ)) = (2 : ℝ) ^ j * (((2 : ℤ) ^ n : ℤ) : ℝ)
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    norm_cast
  obtain ⟨hIntLower, hIntUpper⟩ := integer_ancestor_bounds (k i) n
  have hLower : (q : ℝ) * (N : ℝ) ≤ (k i : ℝ) := by exact_mod_cast hIntLower
  have hUpper : (k i : ℝ) + 1 ≤ ((q : ℝ) + 1) * (N : ℝ) := by exact_mod_cast hIntUpper
  have hi : (k i : ℝ) * s ≤ x i ∧ x i < ((k i : ℝ) + 1) * s := hx i
  change (q : ℝ) * (2 : ℝ) ^ (j + (n : ℤ)) ≤ x i ∧
    x i < ((q : ℝ) + 1) * (2 : ℝ) ^ (j + (n : ℤ))
  rw [hScale]
  constructor
  · calc
      _ = ((q : ℝ) * (N : ℝ)) * s := by ring
      _ ≤ (k i : ℝ) * s := mul_le_mul_of_nonneg_right hLower hs.le
      _ ≤ x i := hi.1
  · calc
      x i < ((k i : ℝ) + 1) * s := hi.2
      _ ≤ (((q : ℝ) + 1) * (N : ℝ)) * s := mul_le_mul_of_nonneg_right hUpper hs.le
      _ = _ := by ring

run_cmd recordBoundary "EXACT_ANCESTOR_FROM_EUCLIDEAN_INTEGER_DIVISION_END"

private theorem cell_nested (j l : ℤ) (k m : Fin 4 → ℤ) (hjl : j ≤ l)
    (hMeet : (cell j k ∩ cell l m).Nonempty) : cell j k ⊆ cell l m := by
  let n := (l - j).toNat
  have hLevel : j + (n : ℤ) = l := by
    dsimp only [n]
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr hjl)]
    omega
  have hAncestor := cell_ancestor j k n
  rw [hLevel] at hAncestor
  obtain ⟨x, hx, hm⟩ := hMeet
  have hIndex := cell_of_common_point (hAncestor hx) hm
  simpa only [hIndex] using hAncestor


theorem original_four_coordinate_dyadic_grid :
  let Q := fun (j : ℤ) (k : Fin 4 → ℤ) =>
    {x : E4 | ∀ i : Fin 4, (k i : ℝ) * (2 : ℝ) ^ j ≤ x i ∧
      x i < ((k i : ℝ) + 1) * (2 : ℝ) ^ j};
  (∀ j : ℤ, ∀ x : E4, ∃! k : Fin 4 → ℤ, x ∈ Q j k) ∧
  (∀ j : ℤ, Pairwise (fun k l : Fin 4 → ℤ => Disjoint (Q j k) (Q j l))) ∧
  (∀ (j : ℤ) (k : Fin 4 → ℤ) (n : ℕ),
    Q j k ⊆ Q (j + (n : ℤ)) (fun i => k i / ((2 : ℤ) ^ n))) ∧
  ∀ (j l : ℤ) (k m : Fin 4 → ℤ), j ≤ l → (Q j k ∩ Q l m).Nonempty → Q j k ⊆ Q l m := by
  exact ⟨cell_unique, cell_pairwise, cell_ancestor, cell_nested⟩

run_cmd recordBoundary "ACTUAL_GRID_AND_NESTING_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateDyadicGrid
