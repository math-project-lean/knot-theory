import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeCompactMiddle
import KnotHolonomy.ContractRevision20261020.NativeCountableSobolevGluing
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Order.Interval.Finset.Nat

/-! The original attached time supplies a countable cover whose enlarged
slabs have overlap at most four. This is the actual geometric overlap input
for summing local restricted energies on the two original ends. -/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Filter
open scoped Topology ENNReal
namespace KnotHolonomy.ContractRevision20261020.NativeTimeSlabCover

def nativeTimeSlab {X : Type*} (τ : X → ℝ) (n : ℕ) : Set X :=
  τ ⁻¹' Icc (n : ℝ) ((n : ℝ)+1)

def nativeExpandedTimeSlab {X : Type*} (τ : X → ℝ) (n : ℕ) : Set X :=
  τ ⁻¹' Icc ((n : ℝ)-1) ((n : ℝ)+2)

theorem nativeTimeSlab_measurable {X : Type*} [MeasurableSpace X]
    (τ : X → ℝ) (hτ : Measurable τ) (n : ℕ) : MeasurableSet (nativeTimeSlab τ n) :=
  hτ measurableSet_Icc

theorem nativeExpandedTimeSlab_measurable {X : Type*} [MeasurableSpace X]
    (τ : X → ℝ) (hτ : Measurable τ) (n : ℕ) : MeasurableSet (nativeExpandedTimeSlab τ n) :=
  hτ measurableSet_Icc

theorem nativeTimeSlab_cover {X : Type*} (τ : X → ℝ) (hτ : ∀ x, 0 ≤ τ x) (x : X) :
    ∃ n, x ∈ nativeTimeSlab τ n :=
  ⟨Nat.floor (τ x),Nat.floor_le (hτ x),(Nat.lt_floor_add_one (τ x)).le⟩

theorem nativeTimeSlab_subset_expanded {X : Type*} (τ : X → ℝ) (n : ℕ) :
    nativeTimeSlab τ n ⊆ nativeExpandedTimeSlab τ n := by
  intro x hx
  change (n : ℝ) ≤ τ x ∧ τ x ≤ (n : ℝ)+1 at hx
  change (n : ℝ)-1 ≤ τ x ∧ τ x ≤ (n : ℝ)+2
  constructor <;> linarith [hx.1,hx.2]

theorem nativeExpandedTimeSlab_overlap_le_four {X : Type*}
    (τ : X → ℝ) (hτ : ∀ x, 0 ≤ τ x) (x : X) :
    (∑' n, (nativeExpandedTimeSlab τ n).indicator (fun _ => (1 : ℝ≥0∞)) x) ≤ 4 := by
  classical
  let k := Nat.floor (τ x)
  let s : Finset ℕ := Finset.Icc (k-2) (k+1)
  have hfloor : (k : ℝ) ≤ τ x := Nat.floor_le (hτ x)
  have hfloor' : τ x < (k : ℝ)+1 := Nat.lt_floor_add_one (τ x)
  have hs (n : ℕ) (hn : x ∈ nativeExpandedTimeSlab τ n) : n ∈ s := by
    change (n : ℝ)-1 ≤ τ x ∧ τ x ≤ (n : ℝ)+2 at hn
    have hkn : k ≤ n+2 := by
      have h : (k : ℝ) ≤ (n : ℝ)+2 := hfloor.trans hn.2
      exact_mod_cast h
    have hnk : n < k+2 := by
      have h : (n : ℝ) < (k : ℝ)+2 := by linarith [hn.1]
      exact_mod_cast h
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hcard : s.card ≤ 4 := by
    simp only [s,Nat.card_Icc]
    omega
  calc
    _ = ∑ n ∈ s, (nativeExpandedTimeSlab τ n).indicator (fun _ => (1 : ℝ≥0∞)) x := by
      apply tsum_eq_sum
      intro n hn
      exact indicator_of_notMem (fun hx => hn (hs n hx)) _
    _ ≤ ∑ _n ∈ s, (1 : ℝ≥0∞) := by
      apply Finset.sum_le_sum
      intro n hn
      by_cases hx : x ∈ nativeExpandedTimeSlab τ n <;> simp [hx]
    _ = (s.card : ℝ≥0∞) := by simp
    _ ≤ 4 := by exact_mod_cast hcard

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 PositiveWeightSupply

variable {K : Representative} (d : ImmersedDisk K)

theorem nativeActualAttachedTime_nonneg (p : Completion.Ambient d) :
    0 ≤ actualAttachedTime d p := by
  refine Quotient.inductionOn p ?_
  intro q
  cases q with
  | inl q => exact le_rfl
  | inr q => exact q.2.property

variable {d} (G : Completion.Geometry d)
local instance nativeTimeSlabMeasurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)

def actualTimeSlab (n : ℕ) : Set (ASDGeometry.Complement G) :=
  nativeTimeSlab (fun q => actualAttachedTime d q.val) n

def actualExpandedTimeSlab (n : ℕ) : Set (ASDGeometry.Complement G) :=
  nativeExpandedTimeSlab (fun q => actualAttachedTime d q.val) n

theorem actualTimeSlab_measurable (n : ℕ) : MeasurableSet (actualTimeSlab G n) := by
  have ht : Continuous (fun q : ASDGeometry.Complement G => actualAttachedTime d q.val) :=
    (actualAttachedTime_continuous d).comp continuous_subtype_val
  exact @nativeTimeSlab_measurable (ASDGeometry.Complement G)
    (borel (ASDGeometry.Complement G))
    (fun q : ASDGeometry.Complement G => actualAttachedTime d q.val) ht.borel_measurable n

theorem actualExpandedTimeSlab_measurable (n : ℕ) : MeasurableSet (actualExpandedTimeSlab G n) := by
  have ht : Continuous (fun q : ASDGeometry.Complement G => actualAttachedTime d q.val) :=
    (actualAttachedTime_continuous d).comp continuous_subtype_val
  exact @nativeExpandedTimeSlab_measurable (ASDGeometry.Complement G)
    (borel (ASDGeometry.Complement G))
    (fun q : ASDGeometry.Complement G => actualAttachedTime d q.val) ht.borel_measurable n

theorem actualTimeSlab_cover (q : ASDGeometry.Complement G) : ∃ n, q ∈ actualTimeSlab G n :=
  nativeTimeSlab_cover (fun q : ASDGeometry.Complement G => actualAttachedTime d q.val)
    (fun q => nativeActualAttachedTime_nonneg d q.val) q

theorem actualExpandedTimeSlab_overlap_le_four (q : ASDGeometry.Complement G) :
    (∑' n, (actualExpandedTimeSlab G n).indicator (fun _ => (1 : ℝ≥0∞)) q) ≤ 4 :=
  nativeExpandedTimeSlab_overlap_le_four
    (fun q : ASDGeometry.Complement G => actualAttachedTime d q.val)
    (fun q => nativeActualAttachedTime_nonneg d q.val) q

end KnotHolonomy.ContractRevision20261020.NativeTimeSlabCover
