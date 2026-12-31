import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function
open scoped Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 12500000
open TopologicalSpace
open scoped NNReal Classical
set_option maxRecDepth 56000
set_option maxHeartbeats 134000000
set_option synthInstance.maxHeartbeats 1500000

namespace KnotHolonomy.ProofExecution20261113.OriginalOneCountableCollectionOfNestedWindowsCarriesEveryFiniteCoverAndAllOfItsFixedColumns

universe u

private theorem enumerateWindows (E : Type) [MetricSpace E] [ProperSpace E]
    [SecondCountableTopology E] :
    ∃ W : ℕ → Set E, (∀ d, IsOpen (W d) ∧ IsCompact (closure (W d))) ∧
      ∀ (z : E) (V : Set E), IsOpen V → z ∈ V →
        ∃ d, z ∈ W d ∧ closure (W d) ⊆ V := by
  obtain ⟨B, hB, _, hb⟩ := TopologicalSpace.exists_countable_basis E
  let D : Set (Set E) := {U | U ∈ B ∧ IsCompact (closure U)}
  have hD : D.Countable := hB.mono (fun _ h => h.1)
  obtain ⟨W, hW⟩ := (hD.insert ∅).exists_eq_range ⟨∅, Set.mem_insert _ _⟩
  refine ⟨W, ?_, ?_⟩
  · intro d
    have hd : W d ∈ insert (∅ : Set E) D := hW.symm ▸ Set.mem_range_self d
    rcases Set.mem_insert_iff.mp hd with he | hu
    · rw [he, closure_empty]
      exact ⟨isOpen_empty, isCompact_empty⟩
    exact ⟨hb.isOpen hu.1, hu.2⟩
  · intro z V ho hz
    obtain ⟨r, hr, hrV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hz)
    obtain ⟨U, hu, hzu, hur⟩ := hb.mem_nhds_iff.mp (Metric.closedBall_mem_nhds z hr)
    have hc := closure_minimal hur Metric.isClosed_closedBall
    have hUD : U ∈ D :=
      ⟨hu, (isCompact_closedBall z r).of_isClosed_subset isClosed_closure hc⟩
    have hUr : U ∈ Set.range W := by
      rw [← hW]
      exact Set.mem_insert_of_mem _ hUD
    obtain ⟨d, hd⟩ := hUr
    refine ⟨d, ?_⟩
    rw [hd]
    exact ⟨hzu, hc.trans hrV⟩

private theorem storeColumns {A : Type} [Countable A] (old : ℕ → ℕ → ℝ≥0)
    (P : A → (ℕ → ℝ≥0) → Prop) :
    ∃ f : ℕ → ℕ → ℝ≥0, (∀ a, ∃ b, ∀ i, f i b = old i a) ∧
      ∀ a, (∃ R, P a R) → ∃ b, P a (fun i => f i b) := by
  classical
  have supply : ∀ a, ∃ R, (∃ S, P a S) → P a R := by
    intro a
    by_cases h : ∃ S, P a S
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    exact ⟨0, fun hs => (h hs).elim⟩
  choose R hR using supply
  obtain ⟨e, he⟩ := exists_injective_nat (ℕ ⊕ A)
  let g : ℕ ⊕ A → ℕ → ℝ≥0 := Sum.elim (fun a i => old i a) R
  let col := Function.extend e g (fun _ => 0)
  have hcol (k : ℕ ⊕ A) : col (e k) = g k := he.extend_apply g _ k
  refine ⟨fun i b => col b i, ?_, ?_⟩
  · intro a
    exact ⟨e (.inl a), fun i => congrFun (hcol (.inl a)) i⟩
  · intro a ha
    refine ⟨e (.inr a), ?_⟩
    change P a (col (e (.inr a)))
    rw [hcol]
    exact hR a ha

theorem the_column_table_can_be_chosen_before_the_local_admissible_domains_in_every_countable_physical_atlas :
  ∀ {ι E T : Type} [Countable ι] [Countable T]
    [MetricSpace E] [ProperSpace E] [SecondCountableTopology E]
    {M : Type u} [TopologicalSpace M],
    let H := ι × ℕ × ℕ
    ∀ (q : ι → E → M) (Ω : ι → Set E) (old : ℕ → ℕ → ℝ≥0)
      (cost : (ℕ → Set E) → Finset H → H → T → (ℕ → ℝ≥0) → Prop),
    ∃ (W : ℕ → Set E) (further : ℕ → ℕ → ℝ≥0),
      let large := fun j : H => W j.2.1
      let core := fun j : H => closure (W j.2.2)
      let good := fun j : H => closure (large j) ⊆ Ω j.1 ∧ core j ⊆ large j
      (∀ d, IsOpen (W d) ∧ IsCompact (closure (W d))) ∧
      (∀ a : ℕ, ∃ b : ℕ, ∀ i, further i b = old i a) ∧
      (∀ (F : Finset H) (j : H) (t : T),
        (∃ R, cost W F j t R) → ∃ b : ℕ, cost W F j t (fun i => further i b)) ∧
      ∀ (C : Set M), IsCompact C →
      ∀ (adm : ι → Set E → Prop),
        (∀ x ∈ C, ∃ (i : ι) (z : E) (V : Set E),
          IsOpen V ∧ z ∈ V ∧ V ⊆ Ω i ∧ q i z = x ∧
          (∀ U : Set E, IsOpen U → z ∈ U → U ⊆ V → x ∈ interior (q i '' U)) ∧
          (∀ U : Set E, IsOpen U → z ∈ U → closure U ⊆ V → adm i U)) →
        ∃ F : Finset H, (∀ j ∈ F, good j ∧ adm j.1 (large j)) ∧
          ∀ x ∈ C, ∃ j ∈ F, ∃ z ∈ interior (core j), q j.1 z = x := by
  classical
  intro ι E T _ _ _ _ _ M _ H q Ω old cost
  obtain ⟨W, hW, shrink⟩ := enumerateWindows E
  obtain ⟨f, hold, hcost⟩ := storeColumns old
    (fun a : Finset H × H × T => cost W a.1 a.2.1 a.2.2)
  refine ⟨W, f, ?_⟩
  intro large core good
  refine ⟨hW, hold, fun F j t => hcost (F, j, t), ?_⟩
  intro C hC adm hadm
  let J := {j : H // good j ∧ adm j.1 (large j)}
  let U : J → Set M := fun j => interior (q j.val.1 '' W j.val.2.2)
  have cover : C ⊆ ⋃ j, U j := by
    intro x hx
    obtain ⟨i, z, V, ho, hz, hV, _, him, ha⟩ := hadm x hx
    obtain ⟨a, hza, hav⟩ := shrink z V ho hz
    obtain ⟨b, hzb, hba⟩ := shrink z (W a) (hW a).1 hza
    let j : J := ⟨(i, a, b), ⟨hav.trans hV, hba⟩, ha _ (hW a).1 hza hav⟩
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    exact him _ (hW b).1 hzb
      (subset_closure.trans (hba.trans (subset_closure.trans hav)))
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover U (fun _ => isOpen_interior) cover
  refine ⟨s.image (fun j => j.val), ?_, ?_⟩
  · intro j hj
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj
    exact k.property
  · intro x hx
    obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp (hs hx)
    have hxq : x ∈ q j.val.1 '' W j.val.2.2 := interior_subset hxj
    obtain ⟨z, hz, he⟩ := hxq
    refine ⟨j.val, Finset.mem_image.mpr ⟨j, hj, rfl⟩, z, ?_, he⟩
    exact interior_maximal subset_closure (hW j.val.2.2).1 hz

end KnotHolonomy.ProofExecution20261113.OriginalOneCountableCollectionOfNestedWindowsCarriesEveryFiniteCoverAndAllOfItsFixedColumns
