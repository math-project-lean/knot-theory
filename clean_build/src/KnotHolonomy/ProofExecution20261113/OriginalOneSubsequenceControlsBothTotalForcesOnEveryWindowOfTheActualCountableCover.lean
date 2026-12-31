import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function
open scoped _root_.Topology NNReal ENNReal BigOperators Classical
set_option maxHeartbeats 418000000
set_option maxRecDepth 84000
set_option synthInstance.maxHeartbeats 2950000
set_option synthInstance.maxSize 4096
open scoped BoundedContinuousFunction
set_option maxHeartbeats 520000000
set_option maxRecDepth 94000

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSubsequenceControlsBothTotalForcesOnEveryWindowOfTheActualCountableCover

universe u

section
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [ProperSpace F]

private theorem restrict_family (K U : Set E) (hk : IsCompact K) (hu : K ⊆ U)
    (f : ℕ → E → F)
    (h : ∃ L : ℝ, 0 < L ∧ ∀ n, (∀ x ∈ U, ‖f n x‖ ≤ L) ∧
        ∀ x ∈ U, ∀ y ∈ U, ‖f n x - f n y‖ ≤ L * dist x y) :
    ∃ g : ℕ → (↥K →ᵇ F), (∀ n (x : ↥K), g n x = f n x.val) ∧
      IsCompact (closure (Set.range g)) := by
  obtain ⟨L, hL, hf⟩ := h
  letI : CompactSpace ↥K := isCompact_iff_compactSpace.mp hk
  have hd (n : ℕ) (x y : ↥K) :
      dist (f n x.val) (f n y.val) ≤ L * dist x y := by
    rw [dist_eq_norm]
    exact (hf n).2 x.val (hu x.property) y.val (hu y.property)
  have hlip (n : ℕ) : LipschitzWith ⟨L, hL.le⟩ (fun x : ↥K => f n x.val) :=
    LipschitzWith.of_dist_le_mul (hd n)
  let c (n : ℕ) : C(↥K, F) := ⟨fun x => f n x.val, (hlip n).continuous⟩
  let g (n : ℕ) := BoundedContinuousFunction.mkOfCompact (c n)
  refine ⟨g, fun _ _ => rfl, ?_⟩
  apply BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : F) L)
    (isCompact_closedBall _ _) (Set.range g)
  · intro v x hv
    obtain ⟨n, rfl⟩ := hv
    apply Metric.mem_closedBall.mpr
    rw [dist_zero_right]
    exact (hf n).1 x.val (hu x.property)
  · have ht : Tendsto (fun t : ℝ => L * t) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := L)).mul (tendsto_id (α := ℝ) (x := 𝓝 0))
    apply Metric.equicontinuous_of_continuity_modulus _ ht
    intro x y v
    obtain ⟨v, n, rfl⟩ := v
    exact hd n x y

private theorem common_choice {J : Type u} [Countable J]
    (K U : J → Set E) (hk : ∀ j, IsCompact (K j)) (hu : ∀ j, K j ⊆ U j)
    (f : J → ℕ → E → F)
    (h : ∀ j, ∃ L : ℝ, 0 < L ∧ ∀ n, (∀ x ∈ U j, ‖f j n x‖ ≤ L) ∧
        ∀ x ∈ U j, ∀ y ∈ U j, ‖f j n x - f j n y‖ ≤ L * dist x y) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ j, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
      ∀ n ≥ N, ∀ m ≥ N, ∀ x ∈ K j, ‖f j (s n) x - f j (s m) x‖ ≤ ε := by
  choose g he hc using fun j => restrict_family (K j) (U j) (hk j) (hu j) (f j) (h j)
  let A (j : J) := closure (Set.range (g j))
  let Y := ∀ j : J, ↥(K j) →ᵇ F
  let Q : Set Y := {y | ∀ j, y j ∈ A j}
  have hQ : IsCompact Q := isCompact_pi_infinite (s := A) hc
  let seq (n : ℕ) : Y := fun j => g j n
  have hseq (n : ℕ) : seq n ∈ Q := fun j => subset_closure (Set.mem_range_self n)
  obtain ⟨v, _, s, hs, ht⟩ := hQ.tendsto_subseq hseq
  refine ⟨s, hs, ?_⟩
  intro j ε hε
  have hj : Tendsto (fun n => g j (s n)) atTop (𝓝 (v j)) := (tendsto_pi_nhds.mp ht) j
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hj.cauchySeq ε hε
  refine ⟨N, ?_⟩
  intro n hn m hm x hx
  let z : ↥(K j) := ⟨x, hx⟩
  have hb : dist (g j (s n) z) (g j (s m) z) ≤ ε :=
    (BoundedContinuousFunction.dist_coe_le_dist z).trans (hN n hn m hm).le
  rw [he, he, dist_eq_norm] at hb
  exact hb

end

theorem one_countable_choice_of_windows_and_one_subsequence_give_local_cauchy_values_for_both_actual_forces :
  ∀ {I : Type u} [Countable I] {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F],
    ∀ Ω : I → Set E,
    ∀ P : I → Set E → (ℕ → E → F) → (ℕ → E → F) → Prop,
    let equi := fun (U : Set E) (f : ℕ → E → F) => ∃ L : ℝ, 0 < L ∧
      ∀ n, (∀ x ∈ U, ‖f n x‖ ≤ L) ∧
        ∀ x ∈ U, ∀ y ∈ U, ‖f n x - f n y‖ ≤ L * dist x y
    let good := fun (s : ℕ → ℕ) (K : Set E) (f : ℕ → E → F) =>
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
        ∀ x ∈ K, ‖f (s n) x - f (s m) x‖ ≤ ε
    (∀ i, ∀ x ∈ Ω i, ∃ (U : Set E) (a b : ℕ → E → F),
      IsOpen U ∧ x ∈ U ∧ U ⊆ Ω i ∧ P i U a b ∧ equi U a ∧ equi U b) →
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ i, ∀ x ∈ Ω i,
      ∃ (U : Set E) (a b : ℕ → E → F) (R : ℝ),
        IsOpen U ∧ U ⊆ Ω i ∧ P i U a b ∧ 0 < R ∧ Metric.closedBall x R ⊆ U ∧
          good s (Metric.ball x R) a ∧ good s (Metric.ball x R) b := by
  intro I instI E F e1 e2 e3 f1 f2 f3 Ω P equi good h
  choose U a b hw using fun i (x : ↥(Ω i)) => h i x.val x.property
  choose r hr hsub using fun i (x : ↥(Ω i)) =>
    Metric.nhds_basis_closedBall.mem_iff.mp ((hw i x).1.mem_nhds (hw i x).2.1)
  let V (i : I) (x : ↥(Ω i)) := Metric.ball x.val (r i x)
  choose T hT hcover using fun i =>
    TopologicalSpace.isOpen_iUnion_countable (V i) (fun _ => Metric.isOpen_ball)
  letI : ∀ i, Countable ↥(T i) := fun i => (hT i).to_subtype
  let J := (Σ i : I, ↥(T i)) × Bool
  let K (j : J) := Metric.closedBall j.1.2.val.val (r j.1.1 j.1.2.val)
  let W (j : J) := U j.1.1 j.1.2.val
  let f (j : J) := if j.2 then a j.1.1 j.1.2.val else b j.1.1 j.1.2.val
  have hf (j : J) : equi (W j) (f j) := by
    rcases j with ⟨⟨i, y⟩, c⟩
    cases c
    · exact (hw i y.val).2.2.2.2.2
    · exact (hw i y.val).2.2.2.2.1
  obtain ⟨s, hs, hgood⟩ := common_choice K W (fun j => isCompact_closedBall _ _)
    (fun j => hsub j.1.1 j.1.2.val) f hf
  refine ⟨s, hs, ?_⟩
  intro i x hx
  have hmem : x ∈ ⋃ y ∈ T i, V i y := by
    rw [hcover i]
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr i ⟨x, hx⟩)⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp hmem
  obtain ⟨R, hR, hsmall⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (Metric.isOpen_ball.mem_nhds hxy)
  have hK : Metric.closedBall x R ⊆ Metric.closedBall y.val (r i y) :=
    hsmall.trans Metric.ball_subset_closedBall
  have localGood (c : Bool) : good s (Metric.ball x R) (f (⟨i, ⟨y, hy⟩⟩, c)) := by
    intro ε hε
    obtain ⟨N, hN⟩ := hgood (⟨i, ⟨y, hy⟩⟩, c) ε hε
    exact ⟨N, fun n hn m hm z hz => hN n hn m hm z (hK (Metric.ball_subset_closedBall hz))⟩
  exact ⟨U i y, a i y, b i y, R, (hw i y).1, (hw i y).2.2.1, (hw i y).2.2.2.1,
    hR, hK.trans (hsub i y), localGood true, localGood false⟩

end KnotHolonomy.ProofExecution20261113.OriginalOneSubsequenceControlsBothTotalForcesOnEveryWindowOfTheActualCountableCover
