import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Normed.Operator.Basic
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits
import Mathlib.Tactic.Positivity

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 90000000

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113 Module
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open private CFCBlock endModelProduct end_orders_add from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets
open private OrderedSplit OrderedSplit.left OrderedSplit.right splits from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz
open private originalEndMultiplication from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndProductAndBorelJets
open private blockProduct from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketTensorHasItsLiteralFirstCovariantLeibnizRule
open private measured_limit bounded_limit measured_list_sum measured_difference
  split_product ordered_product_reads
  mixed_rank_product_measured actual_end_measured_l4 native_end_subtract_reads from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits

namespace KnotHolonomy.ProofExecution20261113.OriginalOrderedProductsRecoverTheFourthJetWithFiveOddPowers

universe u v

private def diff {V : Type u} [AddCommGroup V] : ℕ → (ℕ → V) → ℕ → V
  | 0, f => f
  | k+1, f => fun m => diff k f m - diff k f (m+1)

/-- Evaluate the quartic on the five odd inputs. The coefficients of the
fifth differences are the exact polynomial quotient, so this uses no division
by a vector and no scalarization of the coefficient space. -/
private theorem odd_values {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℕ → V) (h : ∀ m, diff 5 f m = 0) :
    f 0 = (315/128 : ℝ) • f 1 - (420/128 : ℝ) • f 3 + (378/128 : ℝ) • f 5 -
      (180/128 : ℝ) • f 7 + (35/128 : ℝ) • f 9 := by
  have e : f 0 = (315/128 : ℝ) • f 1 - (420/128 : ℝ) • f 3 + (378/128 : ℝ) • f 5 -
      (180/128 : ℝ) • f 7 + (35/128 : ℝ) • f 9 +
      diff 5 f 0 + (325/128 : ℝ) • diff 5 f 1 + (345/128 : ℝ) • diff 5 f 2 +
      (175/128 : ℝ) • diff 5 f 3 + (35/128 : ℝ) • diff 5 f 4 := by
    simp only [diff,Nat.reduceAdd]
    (module)
  simpa only [h,smul_zero,add_zero] using e

private theorem list_sub {I : Type v} {X : Type u} [AddCommGroup X]
    (l : List I) (a b : I → X) :
    (l.map a).sum - (l.map b).sum = (l.map (fun i => a i - b i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [← ih]
    abel

private theorem list_smul {I : Type v} {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (l : List I) (a : I → X) (c : ℝ) :
    c • (l.map a).sum = (l.map (fun i => c • a i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons,List.sum_cons,smul_add,ih]

/-- Every finite difference lowers the jet order. Thus five suffice for
orders zero through four, regardless of the number of ordered words. -/
private theorem lower_triangular
    (X : ℕ → Type u) [∀ j, NormedAddCommGroup (X j)] [∀ j, NormedSpace ℝ (X j)]
    (I : ℕ → Type v) (terms : ∀ j, List (I j)) (r : ∀ j, I j → ℕ)
    (B : ∀ j, ∀ i : I j, X (r j i) →L[ℝ] X j)
    (F : ∀ j, ℕ → X j)
    (hB : ∀ j i, j ≤ r j i → B j i = 0)
    (hF : ∀ j m, F j m - F j (m+1) =
      ((terms j).map fun i => B j i (F (r j i) m)).sum) :
    ∀ j ≤ 4, F j 0 = (315/128 : ℝ) • F j 1 - (420/128 : ℝ) • F j 3 +
      (378/128 : ℝ) • F j 5 - (180/128 : ℝ) • F j 7 + (35/128 : ℝ) • F j 9 := by
  have iter (n j m : ℕ) :
      diff (n+1) (F j) m =
        ((terms j).map fun i => B j i (diff n (F (r j i)) m)).sum := by
    induction n generalizing m with
    | zero => exact hF j m
    | succ n ih =>
      change diff (n+1) (F j) m - diff (n+1) (F j) (m+1) = _
      rw [ih,ih,list_sub]
      apply congrArg List.sum
      apply List.map_congr_left
      intro i _
      exact (map_sub (B j i) (diff n (F (r j i)) m) (diff n (F (r j i)) (m+1))).symm
  have van : ∀ n j, j < n → ∀ m, diff n (F j) m = 0 := by
    intro n
    induction n with
    | zero => intro j h; omega
    | succ n ih =>
      intro j hj m
      rw [iter]
      have hz (i : I j) : B j i (diff n (F (r j i)) m) = 0 := by
        by_cases h : j ≤ r j i
        · rw [hB j i h, _root_.zero_apply]
        rw [ih (r j i) (by omega) m,map_zero]
      generalize terms j = terms'
      induction terms' with
      | nil => exact List.sum_nil
      | cons i l ih =>
        rw [List.map_cons, List.sum_cons, ih, add_zero]
        exact hz i
  intro j hj
  exact odd_values (F j) (van 5 j (by omega))

/-- Fix a point of the base. A is the jet of the identity, D the jet of
a left factor d I, and G m the jet of (d I)^m L. At this point a d = 1.
The two product formulas are the *same native* ordered Leibniz rule.
No differentiability of a separately chosen square root enters the proof. -/
theorem interpolation_from_ordered_products :
  ∀ (X : ℕ → Type u) [∀ j, NormedAddCommGroup (X j)] [∀ j, NormedSpace ℝ (X j)]
    (I : ℕ → Type v) (terms : ∀ j, List (I j)) (l r : ∀ j, I j → ℕ)
    (hlen : ∀ j i, l j i + r j i = j)
    (P : ∀ j, ∀ i : I j, X (l j i) →L[ℝ] X (r j i) →L[ℝ] X j)
    (A D : ∀ j, X j) (G : ∀ j, ℕ → X j) (a : ℝ)
    (h0 : A 0 = a • D 0)
    (hid : ∀ j m, G j m =
      ((terms j).map fun i => P j i (A (l j i)) (G (r j i) m)).sum)
    (hnext : ∀ j m, G j (m+1) =
      ((terms j).map fun i => P j i (D (l j i)) (G (r j i) m)).sum),
    ∀ j ≤ 4, G j 0 =
      (315/128 : ℝ) • (a ^ 1 • G j 1) - (420/128 : ℝ) • (a ^ 3 • G j 3) +
      (378/128 : ℝ) • (a ^ 5 • G j 5) - (180/128 : ℝ) • (a ^ 7 • G j 7) +
      (35/128 : ℝ) • (a ^ 9 • G j 9) := by
  intro X _ _ I terms l r hlen P A D G a h0 hid hnext
  let F (j m : ℕ) := a ^ m • G j m
  let B := fun j (i : I j) => P j i (A (l j i) - a • D (l j i))
  have zero (j : ℕ) (i : I j) (h : j ≤ r j i) : B j i = 0 := by
    have hl : l j i = 0 := by have hi := hlen j i; omega
    have hA : A (l j i) = a • D (l j i) := by rw [hl,h0]
    exact (congrArg (P j i) (sub_eq_zero.mpr hA)).trans (map_zero _)
  have step (j m : ℕ) : F j m - F j (m+1) =
      ((terms j).map fun i => B j i (F (r j i) m)).sum := by
    change a ^ m • G j m - a ^ (m+1) • G j (m+1) = _
    rw [hid j m,hnext j m,list_smul,list_smul,list_sub]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    dsimp only [B,F]
    rw [map_smul,map_sub,map_smul,_root_.sub_apply,
      _root_.smul_apply,smul_sub,smul_smul,pow_succ]
  intro j hj
  have h := lower_triangular X I terms r B F zero step j hj
  change a ^ (0:ℕ) • G j 0 = _ at h
  rw [pow_zero,one_smul] at h
  exact h

private instance lpFourBound : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem bounded_two.{w,z} {P : Type u} {X : Type v} {Y : Type w} {Z : Type z} [MeasurableSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (μ : Measure P) (B : X →L[ℝ] Y →L[ℝ] Z)
    {f : ℕ → P → X} {g : ℕ → P → Y}
    (hf : bounded_limit μ f) (hg : bounded_limit μ g) :
    bounded_limit μ (fun n q => B (f n q) (g n q)) := by
  obtain ⟨C,U,hC,hU,hfm,hUb,hfb,hfl⟩ := hf
  obtain ⟨D,V,hD,hV,hgm,hVb,hgb,hgl⟩ := hg
  have h (x : X) (y : Y) (hx : ‖x‖ ≤ C) (hy : ‖y‖ ≤ D) :
      ‖B x y‖ ≤ ‖B‖ * C * D :=
    (B x).le_opNorm y |>.trans (mul_le_mul
      ((B.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg B)))
      hy (norm_nonneg y) (mul_nonneg (norm_nonneg B) hC))
  refine ⟨‖B‖ * C * D,fun q => B (U q) (V q),by positivity,
    B.continuous₂.comp_aestronglyMeasurable₂ hU hV,
    fun n => B.continuous₂.comp_aestronglyMeasurable₂ (hfm n) (hgm n),?_,?_,?_⟩
  · filter_upwards [hUb,hVb] with q hq hq'
    exact h _ _ hq hq'
  · intro n
    filter_upwards [hfb n,hgb n] with q hq hq'
    exact h _ _ hq hq'
  filter_upwards [hfl,hgl] with q hq hq'
  exact (B.continuous₂.tendsto (U q,V q)).comp (hq.prodMk_nhds hq')

private theorem bounded_add {P : Type u} {X : Type v} [MeasurableSpace P] [NormedAddCommGroup X]
    (μ : Measure P) {f g : ℕ → P → X}
    (hf : bounded_limit μ f) (hg : bounded_limit μ g) :
    bounded_limit μ (fun n q => f n q + g n q) := by
  obtain ⟨C,U,hC,hU,hfm,hUb,hfb,hfl⟩ := hf
  obtain ⟨D,V,hD,hV,hgm,hVb,hgb,hgl⟩ := hg
  refine ⟨C+D,fun q => U q + V q,add_nonneg hC hD,hU.add hV,
    fun n => (hfm n).add (hgm n),?_,?_,?_⟩
  · filter_upwards [hUb,hVb] with q hq hq'
    exact (norm_add_le _ _).trans (add_le_add hq hq')
  · intro n
    filter_upwards [hfb n,hgb n] with q hq hq'
    exact (norm_add_le _ _).trans (add_le_add hq hq')
  filter_upwards [hfl,hgl] with q hq hq'
  exact hq.add hq'

private theorem bounded_sum.{w} {P : Type u} {X : Type v} {I : Type w} [MeasurableSpace P] [NormedAddCommGroup X]
    (μ : Measure P) (l : List I) (f : I → ℕ → P → X)
    (hf : ∀ i, bounded_limit μ (f i)) :
    bounded_limit μ (fun n q => (l.map fun i => f i n q).sum) := by
  induction l with
  | nil =>
    simp only [List.map_nil,List.sum_nil]
    exact ⟨0,fun _ => 0,le_rfl,aestronglyMeasurable_const,
      fun _ => aestronglyMeasurable_const,Eventually.of_forall (fun _ => (norm_zero).le),
      fun _ => Eventually.of_forall (fun _ => (norm_zero).le),
      Eventually.of_forall (fun _ => tendsto_const_nhds)⟩
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact bounded_add μ (hf i) ih

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk ν omega)

private abbrev Section0 :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber S.bundle) 0

private abbrev Smooth0 (x : Section0 S) : Prop :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.endGeometry.fiberBundle
  letI := S.endGeometry.vectorBundle
  letI := S.endGeometry.smoothBundle
  CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel x

private abbrev Block (j : ℕ) :=
  CFCBlock ASDWeightedGauge.endCoefficientDimension (CovariantSobolev.tensorRank 0 j)

private abbrev R (x : Section0 S) (j : ℕ) : ASDGeometry.Complement S.completion → Block j :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.endGeometry.fiberBundle
  letI := S.endGeometry.vectorBundle
  letI := S.endGeometry.smoothBundle
  CovariantSobolev.weightedJet ASDWeightedGauge.EndModel S.metricData.metric S.nativeEnd.val
    ASDWeightedGauge.endCoefficientBasis (fun _ => 1) x j

private abbrev mul (x y : Section0 S) : Section0 S :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  fun q => blockProduct (originalEndMultiplication (S.bundle.Fiber q)) (x q) (y q)

/-- Zeroth slot compact-open control is only used through the bounded limit.
All positive slots have their original L² topology, with no order shift. -/
private def Limits (m : ℕ) (x : ℕ → Section0 S) : Prop :=
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  (∀ n, Smooth0 S (x n)) ∧ bounded_limit S.measure (fun n => R S (x n) 0) ∧
    ∀ k, 0 < k → k ≤ m → measured_limit S.measure 2 (fun n => R S (x n) k)

private abbrev split (j : ℕ) (o : OrderedSplit j) :
    Block (OrderedSplit.left o) →L[ℝ] Block (OrderedSplit.right o) →L[ℝ] Block j :=
  split_product ASDWeightedGauge.endCoefficientDimension 0 0 o
    (endModelProduct ASDWeightedGauge.endCoefficientDimension ASDWeightedGauge.endCoefficientBasis)

private theorem mul_read (x y : Section0 S) (hx : Smooth0 S x) (hy : Smooth0 S y) :
    Smooth0 S (mul S x y) ∧ ∀ (j : ℕ) (q : ASDGeometry.Complement S.completion),
      R S (mul S x y) j q = ((splits j).map fun o => split j o
        (R S x (OrderedSplit.left o) q) (R S y (OrderedSplit.right o) q)).sum :=
  ordered_product_reads S 0 0 x y hx hy

private theorem limits_mul (hG : S.GeometryConditions) (m : ℕ) (x y : ℕ → Section0 S)
    (hx : Limits S m x) (hy : Limits S m y) :
    Limits S m (fun n => mul S (x n) (y n)) := by
  classical
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  let μ := S.measure
  have prod (n : ℕ) := mul_read S (x n) (y n) (hx.1 n) (hy.1 n)
  have e (j : ℕ) : (fun n => R S (mul S (x n) (y n)) j) =
      (fun n q => ((splits j).map fun o => split j o
        (R S (x n) (OrderedSplit.left o) q) (R S (y n) (OrderedSplit.right o) q)).sum) :=
    funext fun n => funext fun q => (prod n).2 j q
  have z {t : ℕ → Section0 S} (ht : Limits S m t) (k : ℕ) (hk : 0+k = 0) :
      bounded_limit μ (fun n => R S (t n) k) := by
    have : k = 0 := by omega
    subst k
    exact ht.2.1
  have four {t : ℕ → Section0 S} (ht : Limits S m t) (k : ℕ) (hk : 0 < 0+k) (hkm : 0+k < m) :
      measured_limit μ 4 (fun n => R S (t n) k) :=
    actual_end_measured_l4 S hG 0 t ht.1 k
      (ht.2.2 k (by omega) (by omega)) (ht.2.2 (k+1) (by omega) (by omega))
  refine ⟨fun n => (prod n).1,?_,?_⟩
  · rw [e 0]
    apply bounded_sum μ (splits 0) (fun o n q => split 0 o
      (R S (x n) (OrderedSplit.left o) q) (R S (y n) (OrderedSplit.right o) q))
    intro o
    have h := end_orders_add o
    exact bounded_two μ (split 0 o) (z hx _ (by omega)) (z hy _ (by omega))
  intro j hj hm
  rw [e j]
  apply measured_list_sum μ (splits j) (fun o n q => split j o
    (R S (x n) (OrderedSplit.left o) q) (R S (y n) (OrderedSplit.right o) q))
  intro o
  let r := ASDWeightedGauge.endCoefficientDimension
  exact mixed_rank_product_measured μ r 0 0 m j o (by omega) (by omega)
    (endModelProduct r ASDWeightedGauge.endCoefficientBasis)
    (fun n k => R S (x n) k) (fun n k => R S (y n) k)
    (z hx) (z hy)
    (fun k h h' => hx.2.2 k (by omega) (by omega))
    (fun k h h' => hy.2.2 k (by omega) (by omega)) (four hx) (four hy)

private theorem limits_sub (m : ℕ) (x y : ℕ → Section0 S)
    (hx : Limits S m x) (hy : Limits S m y) :
    Limits S m (fun n => x n - y n) := by
  classical
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  have sub (n : ℕ) := native_end_subtract_reads S 0 (x n) (y n) (hx.1 n) (hy.1 n)
  have e (j : ℕ) : (fun n => R S (x n - y n) j) =
      (fun n q => R S (x n) j q - R S (y n) j q) :=
    funext fun n => funext fun q => (sub n).2 j q
  refine ⟨fun n => (sub n).1,?_,?_⟩
  · rw [e 0]
    obtain ⟨C,U,hC,hU,hfm,hUb,hfb,hfl⟩ := hx.2.1
    obtain ⟨D,V,hD,hV,hgm,hVb,hgb,hgl⟩ := hy.2.1
    refine ⟨C+D,fun q => U q - V q,add_nonneg hC hD,hU.sub hV,
      fun n => (hfm n).sub (hgm n),?_,?_,?_⟩
    · filter_upwards [hUb,hVb] with q hq hq'
      exact (norm_sub_le _ _).trans (add_le_add hq hq')
    · intro n
      filter_upwards [hfb n,hgb n] with q hq hq'
      exact (norm_sub_le _ _).trans (add_le_add hq hq')
    filter_upwards [hfl,hgl] with q hq hq'
    exact hq.sub hq'
  intro j hj hm
  rw [e j]
  exact measured_difference _ _ _ (hx.2.2 j hj hm) (hy.2.2 j hj hm)

private theorem checkedExpected :
  ∀ (X : ℕ → Type u) [∀ j, NormedAddCommGroup (X j)] [∀ j, NormedSpace ℝ (X j)]
    (I : ℕ → Type v) (terms : ∀ j, List (I j)) (l r : ∀ j, I j → ℕ)
    (hlen : ∀ j i, l j i + r j i = j)
    (P : ∀ j, ∀ i : I j, X (l j i) →L[ℝ] X (r j i) →L[ℝ] X j)
    (A D : ∀ j, X j) (G : ∀ j, ℕ → X j) (a : ℝ)
    (h0 : A 0 = a • D 0)
    (hid : ∀ j m, G j m =
      ((terms j).map fun i => P j i (A (l j i)) (G (r j i) m)).sum)
    (hnext : ∀ j m, G j (m+1) =
      ((terms j).map fun i => P j i (D (l j i)) (G (r j i) m)).sum),
    ∀ j ≤ 4, G j 0 =
      (315/128 : ℝ) • (a ^ 1 • G j 1) - (420/128 : ℝ) • (a ^ 3 • G j 3) +
      (378/128 : ℝ) • (a ^ 5 • G j 5) - (180/128 : ℝ) • (a ^ 7 • G j 7) +
      (35/128 : ℝ) • (a ^ 9 • G j 9) := interpolation_from_ordered_products.{u,v}

end KnotHolonomy.ProofExecution20261113.OriginalOrderedProductsRecoverTheFourthJetWithFiveOddPowers
