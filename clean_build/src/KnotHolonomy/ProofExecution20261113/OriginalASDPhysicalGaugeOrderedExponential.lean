import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarGaugeQuotient
import KnotHolonomy.ProofExecution20261113.OriginalCompactCoulombInverseAlongItsActualCoefficientFamily
import KnotHolonomy.ProofExecution20261113.OriginalCompactCoulombOneFormForcingAndItsSameCorrection
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientScalarFirstOrder
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientGlobalSobolevBounds
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothAdjointAdditionHasTheActualInducedConnection
import KnotHolonomy.ProofExecution20261113.OriginalASDHigherExtendedScalarActionHasTheSameLiteralLowOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedWeightJetCoefficientsHaveActualMeasuredMultipliers
import KnotHolonomy.ProofExecution20261113.OriginalASDCartanCutoffAndReferenceShellHaveTheirActualAllOrderSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedReferenceCartanShellEntersEveryActualHighNativeDomain
import KnotHolonomy.ProofExecution20261113.GaugeZeroWeakStep
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndProductAndBorelJets
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 340000
set_option maxHeartbeats 17000000

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113 Module

open Filter Set MeasureTheory Manifold Bundle
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped Topology ContDiff Nat Manifold MeasureTheory

noncomputable section
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalSmallGaugeAndCoulombSlice

open private actualGaugeMap actualIntertwining actualPositiveJets actualWeakJets actualWeakJetRealization
  originalNativeEndCovariantDerivative_adjointValue originalCutoffCartan_has_compact_positiveJets
  originalPhysicalCompactCoreSequence originalOperatorExponential_conj
  originalComplexExponential_restrictScalars originalNativeHomExponential_smooth
  originalEnd_sectionSmooth_of_itsActualRealHom originalSmoothEnd_product
  originalEndMultiplication originalNativeEndTensorProduct_allOrderedJets from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndProductAndBorelJets

open private orderedPositiveJetFactorBounds orderedJetFactorMajorantSummable originalLpSeries_hasItsLiteralAlmostEverywhereSum from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore


section PhysicalNativeChartExponentialSeries

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 120000

run_cmd Lean.logInfo "B1527:BEGIN:WORDS_AND_GRADING:NOT_PASS"

section OrderedCovariantPowerWords

open private parts pair_map_sum from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz

/-- The list keeps the order of the operator factors and of the derivative
slots assigned to each factor. Its binary split is the original Leibniz split. -/
private def originalCovariantPowerWords {D : Type*} : ℕ → List D → List (List (List D))
  | 0, [] => [[]]
  | 0, _ :: _ => []
  | n+1, d => (parts d).flatMap fun lr =>
      (originalCovariantPowerWords n lr.1).map fun w => w ++ [lr.2]

private theorem originalOrderedSplit_preservesDegree {D : Type*} (d : List D) :
    ∀ lr ∈ parts d, lr.1.length + lr.2.length = d.length := by
  induction d with
  | nil =>
    intro lr h
    have hh : lr = ([],[]) := by simpa [parts] using h
    simp [hh]
  | cons x d ih =>
    intro lr h
    change lr ∈ (parts d).flatMap (fun ab => [(x :: ab.1,ab.2),(ab.1,x :: ab.2)]) at h
    obtain ⟨ab,hab,hnew⟩ := List.mem_flatMap.mp h
    have hold := ih ab hab
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hnew
    rcases hnew with rfl | rfl <;> simp only [List.length_cons] <;> omega

private theorem originalOrderedSplit_weightedCount {D : Type*} (n : ℕ) (d : List D) :
    ((parts d).map fun ab => n^ab.1.length).sum = (n+1)^d.length := by
  have hScale (a : ℕ) (lis : List ℕ) : (lis.map fun r => a*r).sum = a*lis.sum := by
    induction lis with
    | nil => simp
    | cons x xs ih => simp [ih,mul_add]
  induction d with
  | nil => simp [parts]
  | cons x d ih =>
    change (((parts d).flatMap (fun ab => [(x :: ab.1,ab.2),(ab.1,x :: ab.2)])).map
      fun ab => n^ab.1.length).sum = (n+1)^(d.length+1)
    rw [← pair_map_sum (fun ab : List D × List D => n^ab.1.length)
      (fun ab => (x :: ab.1,ab.2)) (fun ab => (ab.1,x :: ab.2)) (parts d)]
    have hF (ab : List D × List D) : n^(x :: ab.1).length + n^ab.1.length =
        (n+1) * n^ab.1.length := by simp only [List.length_cons,pow_succ']; ring
    calc
      _ = ((parts d).map fun ab => (n+1) * n^ab.1.length).sum := by
        apply congrArg List.sum
        exact List.map_congr_left (fun ab _ => hF ab)
      _ = (n+1) * ((parts d).map fun ab => n^ab.1.length).sum := by
        have hmap : (fun ab : List D × List D => (n+1) * n^ab.1.length) =
            ((fun r : ℕ => (n+1)*r) ∘ (fun ab => n^ab.1.length)) := rfl
        rw [hmap,← List.map_map]
        exact hScale (n+1) _
      _ = _ := by rw [ih,pow_succ']

/-- The ordered product expansion has exactly n^j terms before combining
terms with coincident directions. Each word retains total order j. -/
private theorem originalCovariantPowerWords_count_and_degrees {D : Type*}
    (n : ℕ) (d : List D) :
    (originalCovariantPowerWords n d).length = n^d.length ∧
    ∀ w ∈ originalCovariantPowerWords n d, w.length = n ∧ (w.map List.length).sum = d.length := by
  induction n generalizing d with
  | zero =>
    cases d with
    | nil => simp [originalCovariantPowerWords]
    | cons x d => simp [originalCovariantPowerWords]
  | succ n ih =>
    constructor
    · change ((parts d).flatMap (fun ab => (originalCovariantPowerWords n ab.1).map
          (fun w => w ++ [ab.2]))).length = _
      rw [List.length_flatMap]
      simpa only [List.length_map,fun ab : List D × List D => (ih ab.1).1] using
        originalOrderedSplit_weightedCount n d
    · intro w hw
      change w ∈ (parts d).flatMap (fun ab => (originalCovariantPowerWords n ab.1).map
        (fun u => u ++ [ab.2])) at hw
      obtain ⟨ab,hab,hw'⟩ := List.mem_flatMap.mp hw
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw'
      obtain ⟨hL,hD⟩ := (ih ab.1).2 u hu
      have hs := originalOrderedSplit_preservesDegree d ab hab
      simp only [List.length_append,List.length_cons,List.length_nil,List.map_append,
        List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,add_zero,hL,hD]
      exact ⟨trivial,hs⟩


/-- Iterating the literal binary Leibniz rule keeps the original product
order of every operator factor in the same power. -/
private theorem originalOrderedCovariantPower_eval
    {D R : Type*} [Ring R] (slot : List D → R) (power : ℕ → List D → R)
    (hZero : ∀ d, power 0 d = match d with | [] => 1 | _ :: _ => 0)
    (hSucc : ∀ n d, power (n+1) d = ((parts d).map fun lr => power n lr.1 * slot lr.2).sum) :
    ∀ n d, power n d =
      ((originalCovariantPowerWords n d).map fun w => (w.map slot).prod).sum := by
  have flatSum (r : List (List D × List D))
      (f : (List D × List D) → List (List (List D))) (g : List (List D) → R) :
      ((r.flatMap f).map g).sum = (r.map fun x => ((f x).map g).sum).sum := by
    induction r with
    | nil => rfl
    | cons a as ih => simp [List.flatMap_cons,List.map_append,List.sum_append,ih]
  have sumMul (l : List (List (List D))) (g : List (List D) → R) (r : R) :
      (l.map g).sum * r = (l.map fun a => g a*r).sum := by
    induction l with
    | nil => simp
    | cons x xs ih => simp [add_mul,ih]
  intro n
  induction n with
  | zero =>
    intro d
    cases d with
    | nil => simp [hZero,originalCovariantPowerWords]
    | cons x d => simp [hZero,originalCovariantPowerWords]
  | succ n ih =>
    intro d
    rw [hSucc]
    change ((parts d).map fun lr => power n lr.1 * slot lr.2).sum =
      (((parts d).flatMap fun lr => (originalCovariantPowerWords n lr.1).map
        (fun w => w ++ [lr.2])).map fun w => (w.map slot).prod).sum
    rw [flatSum (parts d)
      (fun lr => (originalCovariantPowerWords n lr.1).map (fun w => w ++ [lr.2]))
      (fun w => (w.map slot).prod)]
    apply congrArg List.sum
    apply List.map_congr_left
    intro lr _
    rw [ih lr.1, sumMul (originalCovariantPowerWords n lr.1) (fun w => (w.map slot).prod)
      (slot lr.2), List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro w _
    simp only [Function.comp_apply,List.map_append,List.map_cons,List.map_nil,
      List.prod_append,List.prod_cons,List.prod_nil,mul_one]

end OrderedCovariantPowerWords


/-- Classify every factor of a positive native jet by its actual available
read. Exactly two quarters of reciprocal exponent are used by each word. -/
private theorem originalPositiveJet_wordGetsItsActualExponents
    {ι : Type*} [Fintype ι] (m : ℕ) (hm : 4 ≤ m) (j : ι → ℕ)
    (hpositive : 0 < ∑ i, j i) (horder : ∑ i, j i ≤ m) :
    ∃ grade : ι → ℕ, (∑ i, grade i) = 2 ∧
      (∀ i, grade i ≤ 2) ∧
      (∀ i, grade i = 0 → j i + 4 ≤ m + 1) ∧
      ∀ i, 0 < grade i → 0 < j i ∧ j i+1 ≤ m+1 := by
  classical
  let high := Finset.univ.filter fun i => m-2 ≤ j i
  obtain ⟨⟨u,hu⟩,hle⟩ := orderedPositiveJetFactorBounds m hm j hpositive horder
  have hiLe (i : ι) : j i ≤ m :=
    (Finset.single_le_sum (f := j) (fun k _ => Nat.zero_le (j k)) (Finset.mem_univ i)).trans horder
  have hHigh (i : ι) (hi : i ∈ high) : 0 < j i := by
    have h := (Finset.mem_filter.mp hi).2
    omega
  have hLow (i : ι) (hi : i ∉ high) : j i + 4 ≤ m+1 := by
    have h : ¬m-2 ≤ j i := fun hh => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hh⟩)
    omega
  by_cases htwo : high.card = 2
  · let grade (i : ι) := if i ∈ high then 1 else 0
    refine ⟨grade,?_,?_,?_,?_⟩
    · simpa only [grade,Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] using htwo
    · intro i; by_cases h : i ∈ high <;> simp [grade,h]
    · intro i hi
      apply hLow i
      intro hh
      simp [grade,hh] at hi
    · intro i hi
      have hh : i ∈ high := by by_contra hn; simp [grade,hn] at hi
      exact ⟨hHigh i hh,Nat.succ_le_succ (hiLe i)⟩
  · have hone : high.card ≤ 1 := by change high.card ≤ 2 at hle; omega
    obtain ⟨pivot,hp,hElse⟩ : ∃ pivot : ι, 0 < j pivot ∧ ∀ i ∈ high, i = pivot := by
      by_cases h : high.Nonempty
      · obtain ⟨i,hi⟩ := h
        refine ⟨i,hHigh i hi,fun k hk => ?_⟩
        exact (Finset.card_le_one_iff.mp hone) hk hi
      · exact ⟨u,hu,fun i hi => False.elim (h ⟨i,hi⟩)⟩
    let grade (i : ι) := if i = pivot then 2 else 0
    refine ⟨grade,?_,?_,?_,?_⟩
    · classical
      simp [grade]
    · intro i; by_cases h : i = pivot <;> simp [grade,h]
    · intro i hi
      apply hLow i
      intro hh
      simp [grade,hElse i hh] at hi
    · intro i hi
      have h : i = pivot := by by_contra hn; simp [grade,hn] at hi
      exact ⟨h ▸ hp,Nat.succ_le_succ (hiLe i)⟩


run_cmd Lean.logInfo "B1527:BEGIN:ORDINARY_POWER_SERIES:NOT_PASS"

section OrdinaryOperatorSeries

open scoped Nat

variable {X R : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedRing R] [NormedAlgebra ℝ R] [NormOneClass R] [CompleteSpace R]

/-- The ordinary derivatives of an actual noncommutative power have the
binomial estimate needed for the same factorial series. -/
private theorem originalNormIteratedDerivative_operatorPower
    (m : ℕ) (f : X → R) (hf : ContDiff ℝ ∞ f) (M : ℝ) (hM : 0 ≤ M)
    (hBound : ∀ j ≤ m, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ M) :
    ∀ (n j : ℕ), j ≤ m → ∀ x : X,
      ‖iteratedFDeriv ℝ j (fun y => f y ^ n) x‖ ≤ (n : ℝ)^j * M^n := by
  intro n
  induction n with
  | zero =>
    intro j _ x
    cases j with
    | zero => simp [norm_iteratedFDeriv_zero]
    | succ j => simp [iteratedFDeriv_const_of_ne]
  | succ n ih =>
    intro j hj x
    have hjSmooth : (j : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by simp
    have h := norm_iteratedFDeriv_mul_le (hf.pow n) hf x hjSmooth
    calc
      _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (fun y => f y ^ n) x‖ * ‖iteratedFDeriv ℝ (j-i) f x‖ := by
        simpa only [pow_succ] using h
      _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * ((n : ℝ)^i * M^n) * M := by
        apply Finset.sum_le_sum
        intro i hi
        have hiJ := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (ih i (hiJ.trans hj) x) (by positivity))
          (hBound (j-i) ((Nat.sub_le j i).trans hj) x) (by positivity) (by positivity)
      _ = ((n : ℝ)+1)^j * M^(n+1) := by
        rw [add_pow,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [one_pow,mul_one,pow_succ]
        ring
      _ = _ := by simp

end OrdinaryOperatorSeries


/-- The original chart coefficient has one compactly supported smooth
representative of its germ, so every required ordinary derivative is bounded. -/
private theorem originalOperatorChart_hasCompactSmoothGerm
    {X R : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup R] [NormedSpace ℝ R]
    (U : Set X) (hU : IsOpen U) (f : X → R) (hf : ContDiffOn ℝ ∞ f U)
    (x : X) (hx : x ∈ U) :
    ∃ (g : X → R) (V : Set X), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ Set.EqOn g f V := by
  classical
  have hSingleton : ({x} : Set X) ⊆ U := Set.singleton_subset_iff.mpr hx
  obtain ⟨W,hWo,hxW,hWU,hWc⟩ :=
    exists_open_between_and_isCompact_closure (isCompact_singleton (x := x)) hU hSingleton
  obtain ⟨V,hVo,hxV,hVW,hVc⟩ :=
    exists_open_between_and_isCompact_closure (isCompact_singleton (x := x)) hWo hxW
  obtain ⟨b,hb,_,hBSupp,hBOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hWo isClosed_closure hVW
  have hSupport : tsupport b ⊆ U := by
    rw [tsupport,hBSupp]
    exact hWU
  let g : X → R := fun y => if y ∈ U then b y • f y else 0
  refine ⟨g,V,hVo,hxV (by simp), (subset_closure.trans hVW).trans (subset_closure.trans hWU), ?_, ?_,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ U
    · have hl := hb.contDiffAt.smul ((hf y hy).contDiffAt (hU.mem_nhds hy))
      apply hl.congr_of_eventuallyEq
      filter_upwards [hU.mem_nhds hy] with z hz
      simp [g,hz]
    · have hy' : y ∉ tsupport b := fun h => hy (hSupport h)
      have hZero : g =ᶠ[𝓝 y] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy'] with z hz
        simp [g,hz]
      exact contDiffAt_const.congr_of_eventuallyEq hZero
  · apply hWc.of_isClosed_subset (isClosed_tsupport g)
    rw [tsupport]
    apply closure_minimal _ isClosed_closure
    intro y hy
    apply subset_closure
    rw [← hBSupp]
    by_contra hn
    exact hy (by simp [g, Function.notMem_support.mp hn])
  · intro y hy
    have hyU := (subset_closure.trans hVW).trans (subset_closure.trans hWU) hy
    have hOne := (hBOne y).mp (subset_closure hy)
    simp [g,hyU,hOne]


section SmoothChartSeries

open scoped Nat

variable {X V W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- A single summable uniform majorant for the ordinary derivatives up to
order m. It allows the real chart operator to act on the same series. -/
private def originalChartSeriesDominated (m : ℕ) (f : ℕ → X → V) : Prop :=
  (∀ n, ContDiff ℝ ∞ (f n)) ∧ ∃ a : ℕ → ℝ, Summable a ∧
    ∀ (j n : ℕ), j ≤ m → ∀ x, ‖iteratedFDeriv ℝ j (f n) x‖ ≤ a n

private theorem originalChartSeriesDominated_summable
    {m : ℕ} {f : ℕ → X → V} (hf : originalChartSeriesDominated m f) (x : X) :
    Summable (fun n => f n x) := by
  obtain ⟨a,ha,hA⟩ := hf.2
  apply Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ ha)
  intro n
  simpa only [norm_iteratedFDeriv_zero] using hA 0 n (Nat.zero_le _) x

private theorem originalChartSeriesDominated_add {m : ℕ} {f g : ℕ → X → V}
    (hf : originalChartSeriesDominated m f) (hg : originalChartSeriesDominated m g) :
    originalChartSeriesDominated m (fun n x => f n x + g n x) := by
  obtain ⟨a,ha,hA⟩ := hf.2
  obtain ⟨b,hb,hB⟩ := hg.2
  refine ⟨fun n => (hf.1 n).add (hg.1 n),fun n => a n+b n,ha.add hb,?_⟩
  intro j n hj x
  let H := fun n : ℕ => ((hf.1 n).of_le (by simp : (j : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω))).contDiffAt (x := x)
  let K := fun n : ℕ => ((hg.1 n).of_le (by simp : (j : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω))).contDiffAt (x := x)
  change ‖iteratedFDeriv ℝ j (f n + g n) x‖ ≤ _
  rw [iteratedFDeriv_add_apply (H n) (K n)]
  exact (norm_add_le _ _).trans (add_le_add (hA j n hj x) (hB j n hj x))

private theorem originalChartSeriesDominated_fderiv {m : ℕ} {f : ℕ → X → V}
    (hf : originalChartSeriesDominated (m+1) f) :
    originalChartSeriesDominated m (fun n => fderiv ℝ (f n)) ∧
    ∀ x, fderiv ℝ (fun z => ∑' n, f n z) x = ∑' n, fderiv ℝ (f n) x := by
  obtain ⟨a,ha,hA⟩ := hf.2
  have hSmooth (n : ℕ) : ContDiff ℝ ∞ (fderiv ℝ (f n)) :=
    (hf.1 n).fderiv_right (m := ∞) (by simp)
  refine ⟨⟨hSmooth,a,ha,fun j n hj x => ?_⟩,?_⟩
  · rw [norm_iteratedFDeriv_fderiv]
    exact hA (j+1) n (Nat.succ_le_succ hj) x
  · intro x
    apply fderiv_tsum_apply ha (fun n => (hf.1 n).differentiable (by simp)) _
      (originalChartSeriesDominated_summable hf (0 : X))
    intro n y
    simpa only [norm_iteratedFDeriv_one] using hA 1 n (by omega) y

private theorem originalChartSeriesDominated_apply {m : ℕ} {f : ℕ → X → V}
    (hf : originalChartSeriesDominated m f) (A : X → V →L[ℝ] W) (hA : ContDiff ℝ ∞ A)
    (C : ℝ) (hC : 0 ≤ C) (hBound : ∀ j ≤ m, ∀ x, ‖iteratedFDeriv ℝ j A x‖ ≤ C) :
    originalChartSeriesDominated m (fun n x => A x (f n x)) ∧
    ∀ x, A x (∑' n, f n x) = ∑' n, A x (f n x) := by
  obtain ⟨v,hv,hV⟩ := hf.2
  have hNonneg (n : ℕ) : 0 ≤ v n := (norm_nonneg _).trans (hV 0 n (Nat.zero_le _) 0)
  refine ⟨⟨fun n => hA.clm_apply (hf.1 n),fun n => C*(2 : ℝ)^m*v n,
    hv.mul_left _,?_⟩,?_⟩
  · intro j n hj x
    refine (norm_iteratedFDeriv_clm_apply hA (hf.1 n) x (by simp)).trans ?_
    calc
      _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * C * v n := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hBound i (hi'.trans hj) x) (by positivity))
          (hV (j-i) n ((Nat.sub_le j i).trans hj) x) (norm_nonneg _) (by positivity)
      _ = (2 : ℝ)^j * C * v n := by
        simp_rw [← Finset.sum_mul]
        have hbin : (∑ i ∈ Finset.range (j+1), (j.choose i : ℝ)) = (2 : ℝ)^j := by
          exact_mod_cast Nat.sum_range_choose j
        rw [hbin]
      _ ≤ C*(2 : ℝ)^m*v n := by
        rw [mul_comm C ((2 : ℝ)^m)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hC) (hNonneg n)
  · intro x
    exact ((A x).hasSum (originalChartSeriesDominated_summable hf x).hasSum).tsum_eq.symm


private theorem originalChartSeriesDominated_constLinear {m : ℕ} {f : ℕ → X → V}
    (hf : originalChartSeriesDominated m f) (L : V →L[ℝ] W) :
    originalChartSeriesDominated m (fun n x => L (f n x)) ∧
    ∀ x, L (∑' n, f n x) = ∑' n, L (f n x) := by
  apply originalChartSeriesDominated_apply hf (fun _ => L) contDiff_const ‖L‖ (norm_nonneg _)
  intro j _ x
  by_cases hj : j = 0
  · subst j; simp [norm_iteratedFDeriv_zero]
  · simp [iteratedFDeriv_const_of_ne hj]

private theorem originalChartSeriesDominated_sum
    {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → ℕ → X → V)
    (hf : ∀ i ∈ s, originalChartSeriesDominated m (f i)) :
    originalChartSeriesDominated m (fun n x => ∑ i ∈ s, f i n x) ∧
    ∀ x, (∑ i ∈ s, ∑' n, f i n x) = ∑' n, ∑ i ∈ s, f i n x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨⟨fun _ => contDiff_const,0,summable_zero,?_⟩,fun x => by simp⟩
    intro j n _ x
    simp only [Finset.sum_empty,Pi.zero_apply]
    by_cases hj : j = 0
    · subst j; simp [norm_iteratedFDeriv_zero]
    · simp [iteratedFDeriv_const_of_ne hj]
  | @insert i s hi ih =>
    have hF := hf i (Finset.mem_insert_self _ _)
    obtain ⟨hS,hComm⟩ := ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))
    refine ⟨?_,?_⟩
    · simpa only [Finset.sum_insert hi] using originalChartSeriesDominated_add hF hS
    · intro x
      simp only [Finset.sum_insert hi,hComm x]
      exact ((originalChartSeriesDominated_summable hF x).tsum_add
        (originalChartSeriesDominated_summable hS x)).symm

/-- A fixed first-order chart operator preserves the summable series at
one lower derivative order. This is the shape of the original End chart map. -/
private theorem originalSmoothSeries_linearChartStep
    {m : ℕ} {f : ℕ → X → V} (hf : originalChartSeriesDominated (m+1) f)
    {ι : Type*} [Fintype ι] (basis : ι → X) (principal : ι → V →L[ℝ] W)
    (B : X → V →L[ℝ] W) (hB : ContDiff ℝ ∞ B) (C : ℝ) (hC : 0 ≤ C)
    (hBound : ∀ j ≤ m, ∀ x, ‖iteratedFDeriv ℝ j B x‖ ≤ C) :
    let D := fun (g : X → V) x =>
      (∑ i, principal i (fderiv ℝ g x (basis i))) + B x (g x);
    originalChartSeriesDominated m (fun n => D (f n)) ∧
      ∀ x, D (fun y => ∑' n, f n y) x = ∑' n, D (f n) x := by
  obtain ⟨hd,hdEq⟩ := originalChartSeriesDominated_fderiv hf
  have hf' : originalChartSeriesDominated m f := by
    obtain ⟨b,hb,hbdd⟩ := hf.2
    exact ⟨hf.1,b,hb,fun j n hj x => hbdd j n (hj.trans (Nat.le_succ m)) x⟩
  obtain ⟨hBdom,hBEq⟩ := originalChartSeriesDominated_apply hf' B hB C hC hBound
  let P (i : ι) := (principal i).comp (ContinuousLinearMap.apply ℝ V (basis i))
  have hP (i : ι) := originalChartSeriesDominated_constLinear hd (P i)
  obtain ⟨hPdom,hPEq⟩ := originalChartSeriesDominated_sum (Finset.univ : Finset ι)
    (fun i n x => P i (fderiv ℝ (f n) x)) (fun i _ => (hP i).1)
  refine ⟨originalChartSeriesDominated_add hPdom hBdom,?_⟩
  intro x
  dsimp only
  change (∑ i, P i (fderiv ℝ (fun y => ∑' n, f n y) x)) + B x (∑' n, f n x) = _
  simp_rw [hdEq x,fun i => (hP i).2 x,hPEq x,hBEq x]
  exact ((originalChartSeriesDominated_summable hPdom x).tsum_add
    (originalChartSeriesDominated_summable hBdom x)).symm

end SmoothChartSeries


open scoped Nat in
/-- The actual factorial powers have one common summable derivative bound
through each prescribed finite ordinary jet order. -/
private theorem originalOperatorPowerSeries_isDominated
    {X R : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedRing R] [NormedAlgebra ℝ R] [NormOneClass R] [CompleteSpace R]
    (m : ℕ) (f : X → R) (hf : ContDiff ℝ ∞ f) (M : ℝ) (hM : 0 ≤ M)
    (hNorm : ∀ j ≤ m, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ M) :
    originalChartSeriesDominated m (fun n x => (n ! : ℝ)⁻¹ • f x^n) := by
  let b (j n : ℕ) := (n : ℝ)^j * M^n / (n ! : ℝ)
  let B (n : ℕ) := ∑ i ∈ Finset.range (m+1), b i n
  have hSum : Summable B := summable_sum (s := Finset.range (m+1)) (fun i _ => orderedJetFactorMajorantSummable i M hM)
  refine ⟨fun n => (hf.pow n).const_smul _,B,hSum,?_⟩
  intro j n hj x
  change ‖iteratedFDeriv ℝ j (fun x => (n ! : ℝ)⁻¹ • f x^n) x‖ ≤ B n
  rw [iteratedFDeriv_const_smul_apply' ((hf.pow n).of_le
    (by simp : (j : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω))).contDiffAt]
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (n ! : ℝ)⁻¹)]
  calc
    _ ≤ (n ! : ℝ)⁻¹ * ((n : ℝ)^j * M^n) :=
      mul_le_mul_of_nonneg_left
        (originalNormIteratedDerivative_operatorPower m f hf M hM hNorm n j hj x) (by positivity)
    _ = b j n := by simp [b,div_eq_mul_inv,mul_comm]
    _ ≤ B n := Finset.single_le_sum
      (f := fun k => b k n) (fun i _ => by dsimp [b]; positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))


run_cmd Lean.logInfo "B1527:BEGIN:ORIGINAL_END_CHART:NOT_PASS"

section OriginalEndChartSeries

universe u

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

private def originalMeasuredMatrixAct {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix κ ι ℝ) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ :=
  LinearMap.toContinuousLinearMap {
    toFun := FiniteIndexMatrixIBP.matrixAct M
    map_add' := by
      intro x y
      apply PiLp.ext
      intro j
      exact congrFun (Matrix.mulVec_add M (WithLp.ofLp x) (WithLp.ofLp y)) j
    map_smul' := by
      intro c x
      apply PiLp.ext
      intro j
      exact congrFun (Matrix.mulVec_smul M c (WithLp.ofLp x)) j }

private def originalMeasuredMatrixActL {ι κ : Type*} [Fintype ι] [Fintype κ] :
    (κ → ι → ℝ) →L[ℝ] (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) :=
  LinearMap.toContinuousLinearMap {
    toFun := originalMeasuredMatrixAct
    map_add' := by
      intro A B
      ext x j
      exact congrFun (Matrix.add_mulVec A B (WithLp.ofLp x)) j
    map_smul' := by
      intro c A
      ext x j
      exact congrFun (Matrix.smul_mulVec c A (WithLp.ofLp x)) j }

/-- On an actual End chart germ the original native coefficient operator
preserves the absolutely dominated ordinary operator series. -/
private theorem originalEndChartOperator_transportsItsSeriesGerm :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := S.bundle;
  let V := E.Fiber;
  letI : ∀ q : P, NormedAddCommGroup (V q) := fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : P, InnerProductSpace ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : P, NormedSpace ℝ (V q) := fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : P, FiniteDimensional ℂ (V q) := fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q;
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  let F := ASDWeightedGauge.EndModel;
  let b := ASDWeightedGauge.endCoefficientBasis;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let D := S.nativeEnd;
  let r := ASDWeightedGauge.endCoefficientDimension;
  let C := fun (p : ℕ) => EuclideanSpace ℝ (EndTensorChartWeakGreen.CoefficientIndex r p);
  ∀ (a : P) (m p : ℕ) (x : Model 4),
    x ∈ CovariantWeakSobolev.chartDomain (n := 4) F (V := ASDWeightedGauge.EndFiber E) a →
    ∀ f : ℕ → Model 4 → C p,
      originalChartSeriesDominated (m+1) f →
      let Dp := EndTensorChartWeakGreen.finiteChartOperator E H p g D.val b a;
      ∃ (V0 : Set (Model 4)) (next : ℕ → Model 4 → C (p+1)),
        IsOpen V0 ∧ x ∈ V0 ∧
        V0 ⊆ CovariantWeakSobolev.chartDomain (n := 4) F (V := ASDWeightedGauge.EndFiber E) a ∧
        originalChartSeriesDominated m next ∧
        (∀ n, Set.EqOn (next n) (Dp (f n)) V0) ∧
        ∀ z ∈ V0, Dp (fun y => ∑' n, f n y) z = ∑' n, next n z := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let V := E.Fiber
  letI : ∀ q : P, NormedAddCommGroup (V q) := fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  letI : ∀ q : P, InnerProductSpace ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : P, NormedSpace ℝ (V q) := fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  letI : ∀ q : P, FiniteDimensional ℂ (V q) := fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q
  let H := S.endGeometry
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  let F := ASDWeightedGauge.EndModel
  let b := ASDWeightedGauge.endCoefficientBasis
  let g := S.metricData.metric
  let Aref := S.reference.val.val
  let D := S.nativeEnd
  let r := ASDWeightedGauge.endCoefficientDimension
  let C := fun (p : ℕ) => EuclideanSpace ℝ (EndTensorChartWeakGreen.CoefficientIndex r p)
  intro a m p x hx f hf
  let U := CovariantWeakSobolev.chartDomain (n := 4) F (V := ASDWeightedGauge.EndFiber E) a
  let W : Model 4 → EndTensorChartWeakGreen.CoefficientIndex r (p+1) →
      EndTensorChartWeakGreen.CoefficientIndex r p → ℝ :=
    fun z => EndTensorChartWeakGreen.zeroOrderMatrix E H p g D.val b a z
  let B : Model 4 → C p →L[ℝ] C (p+1) := fun z => originalMeasuredMatrixActL (W z)
  let A (i : Fin 4) : C p →L[ℝ] C (p+1) :=
    originalMeasuredMatrixAct (EndTensorChartWeakGreen.principalMatrix r p i)
  let basis := EuclideanSpace.basisFun (Fin 4) ℝ
  have hU : IsOpen U := EndTensorChartWeakGreen.chartDomain_isOpen E H a
  have hW : ContDiffOn ℝ ∞ W U := by
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro j
    exact EndTensorChartWeakGreen.zeroOrderMatrix_contDiffOn E H Aref D p g b a i j
  have hB : ContDiffOn ℝ ∞ B U := by
    let T : (EndTensorChartWeakGreen.CoefficientIndex r (p+1) →
        EndTensorChartWeakGreen.CoefficientIndex r p → ℝ) →L[ℝ] (C p →L[ℝ] C (p+1)) :=
      originalMeasuredMatrixActL
    change ContDiffOn ℝ ∞ (T ∘ W) U
    exact T.contDiff.comp_contDiffOn hW
  obtain ⟨B',V0,hVo,hxV,hVU,hB',hs,hEq⟩ := originalOperatorChart_hasCompactSmoothGerm U hU B hB x hx
  obtain ⟨M,hM,hBound⟩ := hs.exists_bound_iteratedFDeriv hB' m
  let L := fun (u : Model 4 → C p) z => (∑ i, A i (fderiv ℝ u z (basis i))) + B' z (u z)
  obtain ⟨hL,hSum⟩ := originalSmoothSeries_linearChartStep hf basis A B' hB' M hM hBound
  have hSame (u : Model 4 → C p) (z : Model 4) (hz : z ∈ V0) :
      L u z = EndTensorChartWeakGreen.finiteChartOperator E H p g D.val b a u z := by
    change _ = FiniteIndexMatrixIBP.localOperator
      (fun i _ => EndTensorChartWeakGreen.principalMatrix r p i) W u z
    rw [FiniteIndexMatrixIBP.localOperator_value]
    change (∑ i, A i (fderiv ℝ u z (basis i))) + B' z (u z) = _
    rw [hEq hz]
    rfl
  refine ⟨V0,fun n => L (f n),hVo,hxV,hVU,hL,fun n z hz => hSame (f n) z hz,?_⟩
  intro z hz
  rw [← hSame _ z hz]
  exact hSum z

/-- A localized power series in the literal zero-order End array has that
same series at each of the original ordered native covariant jet orders. -/
private theorem originalEndChartSeries_hasItsLiteralNativeJetSums :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := S.bundle;
  let V := E.Fiber;
  letI : ∀ q : P, NormedAddCommGroup (V q) := fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : P, InnerProductSpace ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : P, NormedSpace ℝ (V q) := fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : P, FiniteDimensional ℂ (V q) := fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q;
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  let F := ASDWeightedGauge.EndModel;
  let b := ASDWeightedGauge.endCoefficientBasis;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let D := S.nativeEnd;
  let r := ASDWeightedGauge.endCoefficientDimension;
  let C := fun (p : ℕ) => EuclideanSpace ℝ (EndTensorChartWeakGreen.CoefficientIndex r p);
  let T := CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E);
  ∀ (a : P) (m : ℕ) (x : Model 4) (U : Set (Model 4)),
    IsOpen U → x ∈ U → U ⊆ CovariantWeakSobolev.chartDomain
      (n := 4) F (V := ASDWeightedGauge.EndFiber E) a →
    ∀ (p : ℕ) (v : ℕ → T p) (total : T p)
      (hv : ∀ n, CovariantSobolev.SmoothTensor F (v n)) (ht : CovariantSobolev.SmoothTensor F total),
    ∀ f : ℕ → Model 4 → C p,
      originalChartSeriesDominated m f →
      (∀ n, Set.EqOn (f n) (EndTensorChartWeakGreen.tensorCoefficientArray E H b (v n) a) U) →
      Set.EqOn (fun z => ∑' n, f n z) (EndTensorChartWeakGreen.tensorCoefficientArray E H b total a) U →
      ∀ j ≤ m,
        HasSum (fun n => EndTensorChartWeakGreen.tensorCoefficientArray E H b
          (EndHigherCovariantJets.smoothEndJetTensor E H g Aref D (v n) (hv n) j) a x)
          (EndTensorChartWeakGreen.tensorCoefficientArray E H b
            (EndHigherCovariantJets.smoothEndJetTensor E H g Aref D total ht j) a x) := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let V := E.Fiber
  letI : ∀ q : P, NormedAddCommGroup (V q) := fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  letI : ∀ q : P, InnerProductSpace ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : P, NormedSpace ℝ (V q) := fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  letI : ∀ q : P, FiniteDimensional ℂ (V q) := fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q
  let H := S.endGeometry
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  let F := ASDWeightedGauge.EndModel
  let b := ASDWeightedGauge.endCoefficientBasis
  let g := S.metricData.metric
  let Aref := S.reference.val.val
  let D := S.nativeEnd
  let r := ASDWeightedGauge.endCoefficientDimension
  let C := fun (p : ℕ) => EuclideanSpace ℝ (EndTensorChartWeakGreen.CoefficientIndex r p)
  intro a m x U hU hx hDomain
  let T := CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E)
  intro p v total hv ht f hf hF hTotal
  let d := fun j => CovariantSobolev.tensorRank p j
  let U0 := CovariantWeakSobolev.chartDomain (n := 4) F (V := ASDWeightedGauge.EndFiber E) a
  let tf (n j : ℕ) : T (d j) := EndHigherCovariantJets.smoothEndJetTensor E H g Aref D (v n) (hv n) j
  let tfTotal (j : ℕ) : T (d j) := EndHigherCovariantJets.smoothEndJetTensor E H g Aref D total ht j
  let R {i : ℕ} (s : T i) : Model 4 → C i := EndTensorChartWeakGreen.tensorCoefficientArray E H b s a
  let Op (k : ℕ) := EndTensorChartWeakGreen.finiteChartOperator E H k g D.val b a
  have hNext {s : T p} (hs : CovariantSobolev.SmoothTensor F s) (j : ℕ) (y : Model 4) (hy : y ∈ U0) :
      Op (d j) (R (EndHigherCovariantJets.smoothEndJetTensor E H g Aref D s hs j)) y =
        R (EndHigherCovariantJets.smoothEndJetTensor E H g Aref D s hs (j+1)) y := by
    rw [EndHigherCovariantJets.smoothEndJetTensor_succ E H g Aref D s hs j]
    exact EndTensorChartWeakGreen.finiteChartOperator_eq_endFirstTensor_array E H g Aref D b
      (EndHigherCovariantJets.smoothEndJetTensor E H g Aref D s hs j)
      (EndHigherCovariantJets.smoothEndJetTensor_smooth E H g Aref D s hs j) a y hy
  have hCongr (i : ℕ) (a b : Model 4 → C i) (W : Set (Model 4)) (hW : IsOpen W)
      (hEq : Set.EqOn a b W) (y : Model 4) (hy : y ∈ W) : Op i a y = Op i b y := by
    have hh : a =ᶠ[𝓝 y] b := by
      filter_upwards [hW.mem_nhds hy] with z hz using hEq hz
    have hd : fderiv ℝ a y = fderiv ℝ b y := hh.fderiv_eq
    have he : a y = b y := hEq hy
    change FiniteIndexMatrixIBP.localOperator _ _ a y = FiniteIndexMatrixIBP.localOperator _ _ b y
    simp only [FiniteIndexMatrixIBP.localOperator_value,hd,he]
  have hL (j : ℕ) (hj : j ≤ m) : ∃ (W : Set (Model 4)) (e : ℕ → Model 4 → C (d j)),
      IsOpen W ∧ x ∈ W ∧ W ⊆ U0 ∧ originalChartSeriesDominated (m-j) e ∧
      (∀ n, Set.EqOn (e n) (R (tf n j)) W) ∧
      Set.EqOn (fun z => ∑' n, e n z) (R (tfTotal j)) W := by
    induction j with
    | zero =>
      simpa only [d,CovariantSobolev.tensorRank,Nat.add_zero,Nat.sub_zero,tf,tfTotal,
        EndHigherCovariantJets.smoothEndJetTensor_zero] using
        (show ∃ (W : Set (Model 4)) (p0 : ℕ → Model 4 → C p),
          IsOpen W ∧ x ∈ W ∧ W ⊆ U0 ∧ originalChartSeriesDominated m p0 ∧
          (∀ n, Set.EqOn (p0 n) (R (v n)) W) ∧ Set.EqOn (fun z => ∑' n, p0 n z) (R total) W
          from ⟨U,f,hU,hx,hDomain,hf,hF,hTotal⟩)
    | succ j ih =>
      obtain ⟨W,e,hWo,hxW,hW,hE,hTerms,hSum⟩ := ih (by omega)
      have hOrd : m-j = m-(j+1)+1 := by omega
      rw [hOrd] at hE
      obtain ⟨V0,next,hVo,hxV,hV,hNextDom,hTerms',hSum'⟩ :=
        originalEndChartOperator_transportsItsSeriesGerm S a (m-(j+1)) (d j) x (hW hxW) e hE
      refine ⟨W ∩ V0,next,hWo.inter hVo,⟨hxW,hxV⟩,?_,hNextDom,?_,?_⟩
      · exact inter_subset_left.trans hW
      · intro n y hy
        calc
          next n y = Op (d j) (e n) y := hTerms' n hy.2
          _ = Op (d j) (R (tf n j)) y := hCongr _ _ _ W hWo (hTerms n) y hy.1
          _ = R (tf n (j+1)) y := hNext (hv n) j y (hW hy.1)
      · intro y hy
        calc
          _ = Op (d j) (fun z => ∑' n, e n z) y := (hSum' y hy.2).symm
          _ = Op (d j) (R (tfTotal j)) y := hCongr _ _ _ W hWo hSum y hy.1
          _ = _ := hNext ht j y (hW hy.1)
  intro j hj
  obtain ⟨W,e,_,hxW,_,he,hje,hJ⟩ := hL j hj
  have hSum := (originalChartSeriesDominated_summable he x).hasSum
  have hValue : (∑' n, e n x) = R (tfTotal j) x := hJ hxW
  have hTerms : (fun n => e n x) = fun n => R (tf n j) x := funext fun n => hje n hxW
  rwa [hValue,hTerms] at hSum

end OriginalEndChartSeries


section OriginalEndLiteralZeroOperatorCoordinates

private abbrev OriginalEndOperator := SU2Model →L[ℂ] SU2Model
private abbrev OriginalEndZeroChartArray (r : ℕ) :=
  EuclideanSpace ℝ (EndTensorChartWeakGreen.CoefficientIndex r 0)

/-- The exact rank-zero chart coefficient array is a fixed bounded real
linear encoding of the same original complex operator. -/
private def originalEndZeroChart_encode {r : ℕ}
    (b : Module.Basis (Fin r) ℝ ASDWeightedGauge.EndModel) :
    OriginalEndOperator →L[ℝ] OriginalEndZeroChartArray r := by
  let L := (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).symm.toContinuousLinearMap.restrictScalars ℝ
  exact LinearMap.toContinuousLinearMap {
    toFun := fun A => WithLp.toLp 2 (fun i => b.repr (L A) i.2)
    map_add' := by
      intro A B
      apply PiLp.ext
      intro i
      change b.repr (L (A+B)) i.2 = b.repr (L A) i.2 + b.repr (L B) i.2
      rw [map_add,map_add,Finsupp.add_apply]
    map_smul' := by
      intro c A
      apply PiLp.ext
      intro i
      change b.repr (L (c • A)) i.2 = c * b.repr (L A) i.2
      rw [map_smul,map_smul,Finsupp.smul_apply,smul_eq_mul] }

private def originalEndZeroChart_decode {r : ℕ}
    (b : Module.Basis (Fin r) ℝ ASDWeightedGauge.EndModel) :
    OriginalEndZeroChartArray r →L[ℝ] OriginalEndOperator := by
  let L := (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).toContinuousLinearMap.restrictScalars ℝ
  let I : Fin 0 → Fin 4 := Fin.elim0
  let map : OriginalEndZeroChartArray r →ₗ[ℝ] (Fin r → ℝ) :=
    { toFun := fun a i => a (I,i)
      map_add' := by intro x y; rfl
      map_smul' := by intro c x; rfl }
  exact L.toContinuousLinearMap.comp (b.equivFun.symm.toLinearMap.comp map).toContinuousLinearMap

private theorem originalEndZeroChart_decode_encode {r : ℕ}
    (b : Module.Basis (Fin r) ℝ ASDWeightedGauge.EndModel) (A : OriginalEndOperator) :
    originalEndZeroChart_decode b (originalEndZeroChart_encode b A) = A := by
  let L := (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).toContinuousLinearMap.restrictScalars ℝ
  let R := ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model
  change R (b.equivFun.symm (fun i => b.repr (R.symm A) i)) = A
  have hB : (fun i => b.repr (R.symm A) i) = b.equivFun (R.symm A) := rfl
  rw [hB,b.equivFun.symm_apply_apply,R.apply_symm_apply]

private theorem originalEndZeroChart_encode_decode {r : ℕ}
    (b : Module.Basis (Fin r) ℝ ASDWeightedGauge.EndModel) (a : OriginalEndZeroChartArray r) :
    originalEndZeroChart_encode b (originalEndZeroChart_decode b a) = a := by
  let L := (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).toContinuousLinearMap.restrictScalars ℝ
  let I : Fin 0 → Fin 4 := Fin.elim0
  let coord := fun i : Fin r => a (I,i)
  apply PiLp.ext
  intro i
  let R := ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model
  change (b.repr (R.symm (R (b.equivFun.symm coord)))) i.2 = a i
  rw [R.symm_apply_apply]
  have hg := congrFun (b.equivFun.apply_symm_apply coord) i.2
  change b.repr (b.equivFun.symm coord) i.2 = a (I,i.2) at hg
  refine hg.trans (congrArg a ?_)
  exact Prod.ext (Subsingleton.elim _ _) rfl

end OriginalEndLiteralZeroOperatorCoordinates


section ActualEndExponentialChartSum

open scoped Nat
universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

/-- This is the pointwise series for the same native End jets of the
physical exponential. The input powers are the same smooth End tensors. -/
theorem originalEndExponential_atEachNativeJet_isItsPowerSeries :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := S.bundle;
  let V := E.Fiber;
  letI : ∀ q : P, NormedAddCommGroup (V q) := fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : P, InnerProductSpace ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : P, NormedSpace ℝ (V q) := fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : P, FiniteDimensional ℂ (V q) := fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q;
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  let F := ASDWeightedGauge.EndModel;
  let b := ASDWeightedGauge.endCoefficientBasis;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let D := S.nativeEnd;
  let r := ASDWeightedGauge.endCoefficientDimension;
  let C := fun (p : ℕ) => EuclideanSpace ℝ (EndTensorChartWeakGreen.CoefficientIndex r p);
  let T := CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E);
  ∀ (zeta : T 0) (hzeta : CovariantSobolev.SmoothTensor F zeta)
    (term : ℕ → T 0) (total : T 0)
    (hTerm : ∀ n, CovariantSobolev.SmoothTensor F (term n))
    (hTotal : CovariantSobolev.SmoothTensor F total),
    (∀ n q, ASDAdjoint.FrobeniusEnd.toEnd _ (term n q 0) =
      (n ! : ℝ)⁻¹ • ASDAdjoint.FrobeniusEnd.toEnd _ (zeta q 0)^n) →
    (∀ q, ASDAdjoint.FrobeniusEnd.toEnd _ (total q 0) =
      NormedSpace.exp (ASDAdjoint.FrobeniusEnd.toEnd _ (zeta q 0))) →
    ∀ (a : P) (x : Model 4),
      x ∈ CovariantWeakSobolev.chartDomain (n := 4) F (V := ASDWeightedGauge.EndFiber E) a →
      ∀ j : ℕ,
        HasSum (fun n => EndTensorChartWeakGreen.tensorCoefficientArray E H b
          (EndHigherCovariantJets.smoothEndJetTensor E H g Aref D (term n) (hTerm n) j) a x)
          (EndTensorChartWeakGreen.tensorCoefficientArray E H b
            (EndHigherCovariantJets.smoothEndJetTensor E H g Aref D total hTotal j) a x) := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let V := E.Fiber
  letI : ∀ q : P, NormedAddCommGroup (V q) := fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  letI : ∀ q : P, InnerProductSpace ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : P, NormedSpace ℝ (V q) := fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  letI : ∀ q : P, FiniteDimensional ℂ (V q) := fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q
  let H := S.endGeometry
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  let F := ASDWeightedGauge.EndModel
  let b := ASDWeightedGauge.endCoefficientBasis
  let g := S.metricData.metric
  let Aref := S.reference.val.val
  let D := S.nativeEnd
  let r := ASDWeightedGauge.endCoefficientDimension
  let C := fun (p : ℕ) => EuclideanSpace ℝ (EndTensorChartWeakGreen.CoefficientIndex r p)
  let T := CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E)
  intro zeta hzeta term total hTerm hTotal ht hZ a x hx j
  let U0 := CovariantWeakSobolev.chartDomain (n := 4) F (V := ASDWeightedGauge.EndFiber E) a
  let R0 (v : T 0) := EndTensorChartWeakGreen.tensorCoefficientArray E H b v a
  let code := originalEndZeroChart_encode b
  let read := originalEndZeroChart_decode b
  let c := extChartAt (𝓡 4) a
  let M (v : T 0) (y : Model 4) := read (R0 v y)
  letI : NormedAlgebra ℝ OriginalEndOperator := NormedAlgebra.restrictScalars ℝ ℂ _
  letI : NormedAlgebra ℚ OriginalEndOperator := NormedAlgebra.restrictScalars ℚ ℂ _
  have hU : IsOpen U0 := EndTensorChartWeakGreen.chartDomain_isOpen E H a
  have hM : ContDiffOn ℝ ∞ (M zeta) U0 :=
    read.contDiff.comp_contDiffOn (EndTensorChartWeakGreen.tensorCoefficientArray_contDiffOn E H b zeta hzeta a)
  have hModel (v : T 0) (y : Model 4) (hy : y ∈ U0) :
      M v y = (H.unitaryFrame a (c.symm y) hy.2).conjStarAlgEquiv
        (ASDAdjoint.FrobeniusEnd.toEnd _ (v (c.symm y) 0)) := by
    let q := c.symm y
    let e := trivializationAt F (ASDWeightedGauge.EndFiber E) a
    let W := H.unitaryFrame a q hy.2
    have hF : ASDAdjoint.FrobeniusEnd.toEnd _ (e.continuousLinearEquivAt ℝ q hy.2 (v q 0)) =
        W.conjStarAlgEquiv (ASDAdjoint.FrobeniusEnd.toEnd _ (v q 0)) := by
      rw [H.frame_conjugation]
      ext w
      rfl
    have hA : R0 v y = code (ASDAdjoint.FrobeniusEnd.toEnd _
        (e.continuousLinearEquivAt ℝ q hy.2 (v q 0))) := by
      apply PiLp.ext
      intro i
      change b.repr ((e (⟨q,v q (fun k => chartFrame a y (i.1 k))⟩ :
        TotalSpace F (ASDWeightedGauge.EndFiber E))).2) i.2 = _
      rw [show (fun k : Fin 0 => chartFrame a y (i.1 k)) = 0 from Subsingleton.elim _ _]
      change b.repr _ i.2 = b.repr (e.continuousLinearEquivAt ℝ q hy.2 (v q 0)) i.2
      have hq : q ∈ e.baseSet := hy.2
      have hv : e.continuousLinearEquivAt ℝ q hq (v q 0) = (e ⟨q,v q 0⟩).2 :=
        congrFun (e.coe_continuousLinearEquivAt_eq (R := ℝ) hq) _ |>.trans
          (e.continuousLinearMapAt_apply_of_mem ℝ hq _)
      exact congrArg (fun x => b.repr x i.2) hv.symm
    change read (R0 v y) = _
    rw [hA,show ∀ A : OriginalEndOperator, read (code A) = A from originalEndZeroChart_decode_encode b]
    exact hF
  obtain ⟨f,V0,hVo,hxV,hVU,hF,hFcomp,hFval⟩ :=
    originalOperatorChart_hasCompactSmoothGerm U0 hU (M zeta) hM x hx
  obtain ⟨B,hB,hBound⟩ := hFcomp.exists_bound_iteratedFDeriv hF j
  let seq (n : ℕ) (y : Model 4) := (n ! : ℝ)⁻¹ • f y^n
  have hDom : originalChartSeriesDominated j seq := originalOperatorPowerSeries_isDominated j f hF B hB hBound
  have hTransfer := originalChartSeriesDominated_constLinear hDom code
  apply originalEndChartSeries_hasItsLiteralNativeJetSums S a j x V0 hVo hxV hVU 0
    term total hTerm hTotal (fun n y => code (seq n y)) hTransfer.1 _ _ j le_rfl
  · intro n y hy
    have hh := hVU hy
    have hy' := hFval hy
    change code ((n ! : ℝ)⁻¹ • f y^n) = R0 (term n) y
    rw [← originalEndZeroChart_encode_decode b (R0 (term n) y)]
    apply congrArg code
    change _ = M (term n) y
    let q := c.symm y
    have hq : q ∈ (trivializationAt F (ASDWeightedGauge.EndFiber E) a).baseSet := hh.2
    let W := H.unitaryFrame a q hq
    let U := W.conjStarAlgEquiv
    let D0 := ASDAdjoint.FrobeniusEnd.toEnd (V q) (zeta q 0)
    have hLeft : f y = U D0 := (hFval hy).trans (hModel zeta y hh)
    have hRight : M (term n) y = U ((n ! : ℝ)⁻¹ • D0^n) := by
      calc
        _ = U (ASDAdjoint.FrobeniusEnd.toEnd (V q) (term n q 0)) := hModel (term n) y hh
        _ = _ := congrArg U (ht n q)
    rw [hLeft,hRight]
    have hSmul : U ((n ! : ℝ)⁻¹ • D0 ^ n) = (n ! : ℝ)⁻¹ • U (D0 ^ n) := by
      apply ContinuousLinearMap.ext
      intro w
      change W ((n ! : ℝ)⁻¹ • (D0 ^ n) (W.symm w)) = (n ! : ℝ)⁻¹ • W ((D0 ^ n) (W.symm w))
      exact (W.toLinearEquiv.toLinearMap.restrictScalars ℝ).map_smul _ _
    rw [hSmul,map_pow]
  · intro y hy
    have hh := hVU hy
    change (∑' n, code (seq n y)) = R0 total y
    rw [← hTransfer.2 y]
    rw [← originalEndZeroChart_encode_decode b (R0 total y)]
    apply congrArg code
    change _ = M total y
    have hExp : (∑' n, seq n y) = NormedSpace.exp (f y) :=
      (congrFun (NormedSpace.exp_eq_tsum ℝ) (f y)).symm
    rw [hExp]
    let q := c.symm y
    have hq : q ∈ (trivializationAt F (ASDWeightedGauge.EndFiber E) a).baseSet := hh.2
    let W := H.unitaryFrame a q hq
    let U := W.conjStarAlgEquiv
    let D0 := ASDAdjoint.FrobeniusEnd.toEnd (V q) (zeta q 0)
    have hLeft : f y = U D0 := (hFval hy).trans (hModel zeta y hh)
    have hRight : M total y = U (NormedSpace.exp D0) := by
      calc
        _ = U (ASDAdjoint.FrobeniusEnd.toEnd (V q) (total q 0)) := hModel total y hh
        _ = _ := congrArg U (hZ q)
    rw [hLeft,hRight]
    letI : NormedAlgebra ℚ (V q →L[ℂ] V q) := NormedAlgebra.restrictScalars ℚ ℂ _
    exact (originalOperatorExponential_conj W.toContinuousLinearEquiv D0).symm

end ActualEndExponentialChartSum


run_cmd Lean.logInfo "B1527:BEGIN:ORIGINAL_WEAK_TRANSPORT:NOT_PASS"

/-- Changing the smooth connection in the literal weak chart formula changes
only its prescribed zero-order coefficient. -/
private theorem originalWeakFirstJet_transportsSameConnectionDifference
    {M F : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle ∞ F V (𝓡 4)]
    {r : ℕ} (b : Module.Basis (Fin r) ℝ F)
    (g : SmoothMetric (n := 4) M) (A B : CovariantDerivative (𝓡 4) F V)
    (a : CovariantSobolev.Tensor (n := 4) (V := V) 0)
    (da db : CovariantSobolev.Tensor (n := 4) (V := V) 1)
    (hA : CovariantWeakSobolev.WeakCovariantDerivative F g A b a da)
    (hCont : ∀ q i l j, ContinuousOn
      (fun z => CovariantWeakSobolev.connectionCoefficient F B b q i l j z -
        CovariantWeakSobolev.connectionCoefficient F A b q i l j z)
      (CovariantWeakSobolev.chartDomain (n := 4) F (V := V) q))
    (hDiff : ∀ q i (d : Fin 0 → Fin 4) l, Set.EqOn
      (CovariantWeakSobolev.tensorCoefficient F b db q (Fin.cons i d) l)
      (fun z => CovariantWeakSobolev.tensorCoefficient F b da q (Fin.cons i d) l z +
        ∑ j, (CovariantWeakSobolev.connectionCoefficient F B b q i l j z -
          CovariantWeakSobolev.connectionCoefficient F A b q i l j z) *
            CovariantWeakSobolev.tensorCoefficient F b a q d j z)
      (CovariantWeakSobolev.chartDomain (n := 4) F (V := V) q)) :
    CovariantWeakSobolev.WeakCovariantDerivative F g B b a db := by
  classical
  refine ⟨hA.1,?_,?_⟩
  · intro q d l C hC hCU
    let e : Fin 0 → Fin 4 := fun j => d j.succ
    have hd : Fin.cons (d 0) e = d := Fin.cons_self_tail d
    have hMem (j : Fin r) : MemLp
        (fun z => (CovariantWeakSobolev.connectionCoefficient F B b q (d 0) l j z -
          CovariantWeakSobolev.connectionCoefficient F A b q (d 0) l j z) *
          CovariantWeakSobolev.tensorCoefficient F b a q e j z) 2 (volume.restrict C) := by
      let κ := fun z => CovariantWeakSobolev.connectionCoefficient F B b q (d 0) l j z -
        CovariantWeakSobolev.connectionCoefficient F A b q (d 0) l j z
      let v := CovariantWeakSobolev.tensorCoefficient F b a q e j
      have hk : ContinuousOn κ C := (hCont q (d 0) l j).mono hCU
      have hv : MemLp v 2 (volume.restrict C) := hA.1 q e j C hC hCU
      obtain ⟨K,hK⟩ := hC.exists_bound_of_continuousOn hk
      apply hv.of_le_mul ((hk.aestronglyMeasurable hC.measurableSet).mul hv.aestronglyMeasurable)
      filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
      change ‖κ z * v z‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hK z hz) (norm_nonneg _)
    have hSum : MemLp (fun z => ∑ j, (CovariantWeakSobolev.connectionCoefficient F B b q (d 0) l j z -
        CovariantWeakSobolev.connectionCoefficient F A b q (d 0) l j z) *
          CovariantWeakSobolev.tensorCoefficient F b a q e j z) 2 (volume.restrict C) :=
      memLp_finsetSum Finset.univ (fun j _ => hMem j)
    let f := CovariantWeakSobolev.tensorCoefficient F b da q d l
    let g := fun z => ∑ j, (CovariantWeakSobolev.connectionCoefficient F B b q (d 0) l j z -
      CovariantWeakSobolev.connectionCoefficient F A b q (d 0) l j z) *
        CovariantWeakSobolev.tensorCoefficient F b a q e j z
    have hLp : MemLp (f + g) 2 (volume.restrict C) := (hA.2.1 q d l C hC hCU).add hSum
    have heq : (f + g) =ᵐ[volume.restrict C] CovariantWeakSobolev.tensorCoefficient F b db q d l := by
      filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
      simpa only [f,g,Pi.add_apply,hd] using (hDiff q (d 0) e l (hCU hz)).symm
    exact (memLp_congr_ae heq).mp hLp
  · intro q i d l test hSmooth hCompact hSupp
    rw [← hA.2.2 q i d l test hSmooth hCompact hSupp]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ CovariantWeakSobolev.chartDomain (n := 4) F (V := V) q
    · have he : (Fin.cons (α := fun _ => Fin 4) i d : Fin 1 → Fin 4) =
        Fin.cases (motive := fun _ => Fin 4) i d := rfl
      rw [CovariantWeakSobolev.weakPartialCoefficient,CovariantWeakSobolev.weakPartialCoefficient,
        ← he,hDiff q i d l hz]
      simp only [sub_mul,Finset.sum_sub_distrib,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
      ring
    · have htest : test z = 0 := Function.notMem_support.mp
        (fun h => hz (hSupp (subset_closure h)))
      simp [htest]

end PhysicalNativeChartExponentialSeries

section PhysicalSignedStableProducts

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 120000

run_cmd Lean.logInfo "B1527:BEGIN:COMPACT_OPEN_LIMITS:NOT_PASS"

section ActualAdjointJointLimit

universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

open private trace_conjugation from KnotHolonomy.ProofExecution20261113.EndTensorBorelReadout

/-- Uniform convergence in the actual fibre norm lifts to the joint limit in
one original bundle chart, with the base point varying. -/
private theorem originalAdjointSections_jointLimit_fromPhysicalUniform :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := S.bundle;
  let V := E.Fiber;
  letI : ∀ q : P, NormedAddCommGroup (V q) := fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : P, InnerProductSpace ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : P, NormedSpace ℝ (V q) := fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : P, FiniteDimensional ℂ (V q) := fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q;
  let J := S.adjoint;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  let F := ASDAdjoint.AdjointModel;
  let W := ASDAdjoint.Fiber E;
  ∀ (ξn : ℕ → ASDAdjoint.Section E) (ξ : ASDAdjoint.Section E),
    Continuous (fun q : P => (⟨q,ξ q⟩ : TotalSpace F W)) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ q : P, ‖ξn n q - ξ q‖ < ε) →
    ∀ q : P, Tendsto (fun nx : ℕ × P => (⟨nx.2,ξn nx.1 nx.2⟩ : TotalSpace F W))
      (atTop ×ˢ 𝓝 q) (𝓝 (⟨q,ξ q⟩ : TotalSpace F W)) := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let V := E.Fiber
  letI : ∀ q : P, NormedAddCommGroup (V q) := fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  letI : ∀ q : P, InnerProductSpace ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : P, NormedSpace ℝ (V q) := fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  letI : ∀ q : P, FiniteDimensional ℂ (V q) := fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q
  let J := S.adjoint
  letI := J.fiberBundle
  letI := J.vectorBundle
  let F := ASDAdjoint.AdjointModel
  let W := ASDAdjoint.Fiber E
  intro ξn ξ hξ hUniform q
  let e := trivializationAt F W q
  let z : TotalSpace F W := ⟨q,ξ q⟩
  let fn : ℕ × P → TotalSpace F W := fun nx => ⟨nx.2,ξn nx.1 nx.2⟩
  have hq : q ∈ e.baseSet := mem_baseSet_trivializationAt F W q
  have hz : z ∈ e.source := e.mem_source.mpr hq
  have hNorm (x : P) (hx : x ∈ e.baseSet) (T : W x) :
      ‖e.continuousLinearMapAt ℝ x T‖ = ‖T‖ := by
    have hMap : e.continuousLinearMapAt ℝ x T = e.continuousLinearEquivAt ℝ x hx T :=
      (congrFun (e.coe_continuousLinearEquivAt_eq (R := ℝ) hx) T).symm
    rw [hMap]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [ASDAdjoint.AdjointFiber.norm_sq_trace, ASDAdjoint.AdjointFiber.norm_sq_trace,
      J.frame_conjugation q x hx T]
    change (1 / 2 : ℝ) * (LinearMap.trace ℂ SU2Model
      ((((J.unitaryFrame q x hx).conjStarAlgEquiv (ASDAdjoint.AdjointFiber.toEnd (V x) T)).adjoint.comp
        ((J.unitaryFrame q x hx).conjStarAlgEquiv (ASDAdjoint.AdjointFiber.toEnd (V x) T))).toLinearMap)).re = _
    rw [trace_conjugation E (J.unitaryFrame q x hx) _]
  have hfst : Tendsto (Prod.snd : ℕ × P → P) (atTop ×ˢ 𝓝 q) (𝓝 q) := tendsto_snd
  apply (e.tendsto_nhds_iff hz).mpr
  refine ⟨hfst,?_⟩
  let coord (x : P) := (e (⟨x,ξ x⟩ : TotalSpace F W)).2
  have hCoord : ContinuousAt coord q := by
    have hE : ContinuousAt (fun y : TotalSpace F W => (e y).2) z := (e.continuousAt hz).snd
    have hS : ContinuousAt (fun x : P => (⟨x,ξ x⟩ : TotalSpace F W)) q := hξ.continuousAt
    change Tendsto ((fun y : TotalSpace F W => (e y).2) ∘
      (fun x : P => (⟨x,ξ x⟩ : TotalSpace F W))) (𝓝 q) (𝓝 (e z).2)
    have hEt : Tendsto (fun y : TotalSpace F W => (e y).2) (𝓝 z) (𝓝 (e z).2) := hE
    have hSt : Tendsto (fun x : P => (⟨x,ξ x⟩ : TotalSpace F W)) (𝓝 q) (𝓝 z) := hS
    exact hEt.comp hSt
  have hDiff : Tendsto (fun nx => (e (fn nx)).2 - coord nx.2) (atTop ×ˢ 𝓝 q) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(hUniform ε hε).prod_mk (e.open_baseSet.mem_nhds hq)] with nx hx
    change dist ((e (fn nx)).2 - coord nx.2) 0 < ε
    rw [dist_zero_right]
    have hn : ‖ξn nx.1 nx.2 - ξ nx.2‖ < ε := hx.1 nx.2
    have hRead : (e (fn nx)).2 - coord nx.2 =
        e.continuousLinearMapAt ℝ nx.2 (ξn nx.1 nx.2 - ξ nx.2) := by
      dsimp only [fn,coord]
      rw [map_sub,e.continuousLinearMapAt_apply_of_mem ℝ hx.2,e.continuousLinearMapAt_apply_of_mem ℝ hx.2]
    rw [hRead,hNorm _ hx.2]
    exact hn
  have hC := hCoord.tendsto.comp hfst
  have hh := hDiff.add hC
  simpa only [sub_add_cancel,zero_add,coord,z,fn,Function.comp_apply] using hh

end ActualAdjointJointLimit


section ActualHomTotalExponential

universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

/-- The same signed exponential is continuous on the whole original Hom
bundle. The argument also permits the base point to vary. -/
private theorem originalNativeHomTotalExponential_continuous :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := S.bundle;
  let V := E.Fiber;
  letI : ∀ q : P, NormedAddCommGroup (V q) := fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : P, NormedSpace ℝ (V q) := fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q;
  let R := SU2Model →L[ℝ] SU2Model;
  let Hom := fun q => V q →L[ℝ] V q;
  ∀ t : ℝ, Continuous (fun p : TotalSpace R Hom =>
    (⟨p.proj,NormedSpace.exp (t • p.snd)⟩ : TotalSpace R Hom)) := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let V := E.Fiber
  letI : ∀ q : P, NormedAddCommGroup (V q) := fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  letI : ∀ q : P, NormedSpace ℝ (V q) := fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q
  let R := SU2Model →L[ℝ] SU2Model
  let Hom := fun q => V q →L[ℝ] V q
  let H := TotalSpace R Hom
  intro t
  apply continuous_iff_continuousAt.mpr
  intro q
  let e := trivializationAt SU2Model V q.proj
  let Coeff := fun p : H =>
    ContinuousLinearMap.inCoordinates SU2Model V SU2Model V q.proj p.proj q.proj p.proj p.snd
  obtain ⟨hp,hC⟩ := (continuousAt_hom_bundle (F₁ := SU2Model) (E₁ := V) (F₂ := SU2Model) (E₂ := V) (RingHom.id ℝ)
    (fun p : H => p)).mp (continuousAt_id (x := q))
  letI : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℝ _
  have hModel : ContinuousAt (fun p : H => NormedSpace.exp (t • Coeff p)) q :=
    NormedSpace.exp_continuous.continuousAt.comp (hC.const_smul t)
  apply (continuousAt_hom_bundle (F₁ := SU2Model) (E₁ := V) (F₂ := SU2Model) (E₂ := V) (RingHom.id ℝ)
    (fun p : H => (⟨p.proj,NormedSpace.exp (t • p.snd)⟩ : H))).mpr
  refine ⟨hp,hModel.congr_of_eventuallyEq ?_⟩
  have hq : q.proj ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt SU2Model V q.proj
  have hOpen : ∀ᶠ p : H in 𝓝 q, p.proj ∈ e.baseSet := hp (e.open_baseSet.mem_nhds hq)
  filter_upwards [hOpen] with p hx
  let F := e.continuousLinearEquivAt ℝ p.proj hx
  have hCoord (A : Hom p.proj) :
      ContinuousLinearMap.inCoordinates SU2Model V SU2Model V q.proj p.proj q.proj p.proj A =
        F.conjContinuousAlgEquiv A := ContinuousLinearMap.inCoordinates_eq hx hx
  change ContinuousLinearMap.inCoordinates SU2Model V SU2Model V q.proj p.proj q.proj p.proj
      (NormedSpace.exp (t • p.snd)) = NormedSpace.exp (t • ContinuousLinearMap.inCoordinates
        SU2Model V SU2Model V q.proj p.proj q.proj p.proj p.snd)
  rw [hCoord,hCoord,← map_smul]
  letI : NormedAlgebra ℚ (V p.proj →L[ℝ] V p.proj) := NormedAlgebra.restrictScalars ℚ ℝ _
  exact originalOperatorExponential_conj F (t • p.snd)

/-- Application of a converging family of original operators to converging
original vectors in the same fibre is continuous in the total spaces. -/
private theorem originalNativeHom_applyJointLimit :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := S.bundle;
  let V := E.Fiber;
  letI : ∀ q : P, NormedAddCommGroup (V q) := fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : P, NormedSpace ℝ (V q) := fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  let H := TotalSpace (SU2Model →L[ℝ] SU2Model) (fun q => V q →L[ℝ] V q);
  let B := TotalSpace SU2Model V;
  ∀ {ι : Type*} (l : Filter ι) (b : ι → P) (F : ∀ i, V (b i) →L[ℝ] V (b i))
    (v : ∀ i, V (b i)) (q : P) (F0 : V q →L[ℝ] V q) (v0 : V q),
    Tendsto (fun i => (⟨b i,F i⟩ : H)) l (𝓝 (⟨q,F0⟩ : H)) →
    Tendsto (fun i => (⟨b i,v i⟩ : B)) l (𝓝 (⟨q,v0⟩ : B)) →
    Tendsto (fun i => (⟨b i,F i (v i)⟩ : B)) l (𝓝 (⟨q,F0 v0⟩ : B)) := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let V := E.Fiber
  letI : ∀ q : P, NormedAddCommGroup (V q) := fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  letI : ∀ q : P, NormedSpace ℝ (V q) := fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  let Hom := fun q => V q →L[ℝ] V q
  let H := TotalSpace (SU2Model →L[ℝ] SU2Model) Hom
  let B := TotalSpace SU2Model V
  intro ι l b F v q F0 v0 hF hv
  let D := {p : H × B // p.1.proj = p.2.proj}
  let fromD (p : D) : Hom p.val.2.proj := p.property ▸ p.val.1.snd
  have hSame (p : D) : (⟨p.val.2.proj,fromD p⟩ : H) = p.val.1 := by
    rcases p with ⟨⟨⟨a,f⟩,⟨b,w⟩⟩,h⟩
    change a = b at h
    subst b
    rfl
  have hOp : Continuous (fun p : D => (⟨p.val.2.proj,fromD p⟩ : H)) := by
    simp_rw [hSame]
    exact continuous_fst.comp continuous_subtype_val
  have hVec : Continuous (fun p : D => (⟨p.val.2.proj,p.val.2.snd⟩ : B)) :=
    continuous_snd.comp continuous_subtype_val
  have hEval := hOp.clm_bundle_apply hVec
  let f (i : ι) : D := ⟨((⟨b i,F i⟩ : H),(⟨b i,v i⟩ : B)),rfl⟩
  let z : D := ⟨((⟨q,F0⟩ : H),(⟨q,v0⟩ : B)),rfl⟩
  have ht : Tendsto f l (𝓝 z) := tendsto_subtype_rng.mpr (hF.prodMk_nhds hv)
  exact (hEval.tendsto z).comp ht

end ActualHomTotalExponential


/-- A joint limit of the genuine total fibre maps gives their compact-open
limit. The original gauge topology uses this construction in both directions. -/
private theorem originalCompactOpen_ofJointTotalMapLimit
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (u : ℕ → C(X,Y)) (v : C(X,Y))
    (h : ∀ x : X, Tendsto (fun nx : ℕ × X => u nx.1 nx.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (v x))) : Tendsto u atTop (𝓝 v) := by
  rw [ContinuousMap.tendsto_nhds_compactOpen]
  intro K hK U hU hKU
  have hh : ∀ x ∈ K, ∀ᶠ nx : ℕ × X in atTop ×ˢ 𝓝 x, u nx.1 nx.2 ∈ U :=
    fun x hx => h x (hU.mem_nhds (hKU hx))
  have hBoth : ∀ᶠ nx : ℕ × X in (atTop : Filter ℕ) ×ˢ 𝓝ˢ K, u nx.1 nx.2 ∈ U :=
    hK.mem_prod_nhdsSet_of_forall (l := (atTop : Filter ℕ))
      (s := {nx : ℕ × X | u nx.1 nx.2 ∈ U}) hh
  exact hBoth.curry.mono fun n hn x hx => hn.self_of_nhdsSet x hx


section CommonFrameLpTransfer

variable {P Z R I : Type*} [MeasurableSpace P] {μ : Measure P}
  [NormedAddCommGroup Z] [NormedAddCommGroup R] [Fintype I]

/-- Strong convergence of the common unitary operator slots controls the
same metric End array. Its own measurability may be established in the
original End preferred frame independently of the common unitary frame. -/
private theorem originalEndCauchy_transfersFromCommonFrame
    (physical : ℕ → P → Z) (slots : I → ℕ → Lp R 2 μ) (C : ℝ) (hC : 0 ≤ C)
    (hMeas : ∀ n, AEStronglyMeasurable (physical n) μ)
    (hNorm : ∀ n, ∀ᵐ q ∂μ, ‖physical n q‖ ≤ C * ∑ i, ‖slots i n q‖)
    (hDiff : ∀ n m, ∀ᵐ q ∂μ,
      ‖physical n q - physical m q‖ ≤ C * ∑ i, ‖slots i n q - slots i m q‖)
    (hCauchy : ∀ i, CauchySeq (slots i)) :
    ∃ f : ℕ → Lp Z 2 μ, (∀ n, (fun q => f n q) =ᵐ[μ] physical n) ∧ CauchySeq f := by
  classical
  let hLip : LipschitzWith 1 (norm : R → ℝ) := lipschitzWith_iff_dist_le_mul.mpr fun x y => by
    simpa only [NNReal.coe_one,one_mul,dist_eq_norm,Real.norm_eq_abs] using abs_norm_sub_norm_le x y
  let N : Lp R 2 μ → Lp ℝ 2 μ := hLip.compLp norm_zero
  let read (r : I → Lp R 2 μ) : Lp ℝ 2 μ := ∑ i, N (r i)
  have hRead (r : I → Lp R 2 μ) : (fun q => read r q) =ᵐ[μ] fun q => ∑ i, ‖r i q‖ := by
    have hAE : ∀ᵐ q ∂μ, ∀ i, N (r i) q = ‖r i q‖ :=
      ae_all_iff.mpr fun i => hLip.coeFn_compLp norm_zero (r i)
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => N (r i)),hAE] with q hq h
    exact hq.trans (Finset.sum_congr rfl fun i _ => h i)
  have hReadNorm (r : I → Lp R 2 μ) : ‖read r‖ ≤ ∑ i, ‖r i‖ := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    have h := hLip.norm_compLp_le norm_zero (r i)
    simpa only [N,NNReal.coe_one,one_mul] using h
  have hMem (n : ℕ) : MemLp (physical n) 2 μ := by
    apply (Lp.memLp (read fun i => slots i n)).of_le_mul (hMeas n)
    filter_upwards [hNorm n,hRead fun i => slots i n] with q hq hr
    have hg : 0 ≤ read (fun i => slots i n) q := by rw [hr]; positivity
    rw [Real.norm_of_nonneg hg,hr]
    exact hq
  let f (n : ℕ) : Lp Z 2 μ := (hMem n).toLp (physical n)
  refine ⟨f,fun n => (hMem n).coeFn_toLp,?_⟩
  have hDist (n m : ℕ) : dist (f n) (f m) ≤ C * ∑ i, dist (slots i n) (slots i m) := by
    let r (i : I) := slots i n - slots i m
    have hr : ∀ᵐ q ∂μ, ∀ i, (r i) q = slots i n q - slots i m q :=
      ae_all_iff.mpr fun i => Lp.coeFn_sub _ _
    have hD : ‖f n - f m‖ ≤ C * ‖read r‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [Lp.coeFn_sub (f n) (f m),(hMem n).coeFn_toLp,(hMem m).coeFn_toLp,
        hDiff n m,hRead r,hr] with q hq hn hm hb hR hrq
      change ‖(f n - f m) q‖ ≤ C * ‖read r q‖
      rw [hq,Pi.sub_apply,show (f n) q = physical n q from hn,
        show (f m) q = physical m q from hm,hR,Real.norm_of_nonneg (by positivity)]
      simpa only [hrq] using hb
    simp only [dist_eq_norm]
    exact hD.trans (mul_le_mul_of_nonneg_left (hReadNorm r) hC)
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  have h0 : Tendsto (fun nm : ℕ × ℕ => C * ∑ i, dist (slots i nm.1) (slots i nm.2))
      atTop (𝓝 0) := by
    have hs := tendsto_finsetSum Finset.univ (fun i _ =>
      cauchySeq_iff_tendsto_dist_atTop_0.mp (hCauchy i))
    simpa only [Finset.sum_const_zero,mul_zero] using hs.const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => dist_nonneg)
    (fun nm => hDist nm.1 nm.2)

end CommonFrameLpTransfer


section ActualBothCompactOpenGaugeLimits

universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

/-- The original continuous gauge carrier sees both signed exponentials as
compact-open total-map limits of the same smooth adjoint approximants. -/
theorem originalGaugeExp_bothActualCompactOpenLimits :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := S.bundle;
  let V := E.Fiber;
  letI : ∀ q : P, NormedAddCommGroup (V q) := fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : P, InnerProductSpace ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : P, NormedSpace ℝ (V q) := fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : P, FiniteDimensional ℂ (V q) := fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q;
  let J := S.adjoint;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  let F := ASDAdjoint.AdjointModel;
  let W := ASDAdjoint.Fiber E;
  ∀ (ξn : ℕ → ASDAdjoint.Section E) (ξ : ASDAdjoint.Section E),
    Continuous (fun q : P => (⟨q,ξ q⟩ : TotalSpace F W)) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ q : P, ‖ξn n q - ξ q‖ < ε) →
    ∀ (gn : ℕ → ASDWeightedGauge.ContinuousGauge E) (g : ASDWeightedGauge.ContinuousGauge E),
      (∀ n q, ((gn n).map q).toContinuousLinearMap = NormedSpace.exp (ASDAdjoint.AdjointFiber.toEnd (V q) (ξn n q))) →
      (∀ q, (g.map q).toContinuousLinearMap = NormedSpace.exp (ASDAdjoint.AdjointFiber.toEnd (V q) (ξ q))) →
      (∀ n q, ((gn n).map q).symm.toContinuousLinearMap = NormedSpace.exp (-(ASDAdjoint.AdjointFiber.toEnd (V q) (ξn n q)))) →
      (∀ q, (g.map q).symm.toContinuousLinearMap = NormedSpace.exp (-(ASDAdjoint.AdjointFiber.toEnd (V q) (ξ q)))) →
      Tendsto gn atTop (𝓝 g) := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let V := E.Fiber
  letI : ∀ q : P, NormedAddCommGroup (V q) := fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  letI : ∀ q : P, InnerProductSpace ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : P, NormedSpace ℝ (V q) := fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  letI : ∀ q : P, FiniteDimensional ℂ (V q) := fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q
  letI : ∀ q : P, NormedAlgebra ℚ (V q →L[ℂ] V q) := fun q => NormedAlgebra.restrictScalars ℚ ℂ _
  letI : ∀ q : P, NormedAlgebra ℚ (V q →L[ℝ] V q) := fun q => NormedAlgebra.restrictScalars ℚ ℝ _
  let J := S.adjoint
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  let F := ASDAdjoint.AdjointModel
  let W := ASDAdjoint.Fiber E
  let R := SU2Model →L[ℝ] SU2Model
  let Hom := fun q => V q →L[ℝ] V q
  let B := ASDWeightedGauge.OriginalTotal E
  intro ξn ξ hCont hUni gn g hn h0 hnInv h0Inv
  let A (s : ASDAdjoint.Section E) (q : P) : Hom q := (ASDAdjoint.AdjointFiber.toEnd (V q) (s q)).restrictScalars ℝ
  let Eval (t : ℝ) (s : ASDAdjoint.Section E) (y : B) : B :=
    ⟨y.proj, NormedSpace.exp (t • A s y.proj) y.snd⟩
  have hSigned (t : ℝ) (un : ℕ → C(B,B)) (u : C(B,B))
      (hn' : ∀ n y, un n y = Eval t (ξn n) y) (h0' : ∀ y, u y = Eval t ξ y) :
      Tendsto un atTop (𝓝 u) := by
    apply originalCompactOpen_ofJointTotalMapLimit
    intro y
    have hB : Tendsto (fun nx : ℕ × B => (nx.1,nx.2.proj)) (atTop ×ˢ 𝓝 y)
        (atTop ×ˢ 𝓝 y.proj) := by
      have hId : Tendsto (id : ℕ → ℕ) (atTop : Filter ℕ) atTop := tendsto_id
      exact hId.prodMap (FiberBundle.continuous_proj SU2Model V).continuousAt
    have hJoint := (originalAdjointSections_jointLimit_fromPhysicalUniform S ξn ξ hCont hUni y.proj).comp hB
    have hInc := (J.inclusion_smooth.continuous.tendsto (⟨y.proj,ξ y.proj⟩ : TotalSpace F W)).comp hJoint
    have hExp := ((originalNativeHomTotalExponential_continuous S t).tendsto
      (⟨y.proj,A ξ y.proj⟩ : TotalSpace R Hom)).comp hInc
    have he := originalNativeHom_applyJointLimit S (atTop ×ˢ 𝓝 y)
      (fun nx : ℕ × B => nx.2.proj) (fun nx => NormedSpace.exp (t • A (ξn nx.1) nx.2.proj))
      (fun nx => nx.2.snd) y.proj (NormedSpace.exp (t • A ξ y.proj)) y.snd hExp tendsto_snd
    simpa only [hn',h0',Eval] using he
  let evalPair := fun u : ASDWeightedGauge.ContinuousGauge E =>
    (ASDWeightedGauge.ContinuousGauge.forward E u,ASDWeightedGauge.ContinuousGauge.backward E u)
  have hInd : Topology.IsInducing evalPair := ⟨rfl⟩
  apply hInd.tendsto_nhds_iff.mpr
  have hFwd (s : ASDAdjoint.Section E) (u : ASDWeightedGauge.ContinuousGauge E)
      (hU : ∀ q, (u.map q).toContinuousLinearMap = NormedSpace.exp (ASDAdjoint.AdjointFiber.toEnd (V q) (s q)))
      (y : B) : ASDWeightedGauge.ContinuousGauge.forward E u y = Eval 1 s y := by
    apply congrArg (fun v : V y.proj => (⟨y.proj,v⟩ : B))
    change ((u.map y.proj).toContinuousLinearMap.restrictScalars ℝ) y.snd = _
    rw [hU,originalComplexExponential_restrictScalars,one_smul]
  have hInv (s : ASDAdjoint.Section E) (u : ASDWeightedGauge.ContinuousGauge E)
      (hU : ∀ q, (u.map q).symm.toContinuousLinearMap = NormedSpace.exp (-(ASDAdjoint.AdjointFiber.toEnd (V q) (s q))))
      (y : B) : ASDWeightedGauge.ContinuousGauge.backward E u y = Eval (-1) s y := by
    apply congrArg (fun v : V y.proj => (⟨y.proj,v⟩ : B))
    change ((u.map y.proj).symm.toContinuousLinearMap.restrictScalars ℝ) y.snd = _
    rw [hU,originalComplexExponential_restrictScalars,ContinuousLinearMap.restrictScalars_neg]
    change NormedSpace.exp (-(A s y.proj)) y.snd = NormedSpace.exp ((-1 : ℝ) • A s y.proj) y.snd
    exact congrArg (fun L : Hom y.proj => NormedSpace.exp L y.snd) (neg_one_smul ℝ (A s y.proj)).symm
  exact (hSigned 1 (fun n => ASDWeightedGauge.ContinuousGauge.forward E (gn n))
    (ASDWeightedGauge.ContinuousGauge.forward E g) (fun n => hFwd (ξn n) (gn n) (hn n)) (hFwd ξ g h0)).prodMk_nhds
    (hSigned (-1) (fun n => ASDWeightedGauge.ContinuousGauge.backward E (gn n))
      (ASDWeightedGauge.ContinuousGauge.backward E g) (fun n => hInv (ξn n) (gn n) (hnInv n)) (hInv ξ g h0Inv))

end ActualBothCompactOpenGaugeLimits


section BoundedQuarterProducts

variable {P : Type*} [MeasurableSpace P] {μ : Measure P}
variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] [NormOneClass R]

/-- Reciprocal exponents are counted in quarters. The value is used only for
zero, one, and two, with the cap giving a total type for intermediate lists. -/
private def physicalProductExponent (a : ℕ) : ℝ≥0∞ :=
  (((min a 2 : ℕ) : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹)⁻¹

private instance physicalProductExponent_fact (a : ℕ) : Fact (1 ≤ physicalProductExponent a) := by
  constructor
  have h : ((min a 2 : ℕ) : ℝ≥0∞) ≤ 4 := by
    exact_mod_cast ((min_le_right a 2).trans (by decide : 2 ≤ 4))
  have h' : ((min a 2 : ℕ) : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ ≤ 1 :=
    (mul_le_mul' h le_rfl).trans_eq (ENNReal.mul_inv_cancel (by norm_num) (by norm_num))
  simpa [physicalProductExponent] using ENNReal.inv_le_inv.mpr h'

private theorem physicalProductExponent_holder (a b : ℕ) (h : a+b ≤ 2) :
    ENNReal.HolderTriple (physicalProductExponent a) (physicalProductExponent b) (physicalProductExponent (a+b)) := by
  have ha : a ≤ 2 := by omega
  have hb : b ≤ 2 := by omega
  constructor
  simp only [physicalProductExponent,inv_inv,min_eq_left ha,min_eq_left hb,min_eq_left h,Nat.cast_add,add_mul]

private theorem physicalProductExponent_zero : physicalProductExponent 0 = ⊤ := by
  simp [physicalProductExponent]

private theorem physicalProductExponent_one : physicalProductExponent 1 = 4 := by
  simp [physicalProductExponent]

private theorem physicalProductExponent_two : physicalProductExponent 2 = 2 := by
  have h2 : (2 : ℝ≥0∞) * 2 = 4 := by norm_num
  have h4 : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hp : (2 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    apply (ENNReal.mul_left_inj (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).mp
    rw [mul_right_comm (2 : ℝ≥0∞) (4 : ℝ≥0∞)⁻¹ 2,h2,ENNReal.mul_inv_cancel (by norm_num) h4,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  simp [physicalProductExponent,hp]

private theorem originalTendsto_bilinearOfSequences {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (B : E →L[ℂ] F →L[ℂ] G) (x : ℕ → E) (y : ℕ → F) (x0 : E) (y0 : F)
    (hx : Tendsto x atTop (𝓝 x0)) (hy : Tendsto y atTop (𝓝 y0)) :
    Tendsto (fun n => B (x n) (y n)) atTop (𝓝 (B x0 y0)) :=
  (B.continuous₂.tendsto (x0,y0)).comp (hx.prodMk_nhds hy)

/-- A bounded Cauchy family in each of the literal mixed Lp slots produces
an ordered product with the product norm bound and the same ae values. -/
private theorem originalQuarterOrderedProduct_cauchy
    (M : ℝ) (hM : 0 ≤ M) (l : List (ℕ × (ℕ → P → R)))
    (hTotal : (l.map Prod.fst).sum ≤ 2)
    (hReads : ∀ s ∈ l, ∃ x : ℕ → Lp R (physicalProductExponent s.1) μ,
      CauchySeq x ∧ (∀ n, ‖x n‖ ≤ M) ∧ (∀ n, (fun q => x n q) =ᵐ[μ] s.2 n)) :
    ∃ x : ℕ → Lp R (physicalProductExponent ((l.map Prod.fst).sum)) μ,
      CauchySeq x ∧ (∀ n, ‖x n‖ ≤ M^l.length) ∧
      ∀ n, (fun q => x n q) =ᵐ[μ] fun q => (l.map (fun s => s.2 n q)).prod := by
  induction l with
  | nil =>
    have h1 : MemLp (fun _ : P => (1 : R)) (physicalProductExponent 0) μ :=
      physicalProductExponent_zero.symm ▸ memLp_top_const (μ := μ) (1 : R)
    let x := h1.toLp (fun _ : P => (1 : R))
    refine ⟨fun _ => x,cauchySeq_const x,?_,fun _ => h1.coeFn_toLp⟩
    intro n
    rw [Lp.norm_toLp,physicalProductExponent_zero]
    by_cases hμ : μ = 0
    · simp [hμ]
    · rw [eLpNorm_exponent_top aestronglyMeasurable_const,eLpNormEssSup_const _ hμ]
      simp
  | cons s l ih =>
    let d := (l.map Prod.fst).sum
    have hT : s.1+d ≤ 2 := hTotal
    letI := physicalProductExponent_holder s.1 d hT
    obtain ⟨x,hx,hxB,hxV⟩ := hReads s List.mem_cons_self
    obtain ⟨y,hy,hyB,hyV⟩ := ih (by omega : d ≤ 2) (fun t ht => hReads t (List.mem_cons_of_mem s ht))
    obtain ⟨x0,hx0⟩ := cauchySeq_tendsto_of_complete hx
    obtain ⟨y0,hy0⟩ := cauchySeq_tendsto_of_complete hy
    let B : R →L[ℂ] R →L[ℂ] R := ContinuousLinearMap.mul ℂ R
    let H : Lp R (physicalProductExponent s.1) μ →L[ℂ] Lp R (physicalProductExponent d) μ →L[ℂ]
        Lp R (physicalProductExponent (s.1+d)) μ :=
      B.holderL μ (physicalProductExponent s.1) (physicalProductExponent d) (physicalProductExponent (s.1+d))
    let z (n : ℕ) := H (x n) (y n)
    have hZ0 : Tendsto z atTop (𝓝 (H x0 y0)) :=
      originalTendsto_bilinearOfSequences H x y x0 y0 hx0 hy0
    refine ⟨z,hZ0.cauchySeq,?_,?_⟩
    · intro n
      have hB : ‖B‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℂ R
      change ‖z n‖ ≤ M^(l.length+1)
      calc
        ‖z n‖ ≤ ‖B‖ * ‖x n‖ * ‖y n‖ := B.norm_holder_apply_apply_le (x n) (y n)
        _ ≤ 1 * M * M^l.length := by
          exact mul_le_mul (mul_le_mul hB (hxB n) (norm_nonneg _) (by norm_num))
            (hyB n) (norm_nonneg _) (mul_nonneg (by norm_num) hM)
        _ = _ := by simp [pow_succ']
    · intro n
      filter_upwards [B.coeFn_holder (r := physicalProductExponent (s.1+d)) (x n) (y n),hxV n,hyV n] with q h hxn hyn
      change B.holder (physicalProductExponent (s.1+d)) (x n) (y n) q = _
      exact h.trans (by simp only [B,ContinuousLinearMap.mul_apply',List.map_cons,List.prod_cons,hxn,hyn])

end BoundedQuarterProducts


section ActualPositiveSeriesCauchy

open scoped Nat

variable {P Z : Type*} [MeasurableSpace P] {μ : Measure P}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

/-- For the actual smooth cores it suffices to control finite Leibniz words.
The nonsmooth positive tensor is recovered only after closing the original
jet graph. -/
private theorem originalPositiveSeries_cauchy_of_itsSmoothTerms
    (j : ℕ) (M A : ℝ) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (term : ℕ → (k : ℕ) → Fin (k^j) → Lp Z 2 μ)
    (hb : ∀ n k i, ‖term n k i‖ ≤ A * M^k)
    (hterm : ∀ k i, CauchySeq fun n => term n k i)
    (physical : ℕ → P → Z)
    (hphysical : ∀ n, ∀ᵐ q ∂μ, HasSum
      (fun k => (k ! : ℝ)⁻¹ • ∑ i : Fin (k^j), term n k i q) (physical n q)) :
    ∃ f : ℕ → Lp Z 2 μ, CauchySeq f ∧ ∀ n, (fun q => f n q) =ᵐ[μ] physical n := by
  choose out hOut using fun k i => cauchySeq_tendsto_of_complete (hterm k i)
  let v := fun n k => (k ! : ℝ)⁻¹ • ∑ i, term n k i
  let w := fun k => (k ! : ℝ)⁻¹ • ∑ i, out k i
  let bound := fun k : ℕ => A * ((k : ℝ)^j * M^k / (k ! : ℝ))
  have hs : Summable bound := (orderedJetFactorMajorantSummable j M hM).mul_left A
  have hEstimate (n k : ℕ) : ‖v n k‖ ≤ bound k := by
    change ‖(k ! : ℝ)⁻¹ • ∑ i, term n k i‖ ≤ bound k
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (k ! : ℝ)⁻¹)]
    calc
      _ ≤ (k ! : ℝ)⁻¹ * ∑ i : Fin (k^j), ‖term n k i‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (k ! : ℝ)⁻¹ * ∑ _i : Fin (k^j), (A * M^k) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hb n k i) (by positivity)
      _ = bound k := by simp [bound,div_eq_mul_inv]; ring
  let f (n : ℕ) : Lp Z 2 μ := ∑' k, v n k
  refine ⟨f,?_,?_⟩
  · have hLimit : Tendsto f atTop (𝓝 (∑' k, w k)) := by
      apply tendsto_tsum_of_dominated_convergence hs
      · intro k
        exact (tendsto_finsetSum Finset.univ (fun i _ => hOut k i)).const_smul ((k ! : ℝ)⁻¹)
      · exact Eventually.of_forall hEstimate
    exact hLimit.cauchySeq
  · intro n
    have hAbs : Summable (fun k => ‖v n k‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hEstimate n) hs
    apply originalLpSeries_hasItsLiteralAlmostEverywhereSum (v n) (∑' k, v n k)
      hAbs.of_norm.hasSum _ (fun q => physical n q) _ (hphysical n)
    intro k
    exact (Lp.coeFn_smul ((k ! : ℝ)⁻¹) (∑ i : Fin (k^j), term n k i)).trans
      ((Lp.coeFn_fun_finsetSum Finset.univ (term n k)).fun_comp ((k ! : ℝ)⁻¹ • ·))

end ActualPositiveSeriesCauchy


section PositiveOrderedSlotAssembly

open scoped Nat

variable {P D R : Type*} [MeasurableSpace P] {μ : Measure P}
  [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] [NormOneClass R]

private theorem originalLpCauchy_relabelExponent {p e : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ e)] (hp : p = e) (z : ℕ → Lp R p μ)
    (hC : CauchySeq z) (M : ℝ) (hB : ∀ n, ‖z n‖ ≤ M) :
    ∃ out : ℕ → Lp R e μ, CauchySeq out ∧ (∀ n, ‖out n‖ ≤ M) ∧
      ∀ n, (fun q => out n q) =ᵐ[μ] fun q => z n q := by
  subst e
  exact ⟨z,hC,hB,fun n => Filter.EventuallyEq.rfl⟩

/-- Actual ordered slots occupy precisely two quarters of reciprocal exponent
in every positive derivative word. The same factorial sum then converges in L². -/
private theorem originalPositiveOrderedSlot_isStrongL2
    (m : ℕ) (hm : 4 ≤ m) (d : List D) (hd : 0 < d.length) (hOrder : d.length ≤ m)
    (M : ℝ) (hM : 0 ≤ M) (read : List D → ℕ → P → R)
    (hReads : ∀ (s : List D) (e : ℕ), e ≤ 2 → (e = 0 → s.length + 4 ≤ m+1) →
      (0 < e → 0 < s.length ∧ s.length+1 ≤ m+1) →
      ∃ x : ℕ → Lp R (physicalProductExponent e) μ,
        CauchySeq x ∧ (∀ n, ‖x n‖ ≤ M) ∧ ∀ n, (fun q => x n q) =ᵐ[μ] read s n)
    (physical : ℕ → P → R)
    (hSeries : ∀ n q, HasSum (fun k : ℕ => (k ! : ℝ)⁻¹ •
      ((originalCovariantPowerWords k d).map (fun w => (w.map fun s => read s n q).prod)).sum)
      (physical n q)) :
    ∃ f : ℕ → Lp R 2 μ, CauchySeq f ∧ ∀ n, (fun q => f n q) =ᵐ[μ] physical n := by
  classical
  let j := d.length
  let words (k : ℕ) := originalCovariantPowerWords k d
  have hWord (k : ℕ) := originalCovariantPowerWords_count_and_degrees k d
  let word (k : ℕ) (i : Fin (k^j)) := (words k).get (Fin.cast (hWord k).1.symm i)
  have hWordMem (k : ℕ) (i : Fin (k^j)) : word k i ∈ words k := List.get_mem _ _
  have hTerm (k : ℕ) (i : Fin (k^j)) : ∃ t : ℕ → Lp R 2 μ,
      CauchySeq t ∧ (∀ n, ‖t n‖ ≤ M^k) ∧
      ∀ n, (fun q => t n q) =ᵐ[μ] fun q => ((word k i).map fun s => read s n q).prod := by
    let w := word k i
    obtain ⟨hwK,hwD⟩ := (hWord k).2 w (hWordMem k i)
    let r (l : Fin w.length) := (w.get l).length
    have hSum : (∑ l, r l) = j := by
      have hList : (w.map List.length) = List.ofFn r := by
        calc
          _ = (List.ofFn w.get).map List.length := congrArg (List.map List.length) (List.ofFn_get w).symm
          _ = _ := by simp only [List.map_ofFn,r,Function.comp_def]
      rw [hList,List.sum_ofFn] at hwD
      exact hwD
    obtain ⟨e,he,he2,he0,hePos⟩ := originalPositiveJet_wordGetsItsActualExponents
      m hm r (by rwa [hSum]) (by rwa [hSum])
    let tuples := List.ofFn fun l : Fin w.length => (e l,read (w.get l))
    have hE : (tuples.map Prod.fst).sum = 2 := by
      change ((List.ofFn _).map Prod.fst).sum = 2
      rw [List.map_ofFn,List.sum_ofFn]
      exact he
    have hInput : ∀ s ∈ tuples, ∃ x : ℕ → Lp R (physicalProductExponent s.1) μ,
        CauchySeq x ∧ (∀ n, ‖x n‖ ≤ M) ∧ ∀ n, (fun q => x n q) =ᵐ[μ] s.2 n := by
      intro s hs
      have hSome : ∃ l, (e l,read (w.get l)) = s := by simpa only [tuples,List.mem_ofFn] using hs
      obtain ⟨l,hl⟩ := hSome
      subst s
      exact hReads (w.get l) (e l) (he2 l) (he0 l) (hePos l)
    obtain ⟨t,ht,htB,htV⟩ := originalQuarterOrderedProduct_cauchy (μ := μ) M hM tuples (hE.le) hInput
    have hLp : physicalProductExponent ((tuples.map Prod.fst).sum) = 2 :=
      (congrArg physicalProductExponent hE).trans physicalProductExponent_two
    obtain ⟨out,hOut,hB,hEq⟩ := originalLpCauchy_relabelExponent hLp t ht (M^tuples.length) htB
    refine ⟨out,hOut,?_,?_⟩
    · intro n
      simpa only [tuples,List.length_ofFn,hwK] using hB n
    · intro n
      have eq (q : P) : (tuples.map (fun s => s.2 n q)) = w.map (fun s => read s n q) := by
        change (List.ofFn _).map _ = _
        rw [List.map_ofFn]
        conv_rhs => rw [← List.ofFn_get w,List.map_ofFn]
        rfl
      filter_upwards [hEq n,htV n] with q hq h0
      exact hq.trans (h0.trans (congrArg List.prod (eq q)))
  choose term hC hB hAE using hTerm
  apply originalPositiveSeries_cauchy_of_itsSmoothTerms j M 1 hM (by norm_num) (fun n k i => term k i n)
    (fun n k i => by simpa only [one_mul] using hB k i n) hC physical
  intro n
  have allAE : ∀ᵐ q ∂μ, ∀ k (i : Fin (k^j)), term k i n q = ((word k i).map fun s => read s n q).prod := by
    exact ae_all_iff.mpr fun k => ae_all_iff.mpr fun i => hAE k i n
  filter_upwards [allAE] with q hq
  have hSum (k : ℕ) : (∑ i : Fin (k^j), term k i n q) =
      ((words k).map fun w => (w.map fun s => read s n q).prod).sum := by
    have hOf : words k = List.ofFn (word k) := by
      apply List.ext_getElem (by rw [List.length_ofFn]; exact (hWord k).1)
      intro l hl hl'
      rw [List.getElem_ofFn]
      rfl
    rw [hOf,List.map_ofFn,List.sum_ofFn]
    exact Finset.sum_congr rfl (fun i _ => hq k i)
  simpa only [hSum] using hSeries n q

end PositiveOrderedSlotAssembly



end PhysicalSignedStableProducts

run_cmd Lean.logInfo "B1527:STRICT_SPLIT_4614_EOF:NOT_PASS"
end KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalSmallGaugeAndCoulombSlice
