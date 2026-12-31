import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyToriHaveTheirActualSmoothPeriodIntegral
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
open Set Filter Function Manifold MeasureTheory
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Manifold ContDiff Topology BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyToriHaveTheirActualSmoothSheetPartition

universe u

private abbrev D := ℝ × ℂ
private abbrev ID := 𝓘(ℝ, D)
private abbrev IY := 𝓡 3

private theorem bump_for_patch (U S : Set D) (hS : IsOpen S)
    (hCompact : IsCompact (closure U)) (hSub : closure U ⊆ S) :
    ∃ b : D → ℝ,
      ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ tsupport b ⊆ S ∧
      (∀ x : D, b x ∈ Icc (0 : ℝ) 1) ∧ ∀ x ∈ U, b x = 1 := by
  obtain ⟨W, hW, hUW, hWS, hCW⟩ := exists_open_between_and_isCompact_closure hCompact hS hSub
  obtain ⟨b, hb, hRange, hSupp, hOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hW isClosed_closure hUW
  have hT : tsupport b = closure W := congrArg closure hSupp
  have hK : HasCompactSupport b := by
    change IsCompact (tsupport b)
    rw [hT]
    exact hCW
  exact ⟨b, hb, hK, hT.symm ▸ hWS, fun x => hRange ⟨x, rfl⟩,
    fun x hx => (hOne x).1 (subset_closure hx)⟩

private def extendBump {n : ℕ} (b : Fin n → D → ℝ) (k : ℕ) (x : D) : ℝ :=
  if hk : k < n then b ⟨k, hk⟩ x else 0

private theorem extendBump_at {n : ℕ} (b : Fin n → D → ℝ) (j : Fin n) (x : D) :
    extendBump b j.val x = b j x := by
  simp only [extendBump, j.isLt, dite_eq_left]

private theorem extendBump_smooth {n : ℕ} (b : Fin n → D → ℝ)
    (hb : ∀ j, ContDiff ℝ ∞ (b j)) (k : ℕ) : ContDiff ℝ ∞ (extendBump b k) := by
  by_cases hk : k < n
  · have h : extendBump b k = b ⟨k, hk⟩ := by
      funext x
      simp only [extendBump, hk, dite_eq_left]
    rw [h]
    exact hb ⟨k, hk⟩
  · have h : extendBump b k = fun _ : D => (0 : ℝ) := by
      funext x
      simp only [extendBump, dite_eq_right hk]
    rw [h]
    exact contDiff_const

private theorem extendBump_range {n : ℕ} (b : Fin n → D → ℝ)
    (hb : ∀ j x, b j x ∈ Icc (0 : ℝ) 1) (k : ℕ) (x : D) :
    extendBump b k x ∈ Icc (0 : ℝ) 1 := by
  by_cases hk : k < n
  · simpa only [extendBump, hk, dite_eq_left] using hb ⟨k, hk⟩ x
  · simp [extendBump, hk]

private def weight {n : ℕ} (b : Fin n → D → ℝ) (j : Fin n) (x : D) : ℝ :=
  b j x * ∏ k ∈ Finset.range j.val, (1 - extendBump b k x)

private theorem weight_smooth {n : ℕ} (b : Fin n → D → ℝ)
    (hb : ∀ j, ContDiff ℝ ∞ (b j)) (j : Fin n) : ContDiff ℝ ∞ (weight b j) := by
  have hp : ContDiff ℝ ∞ (fun x : D => ∏ k ∈ Finset.range j.val, (1 - extendBump b k x)) :=
    contDiff_prod (fun k _ => contDiff_const.sub (extendBump_smooth b hb k))
  exact (hb j).mul hp

private theorem weight_support {n : ℕ} (b : Fin n → D → ℝ) (j : Fin n) :
    tsupport (weight b j) ⊆ tsupport (b j) :=
  tsupport_mul_subset_left

private theorem weight_range {n : ℕ} (b : Fin n → D → ℝ)
    (hb : ∀ j x, b j x ∈ Icc (0 : ℝ) 1) (j : Fin n) (x : D) :
    weight b j x ∈ Icc (0 : ℝ) 1 := by
  let p := ∏ k ∈ Finset.range j.val, (1 - extendBump b k x)
  have hp0 : 0 ≤ p := Finset.prod_nonneg (fun k _ => sub_nonneg.mpr (extendBump_range b hb k x).2)
  have hp1 : p ≤ 1 := Finset.prod_le_one₀
    (fun k _ => sub_nonneg.mpr (extendBump_range b hb k x).2)
    (fun k _ => sub_le_self _ (extendBump_range b hb k x).1)
  change b j x * p ∈ Icc (0 : ℝ) 1
  refine ⟨mul_nonneg (hb j x).1 hp0, ?_⟩
  simpa only [one_mul] using mul_le_mul (hb j x).2 hp1 hp0 (zero_le_one : (0 : ℝ) ≤ 1)

private theorem prefix_sum (a : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, a j * ∏ k ∈ Finset.range j, (1 - a k)) =
      1 - ∏ k ∈ Finset.range n, (1 - a k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.prod_range_succ]
    ring

private theorem weights_sum_one {n : ℕ} (b : Fin n → D → ℝ) (x : D)
    (j : Fin n) (hj : b j x = 1) : (∑ i : Fin n, weight b i x) = 1 := by
  let a : ℕ → ℝ := fun k => extendBump b k x
  have hA (i : Fin n) : a i.val = b i x := extendBump_at b i x
  have hProd : (∏ k ∈ Finset.range n, (1 - a k)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr j.isLt) (by rw [hA j, hj, sub_self])
  calc
    _ = ∑ i : Fin n, a i.val * ∏ k ∈ Finset.range i.val, (1 - a k) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hA i]
      rfl
    _ = ∑ i ∈ Finset.range n, a i * ∏ k ∈ Finset.range i, (1 - a k) :=
      Fin.sum_univ_eq_sum_range (fun k => a k * ∏ l ∈ Finset.range k, (1 - a l)) n
    _ = 1 - ∏ k ∈ Finset.range n, (1 - a k) := prefix_sum a n
    _ = 1 := by rw [hProd, sub_zero]

private theorem partition_from_cover {n : ℕ} (A : Set D) (S U : Fin n → Set D)
    (hOpen : ∀ j, IsOpen (S j)) (hCompact : ∀ j, IsCompact (closure (U j)))
    (hSub : ∀ j, closure (U j) ⊆ S j) (hCov : A ⊆ ⋃ j, U j) :
    ∃ w : Fin n → D → ℝ,
      (∀ j, ContDiff ℝ ∞ (w j) ∧ HasCompactSupport (w j) ∧ tsupport (w j) ⊆ S j ∧
        ∀ x : D, w j x ∈ Icc (0 : ℝ) 1) ∧
      ∀ x ∈ A, ∑ j : Fin n, w j x = 1 := by
  classical
  have hB (j : Fin n) := bump_for_patch (U j) (S j) (hOpen j) (hCompact j) (hSub j)
  choose b hb using hB
  refine ⟨weight b, ?_, ?_⟩
  · intro j
    have hK : IsCompact (tsupport (b j)) := (hb j).2.1
    exact ⟨weight_smooth b (fun k => (hb k).1) j,
      hK.of_isClosed_subset isClosed_closure (weight_support b j),
      (weight_support b j).trans (hb j).2.2.1,
      weight_range b (fun k => (hb k).2.2.2.1) j⟩
  · intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hCov hx)
    exact weights_sum_one b x j ((hb j).2.2.2.2 x hj)

private theorem partition_integral {n : ℕ} (A : Set D) (S : Fin n → Set D) (w : Fin n → D → ℝ)
    (hSmooth : ∀ j, ContDiff ℝ ∞ (w j)) (hSupp : ∀ j, tsupport (w j) ⊆ S j)
    (hRange : ∀ j x, w j x ∈ Icc (0 : ℝ) 1)
    (hSum : ∀ x ∈ A, ∑ j : Fin n, w j x = 1)
    (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (f : D → V) (hf : Integrable f volume) (hfA : tsupport f ⊆ A) :
    (∀ j, Integrable (fun x => w j x • f x) volume ∧ tsupport (fun x => w j x • f x) ⊆ S j) ∧
    (∫ x, f x) = ∑ j : Fin n, ∫ x, w j x • f x := by
  let g (j : Fin n) (x : D) := w j x • f x
  have hG (j : Fin n) : Integrable (g j) volume :=
    hf.bdd_smul 1 (hSmooth j).continuous.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (hRange j x).1]
      exact (hRange j x).2)
  refine ⟨fun j => ⟨hG j, (tsupport_smul_subset_left (w j) f).trans (hSupp j)⟩, ?_⟩
  have hPoint : f = fun x => ∑ j, g j x := by
    funext x
    simp only [g, ← Finset.sum_smul]
    by_cases hx : x ∈ A
    · rw [hSum x hx, one_smul]
    · have h0 : f x = 0 := by
        by_contra hn
        exact hx (hfA (subset_closure hn))
      rw [h0, smul_zero]
  calc
    _ = ∫ x, ∑ j, g j x := congrArg (integral volume) hPoint
    _ = ∑ j, ∫ x, g j x := integral_finsetSum Finset.univ (fun j _ => hG j)


theorem the_same_original_boundary_holonomy_tori_have_their_actual_smooth_sheet_partition :
  ∀ (K : Representative) (P : IntrinsicGenerator K) (ρ : ℝ), 0 ≤ ρ → ρ < 1 →
    let D := ℝ × ℂ
    let A := Set.Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) ρ
    ∀ i : Fin P.arity,
      let q := P.tori.q i
      ∃ (n : ℕ) (H : Fin n → OpenPartialHomeomorph D (Complement K)) (w : Fin n → D → ℝ),
        IsCompact (q '' A) ∧
        (∀ j, (H j).source ⊆ {tz : D | ‖tz.2‖ < 1} ∧
          Set.EqOn (H j) q (H j).source ∧
          ContMDiffOn 𝓘(ℝ, D) (𝓡 3) ∞ q (H j).source ∧
          ContMDiffOn (𝓡 3) 𝓘(ℝ, D) ∞ (H j).symm (H j).target ∧
          (∀ p ∈ (H j).target, q ((H j).symm p) = p) ∧
          (∀ tz ∈ (H j).source, (H j).symm (q tz) = tz) ∧
          ContDiff ℝ ∞ (w j) ∧ HasCompactSupport (w j) ∧ tsupport (w j) ⊆ (H j).source ∧
          ∀ tz : D, w j tz ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ tz ∈ A, ∑ j : Fin n, w j tz = 1) ∧
        ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
          (f : D → V), Integrable f volume → tsupport f ⊆ A →
          (∀ j, Integrable (fun tz => w j tz • f tz) volume ∧
            tsupport (fun tz => w j tz • f tz) ⊆ (H j).source) ∧
          (∫ tz, f tz) = ∑ j : Fin n, ∫ tz, w j tz • f tz := by
  have hPeriod :=
    KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyToriHaveTheirActualSmoothPeriodIntegral.the_same_original_boundary_holonomy_tori_have_their_actual_smooth_period_integral.{u}
  intro K P ρ hρ hρ1
  dsimp only
  intro i
  let A : Set D := Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) ρ
  obtain ⟨_, hCompact, n, H, U, hCov, hSheet, _⟩ :=
    hPeriod.2.2.2.2.2.2 K P ρ hρ hρ1 i
  obtain ⟨w, hw, hSum⟩ := partition_from_cover A (fun j => (H j).source) U
    (fun j => (H j).open_source) (fun j => (hSheet j).2.1) (fun j => (hSheet j).2.2.1) hCov
  refine ⟨n, H, w, hCompact, ?_, hSum, ?_⟩
  · intro j
    obtain ⟨_, _, _, hD, hValue, hForward, hInverse, hRight, hLeft⟩ := hSheet j
    exact ⟨hD, hValue, hForward, hInverse, hRight, hLeft, hw j⟩
  · exact partition_integral A (fun j => (H j).source) w
      (fun j => (hw j).1) (fun j => (hw j).2.2.1) (fun j => (hw j).2.2.2) hSum

#print axioms the_same_original_boundary_holonomy_tori_have_their_actual_smooth_sheet_partition

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyToriHaveTheirActualSmoothSheetPartition
