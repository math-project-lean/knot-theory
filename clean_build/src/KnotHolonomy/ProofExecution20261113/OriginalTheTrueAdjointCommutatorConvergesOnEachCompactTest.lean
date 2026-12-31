import KnotHolonomy.ProofExecution20261113.OriginalTheMixedAdjointCommutatorOnlyCostsTheCoefficientDifference
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Normed.Group.Bounded

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 380000000

open scoped ContDiff InnerProductSpace Classical Topology
open MeasureTheory Filter
open KnotHolonomy.ProofExecution20261113
open OriginalTheMixedAdjointCommutatorOnlyCostsTheCoefficientDifference

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTrueAdjointCommutatorConvergesOnEachCompactTest

private abbrev X := EuclideanSpace ℝ (Fin 4)
private abbrev Q := Quaternion ℝ
private abbrev FieldQ := X → Q
private abbrev Conn := Fin 4 → FieldQ
private abbrev Weights := Fin 4 → Fin 4 → X → ℝ

private def d (i : Fin 4) (v : FieldQ) (x : X) : Q :=
  fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))

private def row (A B : Conn) (i : Fin 4) (v : FieldQ) (x : X) : Q :=
  d i v x + B i x * v x - v x * A i x

private def test (c : Weights) (φ : FieldQ) (i j : Fin 4) (x : X) : Q :=
  c i j x • φ x

private def F (C : Conn) (x : X) (i j : Fin 4) : Q :=
  d i (C j) x - d j (C i) x + C i x * C j x - C j x * C i x

private def projection (c : Weights) (C : Conn) (x : X) : Q :=
  ∑ i, ∑ j, c i j x • F C x i j


private def Vanishing {E : Type} [NormedAddCommGroup E]
    (μ : Measure X) (f : ℕ → X → E) : Prop :=
  (∀ n, MemLp (f n) 2 μ) ∧ Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0)

section
open scoped ENNReal

private theorem norms {μ : Measure X} {f : ℕ → FieldQ} (hf : Vanishing μ f) :
    Vanishing μ (fun n x => ‖f n x‖) := by
  refine ⟨fun n => (hf.1 n).norm, hf.2.congr' (Eventually.of_forall fun n => ?_)⟩
  exact (eLpNorm_norm (f n) (hf.1 n).aestronglyMeasurable).symm

private theorem plus {μ : Measure X} {f g : ℕ → X → ℝ}
    (hf : Vanishing μ f) (hg : Vanishing μ g) :
    Vanishing μ (fun n x => f n x + g n x) := by
  refine ⟨fun n => (hf.1 n).add (hg.1 n), ?_⟩
  have h := hf.2.add hg.2
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) (fun n => ?_)
  exact eLpNorm_add_le (f := f n) (g := g n) (by norm_num : (1 : ℝ≥0∞) ≤ 2)

private theorem times {μ : Measure X} {f : ℕ → X → ℝ}
    (hf : Vanishing μ f) (C : ℝ) :
    Vanishing μ (fun n x => C * f n x) := by
  refine ⟨fun n => (hf.1 n).const_smul C, ?_⟩
  have h := ENNReal.Tendsto.const_mul (a := ‖C‖ₑ) hf.2 (Or.inr enorm_ne_top)
  rw [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  exact (eLpNorm_const_smul C (f n) 2 μ).symm

private theorem finite {μ : Measure X} {f : Fin 4 → ℕ → X → ℝ}
    (hf : ∀ i, Vanishing μ (f i)) :
    Vanishing μ (fun n x => ∑ i, f i n x) := by
  refine ⟨fun n => memLp_finsetSum (f := fun i => f i n) Finset.univ
    (fun i _ => (hf i).1 n), ?_⟩
  have h := tendsto_finsetSum Finset.univ (fun i _ => (hf i).2)
  simp only [Finset.sum_const_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) (fun n => ?_)
  change eLpNorm (fun x => ∑ i, f i n x) 2 μ ≤ ∑ i, eLpNorm (f i n) 2 μ
  have he : (fun x => ∑ i, f i n x) = ∑ i, f i n := by
    funext x
    rw [Finset.sum_apply]
  rw [he]
  exact
    (eLpNorm_sum_le (μ := μ) (s := Finset.univ) (f := fun i => f i n)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2))

-- The right hand side only needs to be square integrable on K.
private theorem localized {U K : Set X} (hK : MeasurableSet K)
    (hu : K ⊆ U) {f : ℕ → FieldQ} {g : ℕ → X → ℝ}
    (hc : ∀ n, Continuous (f n)) (hs : ∀ n, Function.support (f n) ⊆ K)
    (hg : Vanishing (volume.restrict K) g)
    (hb : ∀ n, ∀ x ∈ K, ‖f n x‖ ≤ g n x) :
    Vanishing (volume.restrict U) f := by
  have hle (n : ℕ) : eLpNorm (f n) 2 (volume.restrict U) ≤
      eLpNorm (g n) 2 (volume.restrict K) := by
    have hm : AEStronglyMeasurable (f n) volume := (hc n).aestronglyMeasurable
    rw [eLpNorm_restrict_eq_of_support_subset hm ((hs n).trans hu),
      ← eLpNorm_restrict_eq_of_support_subset hm (hs n)]
    exact eLpNorm_mono_ae_real hm.restrict ((ae_restrict_mem hK).mono (hb n))
  exact ⟨fun n => (hle n).trans_lt (hg.1 n),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg.2
      (fun _ => bot_le) hle⟩

end

private def gap (A B : Conn) (An Bn : ℕ → Conn) (i : Fin 4) (n : ℕ) (x : X) : ℝ :=
  ‖Bn n i x - B i x‖ + ‖An n i x - A i x‖

private theorem gap_nonneg (A B : Conn) (An Bn : ℕ → Conn)
    (i : Fin 4) (n : ℕ) (x : X) : 0 ≤ gap A B An Bn i n x :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)

private def cost (A B : Conn) (An Bn : ℕ → Conn) (c : Weights)
    (C : ℝ) (n : ℕ) (x : X) : ℝ :=
  C * (‖projection c (Bn n) x‖ + ‖projection c (An n) x‖) +
    ∑ i, ∑ j, (C * gap A B An Bn i n x + C * gap A B An Bn j n x)

private theorem cost_limit (A B : Conn) (An Bn : ℕ → Conn) (c : Weights)
    (C : ℝ) (ν : Measure X)
    (ha : Vanishing ν (fun n => projection c (An n)))
    (hb : Vanishing ν (fun n => projection c (Bn n)))
    (hg : ∀ i, Vanishing ν (gap A B An Bn i)) :
    Vanishing ν (cost A B An Bn c C) := by
  unfold cost
  refine plus (g := fun n x => ∑ i, ∑ j, (C * gap A B An Bn i n x + C * gap A B An Bn j n x))
    (times (plus (norms hb) (norms ha)) C) ?_
  refine finite (f := fun i n x => ∑ j, (C * gap A B An Bn i n x + C * gap A B An Bn j n x)) ?_
  intro i
  refine finite (f := fun j n x => C * gap A B An Bn i n x + C * gap A B An Bn j n x) ?_
  intro j
  exact plus (times (hg i) C) (times (hg j) C)

private def error (A B : Conn) (An Bn : ℕ → Conn) (k : Fin 4)
    (v : FieldQ) (n : ℕ) (x : X) : Q :=
  row (An n) (Bn n) k v x - row A B k v x

private theorem error_eq (A B : Conn) (An Bn : ℕ → Conn) (k : Fin 4)
    (v : FieldQ) (n : ℕ) (x : X) :
    error A B An Bn k v n x =
      (Bn n k x - B k x) * v x - v x * (An n k x - A k x) := by
  simp only [error, row, sub_mul, mul_sub]
  abel

private theorem error_limit (A B : Conn) (An Bn : ℕ → Conn)
    (U K : Set X) (ho : IsOpen U) (hu : K ⊆ U) (hk : IsCompact K)
    (hA : ∀ i, ContinuousOn (A i) U) (hB : ∀ i, ContinuousOn (B i) U)
    (ha : ∀ n i, ContDiff ℝ ∞ (An n i)) (hb : ∀ n i, ContDiff ℝ ∞ (Bn n i))
    (k : Fin 4) (v : FieldQ) (hv : Continuous v) (hs : tsupport v ⊆ K)
    (hg : Vanishing (volume.restrict K) (gap A B An Bn k)) :
    Vanishing (volume.restrict U) (error A B An Bn k v) := by
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn hv.continuousOn
  have hsub (n : ℕ) : Function.support (error A B An Bn k v n) ⊆ K := by
    intro x hx
    by_contra h
    have hvx : v x = 0 := image_eq_zero_of_notMem_tsupport (fun h' => h (hs h'))
    exact hx (by simp [error_eq, hvx])
  refine localized hk.measurableSet hu ?_ hsub (times hg C) ?_
  · intro n
    apply continuous_of_tsupport
    intro x hx
    have hxU := hu (closure_minimal (hsub n) hk.isClosed hx)
    have hax := (ha n k).continuous.continuousAt.sub
      ((hA k).continuousAt (ho.mem_nhds hxU))
    have hbx := (hb n k).continuous.continuousAt.sub
      ((hB k).continuousAt (ho.mem_nhds hxU))
    rw [show error A B An Bn k v n = _ from funext (error_eq A B An Bn k v n)]
    exact (hbx.mul hv.continuousAt).sub (hv.continuousAt.mul hax)
  · intro n x hx
    rw [error_eq]
    calc
      _ ≤ _ := norm_sub_le _ _
      _ ≤ ‖Bn n k x - B k x‖ * ‖v x‖ + ‖v x‖ * ‖An n k x - A k x‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = ‖v x‖ * gap A B An Bn k n x := by
        rw [gap, mul_add, mul_comm ‖v x‖ ‖Bn n k x - B k x‖]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hC x hx) (gap_nonneg _ _ _ _ _ _ _)

private theorem swap_bound (A B : Conn) (An Bn : ℕ → Conn) (n : ℕ)
    (i : Fin 4) (x : X) (v : Q) (C : ℝ) (hv : ‖v‖ ≤ C) :
    (‖B i x - Bn n i x‖ + ‖A i x - An n i x‖) * ‖v‖ ≤
      C * gap A B An Bn i n x := by
  rw [norm_sub_rev (B i x), norm_sub_rev (A i x), mul_comm]
  exact mul_le_mul_of_nonneg_right hv (gap_nonneg _ _ _ _ _ _ _)

theorem the_true_adjoint_commutator_converges_on_each_compact_test :
∀ (A B : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (An Bn : ℕ → Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (c : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 4) → ℝ)
    (φ : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (U : Set (EuclideanSpace ℝ (Fin 4))),
  IsOpen U → tsupport φ ⊆ U →
  (∀ i, ContinuousOn (A i) U) → (∀ i, ContinuousOn (B i) U) →
  (∀ n i, ContDiff ℝ ∞ (An n i)) → (∀ n i, ContDiff ℝ ∞ (Bn n i)) →
  (∀ i j, ContDiff ℝ ∞ (c i j)) →
  ContDiff ℝ ∞ φ → HasCompactSupport φ →
  let d := fun (i : Fin 4) (v : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) =>
      fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
  let D := fun (C E : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (i : Fin 4) (v : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ) x =>
      d i v x + E i x * v x - v x * C i x
  let ψ := fun (i j : Fin 4) x => c i j x • φ x
  let F := fun (C : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (i j : Fin 4) =>
      d i (C j) x - d j (C i) x + C i x * C j x - C j x * C i x
  let P := fun (C : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ) x =>
    ∑ i, ∑ j, c i j x • F C x i j
  let μ := volume.restrict U
  let ν := volume.restrict (tsupport φ)
  let small := fun (f : ℕ → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ) =>
    (∀ n, MemLp (f n) 2 ν) ∧ Tendsto (fun n => eLpNorm (f n) 2 ν) atTop (𝓝 0)
  small (fun n => P (An n)) → small (fun n => P (Bn n)) →
  (∀ i, small (fun n x => An n i x - A i x)) →
  (∀ i, small (fun n x => Bn n i x - B i x)) →
  ∀ C : ℝ, 0 ≤ C →
  (∀ x ∈ tsupport φ, ‖φ x‖ ≤ C) →
  (∀ n i j k, ∀ x ∈ tsupport φ, ‖D (An n) (Bn n) k (ψ i j) x‖ ≤ C) →
  let T := fun n x =>
    ∑ i, ∑ j, (D A B i (D (An n) (Bn n) j (ψ i j)) x -
      D A B j (D (An n) (Bn n) i (ψ i j)) x)
  let E := fun n i j k x => D (An n) (Bn n) k (ψ i j) x - D A B k (ψ i j) x
  ((∀ n, MemLp (T n) 2 μ) ∧ Tendsto (fun n => eLpNorm (T n) 2 μ) atTop (𝓝 0)) ∧
  ∀ i j k, (∀ n, MemLp (E n i j k) 2 μ) ∧
    Tendsto (fun n => eLpNorm (E n i j k) 2 μ) atTop (𝓝 0) := by
  intro A B An Bn c φ U ho hu hA hB ha hb hc hφ hk d D ψ F P μ ν small
    hpa hpb hda hdb C _hC h0 h1 T E
  have hg (i : Fin 4) : Vanishing ν (gap A B An Bn i) :=
    plus (norms (f := fun n x => Bn n i x - B i x) (hdb i))
      (norms (f := fun n x => An n i x - A i x) (hda i))
  have hp (n : ℕ) :=
    the_mixed_adjoint_commutator_only_costs_the_coefficient_difference
      A B (An n) (Bn n) c φ (ha n) (hb n) hc hφ hk
  constructor
  · have hl := cost_limit A B An Bn c C ν hpa hpb hg
    change Vanishing μ T
    refine localized (f := T) (isClosed_tsupport φ).measurableSet hu ?_ ?_ hl ?_
    · intro n
      exact ((hp n).2.2.2.2 U ho hu hA hB).2.1
    · intro n
      exact (subset_tsupport (T n)).trans (hp n).2.2.2.1
    · intro n x hx
      refine ((hp n).2.2.1 x).trans (add_le_add ?_ ?_)
      · rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (h0 x hx) (add_nonneg (norm_nonneg _) (norm_nonneg _))
      · refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
        exact add_le_add
          (swap_bound A B An Bn n i x _ C (h1 n i j j x hx))
          (swap_bound A B An Bn n j x _ C (h1 n i j i x hx))
  · intro i j k
    exact error_limit A B An Bn U (tsupport φ) ho hu hk hA hB ha hb k
      (ψ i j) ((hc i j).continuous.smul hφ.continuous)
      (tsupport_smul_subset_right (c i j) φ) (hg k)

private theorem checkedExpected :
  ∀ (A B : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (An Bn : ℕ → Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (c : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 4) → ℝ)
    (φ : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (U : Set (EuclideanSpace ℝ (Fin 4))),
  IsOpen U → tsupport φ ⊆ U →
  (∀ i, ContinuousOn (A i) U) → (∀ i, ContinuousOn (B i) U) →
  (∀ n i, ContDiff ℝ ∞ (An n i)) → (∀ n i, ContDiff ℝ ∞ (Bn n i)) →
  (∀ i j, ContDiff ℝ ∞ (c i j)) →
  ContDiff ℝ ∞ φ → HasCompactSupport φ →
  let d := fun (i : Fin 4) (v : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) =>
      fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
  let D := fun (C E : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (i : Fin 4) (v : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ) x =>
      d i v x + E i x * v x - v x * C i x
  let ψ := fun (i j : Fin 4) x => c i j x • φ x
  let F := fun (C : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (i j : Fin 4) =>
      d i (C j) x - d j (C i) x + C i x * C j x - C j x * C i x
  let P := fun (C : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ) x =>
    ∑ i, ∑ j, c i j x • F C x i j
  let μ := volume.restrict U
  let ν := volume.restrict (tsupport φ)
  let small := fun (f : ℕ → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ) =>
    (∀ n, MemLp (f n) 2 ν) ∧ Tendsto (fun n => eLpNorm (f n) 2 ν) atTop (𝓝 0)
  small (fun n => P (An n)) → small (fun n => P (Bn n)) →
  (∀ i, small (fun n x => An n i x - A i x)) →
  (∀ i, small (fun n x => Bn n i x - B i x)) →
  ∀ C : ℝ, 0 ≤ C →
  (∀ x ∈ tsupport φ, ‖φ x‖ ≤ C) →
  (∀ n i j k, ∀ x ∈ tsupport φ, ‖D (An n) (Bn n) k (ψ i j) x‖ ≤ C) →
  let T := fun n x =>
    ∑ i, ∑ j, (D A B i (D (An n) (Bn n) j (ψ i j)) x -
      D A B j (D (An n) (Bn n) i (ψ i j)) x)
  let E := fun n i j k x => D (An n) (Bn n) k (ψ i j) x - D A B k (ψ i j) x
  ((∀ n, MemLp (T n) 2 μ) ∧ Tendsto (fun n => eLpNorm (T n) 2 μ) atTop (𝓝 0)) ∧
  ∀ i j k, (∀ n, MemLp (E n i j k) 2 μ) ∧
    Tendsto (fun n => eLpNorm (E n i j k) 2 μ) atTop (𝓝 0) := the_true_adjoint_commutator_converges_on_each_compact_test

end KnotHolonomy.ProofExecution20261113.OriginalTheTrueAdjointCommutatorConvergesOnEachCompactTest
