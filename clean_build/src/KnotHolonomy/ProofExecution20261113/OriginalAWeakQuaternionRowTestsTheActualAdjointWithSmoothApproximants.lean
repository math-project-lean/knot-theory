import KnotHolonomy.ProofExecution20261113.OriginalTheMixedAdjointCommutatorOnlyCostsTheCoefficientDifference
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Const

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

open scoped ContDiff InnerProductSpace Classical
open KnotHolonomy.ProofExecution20261113
open scoped Topology
open MeasureTheory Filter
open OriginalTheMixedAdjointCommutatorOnlyCostsTheCoefficientDifference

namespace KnotHolonomy.ProofExecution20261113.OriginalAWeakQuaternionRowTestsTheActualAdjointWithSmoothApproximants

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

private def mixed (A B A' B' : Conn) (c : Weights) (φ : FieldQ) (x : X) : Q :=
  ∑ i, ∑ j, (row A B i (row A' B' j (test c φ i j)) x -
    row A B j (row A' B' i (test c φ i j)) x)

private def residual (μ : Measure X) (r A' B' : Conn) (c : Weights) (φ : FieldQ) : ℝ :=
  ∑ i, ∑ j,
    ((∫ x, ⟪r i x, row A' B' j (test c φ i j) x⟫_ℝ ∂μ) -
      ∫ x, ⟪r j x, row A' B' i (test c φ i j) x⟫_ℝ ∂μ)

private theorem integrable_pair {μ : Measure X} {f g : FieldQ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => ⟪f x, g x⟫_ℝ) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  exact congrArg₂ (inner ℝ) hx hy

private theorem pair_bound {μ : Measure X} {f g : FieldQ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, ⟪f x, g x⟫_ℝ ∂μ| ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have he : (∫ x, ⟪f x, g x⟫_ℝ ∂μ) = ⟪hf.toLp f, hg.toLp g⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    exact congrArg₂ (inner ℝ) hx.symm hy.symm
  rw [he, ← Lp.norm_toLp f hf, ← Lp.norm_toLp g hg]
  exact abs_real_inner_le_norm _ _

private theorem integrate_pairs (μ : Measure X) (w : FieldQ)
    (f g : Fin 4 → Fin 4 → FieldQ)
    (hf : ∀ i j, Integrable (fun x => ⟪w x, f i j x⟫_ℝ) μ)
    (hg : ∀ i j, Integrable (fun x => ⟪w x, g i j x⟫_ℝ) μ) :
    (∫ x, ⟪w x, ∑ i, ∑ j, (f i j x - g i j x)⟫_ℝ ∂μ) =
    ∑ i, ∑ j, ((∫ x, ⟪w x, f i j x⟫_ℝ ∂μ) - ∫ x, ⟪w x, g i j x⟫_ℝ ∂μ) := by
  let p := fun i j x => ⟪w x, f i j x⟫_ℝ - ⟪w x, g i j x⟫_ℝ
  have hp (i j : Fin 4) : Integrable (p i j) μ := (hf i j).sub (hg i j)
  have hq (i : Fin 4) : Integrable (fun x => ∑ j, p i j x) μ :=
    integrable_finsetSum _ (f := p i) fun j _ => hp i j
  simp only [inner_sum, inner_sub_right]
  change (∫ x, ∑ i, ∑ j, p i j x ∂μ) = _
  rw [integral_finsetSum _ (f := fun i x => ∑ j, p i j x) (fun i _ => hq i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (f := p i) (fun j _ => hp i j)]
  apply Finset.sum_congr rfl
  intro j _
  exact integral_sub (hf i j) (hg i j)

private def weak (U : Set X) (A B : Conn) (w : FieldQ) (r : Conn) : Prop :=
  ∀ (i : Fin 4) (v : FieldQ), ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ U →
    (∫ x, ⟪r i x, v x⟫_ℝ ∂(volume.restrict U)) +
    (∫ x, ⟪w x, row A B i v x⟫_ℝ ∂(volume.restrict U)) = 0

private theorem apply_rows (U : Set X) (A B : Conn) (w : FieldQ) (r : Conn)
    (c : Weights) (φ : FieldQ) (ho : IsOpen U) (hu : tsupport φ ⊆ U)
    (hA : ∀ i, ContinuousOn (A i) U) (hB : ∀ i, ContinuousOn (B i) U)
    (hc : ∀ i j, ContDiff ℝ ∞ (c i j)) (hs : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) (hw : MemLp w 2 (volume.restrict U))
    (hr : ∀ i, MemLp (r i) 2 (volume.restrict U)) (hd : weak U A B w r)
    (A' B' : Conn) (ha : ∀ i, ContDiff ℝ ∞ (A' i)) (hb : ∀ i, ContDiff ℝ ∞ (B' i)) :
    let μ := volume.restrict U
    let T := mixed A B A' B' c φ
    let R := residual μ r A' B' c φ
    MemLp T 2 μ ∧
    (∀ i j k l, Integrable (fun x => ⟪r k x, row A' B' l (test c φ i j) x⟫_ℝ) μ ∧
      Integrable (fun x => ⟪w x, row A B k (row A' B' l (test c φ i j)) x⟫_ℝ) μ) ∧
    (∫ x, ⟪w x, T x⟫_ℝ ∂μ) + R = 0 ∧
    |R| ≤ (eLpNorm w 2 μ).toReal * (eLpNorm T 2 μ).toReal := by
  intro μ T R
  obtain ⟨ht, _, _, _, hreg⟩ :=
    the_mixed_adjoint_commutator_only_costs_the_coefficient_difference
      A B A' B' c φ ha hb hc hs hk
  obtain ⟨hout, hcont, hcomp⟩ := hreg U ho hu hA hB
  have hT : MemLp T 2 μ := hcont.memLp_of_hasCompactSupport hcomp
  let v := fun i j l => row A' B' l (test c φ i j)
  let z := fun i j k l => row A B k (v i j l)
  have hint (i j k l : Fin 4) :
      Integrable (fun x => ⟪r k x, v i j l x⟫_ℝ) μ ∧
      Integrable (fun x => ⟪w x, z i j k l x⟫_ℝ) μ := by
    obtain ⟨hvs, _, hvk⟩ := ht i j l
    obtain ⟨hzs, hzk⟩ := hout i j k l
    have hv : MemLp (v i j l) 2 μ := hvs.continuous.memLp_of_hasCompactSupport hvk
    have hz : MemLp (z i j k l) 2 μ := hzs.memLp_of_hasCompactSupport hzk
    exact ⟨integrable_pair (hr k) hv, integrable_pair hw hz⟩
  have htest (i j k l : Fin 4) :
      (∫ x, ⟪r k x, v i j l x⟫_ℝ ∂μ) + (∫ x, ⟪w x, z i j k l x⟫_ℝ ∂μ) = 0 := by
    obtain ⟨hvs, hvu, hvk⟩ := ht i j l
    exact hd k (v i j l) hvs hvk (hvu.trans hu)
  have he : (∫ x, ⟪w x, T x⟫_ℝ ∂μ) + R = 0 := by
    have hp := integrate_pairs μ w (fun i j => z i j i j) (fun i j => z i j j i)
      (fun i j => (hint i j i j).2) (fun i j => (hint i j j i).2)
    change (∫ x, ⟪w x, ∑ i, ∑ j, (z i j i j x - z i j j i x)⟫_ℝ ∂μ) +
      (∑ i, ∑ j, ((∫ x, ⟪r i x, v i j j x⟫_ℝ ∂μ) -
        ∫ x, ⟪r j x, v i j i x⟫_ℝ ∂μ)) = 0
    rw [hp, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro j _
    rw [eq_neg_of_add_eq_zero_left (htest i j i j),
      eq_neg_of_add_eq_zero_left (htest i j j i)]
    abel
  refine ⟨hT, hint, he, ?_⟩
  rw [eq_neg_of_add_eq_zero_right he, abs_neg]
  exact pair_bound hw hT

theorem a_weak_quaternion_row_tests_the_actual_adjoint_with_smooth_approximants :
  ∀ (U : Set (EuclideanSpace ℝ (Fin 4)))
    (A B : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (w : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (r : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (c : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 4) → ℝ)
    (φ : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ),
  IsOpen U → tsupport φ ⊆ U →
  (∀ i, ContinuousOn (A i) U) → (∀ i, ContinuousOn (B i) U) →
  (∀ i j, ContDiff ℝ ∞ (c i j)) → ContDiff ℝ ∞ φ → HasCompactSupport φ →
  let μ := volume.restrict U
  let d := fun (i : Fin 4) (v : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) =>
      fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
  let D := fun (C E : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (i : Fin 4) (v : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ) x =>
      d i v x + E i x * v x - v x * C i x
  let ψ := fun (i j : Fin 4) x => c i j x • φ x
  MemLp w 2 μ → (∀ i, MemLp (r i) 2 μ) →
  (∀ (i : Fin 4) (v : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ),
    ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ U →
      (∫ x, ⟪r i x, v x⟫_ℝ ∂μ) + (∫ x, ⟪w x, D A B i v x⟫_ℝ ∂μ) = 0) →
  let T := fun (A' B' : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ) x =>
    ∑ i, ∑ j, (D A B i (D A' B' j (ψ i j)) x - D A B j (D A' B' i (ψ i j)) x)
  let R := fun (A' B' : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ) =>
    ∑ i, ∑ j, ((∫ x, ⟪r i x, D A' B' j (ψ i j) x⟫_ℝ ∂μ) -
      ∫ x, ⟪r j x, D A' B' i (ψ i j) x⟫_ℝ ∂μ)
  (∀ A' B' : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ,
    (∀ i, ContDiff ℝ ∞ (A' i)) → (∀ i, ContDiff ℝ ∞ (B' i)) →
    MemLp (T A' B') 2 μ ∧
    (∀ i j k l, Integrable (fun x => ⟪r k x, D A' B' l (ψ i j) x⟫_ℝ) μ ∧
      Integrable (fun x => ⟪w x, D A B k (D A' B' l (ψ i j)) x⟫_ℝ) μ) ∧
    (∫ x, ⟪w x, T A' B' x⟫_ℝ ∂μ) + R A' B' = 0 ∧
    |R A' B'| ≤ (eLpNorm w 2 μ).toReal * (eLpNorm (T A' B') 2 μ).toReal) ∧
  ∀ a b : ℕ → Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ,
    (∀ n i, ContDiff ℝ ∞ (a n i)) → (∀ n i, ContDiff ℝ ∞ (b n i)) →
    Tendsto (fun n => (eLpNorm (T (a n) (b n)) 2 μ).toReal) atTop (𝓝 0) →
    Tendsto (fun n => R (a n) (b n)) atTop (𝓝 0) := by
  intro U A B w r c φ ho hu hA hB hc hs hk μ d D ψ hw hr hd T R
  have h := apply_rows U A B w r c φ ho hu hA hB hc hs hk hw hr hd
  refine ⟨h, ?_⟩
  intro a b ha hb hlim
  have hbound : Tendsto
      (fun n => (eLpNorm w 2 μ).toReal * (eLpNorm (T (a n) (b n)) 2 μ).toReal)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul (eLpNorm w 2 μ).toReal
  refine squeeze_zero_norm (fun n => ?_) hbound
  rw [Real.norm_eq_abs]
  exact (h (a n) (b n) (ha n) (hb n)).2.2.2

private theorem checkedExpected :
  ∀ (U : Set (EuclideanSpace ℝ (Fin 4)))
    (A B : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (w : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (r : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (c : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 4) → ℝ)
    (φ : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ),
  IsOpen U → tsupport φ ⊆ U →
  (∀ i, ContinuousOn (A i) U) → (∀ i, ContinuousOn (B i) U) →
  (∀ i j, ContDiff ℝ ∞ (c i j)) → ContDiff ℝ ∞ φ → HasCompactSupport φ →
  let μ := volume.restrict U
  let d := fun (i : Fin 4) (v : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) =>
      fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
  let D := fun (C E : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (i : Fin 4) (v : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ) x =>
      d i v x + E i x * v x - v x * C i x
  let ψ := fun (i j : Fin 4) x => c i j x • φ x
  MemLp w 2 μ → (∀ i, MemLp (r i) 2 μ) →
  (∀ (i : Fin 4) (v : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ),
    ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ U →
      (∫ x, ⟪r i x, v x⟫_ℝ ∂μ) + (∫ x, ⟪w x, D A B i v x⟫_ℝ ∂μ) = 0) →
  let T := fun (A' B' : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ) x =>
    ∑ i, ∑ j, (D A B i (D A' B' j (ψ i j)) x - D A B j (D A' B' i (ψ i j)) x)
  let R := fun (A' B' : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ) =>
    ∑ i, ∑ j, ((∫ x, ⟪r i x, D A' B' j (ψ i j) x⟫_ℝ ∂μ) -
      ∫ x, ⟪r j x, D A' B' i (ψ i j) x⟫_ℝ ∂μ)
  (∀ A' B' : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ,
    (∀ i, ContDiff ℝ ∞ (A' i)) → (∀ i, ContDiff ℝ ∞ (B' i)) →
    MemLp (T A' B') 2 μ ∧
    (∀ i j k l, Integrable (fun x => ⟪r k x, D A' B' l (ψ i j) x⟫_ℝ) μ ∧
      Integrable (fun x => ⟪w x, D A B k (D A' B' l (ψ i j)) x⟫_ℝ) μ) ∧
    (∫ x, ⟪w x, T A' B' x⟫_ℝ ∂μ) + R A' B' = 0 ∧
    |R A' B'| ≤ (eLpNorm w 2 μ).toReal * (eLpNorm (T A' B') 2 μ).toReal) ∧
  ∀ a b : ℕ → Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ,
    (∀ n i, ContDiff ℝ ∞ (a n i)) → (∀ n i, ContDiff ℝ ∞ (b n i)) →
    Tendsto (fun n => (eLpNorm (T (a n) (b n)) 2 μ).toReal) atTop (𝓝 0) →
    Tendsto (fun n => R (a n) (b n)) atTop (𝓝 0) := a_weak_quaternion_row_tests_the_actual_adjoint_with_smooth_approximants

end KnotHolonomy.ProofExecution20261113.OriginalAWeakQuaternionRowTestsTheActualAdjointWithSmoothApproximants
