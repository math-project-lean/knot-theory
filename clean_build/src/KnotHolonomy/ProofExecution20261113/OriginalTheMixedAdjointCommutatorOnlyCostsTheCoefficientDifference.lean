import KnotHolonomy.ProofExecution20261113.OriginalTwoSidedQuaternionDerivativesReadTheActualCurvatureDifference
import Mathlib.Tactic.Abel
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
open OriginalTwoSidedQuaternionDerivativesReadTheActualCurvatureDifference

namespace KnotHolonomy.ProofExecution20261113.OriginalTheMixedAdjointCommutatorOnlyCostsTheCoefficientDifference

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

private def F (C : Conn) (x : X) (i j : Fin 4) : Q :=
  d i (C j) x - d j (C i) x + C i x * C j x - C j x * C i x

private def projection (c : Weights) (C : Conn) (x : X) : Q :=
  ∑ i, ∑ j, c i j x • F C x i j

private def Z (A B A' B' : Conn) (i : Fin 4) (v : FieldQ) (x : X) : Q :=
  (B i x - B' i x) * v x - v x * (A i x - A' i x)

private def remainder (A B A' B' : Conn) (c : Weights) (φ : FieldQ)
    (x : X) (i j : Fin 4) : Q :=
  Z A B A' B' i (row A' B' j (test c φ i j)) x -
    Z A B A' B' j (row A' B' i (test c φ i j)) x

private def gap (A B A' B' : Conn) (x : X) (i : Fin 4) : ℝ :=
  ‖B i x - B' i x‖ + ‖A i x - A' i x‖

private theorem smooth_d (v : FieldQ) (hv : ContDiff ℝ ∞ v) (i : Fin 4) :
    ContDiff ℝ ∞ (d i v) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ v) := hv.fderiv_right (by simp)
  exact h.clm_apply (contDiff_const (c := EuclideanSpace.single i (1 : ℝ)))

private theorem smooth_row (A B : Conn)
    (ha : ∀ i, ContDiff ℝ ∞ (A i)) (hb : ∀ i, ContDiff ℝ ∞ (B i))
    (i : Fin 4) (v : FieldQ) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (row A B i v) := by
  exact ((smooth_d v hv i).add ((hb i).mul hv)).sub (hv.mul (ha i))

private theorem row_support (A B : Conn) (i : Fin 4) (v : FieldQ) :
    tsupport (row A B i v) ⊆ tsupport v := by
  apply closure_minimal _ (isClosed_tsupport v)
  intro x hx
  by_contra h
  have hv : v x = 0 := image_eq_zero_of_notMem_tsupport h
  have hd : d i v x = 0 :=
    image_eq_zero_of_notMem_tsupport (f := d i v) fun hx' =>
      h (tsupport_fderiv_apply_subset (f := v) ℝ (EuclideanSpace.single i (1 : ℝ)) hx')
  exact hx (by simp [row, hv, hd])

private theorem test_support (c : Weights) (φ : FieldQ) (i j : Fin 4) :
    tsupport (test c φ i j) ⊆ tsupport φ :=
  tsupport_smul_subset_right (c i j) φ

private theorem test_rows (A B : Conn) (c : Weights) (φ : FieldQ)
    (ha : ∀ i, ContDiff ℝ ∞ (A i)) (hb : ∀ i, ContDiff ℝ ∞ (B i))
    (hc : ∀ i j, ContDiff ℝ ∞ (c i j))
    (hs : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (i j k : Fin 4) :
    ContDiff ℝ ∞ (row A B k (test c φ i j)) ∧
    tsupport (row A B k (test c φ i j)) ⊆ tsupport φ ∧
    HasCompactSupport (row A B k (test c φ i j)) := by
  have h := (row_support A B k (test c φ i j)).trans (test_support c φ i j)
  exact ⟨smooth_row A B ha hb k (test c φ i j) ((hc i j).smul hs), h,
    hk.of_isClosed_subset (isClosed_tsupport _) h⟩

private theorem mixed_support (A B A' B' : Conn) (c : Weights) (φ : FieldQ) :
    tsupport (mixed A B A' B' c φ) ⊆ tsupport φ := by
  apply closure_minimal _ (isClosed_tsupport φ)
  intro x hx
  by_contra h
  have hz (i j k l : Fin 4) :
      row A B k (row A' B' l (test c φ i j)) x = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    exact fun hm => h (test_support c φ i j
      (row_support A' B' l _ (row_support A B k _ hm)))
  exact hx (by simp [mixed, hz])

-- Only the inner row is differentiated. Replacing the outer coefficients
-- costs a zeroth order term even for an arbitrary quaternion field.
private theorem split_row (A B A' B' : Conn) (v : FieldQ) (i : Fin 4) (x : X) :
    row A B i v x = row A' B' i v x + Z A B A' B' i v x := by
  unfold row Z
  rw [sub_mul, mul_sub]
  abel

private theorem smooth_commutator (A B : Conn)
    (ha : ∀ i, ContDiff ℝ ∞ (A i)) (hb : ∀ i, ContDiff ℝ ∞ (B i))
    (v : FieldQ) (hv : ContDiff ℝ ∞ v) (x : X) (i j : Fin 4) :
    row A B i (row A B j v) x - row A B j (row A B i v) x =
      F B x i j * v x - v x * F A x i j := by
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ :=
    two_sided_quaternion_derivatives_read_the_actual_curvature_difference A B v
  have ha' : ∀ k, DifferentiableAt ℝ (A k) x :=
    fun k => (ha k).differentiable (by simp) x
  have hb' : ∀ k, DifferentiableAt ℝ (B k) x :=
    fun k => (hb k).differentiable (by simp) x
  have hv' : ContDiffAt ℝ 2 v x := hv.contDiffAt.of_le (by simp)
  have he :
      d i (row A B j v) x - d j (row A B i v) x +
        B i x * row A B j v x - B j x * row A B i v x +
        row A B i v x * A j x - row A B j v x * A i x =
      F B x i j * v x - v x * F A x i j :=
    (h.2.2 x ha' hb' hv' i j).1
  rw [← he]
  unfold row
  abel

private theorem weighted_commutator (A B : Conn) (c : Weights) (φ : FieldQ)
    (ha : ∀ i, ContDiff ℝ ∞ (A i)) (hb : ∀ i, ContDiff ℝ ∞ (B i))
    (hc : ∀ i j, ContDiff ℝ ∞ (c i j)) (hs : ContDiff ℝ ∞ φ)
    (x : X) (i j : Fin 4) :
    row A B i (row A B j (test c φ i j)) x -
      row A B j (row A B i (test c φ i j)) x =
      (c i j x • F B x i j) * φ x - φ x * (c i j x • F A x i j) := by
  rw [smooth_commutator A B ha hb (test c φ i j) ((hc i j).smul hs) x i j]
  simp only [test, mul_smul_comm, smul_mul_assoc]

private theorem mixed_entry (A B A' B' : Conn) (c : Weights) (φ : FieldQ)
    (ha : ∀ i, ContDiff ℝ ∞ (A' i)) (hb : ∀ i, ContDiff ℝ ∞ (B' i))
    (hc : ∀ i j, ContDiff ℝ ∞ (c i j)) (hs : ContDiff ℝ ∞ φ)
    (x : X) (i j : Fin 4) :
    row A B i (row A' B' j (test c φ i j)) x -
      row A B j (row A' B' i (test c φ i j)) x =
      (c i j x • F B' x i j) * φ x - φ x * (c i j x • F A' x i j) +
        remainder A B A' B' c φ x i j := by
  rw [split_row A B A' B' _ i x, split_row A B A' B' _ j x,
    ← weighted_commutator A' B' c φ ha hb hc hs x i j]
  unfold remainder
  abel

private theorem mixed_formula (A B A' B' : Conn) (c : Weights) (φ : FieldQ)
    (ha : ∀ i, ContDiff ℝ ∞ (A' i)) (hb : ∀ i, ContDiff ℝ ∞ (B' i))
    (hc : ∀ i j, ContDiff ℝ ∞ (c i j)) (hs : ContDiff ℝ ∞ φ) (x : X) :
    mixed A B A' B' c φ x =
      projection c B' x * φ x - φ x * projection c A' x +
        ∑ i, ∑ j, remainder A B A' B' c φ x i j := by
  unfold mixed projection
  simp only [mixed_entry A B A' B' c φ ha hb hc hs x, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]

private theorem two_sided_bound (a b v : Q) :
    ‖b * v - v * a‖ ≤ (‖b‖ + ‖a‖) * ‖v‖ := by
  calc
    _ ≤ ‖b * v‖ + ‖v * a‖ := norm_sub_le _ _
    _ ≤ ‖b‖ * ‖v‖ + ‖v‖ * ‖a‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = _ := by rw [add_mul, mul_comm ‖a‖ ‖v‖]

private theorem gap_bound (A B A' B' : Conn) (x : X) (i : Fin 4) (v : FieldQ) :
    ‖Z A B A' B' i v x‖ ≤ gap A B A' B' x i * ‖v x‖ :=
  two_sided_bound (A i x - A' i x) (B i x - B' i x) (v x)

private theorem remainder_bound (A B A' B' : Conn) (c : Weights) (φ : FieldQ)
    (x : X) (i j : Fin 4) :
    ‖remainder A B A' B' c φ x i j‖ ≤
      gap A B A' B' x i * ‖row A' B' j (test c φ i j) x‖ +
      gap A B A' B' x j * ‖row A' B' i (test c φ i j) x‖ := by
  unfold remainder
  exact (norm_sub_le _ _).trans (add_le_add
    (gap_bound A B A' B' x i _) (gap_bound A B A' B' x j _))

private theorem mixed_bound (A B A' B' : Conn) (c : Weights) (φ : FieldQ)
    (ha : ∀ i, ContDiff ℝ ∞ (A' i)) (hb : ∀ i, ContDiff ℝ ∞ (B' i))
    (hc : ∀ i j, ContDiff ℝ ∞ (c i j)) (hs : ContDiff ℝ ∞ φ) (x : X) :
    ‖mixed A B A' B' c φ x‖ ≤
      (‖projection c B' x‖ + ‖projection c A' x‖) * ‖φ x‖ +
      ∑ i, ∑ j, (gap A B A' B' x i * ‖row A' B' j (test c φ i j) x‖ +
        gap A B A' B' x j * ‖row A' B' i (test c φ i j) x‖) := by
  rw [mixed_formula A B A' B' c φ ha hb hc hs x]
  refine (norm_add_le _ _).trans (add_le_add
    (two_sided_bound (projection c A' x) (projection c B' x) (φ x)) ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  exact remainder_bound A B A' B' c φ x i j

-- The outer coefficients need only be continuous where the tests live.
-- Every other point has a neighbourhood on which the whole row vanishes.
private theorem outer_continuous (A B : Conn) (U : Set X)
    (ho : IsOpen U) (ha : ∀ i, ContinuousOn (A i) U)
    (hb : ∀ i, ContinuousOn (B i) U)
    (i : Fin 4) (v : FieldQ) (hs : ContDiff ℝ ∞ v) (hu : tsupport v ⊆ U) :
    Continuous (row A B i v) := by
  apply continuous_of_tsupport
  intro x hx
  have hxU := hu (row_support A B i v hx)
  have hax := (ha i).continuousAt (ho.mem_nhds hxU)
  have hbx := (hb i).continuousAt (ho.mem_nhds hxU)
  have hv : ContinuousAt v x := hs.continuous.continuousAt
  have hd : ContinuousAt (d i v) x := (smooth_d v hs i).continuous.continuousAt
  exact (hd.add (hbx.mul hv)).sub (hv.mul hax)

private theorem outer_tests (A B A' B' : Conn) (c : Weights) (φ : FieldQ)
    (ha : ∀ i, ContDiff ℝ ∞ (A' i)) (hb : ∀ i, ContDiff ℝ ∞ (B' i))
    (hc : ∀ i j, ContDiff ℝ ∞ (c i j)) (hs : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) (U : Set X) (ho : IsOpen U) (hu : tsupport φ ⊆ U)
    (hA : ∀ i, ContinuousOn (A i) U) (hB : ∀ i, ContinuousOn (B i) U)
    (i j k l : Fin 4) :
    Continuous (row A B k (row A' B' l (test c φ i j))) ∧
    HasCompactSupport (row A B k (row A' B' l (test c φ i j))) := by
  obtain ⟨hreg, hsub, hcomp⟩ := test_rows A' B' c φ ha hb hc hs hk i j l
  have hout := row_support A B k (row A' B' l (test c φ i j))
  exact ⟨outer_continuous A B U ho hA hB k _ hreg (hsub.trans hu),
    hcomp.of_isClosed_subset (isClosed_tsupport _) hout⟩

private theorem mixed_regular (A B A' B' : Conn) (c : Weights) (φ : FieldQ)
    (ha : ∀ i, ContDiff ℝ ∞ (A' i)) (hb : ∀ i, ContDiff ℝ ∞ (B' i))
    (hc : ∀ i j, ContDiff ℝ ∞ (c i j)) (hs : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) (U : Set X) (ho : IsOpen U) (hu : tsupport φ ⊆ U)
    (hA : ∀ i, ContinuousOn (A i) U) (hB : ∀ i, ContinuousOn (B i) U) :
    (∀ i j k l,
      Continuous (row A B k (row A' B' l (test c φ i j))) ∧
      HasCompactSupport (row A B k (row A' B' l (test c φ i j)))) ∧
    Continuous (mixed A B A' B' c φ) ∧ HasCompactSupport (mixed A B A' B' c φ) := by
  have htest := outer_tests A B A' B' c φ ha hb hc hs hk U ho hu hA hB
  refine ⟨htest, ?_, hk.of_isClosed_subset (isClosed_tsupport _)
    (mixed_support A B A' B' c φ)⟩
  unfold mixed
  refine continuous_finsetSum _ fun i _ => ?_
  refine continuous_finsetSum _ fun j _ => ?_
  exact (htest i j i j).1.sub (htest i j j i).1

theorem the_mixed_adjoint_commutator_only_costs_the_coefficient_difference :
  ∀ (A B A' B' : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (c : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 4) → ℝ)
    (φ : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ),
  (∀ i, ContDiff ℝ ∞ (A' i)) →
  (∀ i, ContDiff ℝ ∞ (B' i)) →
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
  let T := fun x =>
    ∑ i, ∑ j, (D A B i (D A' B' j (ψ i j)) x - D A B j (D A' B' i (ψ i j)) x)
  let Z := fun (k : Fin 4) (v : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ) x =>
    (B k x - B' k x) * v x - v x * (A k x - A' k x)
  (∀ i j k, ContDiff ℝ ∞ (D A' B' k (ψ i j)) ∧
    tsupport (D A' B' k (ψ i j)) ⊆ tsupport φ ∧
    HasCompactSupport (D A' B' k (ψ i j))) ∧
  (∀ x, T x = P B' x * φ x - φ x * P A' x +
    ∑ i, ∑ j, (Z i (D A' B' j (ψ i j)) x - Z j (D A' B' i (ψ i j)) x)) ∧
  (∀ x, ‖T x‖ ≤ (‖P B' x‖ + ‖P A' x‖) * ‖φ x‖ +
    ∑ i, ∑ j, ((‖B i x - B' i x‖ + ‖A i x - A' i x‖) * ‖D A' B' j (ψ i j) x‖ +
      (‖B j x - B' j x‖ + ‖A j x - A' j x‖) * ‖D A' B' i (ψ i j) x‖)) ∧
  tsupport T ⊆ tsupport φ ∧
  ∀ U : Set (EuclideanSpace ℝ (Fin 4)), IsOpen U → tsupport φ ⊆ U →
    (∀ i, ContinuousOn (A i) U) → (∀ i, ContinuousOn (B i) U) →
    (∀ i j k l, Continuous (D A B k (D A' B' l (ψ i j))) ∧
      HasCompactSupport (D A B k (D A' B' l (ψ i j)))) ∧
    Continuous T ∧ HasCompactSupport T := by
  intro A B A' B' c φ ha hb hc hs hk d D ψ F P T Z
  exact ⟨test_rows A' B' c φ ha hb hc hs hk,
    mixed_formula A B A' B' c φ ha hb hc hs,
    mixed_bound A B A' B' c φ ha hb hc hs,
    mixed_support A B A' B' c φ,
    mixed_regular A B A' B' c φ ha hb hc hs hk⟩

private theorem checkedExpected :
  ∀ (A B A' B' : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (c : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 4) → ℝ)
    (φ : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ),
  (∀ i, ContDiff ℝ ∞ (A' i)) →
  (∀ i, ContDiff ℝ ∞ (B' i)) →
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
  let T := fun x =>
    ∑ i, ∑ j, (D A B i (D A' B' j (ψ i j)) x - D A B j (D A' B' i (ψ i j)) x)
  let Z := fun (k : Fin 4) (v : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ) x =>
    (B k x - B' k x) * v x - v x * (A k x - A' k x)
  (∀ i j k, ContDiff ℝ ∞ (D A' B' k (ψ i j)) ∧
    tsupport (D A' B' k (ψ i j)) ⊆ tsupport φ ∧
    HasCompactSupport (D A' B' k (ψ i j))) ∧
  (∀ x, T x = P B' x * φ x - φ x * P A' x +
    ∑ i, ∑ j, (Z i (D A' B' j (ψ i j)) x - Z j (D A' B' i (ψ i j)) x)) ∧
  (∀ x, ‖T x‖ ≤ (‖P B' x‖ + ‖P A' x‖) * ‖φ x‖ +
    ∑ i, ∑ j, ((‖B i x - B' i x‖ + ‖A i x - A' i x‖) * ‖D A' B' j (ψ i j) x‖ +
      (‖B j x - B' j x‖ + ‖A j x - A' j x‖) * ‖D A' B' i (ψ i j) x‖)) ∧
  tsupport T ⊆ tsupport φ ∧
  ∀ U : Set (EuclideanSpace ℝ (Fin 4)), IsOpen U → tsupport φ ⊆ U →
    (∀ i, ContinuousOn (A i) U) → (∀ i, ContinuousOn (B i) U) →
    (∀ i j k l, Continuous (D A B k (D A' B' l (ψ i j))) ∧
      HasCompactSupport (D A B k (D A' B' l (ψ i j)))) ∧
    Continuous T ∧ HasCompactSupport T := the_mixed_adjoint_commutator_only_costs_the_coefficient_difference

end KnotHolonomy.ProofExecution20261113.OriginalTheMixedAdjointCommutatorOnlyCostsTheCoefficientDifference
