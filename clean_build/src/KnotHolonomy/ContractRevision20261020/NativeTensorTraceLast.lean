import KnotHolonomy.ContractRevision20261020.PositiveWeightTwoTensorContraction
import Mathlib.LinearAlgebra.Multilinear.Curry

/-! Contraction of the last two slots of the SAME original tensor.
The construction retains the original tangent topology, and its all-rank
norm bound uses every coefficient of the original tensor. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261020.NativeTensorTraceLast
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open NativeCovariantCalculus NativeMetricCoordinates

section Finite
variable {I R : Type*} [Fintype I] [AddCommMonoid R]

theorem nativeSum_snoc {p : ℕ} (f : (Fin (p+1) → I) → R) :
    (∑ v : Fin (p+1) → I, f v) = ∑ v : Fin p → I, ∑ i : I, f (Fin.snoc v i) := by
  classical
  calc
    _ = ∑ i : I, ∑ v : Fin p → I, f (Fin.snoc v i) := by
      have h := Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (p+1) => I)).symm f
        (fun iv : I × (Fin p → I) => f (Fin.snoc iv.2 iv.1)) (by
          intro v
          change f v = f (Fin.snoc (Fin.init v) (v (Fin.last p)))
          rw [Fin.snoc_init_self])
      simpa only [Fintype.sum_prod_type] using h
    _ = _ := Finset.sum_comm

theorem nativeTrace_snoc_map {A B : Type*} {p : ℕ} (f : A → B)
    (v : Fin p → A) (w : A) :
    (fun i : Fin (p+1) => f (Fin.snoc (α := fun _ : Fin (p+1) => A) v w i)) =
      Fin.snoc (α := fun _ : Fin (p+1) => B) (fun i : Fin p => f (v i)) (f w) :=
  Fin.comp_snoc f v w

end Finite

section Algebra
variable {T W : Type*} [AddCommGroup T] [Module ℝ T] [TopologicalSpace T]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Fixing the last argument uses only the original tangent topology.
No auxiliary norm on the tangent fiber or on a space of multilinear maps
is introduced. -/
def nativeTensorFixLast {p : ℕ}
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => T) W) (w : T) :
    ContinuousMultilinearMap ℝ (fun _ : Fin p => T) W where
  toMultilinearMap := (LinearMap.applyₗ w).compMultilinearMap
    (MultilinearMap.curryRight (n := p) (M := fun _ : Fin (p+1) => T) B.toMultilinearMap)
  cont := by
    change Continuous (fun v : Fin p → T => B (Fin.snoc v w))
    apply B.cont.comp
    apply continuous_pi
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa only [Fin.snoc_last] using (continuous_const : Continuous (fun _ : Fin p → T => w))
    · simpa only [Fin.snoc_castSucc] using (continuous_apply i : Continuous (fun v : Fin p → T => v i))

theorem nativeTensorFixLast_apply {p : ℕ}
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => T) W)
    (w : T) (v : Fin p → T) : nativeTensorFixLast B w v = B (Fin.snoc v w) := rfl

theorem nativeTensor_last_sum {p : ℕ} {ι : Type*} [Fintype ι]
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => T) W)
    (v : Fin p → T) (w : ι → T) :
    B (Fin.snoc v (∑ i, w i)) = ∑ i, B (Fin.snoc v (w i)) := by
  exact map_sum (MultilinearMap.curryRight (n := p)
    (M := fun _ : Fin (p+1) => T) B.toMultilinearMap v) w Finset.univ

theorem nativeTensor_last_smul {p : ℕ}
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => T) W)
    (v : Fin p → T) (c : ℝ) (w : T) :
    B (Fin.snoc v (c • w)) = c • B (Fin.snoc v w) :=
  MultilinearMap.snoc_smul B.toMultilinearMap v c w

theorem nativeTensor_lastTwo_sum_left {p : ℕ} {ι : Type*} [Fintype ι]
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin (p+2) => T) W)
    (v : Fin p → T) (w : ι → T) (u : T) :
    B (Fin.snoc (Fin.snoc v (∑ i, w i)) u) =
      ∑ i, B (Fin.snoc (Fin.snoc v (w i)) u) :=
  nativeTensor_last_sum (nativeTensorFixLast B u) v w

theorem nativeTensor_lastTwo_smul_left {p : ℕ}
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin (p+2) => T) W)
    (v : Fin p → T) (c : ℝ) (w u : T) :
    B (Fin.snoc (Fin.snoc v (c • w)) u) =
      c • B (Fin.snoc (Fin.snoc v w) u) :=
  nativeTensor_last_smul (nativeTensorFixLast B u) v c w

end Algebra

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  (g : SmoothMetric (n := n) M)

def nativeTensorTraceLast {p : ℕ} (B : Tensor (n := n) (V := V) (p+2)) :
    Tensor (n := n) (V := V) p := fun q =>
  ∑ i : Fin n, nativeTensorFixLast (nativeTensorFixLast (B q) (metricFrame g q i))
    (metricFrame g q i)

theorem nativeTensorTraceLast_apply {p : ℕ} (B : Tensor (n := n) (V := V) (p+2))
    (q : M) (v : Fin p → TangentSpace (𝓡 n) q) :
    nativeTensorTraceLast g B q v =
      ∑ i : Fin n, B q (Fin.snoc (Fin.snoc v (metricFrame g q i)) (metricFrame g q i)) := by
  simp only [nativeTensorTraceLast,ContinuousMultilinearMap.sum_apply,nativeTensorFixLast_apply]

theorem nativeTensorTraceLast_add {p : ℕ} (B C : Tensor (n := n) (V := V) (p+2)) :
    nativeTensorTraceLast g (B+C) = nativeTensorTraceLast g B+nativeTensorTraceLast g C := by
  funext q
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [Pi.add_apply,ContinuousMultilinearMap.add_apply,nativeTensorTraceLast_apply,
    Finset.sum_add_distrib]

theorem nativeTensorTraceLast_smul {p : ℕ} (c : ℝ)
    (B : Tensor (n := n) (V := V) (p+2)) :
    nativeTensorTraceLast g (c • B) = c • nativeTensorTraceLast g B := by
  funext q
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [Pi.smul_apply,ContinuousMultilinearMap.smul_apply,nativeTensorTraceLast_apply,
    Finset.smul_sum]

/-- Rank zero is the exact trace already used by the original operator. -/
theorem nativeTensorTraceLast_zero (B : Tensor (n := n) (V := V) 2) :
    nativeTensorTraceLast g B = actualMetricTraceTensor g B := by
  funext q
  apply ContinuousMultilinearMap.ext
  intro v
  rw [nativeTensorTraceLast_apply]
  simp only [actualMetricTraceTensor,ContinuousMultilinearMap.constOfIsEmpty_apply,
    actualTwoTensor_trace_eq_metricFrame]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  funext j
  fin_cases j <;> rfl

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {r : ℕ} (basis : Module.Basis (Fin r) ℝ F)

theorem nativeTensorTraceLast_norm_sq_bound {p : ℕ}
    (B : Tensor (n := n) (V := V) (p+2)) (q : M) :
    ‖CovariantWeakSobolev.weightedTensor F g basis (fun _ => 1) (nativeTensorTraceLast g B) q‖ ^ 2 ≤
      (n : ℝ) * ‖CovariantWeakSobolev.weightedTensor F g basis (fun _ => 1) B q‖ ^ 2 := by
  classical
  have hB : ‖CovariantWeakSobolev.weightedTensor F g basis (fun _ => 1) B q‖ ^ 2 =
      ∑ v : Fin p → Fin n, ∑ i : Fin n, ∑ j : Fin n,
        ‖B q (Fin.snoc (Fin.snoc (fun k => metricFrame g q (v k))
          (metricFrame g q i)) (metricFrame g q j))‖ ^ 2 := by
    rw [actualWeightedTensor_norm_sq,nativeSum_snoc,nativeSum_snoc]
    simp only [nativeTrace_snoc_map]
  rw [actualWeightedTensor_norm_sq,hB,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  rw [nativeTensorTraceLast_apply]
  simpa only [Fintype.card_fin] using actualFiniteTrace_norm_sq_le
    (fun i j : Fin n => B q (Fin.snoc (Fin.snoc (fun k => metricFrame g q (v k))
      (metricFrame g q i)) (metricFrame g q j)))

end KnotHolonomy.ContractRevision20261020.NativeTensorTraceLast
