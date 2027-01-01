import FramePath
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1550000
set_option maxRecDepth 9000
set_option linter.unusedSectionVars false
open Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace BigOperators InnerProductSpace
namespace Knot036.ShortIndex
open ContinuousLinearMap
variable {ι κ α β H K E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {T M : ℝ}

/-- Information for a single column tested on itself. -/
structure ReturnValue (v r : TimeFamily μ H) (T : ℝ) (d : ℝ → α → ℝ) where
  g : α → ℝ
  ig : Integrable g μ
  integrable : ∀ t ∈ Ioc 0 T, Integrable (d (2*t)) μ
  reflection : ∀ t ∈ Ioc 0 T, ∀ᵐ p ∂μ, 0 ≤ g p ∧
    (∀ s ∈ Ioo 0 t, |⟪r.val s p,v.val (2*t-s) p⟫_ℝ| ≤ g p ∧
      |⟪v.val s p,r.val (2*t-s) p⟫_ℝ| ≤ g p) ∧
    Tendsto (fun s => ⟪v.val s p,v.val (2*t-s) p⟫_ℝ) (𝓝[>] 0) (𝓝 (d (2*t) p))

def SelfSymmetric (v l : TimeFamily μ H) : Prop :=
  ∀ᵐ p ∂μ, ∀ s : ℝ, 0 < s → ∀ t : ℝ, 0 < t →
  ⟪l.val s p,v.val t p⟫_ℝ = ⟪v.val s p,l.val t p⟫_ℝ

namespace Evolution
variable {σ : Type*} {j : H →ₗᵢ[ℝ] Lp ℝ 2 μ} {a : σ → H}
  {v l r : TimeFamily μ H} (h : Evolution j a v l r T M) (ha : DenseRange a)
  (hsym : SymmetricColumns v l)
  {d : ℝ → α → ℝ}

def columns (h : Evolution j a v l r T M) (ha : DenseRange a)
    (hsym : SymmetricColumns v l) (hself : SelfSymmetric v l) (D : ReturnValue v r T d) :
    ChartColumns μ (h.outer ha hsym) T where
  v := v.val
  L := l.val
  R := r.val
  d := d
  g := D.g
  ig := D.ig
  mem _ ht := v.mem _ ht.1
  eq t ht := v.at_pos _ t ht.1
  integrable := D.integrable
  segment t ht := by
    filter_upwards [h.derivative,hself,D.reflection t ht] with p hp hs hr
    refine ⟨hr.1,hp,?_,hr.2⟩
    intro s hst
    exact hs s hst.1 _ (by linarith only [hst.2, ht.1])

end Evolution

namespace TimeFamily
def Regular (v : TimeFamily μ H) : Prop :=
  (∀ᵐ p ∂μ, ∀ t : ℝ, 0 < t → ContinuousAt (fun s => v.val s p) t) ∧
  ∀ t : ℝ, 0 < t → ∃ g : α → ℝ, MemLp g 2 μ ∧
    ∀ᵐ p ∂μ, ∀ s ∈ Ioo (t/2) (2*t), ‖v.val s p‖ ≤ g p

theorem Regular.continuousAt {v : TimeFamily μ H} (h : v.Regular)
    (A : Lp ℝ 2 μ →L[ℝ] H) (t : ℝ) (ht : 0 < t) (x : Lp ℝ 2 μ) :
    ContinuousAt (fun u => v.atTime A u x) t :=
  frame_continuous μ v.val (v.atTime A) v.mem (v.at_pos A) h.1 h.2 t ht x

theorem initial_count {j : H →ₗᵢ[ℝ] Lp ℝ 2 μ} (e : HilbertBasis ι ℝ H)
    (P : OuterPath j) (h : P.Estimates e T M) (hT : 0 < T) :
    Countable ι := by
  refine frame_countable e j P.V hT h.size ?_
  intro z x
  have hi : Tendsto (fun t => ⟪P.V t z,x⟫_ℝ) (𝓝[>] 0) (𝓝 ⟪P.V 0 z,x⟫_ℝ) :=
    ((P.continuous z).inner continuousOn_const 0 self_mem_Ici).mono Ioi_subset_Ici_self
  rw [← adjoint_inner_right,P.initial] at hi
  exact hi

end TimeFamily
#print axioms SelfSymmetric
#print axioms Evolution.columns
#print axioms TimeFamily.Regular
#print axioms TimeFamily.Regular.continuousAt
#print axioms TimeFamily.initial_count
end Knot036.ShortIndex
end
