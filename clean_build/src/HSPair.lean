import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Absolute convergence, cyclicity and estimates for the diagonal
of a product. The two real Hilbert spaces can have unrelated bases.
There is no countability assumption and no spectral decomposition. -/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 335000
set_option linter.unusedSectionVars false
set_option maxRecDepth 8192
open Filter Topology
open scoped RealInnerProductSpace BigOperators InnerProductSpace
namespace Knot036.ShortIndex

variable {ι κ H K M : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]

open ContinuousLinearMap

def HSBound (e : HilbertBasis ι ℝ H) (A : H →L[ℝ] K) (a : ℝ) : Prop :=
  0 ≤ a ∧ Summable (fun i => ‖A (e i)‖ ^ 2) ∧
    (∑' i, ‖A (e i)‖ ^ 2) ≤ a ^ 2

def diag (e : HilbertBasis ι ℝ H) (T : H →L[ℝ] H) (i : ι) : ℝ :=
  ⟪T (e i), e i⟫_ℝ

def tr (e : HilbertBasis ι ℝ H) (T : H →L[ℝ] H) : ℝ := ∑' i, diag e T i

theorem coeff_sq (f : HilbertBasis κ ℝ K) (z : K) :
    HasSum (fun j => ⟪z, f j⟫_ℝ ^ 2) (‖z‖ ^ 2) := by
  simpa only [real_inner_self_eq_norm_sq, real_inner_comm (f _) z, sq] using
    f.hasSum_inner_mul_inner z z

theorem HSBound.matrix {e : HilbertBasis ι ℝ H} {A : H →L[ℝ] K}
    {a : ℝ} (h : HSBound e A a) (f : HilbertBasis κ ℝ K) :
    Summable (fun p : ι × κ => ⟪A (e p.1), f p.2⟫_ℝ ^ 2) ∧
      (∑' p : ι × κ, ⟪A (e p.1), f p.2⟫_ℝ ^ 2) ≤ a ^ 2 := by
  have he (i : ι) : (∑' j, ⟪A (e i), f j⟫_ℝ ^ 2) = ‖A (e i)‖ ^ 2 :=
    (coeff_sq f (A (e i))).tsum_eq
  have hs : Summable (fun p : ι × κ => ⟪A (e p.1), f p.2⟫_ℝ ^ 2) := by
    have hp : (0 : ι × κ → ℝ) ≤ (fun p => ⟪A (e p.1), f p.2⟫_ℝ ^ 2) := fun p => sq_nonneg _
    apply (summable_prod_of_nonneg hp).mpr
    constructor
    · intro i
      exact (coeff_sq f (A (e i))).summable
    · change Summable (fun i => ∑' j, ⟪A (e i), f j⟫_ℝ ^ 2)
      simp_rw [he]
      exact h.2.1
  refine ⟨hs, ?_⟩
  rw [hs.tsum_prod]
  simp_rw [he]
  exact h.2.2

theorem HSBound.adjoint_bound {e : HilbertBasis ι ℝ H} {A : H →L[ℝ] K}
    {a : ℝ} (h : HSBound e A a) (f : HilbertBasis κ ℝ K) :
    HSBound f (adjoint A) a := by
  obtain ⟨hs,hb⟩ := h.matrix f
  have hp : HasSum (fun j => ‖adjoint A (f j)‖ ^ 2)
      (∑' p : ι × κ, ⟪A (e p.1), f p.2⟫_ℝ ^ 2) := by
    apply ((Equiv.prodComm κ ι).hasSum_iff.mpr hs.hasSum).prod_fiberwise
    intro j
    simpa only [Function.comp_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
      adjoint_inner_left,real_inner_comm (f j)] using coeff_sq e (adjoint A (f j))
  exact ⟨h.1,hp.summable,hp.tsum_eq.trans_le hb⟩

theorem HSBound.comp_left {e : HilbertBasis ι ℝ H} {A : H →L[ℝ] K}
    {a : ℝ} (h : HSBound e A a) (T : K →L[ℝ] M) :
    HSBound e (T.comp A) (‖T‖ * a) := by
  have hi (i : ι) : ‖T.comp A (e i)‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖A (e i)‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) _
  have hs := h.2.1.mul_left (‖T‖ ^ 2)
  have ho := Summable.of_nonneg_of_le (fun i => sq_nonneg _) hi hs
  refine ⟨mul_nonneg (norm_nonneg _) h.1, ho, (ho.tsum_le_tsum hi hs).trans ?_⟩
  rw [tsum_mul_left,mul_pow]
  exact mul_le_mul_of_nonneg_left h.2.2 (sq_nonneg _)

theorem HSBound.comp_right {e : HilbertBasis ι ℝ H} {A : H →L[ℝ] K}
    {a : ℝ} (h : HSBound e A a) (f : HilbertBasis κ ℝ K)
    {σ : Type*} (g : HilbertBasis σ ℝ M) (T : M →L[ℝ] H) :
    HSBound g (A.comp T) (‖T‖ * a) := by
  have ha := (((h.adjoint_bound f).comp_left (adjoint T)).adjoint_bound g)
  rw [adjoint_comp,adjoint_adjoint,adjoint_adjoint,LinearIsometryEquiv.norm_map] at ha
  exact ha

theorem scalar_pair {σ : Type*} (x y : σ → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : Summable (fun i => x i ^ 2)) (hy : Summable (fun i => y i ^ 2))
    (hxa : (∑' i, x i ^ 2) ≤ a ^ 2) (hyb : (∑' i, y i ^ 2) ≤ b ^ 2) :
    Summable (fun i => x i * y i) ∧ |∑' i, x i * y i| ≤ a * b := by
  have hs : Summable (fun i => x i * y i) := by
    apply (hx.add hy).of_norm_bounded
    intro i
    rw [Real.norm_eq_abs,abs_mul]
    nlinarith [sq_nonneg (|x i| - |y i|),sq_nonneg (x i),sq_nonneg (y i),
      sq_abs (x i),sq_abs (y i)]
  refine ⟨hs,abs_le_of_sq_le_sq ?_ (mul_nonneg ha hb)⟩
  have ht : Tendsto (fun s : Finset σ => ∑ i ∈ s, x i * y i) atTop (𝓝 (∑' i, x i*y i)) :=
    hs.hasSum
  apply le_of_tendsto' (ht.pow 2)
  intro s
  exact (Finset.sum_mul_sq_le_sq_mul_sq s x y).trans (by
    rw [mul_pow]
    exact mul_le_mul ((hx.sum_le_tsum s (fun i _ => sq_nonneg _)).trans hxa)
      ((hy.sum_le_tsum s (fun i _ => sq_nonneg _)).trans hyb)
      (Finset.sum_nonneg (fun i _ => sq_nonneg _)) (sq_nonneg _))

theorem pair {e : HilbertBasis ι ℝ H} {f : HilbertBasis κ ℝ K}
    {A : H →L[ℝ] K} {B : K →L[ℝ] H} {a b : ℝ}
    (ha : HSBound e A a) (hb : HSBound f B b) :
    HasSum (diag e (B.comp A)) (tr e (B.comp A)) ∧
    tr e (B.comp A) = tr f (A.comp B) ∧ |tr e (B.comp A)| ≤ a * b := by
  let x := fun p : ι × κ => ⟪A (e p.1), f p.2⟫_ℝ
  let y := fun p : ι × κ => ⟪B (f p.2), e p.1⟫_ℝ
  obtain ⟨hx,hxa⟩ := ha.matrix f
  obtain ⟨hy,hyb⟩ := hb.matrix e
  have hy' : Summable (fun p => y p ^ 2) := hy.prod_symm
  have hyb' : (∑' p, y p ^ 2) ≤ b ^ 2 :=
    ((Equiv.prodComm ι κ).tsum_eq (fun p => ⟪B (f p.1), e p.2⟫_ℝ ^ 2)).trans_le hyb
  obtain ⟨hs,hbound⟩ := scalar_pair x y ha.1 hb.1 hx hy' hxa hyb'
  let z := ∑' p, x p * y p
  have hL : HasSum (diag e (B.comp A)) z := by
    apply hs.hasSum.prod_fiberwise
    intro i
    simpa only [diag,ContinuousLinearMap.comp_apply, x,y, adjoint_inner_right] using
      f.hasSum_inner_mul_inner (A (e i)) (adjoint B (e i))
  have hR : HasSum (diag f (A.comp B)) z := by
    apply ((Equiv.prodComm κ ι).hasSum_iff.mpr hs.hasSum).prod_fiberwise
    intro j
    simpa only [diag,ContinuousLinearMap.comp_apply,x,y,adjoint_inner_right,
      Function.comp_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,mul_comm] using
      e.hasSum_inner_mul_inner (B (f j)) (adjoint A (f j))
  have hel : tr e (B.comp A) = z := hL.tsum_eq
  exact ⟨hL.summable.hasSum, hel.trans hR.tsum_eq.symm, by rw [hel]; exact hbound⟩

#print axioms HSBound.adjoint_bound
#print axioms HSBound.comp_right
#print axioms scalar_pair
#print axioms pair
end Knot036.ShortIndex
end
