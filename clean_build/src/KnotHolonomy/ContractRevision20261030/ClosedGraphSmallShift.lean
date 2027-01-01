import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Only the small scalar shift needed by the actual weighted ends.
The original closed symmetric graph is retained.  Its existing gap on
the orthogonal complement of its literal kernel is combined with the
nonzero scalar shift on that kernel.  No spectral theorem is used.

Verification status is supplied by the matching native receipt. This is
an intermediate direction, not an actual Fredholm theorem or a new
final-contract input.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function
open scoped Topology InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ClosedGraphSmallShift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A nonzero shift smaller than the original orthogonal gap is coercive
on the whole graph, including its original kernel. -/
theorem closedGraph_smallShift_gap
    (G : Submodule ℝ (E × E)) (hG : IsClosed (G : Set (E × E)))
    (hsym : ∀ a b c d : E, (a,b) ∈ G → (c,d) ∈ G →
      inner ℝ b c = inner ℝ a d)
    (gamma : ℝ) (hgamma : 0 < gamma)
    (hgap : ∀ a b : E, (a,b) ∈ G →
      (∀ z : E, (z,0) ∈ G → inner ℝ a z = 0) → gamma * ‖a‖ ≤ ‖b‖)
    (s : ℝ) (hs : 0 < |s|) (hsmall : |s| < gamma)
    (a b : E) (hab : (a,b) ∈ G) :
    (min |s| (gamma - |s|) / 2) * ‖a‖ ≤ ‖b - s • a‖ := by
  let N : Submodule ℝ E := G.comap (LinearMap.inl ℝ E E)
  have hN : IsClosed (N : Set E) := hG.preimage (continuous_id.prodMk continuous_const)
  letI : CompleteSpace N := hN.completeSpace_coe
  obtain ⟨k,hk,w,hw,ha⟩ := N.exists_add_mem_mem_orthogonal a
  have hkg : (k,0) ∈ G := hk
  have hwg : (w,b) ∈ G := by
    have h := G.sub_mem hab hkg
    have he : (a,b) - (k,0) = (w,b) := by
      ext <;> simp [ha]
    rwa [he] at h
  have hbo : b ∈ Nᗮ := by
    intro z hz
    rw [real_inner_comm]
    have h := hsym a b z 0 hab hz
    simpa only [inner_zero_right] using h
  have hwbound : gamma * ‖w‖ ≤ ‖b‖ := by
    apply hgap w b hwg
    intro z hz
    rw [real_inner_comm]
    exact hw z hz
  let v : E := b - s • w
  let d : E := (-s) • k
  have hvo : v ∈ Nᗮ := Nᗮ.sub_mem hbo (Nᗮ.smul_mem s hw)
  have hdn : d ∈ N := N.smul_mem (-s) hk
  have hdv : inner ℝ d v = 0 := hvo d hdn
  have hsplit : b - s • a = d + v := by
    dsimp only [d,v]
    rw [ha,smul_add,neg_smul]
    abel
  have hsq : ‖b - s • a‖ ^ 2 = ‖d‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [hsplit]
    simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero d v hdv
  have hdle : ‖d‖ ≤ ‖b - s • a‖ := by
    nlinarith [norm_nonneg d,norm_nonneg (b - s • a),sq_nonneg ‖v‖]
  have hvle : ‖v‖ ≤ ‖b - s • a‖ := by
    nlinarith [norm_nonneg v,norm_nonneg (b - s • a),sq_nonneg ‖d‖]
  have hkle : |s| * ‖k‖ ≤ ‖b - s • a‖ := by
    simpa only [d,norm_smul,Real.norm_eq_abs,abs_neg] using hdle
  have hbtriangle : ‖b‖ ≤ ‖v‖ + |s| * ‖w‖ := by
    calc
      ‖b‖ = ‖v + s • w‖ := by dsimp only [v]; rw [sub_add_cancel]
      _ ≤ ‖v‖ + ‖s • w‖ := norm_add_le _ _
      _ = _ := by rw [norm_smul,Real.norm_eq_abs]
  have hwle : (gamma - |s|) * ‖w‖ ≤ ‖b - s • a‖ := by
    nlinarith
  have hamajor : ‖a‖ ≤ ‖k‖ + ‖w‖ := by rw [ha]; exact norm_add_le _ _
  have hm : 0 ≤ min |s| (gamma - |s|) :=
    le_min hs.le (sub_nonneg.mpr hsmall.le)
  have hmk := mul_le_mul_of_nonneg_right (min_le_left |s| (gamma - |s|)) (norm_nonneg k)
  have hmw := mul_le_mul_of_nonneg_right (min_le_right |s| (gamma - |s|)) (norm_nonneg w)
  have hma := mul_le_mul_of_nonneg_left hamajor hm
  nlinarith

/-- The graph whose output is the original output minus s times its
original input. It introduces no extension or changed domain. -/
def shiftedGraph (G : Submodule ℝ (E × E)) (s : ℝ) : Submodule ℝ (E × E) :=
  G.comap (((ContinuousLinearMap.fst ℝ E E).prod
    ((ContinuousLinearMap.snd ℝ E E) + s • ContinuousLinearMap.fst ℝ E E)).toLinearMap)

theorem shiftedGraph_isClosed
    (G : Submodule ℝ (E × E)) (hG : IsClosed (G : Set (E × E))) (s : ℝ) :
    IsClosed (shiftedGraph G s : Set (E × E)) :=
  hG.preimage (((ContinuousLinearMap.fst ℝ E E).prod
    ((ContinuousLinearMap.snd ℝ E E) + s • ContinuousLinearMap.fst ℝ E E)).continuous)

theorem shiftedGraph_symmetric
    (G : Submodule ℝ (E × E))
    (hsym : ∀ a b c d : E, (a,b) ∈ G → (c,d) ∈ G →
      inner ℝ b c = inner ℝ a d) (s : ℝ)
    (a b c d : E) (hab : (a,b) ∈ shiftedGraph G s) (hcd : (c,d) ∈ shiftedGraph G s) :
    inner ℝ b c = inner ℝ a d := by
  have h := hsym a (b + s • a) c (d + s • c) hab hcd
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right] at h
  linarith

theorem shiftedGraph_gap
    (G : Submodule ℝ (E × E)) (hG : IsClosed (G : Set (E × E)))
    (hsym : ∀ a b c d : E, (a,b) ∈ G → (c,d) ∈ G →
      inner ℝ b c = inner ℝ a d)
    (gamma : ℝ) (hgamma : 0 < gamma)
    (hgap : ∀ a b : E, (a,b) ∈ G →
      (∀ z : E, (z,0) ∈ G → inner ℝ a z = 0) → gamma * ‖a‖ ≤ ‖b‖)
    (s : ℝ) (hs : 0 < |s|) (hsmall : |s| < gamma)
    (a b : E) (hab : (a,b) ∈ shiftedGraph G s) :
    (min |s| (gamma - |s|) / 2) * ‖a‖ ≤ ‖b‖ := by
  have h := closedGraph_smallShift_gap G hG hsym gamma hgamma hgap s hs hsmall
    a (b + s • a) hab
  simpa only [add_sub_cancel_right] using h

#print axioms closedGraph_smallShift_gap
#print axioms shiftedGraph_isClosed
#print axioms shiftedGraph_symmetric
#print axioms shiftedGraph_gap
end KnotHolonomy.ContractRevision20261030.ClosedGraphSmallShift
end
