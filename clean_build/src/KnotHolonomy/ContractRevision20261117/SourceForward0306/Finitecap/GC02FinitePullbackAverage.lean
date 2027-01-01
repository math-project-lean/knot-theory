import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC02FiniteSeedTensor
noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
variable {G E : Type*} [Fintype G]
  [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]

/-- Finite pullback average in the original continuous-bilinear-map type.
The inputs can be actual derivative equivalences into different tangent fibres. -/
def finitePullbackAverage {V : G → Type*}
    [∀ i, TopologicalSpace (V i)] [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
    (D : (i : G) → E →L[ℝ] V i) (g : (i : G) → V i →L[ℝ] V i →L[ℝ] ℝ) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  (Fintype.card G : ℝ)⁻¹ • ∑ i : G, ((D i).precomp ℝ).comp ((g i).comp (D i))

theorem finitePullbackAverage_apply {V : G → Type*}
    [∀ i, TopologicalSpace (V i)] [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
    (D : (i : G) → E →L[ℝ] V i) (g : (i : G) → V i →L[ℝ] V i →L[ℝ] ℝ) (u v : E) :
    finitePullbackAverage D g u v = (Fintype.card G : ℝ)⁻¹ * ∑ i : G, g i (D i u) (D i v) := by
  simp [finitePullbackAverage, ContinuousLinearMap.precomp]
  left
  rfl

theorem finitePullbackAverage_pos [Nonempty G] {V : G → Type*}
    [∀ i, TopologicalSpace (V i)] [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
    (D : (i : G) → E →L[ℝ] V i) (g : (i : G) → V i →L[ℝ] V i →L[ℝ] ℝ)
    (hD : ∀ i, Function.Injective (D i)) (hg : ∀ i v, v ≠ 0 → 0 < g i v v)
    (v : E) (hv : v ≠ 0) :
    0 < finitePullbackAverage D g v v := by
  rw [finitePullbackAverage_apply]
  refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) ?_
  apply Finset.sum_pos
  · intro i _
    exact hg i _ (fun h => hv (hD i (h.trans (map_zero (D i)).symm)))
  · exact Finset.univ_nonempty

theorem finitePullbackAverage_eq_of_pullbacks [Nonempty G] {V : G → Type*}
    [∀ i, TopologicalSpace (V i)] [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
    (D : (i : G) → E →L[ℝ] V i) (g : (i : G) → V i →L[ℝ] V i →L[ℝ] ℝ)
    (h : E →L[ℝ] E →L[ℝ] ℝ) (H : ∀ i u v, g i (D i u) (D i v) = h u v) :
    finitePullbackAverage D g = h := by
  ext u v
  rw [finitePullbackAverage_apply]
  simp only [H, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  rw [inv_mul_cancel₀ (ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)), one_mul]

#print axioms finitePullbackAverage_pos
#print axioms finitePullbackAverage_eq_of_pullbacks
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
