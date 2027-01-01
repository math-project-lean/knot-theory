import GG39bTranslatedSquarePartition

/-! Finite boundary-coordinate closure estimates. The finite chart functions
are supplied by the genuine subordinate boundary partition construction.
No cap/core/flatness conclusion is assumed or claimed in this analytic helper. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1000000
open Set Function Topology
open scoped ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bFixedGrid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def chartGenerator (f : E → ℝ) (q : E × ℝ) : ℝ := f q.1 * bump q.2

theorem chartGenerator_smooth {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (chartGenerator f) :=
  (hf.comp contDiff_fst).mul (bump_smooth.comp contDiff_snd)

theorem chartGenerator_tsupport {f : E → ℝ} :
    tsupport (chartGenerator f) ⊆ tsupport f ×ˢ Icc (0 : ℝ) 2 := by
  apply closure_minimal _ (isClosed_closure.prod isClosed_Icc)
  intro q hq
  have hne : f q.1 * bump q.2 ≠ 0 := hq
  have h₁ : f q.1 ≠ 0 := fun h => hne (by simp [h])
  have h₂ : bump q.2 ≠ 0 := fun h => hne (by simp [h])
  exact ⟨subset_closure h₁, Ioo_subset_Icc_self (bump_support h₂)⟩

theorem chartGenerator_compact {f : E → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (chartGenerator f) :=
  (hf.prod isCompact_Icc).of_isClosed_subset isClosed_closure chartGenerator_tsupport

def chartTranslated (f : E → ℝ) (a : ℝ) (q : E × ℝ) : ℝ :=
  f q.1 * translated a q.2

theorem chartTranslated_smooth {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (a : ℝ) :
    ContDiff ℝ ∞ (chartTranslated f a) :=
  (hf.comp contDiff_fst).mul ((translated_smooth a).comp contDiff_snd)

/-- Equality of full continuous multilinear derivative tensors, so both spatial
and clock directions and every requested finite order are included. -/
theorem chartTranslated_derivative (f : E → ℝ) (a : ℝ) (m : ℕ) (q : E × ℝ) :
    iteratedFDeriv ℝ m (chartTranslated f a) q =
      iteratedFDeriv ℝ m (chartGenerator f) (q.1, q.2-a) := by
  have heq : chartTranslated f a = fun z => chartGenerator f (z - (0,a)) := by
    funext z
    simp [chartTranslated, chartGenerator, translated]
  rw [heq, iteratedFDeriv_comp_sub]
  congr 1
  exact Prod.ext (sub_zero _) rfl

variable {ι : Type*} [Fintype ι]

def chartDerivativeRange (f : ι → E → ℝ) (m : ℕ) : Set ℝ :=
  {r | ∃ i : ι, ∃ k ≤ m, ∃ q : E × ℝ, r = ‖iteratedFDeriv ℝ k (chartGenerator (f i)) q‖}

theorem chartDerivativeRange_bdd (f : ι → E → ℝ)
    (hc : ∀ i, HasCompactSupport (f i)) (hs : ∀ i, ContDiff ℝ ∞ (f i)) (m : ℕ) :
    BddAbove (chartDerivativeRange f m) := by
  have h : ∀ i, ∃ C, 0 ≤ C ∧ ∀ k ≤ m, ∀ q, ‖iteratedFDeriv ℝ k (chartGenerator (f i)) q‖ ≤ C :=
    fun i => (chartGenerator_compact (hc i)).exists_bound_iteratedFDeriv
      (chartGenerator_smooth (hs i)) m
  choose C hCpos hC using h
  refine ⟨∑ i, C i, ?_⟩
  rintro r ⟨i,k,hk,q,rfl⟩
  exact (hC i k hk q).trans (Finset.single_le_sum (fun j _ => hCpos j) (Finset.mem_univ i))

def chartDerivativeBound (f : ι → E → ℝ) (m : ℕ) : ℝ :=
  max 0 (sSup (chartDerivativeRange f m)) + 1

theorem chartDerivativeBound_positive (f : ι → E → ℝ) (m : ℕ) :
    0 < chartDerivativeBound f m := by
  unfold chartDerivativeBound
  linarith [le_max_left (0 : ℝ) (sSup (chartDerivativeRange f m))]

theorem chartTranslated_derivative_bound (f : ι → E → ℝ)
    (hc : ∀ i, HasCompactSupport (f i)) (hs : ∀ i, ContDiff ℝ ∞ (f i))
    (m k : ℕ) (hk : k ≤ m) (i : ι) (a : ℝ) (q : E × ℝ) :
    ‖iteratedFDeriv ℝ k (chartTranslated (f i) a) q‖ ≤ chartDerivativeBound f m := by
  rw [chartTranslated_derivative]
  have h := le_csSup (chartDerivativeRange_bdd f hc hs m)
    (show ‖iteratedFDeriv ℝ k (chartGenerator (f i)) (q.1,q.2-a)‖ ∈ chartDerivativeRange f m
      from ⟨i,k,hk,(q.1,q.2-a),rfl⟩)
  unfold chartDerivativeBound
  linarith [le_max_right (0 : ℝ) (sSup (chartDerivativeRange f m))]

/-- Tensor-product square sum on the actual finite boundary family and exact
integer grid. It is a real field equality, not an imported declaration check. -/
theorem chart_grid_square_sum (f : ι → E → ℝ) (z : E) (t : ℝ)
    (hz : ∑ i, f i z ^ 2 = 1) :
    ∑ i, ∑ k ∈ activeGrid t, chartTranslated (f i) (k : ℝ) (z,t) ^ 2 = 1 := by
  simp only [chartTranslated, mul_pow]
  simp_rw [← Finset.mul_sum]
  rw [grid_square_sum]
  simpa using hz

#print axioms chartTranslated_derivative_bound
#print axioms chart_grid_square_sum
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bFixedGrid
