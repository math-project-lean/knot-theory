import P013BoundaryHalfSpace4Dilation

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open Set Filter Function
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P013HalfSpace4

/-- The actual four-dimensional halfspace, with the original normal coordinate. -/
def H : Set E := range (modelWithCornersEuclideanHalfSpace 4)

@[simp] theorem mem_H (x : E) : x ∈ H ↔ 0 ≤ x 0 := by
  constructor
  · rintro ⟨y,rfl⟩
    exact y.property
  · intro hx
    exact ⟨⟨x,hx⟩,rfl⟩

theorem H_closed : IsClosed H := by
  have he : H = {x : E | 0 ≤ x 0} := Set.ext mem_H
  rw [he]
  exact isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0)

theorem H_convex : Convex ℝ H := (modelWithCornersEuclideanHalfSpace 4).convex_range

theorem H_uniqueDiffOn : UniqueDiffOn ℝ H := (modelWithCornersEuclideanHalfSpace 4).uniqueDiffOn

abbrev Jet (k : ℕ) := E [×k]→L[ℝ] E

def jet (f : E → E) (k : ℕ) : E → Jet k := iteratedFDerivWithin ℝ k f H

def relativeSupport (f : E → E) : Set E := closure (H ∩ support f)

theorem relativeSupport_closed (f : E → E) : IsClosed (relativeSupport f) := isClosed_closure

theorem relativeSupport_subset (f : E → E) : relativeSupport f ⊆ H :=
  closure_minimal inter_subset_left H_closed

theorem zero_eventuallyWithin_of_not_mem_relativeSupport {f : E → E} {x : E}
    (hx : x ∉ relativeSupport f) : f =ᶠ[𝓝[H] x] (fun _ => 0) := by
  have hU := (relativeSupport_closed f).isOpen_compl.mem_nhds hx
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hU] with y hyH hy
  by_contra hfy
  exact hy (subset_closure ⟨hyH,hfy⟩)

theorem jet_zero_constant (k : ℕ) (x : E) : jet (fun _ => 0) k x = 0 := by
  simp [jet]

theorem jet_zero_of_not_mem_relativeSupport {f : E → E} {x : E}
    (hx : x ∈ H) (hxs : x ∉ relativeSupport f) (k : ℕ) : jet f k x = 0 := by
  have heq := zero_eventuallyWithin_of_not_mem_relativeSupport hxs
  have hval := heq.eq_of_nhdsWithin hx
  exact (heq.iteratedFDerivWithin_eq hval k).trans (jet_zero_constant k x)

theorem jet_relativeSupport_subset (f : E → E) (k : ℕ) :
    closure (H ∩ support (jet f k)) ⊆ relativeSupport f := by
  apply closure_minimal ?_ (relativeSupport_closed f)
  intro x hx
  by_contra hxs
  exact hx.2 (jet_zero_of_not_mem_relativeSupport hx.1 hxs k)

theorem jet_relativeSupport_compact {f : E → E}
    (hs : IsCompact (relativeSupport f)) (k : ℕ) :
    IsCompact (closure (H ∩ support (jet f k))) :=
  hs.of_isClosed_subset isClosed_closure (jet_relativeSupport_subset f k)

theorem jet_continuousOn {f : E → E} (hf : ContDiffOn ℝ ∞ f H) (k : ℕ) :
    ContinuousOn (jet f k) H :=
  hf.continuousOn_iteratedFDerivWithin (by simp) H_uniqueDiffOn

theorem jet_differentiableOn {f : E → E} (hf : ContDiffOn ℝ ∞ f H) (k : ℕ) :
    DifferentiableOn ℝ (jet f k) H :=
  hf.differentiableOn_iteratedFDerivWithin (by exact_mod_cast ENat.natCast_lt_top k) H_uniqueDiffOn

theorem jet_hasFDerivWithinAt {f : E → E} (hf : ContDiffOn ℝ ∞ f H)
    (k : ℕ) {x : E} (hx : x ∈ H) :
    HasFDerivWithinAt (jet f k)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => E) E (jet f (k+1) x)) H x := by
  exact (jet_differentiableOn hf k x hx).hasFDerivWithinAt

theorem norm_fderivWithin_jet (f : E → E) (k : ℕ) (x : E) :
    ‖fderivWithin ℝ (jet f k) H x‖ = ‖jet f (k+1) x‖ :=
  norm_fderivWithin_iteratedFDerivWithin

theorem exists_jet_bound {f : E → E} (hf : ContDiffOn ℝ ∞ f H)
    (hs : IsCompact (relativeSupport f)) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ H, ‖jet f k x‖ ≤ M := by
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuousOn ((jet_continuousOn hf k).mono (relativeSupport_subset f))
  refine ⟨max M 0,le_max_right _ _,?_⟩
  intro x hx
  by_cases hxs : x ∈ relativeSupport f
  · exact (hM x hxs).trans (le_max_left _ _)
  · rw [jet_zero_of_not_mem_relativeSupport hx hxs k,norm_zero]
    exact le_max_right _ _

theorem jet_sub_norm_le {f : E → E} (hf : ContDiffOn ℝ ∞ f H) (k : ℕ)
    {M : ℝ} (hM : ∀ z ∈ H, ‖jet f (k+1) z‖ ≤ M)
    {x y : E} (hx : x ∈ H) (hy : y ∈ H) :
    ‖jet f k y - jet f k x‖ ≤ M * ‖y-x‖ := by
  exact Convex.norm_image_sub_le_of_norm_fderivWithin_le (jet_differentiableOn hf k)
    (fun z hz => by rw [norm_fderivWithin_jet]; exact hM z hz) H_convex hx hy

theorem jet_remainder_norm_le {f : E → E} (hf : ContDiffOn ℝ ∞ f H) (k : ℕ)
    {M : ℝ} (hM : ∀ z ∈ H, ‖jet f (k+1) z‖ ≤ M)
    {x y : E} (hx : x ∈ H) (hy : y ∈ H) :
    ‖jet f k y - jet f k x - fderivWithin ℝ (jet f k) H x (y-x)‖ ≤ 2*M*‖y-x‖ := by
  calc
    _ ≤ ‖jet f k y - jet f k x‖ + ‖fderivWithin ℝ (jet f k) H x (y-x)‖ := norm_sub_le _ _
    _ ≤ M*‖y-x‖ + M*‖y-x‖ := add_le_add (jet_sub_norm_le hf k hM hx hy)
      ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right ((norm_fderivWithin_jet f k x).trans_le (hM x hx)) (norm_nonneg _)))
    _ = 2*M*‖y-x‖ := by ring

#print axioms exists_jet_bound
#print axioms jet_remainder_norm_le
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P013HalfSpace4
