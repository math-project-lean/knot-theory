import KnotHolonomy.Dots.SharedGeometry
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Actual within-jets on the standard real two-dimensional halfspace

The halfspace is exactly the range of the native boundary model used by the
standard disk. Compact relative support and actual within smoothness imply
bounds on all canonical finite within-jets, including the boundary. This does
not assume or construct a smooth extension across the boundary.
-/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

namespace KnotHolonomy.Geometry.HalfSpace2CompactJets
open KnotHolonomy.Dots.SharedGeometry

/-- The unchanged native boundary model range. -/
def H : Set E2 := Set.range (𝓡∂ 2)

@[simp] theorem mem_H (x : E2) : x ∈ H ↔ 0 ≤ x 0 := by
  change (∃ y : EuclideanHalfSpace 2, y.1 = x) ↔ 0 ≤ x 0
  constructor
  · rintro ⟨y, rfl⟩
    exact y.property
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

theorem H_closed : IsClosed H := by
  have h : H = {x : E2 | 0 ≤ x 0} := Set.ext mem_H
  rw [h]
  exact isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)

theorem H_convex : Convex ℝ H := (𝓡∂ 2).convex_range

theorem H_uniqueDiffOn : UniqueDiffOn ℝ H := (𝓡∂ 2).uniqueDiffOn

/-- Only the actual values in the halfspace determine this support. -/
def relativeSupport (f : E2 → E4) : Set E2 := closure (H ∩ Function.support f)

theorem relativeSupport_closed (f : E2 → E4) : IsClosed (relativeSupport f) :=
  isClosed_closure

theorem relativeSupport_subset (f : E2 → E4) : relativeSupport f ⊆ H :=
  closure_minimal Set.inter_subset_left H_closed

/-- Actual canonical finite within-jets, not supplied Taylor data. -/
abbrev Jet (k : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin k => E2) E4

def jet (f : E2 → E4) (k : ℕ) : E2 → Jet k := iteratedFDerivWithin ℝ k f H

theorem zero_eventuallyWithin_of_not_mem_relativeSupport {f : E2 → E4} {x : E2}
    (hx : x ∉ relativeSupport f) : f =ᶠ[𝓝[H] x] fun _ => 0 := by
  have hU : (relativeSupport f)ᶜ ∈ 𝓝 x :=
    (relativeSupport_closed f).isOpen_compl.mem_nhds hx
  filter_upwards [mem_nhdsWithin_of_mem_nhds hU, self_mem_nhdsWithin] with y hy hyH
  by_contra hfy
  exact hy (subset_closure ⟨hyH, hfy⟩)

theorem jet_zero_constant (k : ℕ) (x : E2) : jet (fun _ => 0) k x = 0 := by
  cases k with
  | zero =>
    ext v
    simp [jet]
  | succ k => simp [jet]

theorem jet_zero_of_not_mem_relativeSupport {f : E2 → E4} {x : E2}
    (hx : x ∈ H) (hxs : x ∉ relativeSupport f) (k : ℕ) : jet f k x = 0 := by
  have heq := zero_eventuallyWithin_of_not_mem_relativeSupport hxs
  have hval : f x = 0 := heq.eq_of_nhdsWithin hx
  exact (heq.iteratedFDerivWithin_eq hval k).trans (jet_zero_constant k x)

theorem jet_continuousOn {f : E2 → E4} (hf : ContDiffOn ℝ ∞ f H) (k : ℕ) :
    ContinuousOn (jet f k) H :=
  hf.continuousOn_iteratedFDerivWithin (by simp) H_uniqueDiffOn

theorem jet_differentiableOn {f : E2 → E4} (hf : ContDiffOn ℝ ∞ f H) (k : ℕ) :
    DifferentiableOn ℝ (jet f k) H :=
  hf.differentiableOn_iteratedFDerivWithin (by exact_mod_cast (ENat.natCast_lt_top k))
    H_uniqueDiffOn

/-- A bound is derived from the actual compact support and actual canonical jets. -/
theorem exists_jet_bound {f : E2 → E4} (hf : ContDiffOn ℝ ∞ f H)
    (hs : IsCompact (relativeSupport f)) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ H, ‖jet f k x‖ ≤ M := by
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuousOn
    ((jet_continuousOn hf k).mono (relativeSupport_subset f))
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  intro x hx
  by_cases hxs : x ∈ relativeSupport f
  · exact (hM x hxs).trans (le_max_left _ _)
  · rw [jet_zero_of_not_mem_relativeSupport hx hxs k, norm_zero]
    exact le_max_right _ _

/-- Canonical within-jets introduce no new relative support. -/
theorem jet_relativeSupport_subset (f : E2 → E4) (k : ℕ) :
    closure (H ∩ Function.support (jet f k)) ⊆ relativeSupport f := by
  apply closure_minimal _ (relativeSupport_closed f)
  rintro x ⟨hx, hjet⟩
  by_contra hxs
  exact hjet (jet_zero_of_not_mem_relativeSupport hx hxs k)

theorem jet_relativeSupport_compact {f : E2 → E4}
    (hs : IsCompact (relativeSupport f)) (k : ℕ) :
    IsCompact (closure (H ∩ Function.support (jet f k))) :=
  hs.of_isClosed_subset isClosed_closure (jet_relativeSupport_subset f k)

/-- The actual derivative of a canonical within-jet is the curried next jet. -/
theorem jet_hasFDerivWithinAt {f : E2 → E4} (hf : ContDiffOn ℝ ∞ f H)
    (k : ℕ) {x : E2} (hx : x ∈ H) :
    HasFDerivWithinAt (jet f k)
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E2) E4)
        (jet f (k + 1) x)) H x := by
  simpa only [jet, fderivWithin_iteratedFDerivWithin, Function.comp_apply] using
    (jet_differentiableOn hf k x hx).hasFDerivWithinAt

theorem norm_fderivWithin_jet (f : E2 → E4) (k : ℕ) (x : E2) :
    ‖fderivWithin ℝ (jet f k) H x‖ = ‖jet f (k + 1) x‖ :=
  norm_fderivWithin_iteratedFDerivWithin

/-- The actual convex-halfspace mean-value estimate, valid at boundary points. -/
theorem jet_sub_norm_le {f : E2 → E4} (hf : ContDiffOn ℝ ∞ f H)
    (k : ℕ) {M : ℝ} (hM : ∀ z ∈ H, ‖jet f (k + 1) z‖ ≤ M)
    {x y : E2} (hx : x ∈ H) (hy : y ∈ H) :
    ‖jet f k y - jet f k x‖ ≤ M * ‖y - x‖ := by
  apply Convex.norm_image_sub_le_of_norm_fderivWithin_le
    (jet_differentiableOn hf k) _ H_convex hx hy
  intro z hz
  rw [norm_fderivWithin_jet]
  exact hM z hz

/-- Uniform normalized-remainder majorants follow from actual derivatives and
actual mean-value bounds; no Taylor remainder is a supplied certificate. -/
theorem jet_remainder_norm_le {f : E2 → E4} (hf : ContDiffOn ℝ ∞ f H)
    (k : ℕ) {M : ℝ} (hM : ∀ z ∈ H, ‖jet f (k + 1) z‖ ≤ M)
    {x y : E2} (hx : x ∈ H) (hy : y ∈ H) :
    ‖jet f k y - jet f k x - (fderivWithin ℝ (jet f k) H x) (y - x)‖ ≤
      (2 * M) * ‖y - x‖ := by
  calc
    _ ≤ ‖jet f k y - jet f k x‖ +
        ‖(fderivWithin ℝ (jet f k) H x) (y - x)‖ := norm_sub_le _ _
    _ ≤ M * ‖y - x‖ + M * ‖y - x‖ := by
      apply add_le_add (jet_sub_norm_le hf k hM hx hy)
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right ((norm_fderivWithin_jet f k x).trans_le (hM x hx))
          (norm_nonneg _))
    _ = _ := by ring

end KnotHolonomy.Geometry.HalfSpace2CompactJets
