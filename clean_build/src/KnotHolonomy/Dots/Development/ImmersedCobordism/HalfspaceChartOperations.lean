import KnotHolonomy.Dots.Development.ImmersedCobordism.RegularLevelChart

/-! # Actual localization, ambient pullback, and interior charts for half-space atlases -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceAtlas
variable {n : ℕ} [NeZero n] {S A : Set (EN n)}

/-- Local agreement of two literal subsets restricts an existing actual cut chart. -/
def AmbientHalfspaceChart.localize (c : AmbientHalfspaceChart A) (U : Set (EN n))
    (hU : IsOpen U) (hEq : ∀ x ∈ U, x ∈ S ↔ x ∈ A) : AmbientHalfspaceChart S where
  ambient := c.ambient.restrOpen U hU
  smooth := c.smooth.mono inter_subset_left
  smooth_symm := c.smooth_symm.mono (fun _ h => h.1)
  cut x hx := (hEq x hx.2).trans (c.cut x hx.1)

/-- Pull back a proved cut by a genuine smooth ambient local diffeomorphism. -/
def AmbientHalfspaceChart.pullback (c : AmbientHalfspaceChart A)
    (e : OpenPartialHomeomorph (EN n) (EN n))
    (he : ContDiffOn ℝ ∞ e e.source) (hei : ContDiffOn ℝ ∞ e.symm e.target)
    (hEq : ∀ x ∈ e.source, x ∈ S ↔ e x ∈ A) : AmbientHalfspaceChart S where
  ambient := e.trans c.ambient
  smooth := c.smooth.comp (he.mono inter_subset_left) inter_subset_right
  smooth_symm := hei.comp (c.smooth_symm.mono inter_subset_left) inter_subset_right
  cut x hx := (hEq x hx.1).trans (c.cut _ hx.2)

/-- Every genuine interior point has a chart entirely in the strictly positive
half-space. No boundary-only coverage assumption is used in atlas construction. -/
theorem exists_interior_chart (S : Set (EN n)) {p : EN n} (hp : p ∈ interior S) :
    ∃ c : AmbientHalfspaceChart S, p ∈ c.ambient.source := by
  let a : EN n := EuclideanSpace.single 0 1 - p
  let e : OpenPartialHomeomorph (EN n) (EN n) := (Homeomorph.addLeft a).toOpenPartialHomeomorph
  have he : ContDiff ℝ ∞ e := by
    change ContDiff ℝ ∞ (fun x => a + x)
    fun_prop
  have hei : ContDiff ℝ ∞ e.symm := by
    change ContDiff ℝ ∞ (fun x => -a + x)
    fun_prop
  let U : Set (EN n) := interior S ∩ {x | 0 < e x 0}
  have hU : IsOpen U := isOpen_interior.inter (isOpen_lt continuous_const (by fun_prop))
  have hp0 : e p 0 = 1 := by simp [e, a, Homeomorph.addLeft]
  let c : AmbientHalfspaceChart S :=
    { ambient := e.restrOpen U hU
      smooth := he.contDiffOn
      smooth_symm := hei.contDiffOn
      cut := fun x hx => iff_of_true (interior_subset hx.2.1) hx.2.2.le }
  exact ⟨c, ⟨mem_univ p, hp, by change 0 < e p 0; rw [hp0]; exact zero_lt_one⟩⟩

/-- The regular scalar chart supplies the actual half-space-cut data for a superlevel set. -/
theorem exists_superlevel_chart (n : ℕ) (f : EN (1 + n) → ℝ) (p : EN (1 + n))
    (hf : ContDiff ℝ ∞ f) (hreg : fderiv ℝ f p ≠ 0) :
    ∃ c : AmbientHalfspaceChart {x | 0 ≤ f x}, p ∈ c.ambient.source := by
  obtain ⟨e, hp, he, hei, hfirst⟩ := exists_scalar_chart n f p hf hreg
  exact ⟨⟨e, he, hei, fun x _ => by rw [hfirst]; rfl⟩, hp⟩

end KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceAtlas
