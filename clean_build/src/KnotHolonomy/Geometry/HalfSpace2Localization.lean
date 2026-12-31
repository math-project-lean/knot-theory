import KnotHolonomy.Geometry.HalfSpace2CompactJets
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.Algebra.Support

/-!
# Actual compact localization of a halfspace-smooth map

The halfspace, relative support and canonical jets are the shared definitions.
A genuine smooth scalar bump localizes actual within-C∞ data to compact support.
The localized map stays smooth within the halfspace, including its boundary,
and agrees with the original on a genuine open relative neighborhood. This
constructs no extension across the halfspace boundary.
-/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff EuclideanSpace
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Geometry.HalfSpace2Localization
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Geometry.HalfSpace2CompactJets

/-- Literal multiplication by an actual scalar cutoff. -/
def localizedMap (φ : E2 → ℝ) (f : E2 → E4) (p : E2) : E4 := φ p • f p

/-- A genuine compact scalar smooth bump supported in the prescribed open set. -/
theorem exists_smooth_cutoff_near_point (V : Set E2) (hV : IsOpen V)
    (x : E2) (hx : x ∈ V) :
    ∃ φ : E2 → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ V ∧
      (∀ p, φ p ∈ Icc (0 : ℝ) 1) ∧
      ∃ U : Set E2, IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧ EqOn φ (fun _ => 1) U := by
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hx)
  let φ : ContDiffBump x :=
    { rIn := ε/4
      rOut := ε/2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  have hSupport : tsupport (φ : E2 → ℝ) ⊆ V := by
    rw [φ.tsupport_eq]
    intro p hp
    apply hBall
    have hpD : dist p x ≤ ε/2 := hp
    exact hpD.trans_lt (by linarith)
  refine ⟨φ, φ.contDiff, φ.hasCompactSupport, hSupport,
    fun p => ⟨φ.nonneg' p, φ.le_one⟩,
    Metric.ball x (ε/4), Metric.isOpen_ball, Metric.mem_ball_self (by positivity), ?_, ?_⟩
  · intro p hp
    apply hBall
    exact (Metric.mem_ball.mp hp).trans (by linarith)
  · intro p hp
    exact φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hp)

/-- Outside the actual closed scalar support the literal localized map is zero
on an actual open neighborhood, independently of the original off-domain values. -/
theorem localizedMap_eventually_zero (φ : E2 → ℝ) (f : E2 → E4) {p : E2}
    (hp : p ∉ tsupport φ) : localizedMap φ f =ᶠ[𝓝 p] fun _ => 0 := by
  filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hp] with q hq
  rw [localizedMap, image_eq_zero_of_notMem_tsupport hq, zero_smul]

/-- Relative smoothness near points inside V is enough. Elsewhere the genuine
zero neighborhoods of the scalar bump prove all within derivatives are smooth. -/
theorem localizedMap_contDiffOn_halfspace (f : E2 → E4) (V : Set E2)
    (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ f (V ∩ H)) (φ : E2 → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hSupport : tsupport φ ⊆ V) :
    ContDiffOn ℝ ∞ (localizedMap φ f) H := by
  intro p hpH
  by_cases hpV : p ∈ V
  · have hfLocal : ContDiffWithinAt ℝ ∞ f (H ∩ V) p := by
      simpa only [inter_comm] using hf p ⟨hpV, hpH⟩
    have hfH : ContDiffWithinAt ℝ ∞ f H p :=
      (contDiffWithinAt_inter (hV.mem_nhds hpV)).mp hfLocal
    exact hφ.contDiffAt.contDiffWithinAt.smul hfH
  · have hpSupport : p ∉ tsupport φ := fun h => hpV (hSupport h)
    have hZero : localizedMap φ f =ᶠ[𝓝[H] p] fun _ => 0 :=
      (localizedMap_eventually_zero φ f hpSupport).filter_mono nhdsWithin_le_nhds
    exact contDiffWithinAt_const.congr_of_eventuallyEq_of_mem hZero hpH

/-- The shared relative support is contained in the actual scalar closed support. -/
theorem localizedMap_relativeSupport_subset (φ : E2 → ℝ) (f : E2 → E4) :
    relativeSupport (localizedMap φ f) ⊆ tsupport φ := by
  apply closure_mono
  rintro p ⟨_, hp⟩
  exact support_smul_subset_left φ f hp

/-- Actual compact scalar support gives actual compact relative support. -/
theorem localizedMap_relativeSupport_compact (φ : E2 → ℝ) (f : E2 → E4)
    (hφ : HasCompactSupport φ) : IsCompact (relativeSupport (localizedMap φ f)) :=
  hφ.of_isClosed_subset (relativeSupport_closed _) (localizedMap_relativeSupport_subset φ f)

/-- The literal localized map has compact support even without off-halfspace smoothness. -/
theorem localizedMap_hasCompactSupport (φ : E2 → ℝ) (f : E2 → E4)
    (hφ : HasCompactSupport φ) : HasCompactSupport (localizedMap φ f) := hφ.smul_right

/-- Values agree literally wherever the genuine cutoff is one. -/
theorem localizedMap_eqOn (φ : E2 → ℝ) (f : E2 → E4) (U : Set E2)
    (hφ : EqOn φ (fun _ => 1) U) : EqOn (localizedMap φ f) f U := by
  intro p hp
  rw [localizedMap, hφ hp, one_smul]

/-- Equality on an actual open relative neighborhood preserves every shared
canonical within-jet, with no new jet or Taylor certificate definition. -/
theorem jet_eqOn_of_eqOn_open {f₀ f : E2 → E4} {U : Set E2}
    (hU : IsOpen U) (hEq : EqOn f₀ f (U ∩ H)) (k : ℕ) :
    EqOn (jet f₀ k) (jet f k) (U ∩ H) := by
  intro p hp
  have hNeighborhood : U ∈ 𝓝[H] p := mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hp.1)
  have hEqWithin : f₀ =ᶠ[𝓝[H] p] f := by
    filter_upwards [hNeighborhood, self_mem_nhdsWithin] with q hq hqH
    exact hEq ⟨hq, hqH⟩
  exact hEqWithin.iteratedFDerivWithin_eq (hEq hp) k

/-- The concrete cutoff and its literal product supply the compact halfspace
input; no boundary extension or arbitrary intrinsic germ is assumed. -/
theorem exists_localized_map (f : E2 → E4) (V : Set E2) (hV : IsOpen V)
    (x : E2) (hx : x ∈ V ∩ H) (hf : ContDiffOn ℝ ∞ f (V ∩ H)) :
    ∃ φ : E2 → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ V ∧
      ContDiffOn ℝ ∞ (localizedMap φ f) H ∧
      IsCompact (relativeSupport (localizedMap φ f)) ∧
      ∃ U : Set E2, IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧ EqOn (localizedMap φ f) f (U ∩ H) := by
  obtain ⟨φ, hφ, hCompact, hSupport, _, U, hU, hxU, hUV, hOne⟩ :=
    exists_smooth_cutoff_near_point V hV x hx.1
  exact ⟨φ, hφ, hCompact, hSupport,
    localizedMap_contDiffOn_halfspace f V hV hf φ hφ hSupport,
    localizedMap_relativeSupport_compact φ f hCompact,
    U, hU, hxU, hUV, (localizedMap_eqOn φ f U hOne).mono inter_subset_left⟩

/-- A direct unbundled compact within-C∞ map with genuine local value equality. -/
theorem exists_compact_halfspace_localization (f : E2 → E4) (V : Set E2)
    (hV : IsOpen V) (x : E2) (hx : x ∈ V ∩ H) (hf : ContDiffOn ℝ ∞ f (V ∩ H)) :
    ∃ f₀ : E2 → E4, ContDiffOn ℝ ∞ f₀ H ∧ HasCompactSupport f₀ ∧
      IsCompact (relativeSupport f₀) ∧
      ∃ U : Set E2, IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧ EqOn f₀ f (U ∩ H) := by
  obtain ⟨φ, _, hCompact, _, hSmooth, hRelative, U, hU, hxU, hUV, hEq⟩ :=
    exists_localized_map f V hV x hx hf
  exact ⟨localizedMap φ f, hSmooth, localizedMap_hasCompactSupport φ f hCompact,
    hRelative, U, hU, hxU, hUV, hEq⟩

/-- The same actual localization preserves all shared canonical jets in the
same actual open neighborhood, and their bounds follow from compact geometry. -/
theorem exists_compact_halfspace_localization_with_jets (f : E2 → E4) (V : Set E2)
    (hV : IsOpen V) (x : E2) (hx : x ∈ V ∩ H) (hf : ContDiffOn ℝ ∞ f (V ∩ H)) :
    ∃ f₀ : E2 → E4, ContDiffOn ℝ ∞ f₀ H ∧ HasCompactSupport f₀ ∧
      IsCompact (relativeSupport f₀) ∧
      (∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ H, ‖jet f₀ k p‖ ≤ M) ∧
      ∃ U : Set E2, IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧ EqOn f₀ f (U ∩ H) ∧
        ∀ k : ℕ, EqOn (jet f₀ k) (jet f k) (U ∩ H) := by
  obtain ⟨f₀, hSmooth, hCompact, hRelative, U, hU, hxU, hUV, hEq⟩ :=
    exists_compact_halfspace_localization f V hV x hx hf
  exact ⟨f₀, hSmooth, hCompact, hRelative, fun k => exists_jet_bound hSmooth hRelative k,
    U, hU, hxU, hUV, hEq, fun k => jet_eqOn_of_eqOn_open hU hEq k⟩

end KnotHolonomy.Geometry.HalfSpace2Localization