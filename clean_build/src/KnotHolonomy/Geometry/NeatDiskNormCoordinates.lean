import KnotHolonomy.Geometry.NeatDiskBoundaryCollar
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Actual two-sided norm levels near a neat disk boundary

The source shell is proved on both sides of the unit sphere. Actual compactness,
continuity, differentiation and the intermediate value theorem construct actual
norm-level radii. The choice fallback is excluded whenever root existence is
proved. A genuine parametric implicit function, identified by root uniqueness,
proves joint C∞ dependence and the actual positive reciprocal level derivative.
-/

noncomputable section
open Set Function Filter Topology Metric
open scoped Manifold ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace KnotHolonomy.Geometry.NeatDiskNormCoordinates
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Geometry.NeighborhoodImmersedDisk
open KnotHolonomy.Geometry.NeatDiskBoundaryCollar

abbrev cylinderModel := (𝓘(ℝ, ℝ)).prod (𝓡 1)

/-- Actual norm of the actual disk map at the actual radial source point. -/
def radialNorm (f : E2 → E4) (x : ℝ × Circle) : ℝ :=
  ‖f (x.1 • circlePoint x.2)‖

/-- An actual open sphere neighborhood contains a genuine two-sided shell,
with an inner radius above any prescribed radius smaller than one. -/
theorem exists_twoSidedShell_subset_open {U : Set E2} (hU : IsOpen U)
    (hSphere : ∀ p : E2, ‖p‖ = 1 → p ∈ U) (r₀ : ℝ) (hr₀ : r₀ < 1) :
    ∃ a b : ℝ, 0 < a ∧ r₀ ≤ a ∧ a < 1 ∧ 1 < b ∧ b ≤ 3 / 2 ∧
      ∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b → p ∈ U := by
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_sphere (0 : E2) 1).exists_cthickening_subset_open
    hU (fun p hp => hSphere p (mem_sphere_zero_iff_norm.mp hp))
  let a : ℝ := max (1 / 2) (max r₀ (1 - δ / 2))
  let b : ℝ := min (3 / 2) (1 + δ / 2)
  have ha : 0 < a := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_left _ _)
  have hr₀a : r₀ ≤ a := (le_max_left _ _).trans (le_max_right _ _)
  have ha1 : a < 1 := max_lt (by norm_num) (max_lt hr₀ (by linarith))
  have hb1 : 1 < b := lt_min (by norm_num) (by linarith)
  refine ⟨a, b, ha, hr₀a, ha1, hb1, min_le_left _ _, ?_⟩
  intro p hpa hpb
  let n : ℝ := ‖p‖
  have hn : 0 < n := ha.trans_le hpa
  let q : E2 := n⁻¹ • p
  have hqn : ‖q‖ = 1 := by
    dsimp only [q]
    rw [norm_smul, Real.norm_eq_abs]
    change |n⁻¹| * n = 1
    rw [abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  have hpq : p = n • q := by
    dsimp only [q]
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have hd : dist p q = |n - 1| := by
    calc
      dist p q = dist (n • q) q := congrArg (fun v : E2 => dist v q) hpq
      _ = ‖(n - 1) • q‖ := by rw [dist_eq_norm, sub_smul, one_smul]
      _ = |n - 1| := by rw [norm_smul, Real.norm_eq_abs, hqn, mul_one]
  have hnd : |n - 1| ≤ δ := by
    have haδ : 1 - δ / 2 ≤ a := (le_max_right _ _).trans (le_max_right _ _)
    have hbδ : b ≤ 1 + δ / 2 := min_le_right _ _
    change a ≤ n at hpa
    change n ≤ b at hpb
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact hδU (mem_cthickening_of_dist_le p q δ _
    (mem_sphere_zero_iff_norm.mpr hqn) (by rw [hd]; exact hnd))

/-- Actual neatness and global C∞ yield a uniform positive actual norm slope
on a genuine two-sided shell, rather than an inside-only collar. -/
theorem exists_twoSided_radial_collar (K : Representative) (f : E2 → E4)
    (hf : ContDiff ℝ ∞ f)
    (hBoundary : ∀ z : Circle, f (circlePoint z) = ambientKnot K z)
    (hNeat : ∀ z : Circle,
      0 < ⟪ambientKnot K z, fderiv ℝ f (circlePoint z) (circlePoint z)⟫_ℝ)
    (r₀ : ℝ) (hr₀ : r₀ < 1) :
    ∃ a b ε : ℝ, 0 < a ∧ r₀ ≤ a ∧ a < 1 ∧ 1 < b ∧ 0 < ε ∧
      ∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b →
        0 < ‖f p‖ ∧ ε ≤ radialNormDerivative f p := by
  have hR := continuous_radialPairing hf
  have hPositive : ∀ p ∈ sphere (0 : E2) 1, 0 < radialPairing f p := by
    intro p hp
    obtain ⟨z, rfl⟩ := exists_circlePoint_of_norm_eq_one p (mem_sphere_zero_iff_norm.mp hp)
    simpa only [radialPairing, hBoundary z] using hNeat z
  obtain ⟨m, hm, hmBound⟩ := (isCompact_sphere (0 : E2) 1).exists_forall_le'
    hR.continuousOn hPositive
  let V : Set E2 := {p | (1 / 2 < ‖f p‖ ∧ ‖f p‖ < 2) ∧ m / 2 < radialPairing f p}
  have hV : IsOpen V :=
    ((isOpen_lt continuous_const hf.continuous.norm).inter
      (isOpen_lt hf.continuous.norm continuous_const)).inter (isOpen_lt continuous_const hR)
  have hSphereV : ∀ p : E2, ‖p‖ = 1 → p ∈ V := by
    intro p hp
    have hpS : p ∈ sphere (0 : E2) 1 := mem_sphere_zero_iff_norm.mpr hp
    obtain ⟨z, rfl⟩ := exists_circlePoint_of_norm_eq_one p hp
    refine ⟨?_, (half_lt_self hm).trans_le (hmBound _ hpS)⟩
    rw [hBoundary, ambientKnot_norm]
    norm_num
  obtain ⟨a, b, ha, hr₀a, ha1, hb1, hbBound, hShell⟩ :=
    exists_twoSidedShell_subset_open hV hSphereV r₀ hr₀
  refine ⟨a, b, m / 8, ha, hr₀a, ha1, hb1, by positivity, ?_⟩
  intro p hpa hpb
  obtain ⟨⟨hNormLower, hNormUpper⟩, hPair⟩ := hShell p hpa hpb
  have hNormPos : 0 < ‖f p‖ := lt_trans (by norm_num) hNormLower
  have hpNormPos : 0 < ‖p‖ := ha.trans_le hpa
  have hDenomPos : 0 < ‖p‖ * ‖f p‖ := mul_pos hpNormPos hNormPos
  have hDenomBound : ‖p‖ * ‖f p‖ ≤ 3 := by
    calc
      ‖p‖ * ‖f p‖ ≤ (3 / 2 : ℝ) * 2 :=
        mul_le_mul (hpb.trans hbBound) hNormUpper.le (norm_nonneg _) (by norm_num)
      _ = 3 := by norm_num
  refine ⟨hNormPos, ?_⟩
  unfold radialNormDerivative
  apply (le_div_iff₀ hDenomPos).mpr
  have hMul := mul_le_mul_of_nonneg_left hDenomBound (by positivity : 0 ≤ m / 8)
  nlinarith

/-- The actual uniformly positive slope gives strict monotonicity across both
sides of the boundary for each fixed actual circle direction. -/
theorem strictMonoOn_radialNorm_of_global_uniform_slope (f : E2 → E4)
    (hf : ContDiff ℝ ∞ f) {a b ε : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (hBound : ∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b →
      0 < ‖f p‖ ∧ ε ≤ radialNormDerivative f p) (z : Circle) :
    StrictMonoOn (fun t : ℝ => radialNorm f (t, z)) (Icc a b) := by
  have hSlope : ∀ t ∈ Icc a b,
      HasDerivAt (fun s : ℝ => radialNorm f (s, z))
        (radialNormDerivative f (t • circlePoint z)) t ∧
      ε ≤ radialNormDerivative f (t • circlePoint z) := by
    intro t ht
    have htPos : 0 < t := ha.trans_le ht.1
    have hpNorm : ‖t • circlePoint z‖ = t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos htPos, circlePoint_norm, mul_one]
    have hPos := hBound (t • circlePoint z) (by rw [hpNorm]; exact ht.1)
      (by rw [hpNorm]; exact ht.2)
    exact ⟨hasDerivAt_radialNormDerivative f z htPos
      (hf.differentiable (by simp) _) (norm_pos_iff.mp hPos.1), hPos.2⟩
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun t ht => (hSlope t ht).1.continuousAt.continuousWithinAt)
  intro t ht
  have htIcc := interior_subset ht
  rw [(hSlope t htIcc).1.deriv]
  exact hε.trans_le (hSlope t htIcc).2

/-- Actual compact endpoint norms produce a target interval around one common
to all actual circle directions, with actual source monotonicity and slopes. -/
theorem exists_normCoordinate_intervals_above (K : Representative) (f : E2 → E4)
    (hf : ContDiff ℝ ∞ f)
    (hBoundary : ∀ z : Circle, f (circlePoint z) = ambientKnot K z)
    (hNeat : ∀ z : Circle,
      0 < ⟪ambientKnot K z, fderiv ℝ f (circlePoint z) (circlePoint z)⟫_ℝ)
    (r₀ : ℝ) (hr₀ : r₀ < 1) :
    ∃ a b c d ε : ℝ, 0 < a ∧ r₀ ≤ a ∧ a < 1 ∧ 1 < b ∧
      0 < c ∧ c < 1 ∧ 1 < d ∧ 0 < ε ∧
      (∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b →
        0 < ‖f p‖ ∧ ε ≤ radialNormDerivative f p) ∧
      (∀ z : Circle, StrictMonoOn (fun t : ℝ => radialNorm f (t, z)) (Icc a b)) ∧
      ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z) := by
  obtain ⟨a, b, ε, ha, hr₀a, ha1, hb1, hε, hBound⟩ :=
    exists_twoSided_radial_collar K f hf hBoundary hNeat r₀ hr₀
  have hab : a ≤ b := ha1.le.trans hb1.le
  have hMono : ∀ z : Circle, StrictMonoOn (fun t : ℝ => radialNorm f (t, z)) (Icc a b) :=
    strictMonoOn_radialNorm_of_global_uniform_slope f hf (a := a) (b := b) (ε := ε) ha hε hBound
  have hSphereNonempty : (sphere (0 : E2) 1).Nonempty :=
    ⟨circlePoint (1 : Circle), mem_sphere_zero_iff_norm.mpr (circlePoint_norm _)⟩
  have hScaleA : Continuous (fun p : E2 => a • p) :=
    (continuous_const : Continuous (fun _ : E2 => a)).smul continuous_id
  have hAc : Continuous (fun p : E2 => ‖f (a • p)‖) := (hf.continuous.comp hScaleA).norm
  have hScaleB : Continuous (fun p : E2 => b • p) :=
    (continuous_const : Continuous (fun _ : E2 => b)).smul continuous_id
  have hBc : Continuous (fun p : E2 => ‖f (b • p)‖) := (hf.continuous.comp hScaleB).norm
  obtain ⟨pA, hpA, hMax⟩ := (isCompact_sphere (0 : E2) 1).exists_isMaxOn
    hSphereNonempty (f := fun p : E2 => ‖f (a • p)‖) hAc.continuousOn
  obtain ⟨pB, hpB, hMin⟩ := (isCompact_sphere (0 : E2) 1).exists_isMinOn
    hSphereNonempty (f := fun p : E2 => ‖f (b • p)‖) hBc.continuousOn
  have hA1 : ‖f (a • pA)‖ < 1 := by
    obtain ⟨z, rfl⟩ := exists_circlePoint_of_norm_eq_one pA (mem_sphere_zero_iff_norm.mp hpA)
    simpa only [radialNorm, one_smul, hBoundary z, ambientKnot_norm] using
      hMono z (left_mem_Icc.mpr hab) ⟨ha1.le, hb1.le⟩ ha1
  have hB1 : 1 < ‖f (b • pB)‖ := by
    obtain ⟨z, rfl⟩ := exists_circlePoint_of_norm_eq_one pB (mem_sphere_zero_iff_norm.mp hpB)
    simpa only [radialNorm, one_smul, hBoundary z, ambientKnot_norm] using
      hMono z ⟨ha1.le, hb1.le⟩ (right_mem_Icc.mpr hab) hb1
  let c : ℝ := (‖f (a • pA)‖ + 1) / 2
  let d : ℝ := (‖f (b • pB)‖ + 1) / 2
  refine ⟨a, b, c, d, ε, ha, hr₀a, ha1, hb1, ?_, ?_, ?_, hε, hBound, hMono, ?_⟩
  · dsimp only [c]
    positivity
  · dsimp only [c]
    linarith
  · dsimp only [d]
    linarith
  · intro z
    have hz : circlePoint z ∈ sphere (0 : E2) 1 := mem_sphere_zero_iff_norm.mpr (circlePoint_norm z)
    have hA : ‖f (a • circlePoint z)‖ ≤ ‖f (a • pA)‖ := hMax hz
    have hB : ‖f (b • pB)‖ ≤ ‖f (b • circlePoint z)‖ := hMin hz
    dsimp only [radialNorm, c, d]
    constructor <;> linarith

/-- Plain common source/target intervals, a specialization of the prescribed
lower-radius construction. -/
theorem exists_normCoordinate_intervals (K : Representative) (f : E2 → E4)
    (hf : ContDiff ℝ ∞ f)
    (hBoundary : ∀ z : Circle, f (circlePoint z) = ambientKnot K z)
    (hNeat : ∀ z : Circle,
      0 < ⟪ambientKnot K z, fderiv ℝ f (circlePoint z) (circlePoint z)⟫_ℝ) :
    ∃ a b c d ε : ℝ, 0 < a ∧ a < 1 ∧ 1 < b ∧ 0 < c ∧ c < 1 ∧ 1 < d ∧ 0 < ε ∧
      (∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b →
        0 < ‖f p‖ ∧ ε ≤ radialNormDerivative f p) ∧
      (∀ z : Circle, StrictMonoOn (fun t : ℝ => radialNorm f (t, z)) (Icc a b)) ∧
      ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z) := by
  obtain ⟨a, b, c, d, ε, ha, _, ha1, hb1, hc, hc1, hd1, hε, hBound, hMono, hEnds⟩ :=
    exists_normCoordinate_intervals_above K f hf hBoundary hNeat (1 / 2) (by norm_num)
  exact ⟨a, b, c, d, ε, ha, ha1, hb1, hc, hc1, hd1, hε, hBound, hMono, hEnds⟩

/-- An actual root is chosen only from the actual open source interval. The
fallback value is used only when no such actual root exists. -/
def normLevelRadius (f : E2 → E4) (a b : ℝ) (x : ℝ × Circle) : ℝ :=
  by
    classical
    exact if h : ∃ r : ℝ, r ∈ Ioo a b ∧ radialNorm f (r, x.2) = x.1 then Classical.choose h else 1

/-- Proved actual root existence excludes the fallback and gives its actual
source interval membership and actual norm equation. -/
theorem normLevelRadius_spec_of_exists (f : E2 → E4) (a b : ℝ) (x : ℝ × Circle)
    (h : ∃ r : ℝ, r ∈ Ioo a b ∧ radialNorm f (r, x.2) = x.1) :
    normLevelRadius f a b x ∈ Ioo a b ∧ radialNorm f (normLevelRadius f a b x, x.2) = x.1 := by
  unfold normLevelRadius
  rw [dite_eq_left h]
  exact Classical.choose_spec h

/-- Actual strict monotonicity identifies the chosen root with every actual
root in the allowed source interval. -/
theorem normLevelRadius_eq_of_root (f : E2 → E4) (a b : ℝ) (s : ℝ) (z : Circle)
    (hMono : StrictMonoOn (fun t : ℝ => radialNorm f (t, z)) (Icc a b))
    {r : ℝ} (hr : r ∈ Ioo a b) (hRoot : radialNorm f (r, z) = s) :
    normLevelRadius f a b (s, z) = r := by
  have h := normLevelRadius_spec_of_exists f a b (s, z) ⟨r, hr, hRoot⟩
  exact hMono.injOn (Ioo_subset_Icc_self h.1) (Ioo_subset_Icc_self hr) (h.2.trans hRoot.symm)

/-- Actual IVT gives a unique open-interval norm root at every actual target
level in the common target interval. -/
theorem exists_unique_normLevel_root (f : E2 → E4) (hf : Continuous f) {a b c d s : ℝ}
    (hab : a ≤ b) (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hMono : ∀ z : Circle, StrictMonoOn (fun t : ℝ => radialNorm f (t, z)) (Icc a b))
    (hs : s ∈ Ioo c d) (z : Circle) :
    ∃! r : ℝ, r ∈ Ioo a b ∧ radialNorm f (r, z) = s := by
  have hLine : Continuous (fun t : ℝ => t • circlePoint z) := continuous_id.smul continuous_const
  have hCont : Continuous (fun t : ℝ => radialNorm f (t, z)) := by
    change Continuous (fun t : ℝ => ‖f (t • circlePoint z)‖)
    exact (hf.comp hLine).norm
  have hsRange : s ∈ Ioo (radialNorm f (a, z)) (radialNorm f (b, z)) :=
    ⟨(hEnds z).1.trans hs.1, hs.2.trans (hEnds z).2⟩
  have hIVT : Ioo (radialNorm f (a, z)) (radialNorm f (b, z)) ⊆
      (fun t : ℝ => radialNorm f (t, z)) '' Ioo a b :=
    intermediate_value_Ioo (f := fun t : ℝ => radialNorm f (t, z)) hab
      (hCont.continuousOn : ContinuousOn (fun t : ℝ => radialNorm f (t, z)) (Icc a b))
  obtain ⟨r, hr, hRoot⟩ := hIVT hsRange
  refine ⟨r, ⟨hr, hRoot⟩, ?_⟩
  intro r' hr'
  exact (hMono z).injOn (Ioo_subset_Icc_self hr'.1) (Ioo_subset_Icc_self hr)
    (hr'.2.trans hRoot.symm)

/-- On the common target interval the actual chosen radius is an actual
open-interval root; the default branch cannot occur. -/
theorem normLevelRadius_spec_on_target (f : E2 → E4) (hf : Continuous f) {a b c d s : ℝ}
    (hab : a ≤ b) (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hs : s ∈ Ioo c d) (z : Circle) :
    normLevelRadius f a b (s, z) ∈ Ioo a b ∧
      radialNorm f (normLevelRadius f a b (s, z), z) = s := by
  have hLine : Continuous (fun t : ℝ => t • circlePoint z) := continuous_id.smul continuous_const
  have hCont : Continuous (fun t : ℝ => radialNorm f (t, z)) := by
    change Continuous (fun t : ℝ => ‖f (t • circlePoint z)‖)
    exact (hf.comp hLine).norm
  have hsRange : s ∈ Ioo (radialNorm f (a, z)) (radialNorm f (b, z)) :=
    ⟨(hEnds z).1.trans hs.1, hs.2.trans (hEnds z).2⟩
  have hIVT : Ioo (radialNorm f (a, z)) (radialNorm f (b, z)) ⊆
      (fun t : ℝ => radialNorm f (t, z)) '' Ioo a b :=
    intermediate_value_Ioo (f := fun t : ℝ => radialNorm f (t, z)) hab
      (hCont.continuousOn : ContinuousOn (fun t : ℝ => radialNorm f (t, z)) (Icc a b))
  obtain ⟨r, hr, hRoot⟩ := hIVT hsRange
  exact normLevelRadius_spec_of_exists f a b (s, z) ⟨r, hr, hRoot⟩

/-- The actual radius at level one is exactly the actual boundary radius. -/
theorem normLevelRadius_one (K : Representative) (f : E2 → E4) {a b : ℝ}
    (ha : a < 1) (hb : 1 < b)
    (hBoundary : ∀ z : Circle, f (circlePoint z) = ambientKnot K z)
    (hMono : ∀ z : Circle, StrictMonoOn (fun t : ℝ => radialNorm f (t, z)) (Icc a b))
    (z : Circle) : normLevelRadius f a b (1, z) = 1 := by
  apply normLevelRadius_eq_of_root f a b 1 z (hMono z) ⟨ha, hb⟩
  simp only [radialNorm, one_smul, hBoundary z, ambientKnot_norm]

/-- Levels below one correspond exactly to actual source radii below one. -/
theorem normLevelRadius_lt_one_iff (K : Representative) (f : E2 → E4) (hf : Continuous f)
    {a b c d s : ℝ} (ha : a < 1) (hb : 1 < b)
    (hBoundary : ∀ z : Circle, f (circlePoint z) = ambientKnot K z)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hMono : ∀ z : Circle, StrictMonoOn (fun t : ℝ => radialNorm f (t, z)) (Icc a b))
    (hs : s ∈ Ioo c d) (z : Circle) : normLevelRadius f a b (s, z) < 1 ↔ s < 1 := by
  have hSpec := normLevelRadius_spec_on_target f hf (ha.le.trans hb.le) hEnds hs z
  have hOne : radialNorm f (1, z) = 1 := by
    simp only [radialNorm, one_smul, hBoundary z, ambientKnot_norm]
  constructor
  · intro h
    have hValue := hMono z (Ioo_subset_Icc_self hSpec.1) ⟨ha.le, hb.le⟩ h
    change radialNorm f (normLevelRadius f a b (s, z), z) < radialNorm f (1, z) at hValue
    rwa [hSpec.2, hOne] at hValue
  · intro h
    by_contra hn
    have hValue := (hMono z).monotoneOn ⟨ha.le, hb.le⟩ (Ioo_subset_Icc_self hSpec.1)
      (le_of_not_gt hn)
    change radialNorm f (1, z) ≤ radialNorm f (normLevelRadius f a b (s, z), z) at hValue
    rw [hOne, hSpec.2] at hValue
    linarith

abbrev NormParameters := ℝ × E2

/-- The actual Euclidean implicit norm equation; the last argument is radius. -/
def normEquation (f : E2 → E4) (v : NormParameters × ℝ) : ℝ :=
  ‖f (v.2 • v.1.2)‖ - v.1.1

private theorem realCLM_isInvertible_of_one_ne_zero (A : ℝ →L[ℝ] ℝ) (ha : A 1 ≠ 0) :
    A.IsInvertible := by
  have hA : ∀ t : ℝ, A t = t * A 1 := by
    intro t
    simpa only [smul_eq_mul, mul_one] using A.map_smul t (1 : ℝ)
  let B : ℝ →L[ℝ] ℝ := (A 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := B)
  · apply ContinuousLinearMap.ext
    intro t
    change A (B t) = t
    rw [hA]
    dsimp only [B]
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    field_simp [ha]
  · apply ContinuousLinearMap.ext
    intro t
    change B (A t) = t
    rw [hA]
    dsimp only [B]
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    field_simp [ha]

/-- The actual implicit equation is C∞ wherever its actual image is nonzero. -/
theorem normEquation_contDiffAt (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    (v : NormParameters × ℝ) (hne : f (v.2 • v.1.2) ≠ 0) :
    ContDiffAt ℝ ∞ (normEquation f) v := by
  have hArg : ContDiff ℝ ∞ (fun w : NormParameters × ℝ => w.2 • w.1.2) := by fun_prop
  have hNorm : ContDiffAt ℝ ∞ (fun w : NormParameters × ℝ => ‖f (w.2 • w.1.2)‖) v :=
    (hf.contDiffAt.comp v hArg.contDiffAt).norm ℝ hne
  exact hNorm.sub (contDiffAt_fst.comp v contDiffAt_fst)

/-- A genuine local C∞ implicit solution at an actual chosen norm root, with
actual nearby source-interval membership and actual nearby norm equation. -/
theorem exists_local_normLevel_solution (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    {a b c d : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hBound : ∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b →
      0 < ‖f p‖ ∧ 0 < radialNormDerivative f p)
    (x : ℝ × Circle) (hx : x.1 ∈ Ioo c d) :
    ∃ ψ : NormParameters → ℝ,
      ContDiffAt ℝ ∞ ψ (x.1, circlePoint x.2) ∧
      ψ (x.1, circlePoint x.2) = normLevelRadius f a b x ∧
      ∀ᶠ q : NormParameters in 𝓝 (x.1, circlePoint x.2),
        ψ q ∈ Ioo a b ∧ ‖f (ψ q • q.2)‖ = q.1 := by
  let r : ℝ := normLevelRadius f a b x
  let p₀ : NormParameters := (x.1, circlePoint x.2)
  let u : NormParameters × ℝ := (p₀, r)
  have hRoot := normLevelRadius_spec_on_target f hf.continuous hab hEnds hx x.2
  have hRoot' : r ∈ Ioo a b ∧ radialNorm f (r, x.2) = x.1 := by
    simpa only [r, Prod.mk.eta] using hRoot
  have hr : 0 < r := ha.trans hRoot'.1.1
  have hpNorm : ‖r • circlePoint x.2‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, circlePoint_norm, mul_one]
  have hPos := hBound (r • circlePoint x.2) (by rw [hpNorm]; exact hRoot'.1.1.le)
    (by rw [hpNorm]; exact hRoot'.1.2.le)
  have hne : f (r • circlePoint x.2) ≠ 0 := norm_pos_iff.mp hPos.1
  have hCDF : ContDiffAt ℝ ∞ (normEquation f) u := normEquation_contDiffAt f hf u hne
  have hFull : HasFDerivAt (normEquation f) (fderiv ℝ (normEquation f) u) u :=
    (hCDF.differentiableAt (by simp)).hasFDerivAt
  have hLine : HasDerivAt (fun t : ℝ => (p₀, t)) ((0 : NormParameters), 1) r :=
    (hasDerivAt_const r p₀).prodMk (hasDerivAt_id r)
  have hComputed : HasDerivAt (fun t : ℝ => normEquation f (p₀, t))
      (fderiv ℝ (normEquation f) u ((0 : NormParameters), 1)) r := by
    simpa only [Function.comp_def] using hFull.comp_hasDerivAt r hLine
  have hActual : HasDerivAt (fun t : ℝ => normEquation f (p₀, t))
      (radialNormDerivative f (r • circlePoint x.2)) r := by
    simpa only [normEquation, p₀] using
      (hasDerivAt_radialNormDerivative f x.2 hr (hf.differentiable (by simp) _) hne).sub_const x.1
  have hCoefficient := hComputed.unique hActual
  have hPartialOne :
      (fderiv ℝ (normEquation f) u ∘L ContinuousLinearMap.inr ℝ NormParameters ℝ) 1 =
        radialNormDerivative f (r • circlePoint x.2) := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] using hCoefficient
  have hInv : (fderiv ℝ (normEquation f) u ∘L ContinuousLinearMap.inr ℝ NormParameters ℝ).IsInvertible :=
    realCLM_isInvertible_of_one_ne_zero _ (by rw [hPartialOne]; exact hPos.2.ne')
  let ψ : NormParameters → ℝ := hCDF.implicitFunction (by simp) hInv
  have hψ : ContDiffAt ℝ ∞ ψ p₀ := hCDF.contDiffAt_implicitFunction (by simp) hInv
  have hψu : ψ p₀ = r := hCDF.implicitFunction_apply_self (by simp) hInv
  have hEq0 : normEquation f u = 0 := by
    change radialNorm f (r, x.2) - x.1 = 0
    rw [hRoot'.2, sub_self]
  have hEq := hCDF.eventually_apply_implicitFunction (by simp) hInv
  have hTendsto : Tendsto ψ (𝓝 p₀) (𝓝 r) := by
    simpa only [hψu] using hψ.continuousAt.tendsto
  have hMem := hTendsto.eventually (isOpen_Ioo.mem_nhds hRoot'.1)
  refine ⟨ψ, hψ, hψu, ?_⟩
  filter_upwards [hMem, hEq] with q hq hEqQ
  refine ⟨hq, ?_⟩
  change ‖f (ψ q • q.2)‖ - q.1 = normEquation f u at hEqQ
  rw [hEq0] at hEqQ
  linarith




/-- Literal parameters of the norm equation on the source cylinder. -/
def normParameterLift (x : ℝ × Circle) : NormParameters := (x.1, circlePoint x.2)

/-- The circle-coordinate parameter lift is genuinely jointly C∞. -/
theorem normParameterLift_contMDiff :
    ContMDiff cylinderModel 𝓘(ℝ, NormParameters) ∞ normParameterLift := by
  exact contMDiff_fst.prodMk_space
    (KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_contMDiff.comp contMDiff_snd)

/-- The literal selected norm root agrees locally with a genuine implicit function,
so it is jointly C∞ at every actual target point. -/
theorem normLevelRadius_contMDiffAt (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    {a b c d : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hBound : ∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b →
      0 < ‖f p‖ ∧ 0 < radialNormDerivative f p)
    (hMono : ∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t, z)) (Icc a b))
    (x : ℝ × Circle) (hx : x.1 ∈ Ioo c d) :
    ContMDiffAt cylinderModel 𝓘(ℝ, ℝ) ∞ (normLevelRadius f a b) x := by
  obtain ⟨ψ, hψ, _, hEq⟩ := exists_local_normLevel_solution f hf ha hab hEnds hBound x hx
  have hComp : ContMDiffAt cylinderModel 𝓘(ℝ, ℝ) ∞ (ψ ∘ normParameterLift) x :=
    hψ.contMDiffAt.comp x normParameterLift_contMDiff.contMDiffAt
  apply hComp.congr_of_eventuallyEq
  have hPulled := normParameterLift_contMDiff.continuous.continuousAt.tendsto.eventually hEq
  filter_upwards [hPulled] with y hy
  have hyRoot : ψ (normParameterLift y) ∈ Ioo a b ∧
      radialNorm f (ψ (normParameterLift y), y.2) = y.1 := hy
  simpa only [Function.comp_apply, Prod.mk.eta] using
    normLevelRadius_eq_of_root f a b y.1 y.2 (hMono y.2) hyRoot.1 hyRoot.2

/-- Joint C∞ norm-level coordinates on the actual common target cylinder. -/
theorem normLevelRadius_contMDiffOn (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    {a b c d : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hBound : ∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b →
      0 < ‖f p‖ ∧ 0 < radialNormDerivative f p)
    (hMono : ∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t, z)) (Icc a b)) :
    ContMDiffOn cylinderModel 𝓘(ℝ, ℝ) ∞ (normLevelRadius f a b)
      (Ioo c d ×ˢ (Set.univ : Set Circle)) := by
  intro x hx
  exact (normLevelRadius_contMDiffAt f hf ha hab hEnds hBound hMono x hx.1).contMDiffWithinAt

/-- Every actual target level gives a globally C∞ circle radius. -/
theorem normLevelRadius_level_contMDiff (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    {a b c d s : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hBound : ∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b →
      0 < ‖f p‖ ∧ 0 < radialNormDerivative f p)
    (hMono : ∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t, z)) (Icc a b))
    (hs : s ∈ Ioo c d) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun z : Circle => normLevelRadius f a b (s, z)) := by
  intro z
  exact (normLevelRadius_contMDiffAt f hf ha hab hEnds hBound hMono (s, z) hs).comp z
    (contMDiffAt_const.prodMk contMDiffAt_id)

/-- The actual chosen radius is C∞ in its real level variable. -/
theorem normLevelRadius_contDiffAt_level (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    {a b c d s : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hBound : ∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b →
      0 < ‖f p‖ ∧ 0 < radialNormDerivative f p)
    (hMono : ∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t, z)) (Icc a b))
    (hs : s ∈ Ioo c d) (z : Circle) :
    ContDiffAt ℝ ∞ (fun t : ℝ => normLevelRadius f a b (t, z)) s := by
  exact ((normLevelRadius_contMDiffAt f hf ha hab hEnds hBound hMono (s, z) hs).comp s
    (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt



/-- Differentiating the actual norm equation gives the reciprocal of the actual
positive radial slope; this is the derivative of the literal selected root. -/
theorem normLevelRadius_hasDerivAt_level (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    {a b c d s : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hBound : ∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b →
      0 < ‖f p‖ ∧ 0 < radialNormDerivative f p)
    (hMono : ∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t, z)) (Icc a b))
    (hs : s ∈ Ioo c d) (z : Circle) :
    HasDerivAt (fun t : ℝ => normLevelRadius f a b (t, z))
      (radialNormDerivative f (normLevelRadius f a b (s, z) • circlePoint z))⁻¹ s := by
  let ρ : ℝ → ℝ := fun t => normLevelRadius f a b (t, z)
  have hRadius : HasDerivAt ρ (deriv ρ s) s :=
    (normLevelRadius_contDiffAt_level f hf ha hab hEnds hBound hMono hs z).differentiableAt
      (by simp) |>.hasDerivAt
  have hRoot := normLevelRadius_spec_on_target f hf.continuous hab hEnds hs z
  have hρPos : 0 < ρ s := ha.trans hRoot.1.1
  have hNorm : ‖ρ s • circlePoint z‖ = ρ s := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρPos, circlePoint_norm, mul_one]
  have hPos := hBound (ρ s • circlePoint z) (by rw [hNorm]; exact hRoot.1.1.le)
    (by rw [hNorm]; exact hRoot.1.2.le)
  have hOuter := hasDerivAt_radialNormDerivative f z hρPos (hf.differentiable (by simp) _)
    (norm_pos_iff.mp hPos.1)
  have hChain : HasDerivAt (fun t : ℝ => radialNorm f (ρ t, z))
      (radialNormDerivative f (ρ s • circlePoint z) * deriv ρ s) s := by
    simpa only [radialNorm, Function.comp_def] using hOuter.comp s hRadius
  have hEq : (fun t : ℝ => radialNorm f (ρ t, z)) =ᶠ[𝓝 s] (fun t : ℝ => t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    exact (normLevelRadius_spec_on_target f hf.continuous hab hEnds ht z).2
  have hIdentity : HasDerivAt (fun t : ℝ => t)
      (radialNormDerivative f (ρ s • circlePoint z) * deriv ρ s) s :=
    hChain.congr_of_eventuallyEq hEq.symm
  have hCoefficient := hIdentity.unique (hasDerivAt_id s)
  have hDeriv : deriv ρ s = 1 / radialNormDerivative f (ρ s • circlePoint z) := by
    apply (eq_div_iff hPos.2.ne').mpr
    simpa only [mul_comm] using hCoefficient
  exact hRadius.congr_deriv (by simpa only [one_div] using hDeriv)

/-- The actual norm-level radius increases strictly in the level variable. -/
theorem normLevelRadius_deriv_level_pos (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    {a b c d s : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hBound : ∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b →
      0 < ‖f p‖ ∧ 0 < radialNormDerivative f p)
    (hMono : ∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t, z)) (Icc a b))
    (hs : s ∈ Ioo c d) (z : Circle) :
    0 < deriv (fun t : ℝ => normLevelRadius f a b (t, z)) s := by
  rw [(normLevelRadius_hasDerivAt_level f hf ha hab hEnds hBound hMono hs z).deriv]
  apply inv_pos.mpr
  have hRoot := normLevelRadius_spec_on_target f hf.continuous hab hEnds hs z
  have hr : 0 < normLevelRadius f a b (s, z) := ha.trans hRoot.1.1
  have hNorm : ‖normLevelRadius f a b (s, z) • circlePoint z‖ = normLevelRadius f a b (s, z) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, circlePoint_norm, mul_one]
  exact (hBound _ (by rw [hNorm]; exact hRoot.1.1.le)
    (by rw [hNorm]; exact hRoot.1.2.le)).2

/-- Actual globally smooth neatness produces a common two-sided norm cylinder
with joint C∞ inverse radius and positive actual level derivative. The source
lower endpoint can be placed above any prescribed radius below one. -/
theorem exists_smooth_normCoordinates_above (K : Representative) (f : E2 → E4)
    (hf : ContDiff ℝ ∞ f)
    (hBoundary : ∀ z : Circle, f (circlePoint z) = ambientKnot K z)
    (hNeat : ∀ z : Circle,
      0 < ⟪ambientKnot K z, fderiv ℝ f (circlePoint z) (circlePoint z)⟫_ℝ)
    (r₀ : ℝ) (hr₀ : r₀ < 1) :
    ∃ a b c d ε : ℝ,
      0 < a ∧ r₀ ≤ a ∧ a < 1 ∧ 1 < b ∧ 0 < c ∧ c < 1 ∧ 1 < d ∧ 0 < ε ∧
      (∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b →
        0 < ‖f p‖ ∧ ε ≤ radialNormDerivative f p) ∧
      (∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t, z)) (Icc a b)) ∧
      (∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z)) ∧
      ContMDiffOn cylinderModel 𝓘(ℝ, ℝ) ∞ (normLevelRadius f a b)
        (Ioo c d ×ˢ (Set.univ : Set Circle)) ∧
      (∀ s ∈ Ioo c d, ∀ z : Circle,
        normLevelRadius f a b (s, z) ∈ Ioo a b ∧
        radialNorm f (normLevelRadius f a b (s, z), z) = s) ∧
      (∀ z : Circle, normLevelRadius f a b (1, z) = 1) ∧
      (∀ s ∈ Ioo c d,
        ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun z : Circle => normLevelRadius f a b (s, z))) ∧
      (∀ s ∈ Ioo c d, ∀ z : Circle,
        HasDerivAt (fun t : ℝ => normLevelRadius f a b (t, z))
          (radialNormDerivative f (normLevelRadius f a b (s, z) • circlePoint z))⁻¹ s ∧
        0 < deriv (fun t : ℝ => normLevelRadius f a b (t, z)) s) := by
  obtain ⟨a, b, c, d, ε, ha, hr, ha1, hb1, hc, hc1, hd1, hε, hBound, hMono, hEnds⟩ :=
    exists_normCoordinate_intervals_above K f hf hBoundary hNeat r₀ hr₀
  have hab : a ≤ b := le_of_lt (ha1.trans hb1)
  have hPositive : ∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b →
      0 < ‖f p‖ ∧ 0 < radialNormDerivative f p := by
    intro p hpA hpB
    exact ⟨(hBound p hpA hpB).1, hε.trans_le (hBound p hpA hpB).2⟩
  refine ⟨a, b, c, d, ε, ha, hr, ha1, hb1, hc, hc1, hd1, hε, hBound, hMono, hEnds,
    normLevelRadius_contMDiffOn f hf ha hab hEnds hPositive hMono, ?_,
    normLevelRadius_one K f ha1 hb1 hBoundary hMono, ?_, ?_⟩
  · intro s hs z
    exact normLevelRadius_spec_on_target f hf.continuous hab hEnds hs z
  · intro s hs
    exact normLevelRadius_level_contMDiff f hf ha hab hEnds hPositive hMono hs
  · intro s hs z
    exact ⟨normLevelRadius_hasDerivAt_level f hf ha hab hEnds hPositive hMono hs z,
      normLevelRadius_deriv_level_pos f hf ha hab hEnds hPositive hMono hs z⟩


end KnotHolonomy.Geometry.NeatDiskNormCoordinates






