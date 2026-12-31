import KnotHolonomy.Geometry.NeighborhoodImmersedDisk
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Actual positive radial norm derivative near a neat disk boundary

Compactness of the actual unit source sphere and continuity of the actual
Fréchet derivative give a uniform positive radial slope on an actual annulus.
The norm derivative and strict monotonicity are proved for each fixed actual
circle direction. No radial inverse or collar-straightening conclusion is assumed.
-/

noncomputable section
open Set Function Filter Topology Metric
open scoped Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.Geometry.NeatDiskBoundaryCollar
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Geometry.NeighborhoodImmersedDisk

/-- The actual outward radial first derivative paired with the actual image. -/
def radialPairing (f : E2 → E4) (p : E2) : ℝ :=
  ⟪f p, fderiv ℝ f p p⟫_ℝ

/-- The actual norm derivative in the normalized outward radial direction. -/
def radialNormDerivative (f : E2 → E4) (p : E2) : ℝ :=
  radialPairing f p / (‖p‖ * ‖f p‖)

theorem continuous_radialPairing {f : E2 → E4} (hf : ContDiff ℝ ∞ f) :
    Continuous (radialPairing f) := by
  exact hf.continuous.inner
    ((hf.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_id))

/-- An actual open neighborhood of the entire unit source sphere contains an
actual closed boundary annulus of positive inner radius. -/
theorem exists_boundaryAnnulus_subset_open {U : Set E2} (hU : IsOpen U)
    (hSphere : ∀ p : E2, ‖p‖ = 1 → p ∈ U) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ p : E2, r ≤ ‖p‖ → ‖p‖ ≤ 1 → p ∈ U := by
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_sphere (0 : E2) 1).exists_cthickening_subset_open
    hU (fun p hp => hSphere p (mem_sphere_zero_iff_norm.mp hp))
  let r : ℝ := max (1 / 2) (1 - δ / 2)
  have hr : 0 < r := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_left _ _)
  have hr1 : r < 1 := max_lt (by norm_num) (by linarith)
  refine ⟨r, hr, hr1, ?_⟩
  intro p hpr hp1
  let n : ℝ := ‖p‖
  have hn : 0 < n := hr.trans_le hpr
  let q : E2 := n⁻¹ • p
  have hqn : ‖q‖ = 1 := by
    dsimp only [q]
    rw [norm_smul, Real.norm_eq_abs]
    change |n⁻¹| * n = 1
    rw [abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  have hpq : p = n • q := by
    dsimp only [q]
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have hd : dist p q = 1 - n := by
    calc
      dist p q = dist (n • q) q := congrArg (fun a : E2 => dist a q) hpq
      _ = ‖(n - 1) • q‖ := by rw [dist_eq_norm, sub_smul, one_smul]
      _ = |n - 1| := by rw [norm_smul, Real.norm_eq_abs, hqn, mul_one]
      _ = 1 - n := by rw [abs_of_nonpos (by dsimp only [n]; linarith)]; ring
  have hnd : 1 - n ≤ δ := by
    have hrδ : 1 - δ / 2 ≤ r := le_max_right _ _
    change r ≤ n at hpr
    linarith
  exact hδU (mem_cthickening_of_dist_le p q δ _
    (mem_sphere_zero_iff_norm.mpr hqn) (by rw [hd]; exact hnd))

/-- Equality of actual values and first derivatives preserves the actual
radial norm derivative. -/
theorem radialNormDerivative_eq_of_value_fderiv_eq {f g : E2 → E4} {p : E2}
    (hValue : f p = g p) (hDeriv : fderiv ℝ f p = fderiv ℝ g p) :
    radialNormDerivative f p = radialNormDerivative g p := by
  unfold radialNormDerivative radialPairing
  rw [hValue, hDeriv]

/-- The actual norm chain rule along a fixed actual source circle direction. -/
theorem hasDerivAt_norm_radial_of_differentiableAt (f : E2 → E4) (z : Circle) (t : ℝ)
    (hf : DifferentiableAt ℝ f (t • circlePoint z))
    (hne : f (t • circlePoint z) ≠ 0) :
    HasDerivAt (fun s : ℝ => ‖f (s • circlePoint z)‖)
      (⟪f (t • circlePoint z), fderiv ℝ f (t • circlePoint z) (circlePoint z)⟫_ℝ /
        ‖f (t • circlePoint z)‖) t := by
  have hLine : HasDerivAt (fun s : ℝ => f (s • circlePoint z))
      (fderiv ℝ f (t • circlePoint z) (circlePoint z)) t := by
    simpa only [Function.comp_def, id_eq, one_smul] using
      hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const (circlePoint z))
  have hn : ‖f (t • circlePoint z)‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  have hNorm := hLine.norm_sq.sqrt (pow_ne_zero 2 hn)
  convert hNorm using 1
  · funext s
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  · rw [Real.sqrt_sq (norm_nonneg _)]
    field_simp

/-- For positive source radius the actual norm derivative is the actual
normalized radial scalar defined above. -/
theorem hasDerivAt_radialNormDerivative (f : E2 → E4) (z : Circle) {t : ℝ} (ht : 0 < t)
    (hf : DifferentiableAt ℝ f (t • circlePoint z))
    (hne : f (t • circlePoint z) ≠ 0) :
    HasDerivAt (fun s : ℝ => ‖f (s • circlePoint z)‖)
      (radialNormDerivative f (t • circlePoint z)) t := by
  have h := hasDerivAt_norm_radial_of_differentiableAt f z t hf hne
  have hSlope : radialNormDerivative f (t • circlePoint z) =
      ⟪f (t • circlePoint z), fderiv ℝ f (t • circlePoint z) (circlePoint z)⟫_ℝ /
        ‖f (t • circlePoint z)‖ := by
    unfold radialNormDerivative radialPairing
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, circlePoint_norm, mul_one,
      ContinuousLinearMap.map_smul, real_inner_smul_right]
    field_simp
  exact h.congr_deriv hSlope.symm

/-- Genuine global C∞ and actual neat boundary jets give uniform actual
positive radial pairing and norm derivative on one actual source annulus. -/
theorem exists_uniform_radial_collar_of_global_smooth (K : Representative)
    (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    (hBoundary : ∀ z : Circle, f (circlePoint z) = ambientKnot K z)
    (hNeat : ∀ z : Circle,
      0 < ⟪ambientKnot K z, fderiv ℝ f (circlePoint z) (circlePoint z)⟫_ℝ) :
    ∃ r ε : ℝ, 0 < r ∧ r < 1 ∧ 0 < ε ∧
      ∀ p : E2, r ≤ ‖p‖ → ‖p‖ ≤ 1 →
        0 < ‖f p‖ ∧ ε ≤ radialPairing f p ∧ ε ≤ radialNormDerivative f p := by
  have hR := continuous_radialPairing hf
  have hSpherePositive : ∀ p ∈ sphere (0 : E2) 1, 0 < radialPairing f p := by
    intro p hp
    obtain ⟨z, rfl⟩ := exists_circlePoint_of_norm_eq_one p (mem_sphere_zero_iff_norm.mp hp)
    simpa only [radialPairing, hBoundary z] using hNeat z
  obtain ⟨m, hm, hmBound⟩ := (isCompact_sphere (0 : E2) 1).exists_forall_le'
    hR.continuousOn hSpherePositive
  let V : Set E2 := {p | (1 / 2 < ‖f p‖ ∧ ‖f p‖ < 2) ∧ m / 2 < radialPairing f p}
  have hV : IsOpen V :=
    ((isOpen_lt continuous_const hf.continuous.norm).inter
      (isOpen_lt hf.continuous.norm continuous_const)).inter (isOpen_lt continuous_const hR)
  have hSphereV : ∀ p : E2, ‖p‖ = 1 → p ∈ V := by
    intro p hp
    have hpSphere : p ∈ sphere (0 : E2) 1 := mem_sphere_zero_iff_norm.mpr hp
    obtain ⟨z, rfl⟩ := exists_circlePoint_of_norm_eq_one p hp
    refine ⟨?_, (half_lt_self hm).trans_le (hmBound _ hpSphere)⟩
    rw [hBoundary, ambientKnot_norm]
    norm_num
  obtain ⟨r, hr, hr1, hrV⟩ := exists_boundaryAnnulus_subset_open hV hSphereV
  refine ⟨r, m / 4, hr, hr1, by positivity, ?_⟩
  intro p hpr hp1
  obtain ⟨⟨hNormLower, hNormUpper⟩, hPair⟩ := hrV p hpr hp1
  have hNormPos : 0 < ‖f p‖ := lt_trans (by norm_num) hNormLower
  have hpNormPos : 0 < ‖p‖ := hr.trans_le hpr
  have hDenomPos : 0 < ‖p‖ * ‖f p‖ := mul_pos hpNormPos hNormPos
  have hDenomBound : ‖p‖ * ‖f p‖ ≤ 2 := by
    nlinarith [norm_nonneg p]
  refine ⟨hNormPos, by linarith, ?_⟩
  unfold radialNormDerivative
  apply (le_div_iff₀ hDenomPos).mpr
  nlinarith

variable {K : Representative}

/-- The frozen actual global representative transfers uniform radial bounds
back to the original actual neighborhood disk through literal values and jets. -/
theorem neatDisk_exists_uniform_radial_collar (D : NeighborhoodNeatImmersedDisk K) :
    ∃ r ε : ℝ, 0 < r ∧ r < 1 ∧ 0 < ε ∧
      ∀ p : E2, r ≤ ‖p‖ → ‖p‖ ≤ 1 →
        0 < ‖D.map p‖ ∧ ε ≤ radialPairing D.map p ∧ ε ≤ radialNormDerivative D.map p := by
  obtain ⟨G, hG, _, hEq, hDeriv, _, _⟩ := D.exists_globalRepresentative
  obtain ⟨r, ε, hr, hr1, hε, hBound⟩ :=
    exists_uniform_radial_collar_of_global_smooth K G.map hG G.boundary_eq G.neat
  refine ⟨r, ε, hr, hr1, hε, ?_⟩
  intro p hpr hp1
  have hpD : p ∈ closedD2 := by
    simpa only [closedD2, mem_closedBall, dist_zero_right] using hp1
  simpa only [radialPairing, radialNormDerivative, hEq hpD, hDeriv hpD] using hBound p hpr hp1

/-- Actual neighborhood smoothness gives the actual radial norm derivative at
all positive source radii in the disk whose actual image is nonzero. -/
theorem neighborhoodDisk_hasDerivAt_radialNormDerivative
    (D : NeighborhoodProperImmersedDisk K) (z : Circle) {t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (hne : D.map (t • circlePoint z) ≠ 0) :
    HasDerivAt (fun s : ℝ => ‖D.map (s • circlePoint z)‖)
      (radialNormDerivative D.map (t • circlePoint z)) t := by
  have hpD : t • circlePoint z ∈ closedD2 := by
    simpa only [closedD2, mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht, circlePoint_norm, mul_one] using ht1
  exact hasDerivAt_radialNormDerivative D.map z ht
    ((D.smooth.contDiffAt (D.smoothDomain_open.mem_nhds (D.closedD2_subset hpD))).differentiableAt
      (by simp)) hne

/-- A proved uniform positive actual radial slope gives actual strict
monotonicity for every fixed circle direction on the actual closed annulus. -/
theorem strictMonoOn_radialNorm_of_uniform_slope (D : NeighborhoodProperImmersedDisk K)
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hBound : ∀ p : E2, r ≤ ‖p‖ → ‖p‖ ≤ 1 →
      0 < ‖D.map p‖ ∧ ε ≤ radialNormDerivative D.map p) (z : Circle) :
    StrictMonoOn (fun t : ℝ => ‖D.map (t • circlePoint z)‖) (Icc r 1) := by
  have hSlope : ∀ t ∈ Icc r 1,
      HasDerivAt (fun s : ℝ => ‖D.map (s • circlePoint z)‖)
        (radialNormDerivative D.map (t • circlePoint z)) t ∧
      ε ≤ radialNormDerivative D.map (t • circlePoint z) := by
    intro t ht
    have htPos : 0 < t := hr.trans_le ht.1
    have hpNorm : ‖t • circlePoint z‖ = t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos htPos, circlePoint_norm, mul_one]
    have hPos := hBound (t • circlePoint z) (by rw [hpNorm]; exact ht.1)
      (by rw [hpNorm]; exact ht.2)
    exact ⟨neighborhoodDisk_hasDerivAt_radialNormDerivative D z htPos ht.2
      (norm_pos_iff.mp hPos.1), hPos.2⟩
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun t ht => (hSlope t ht).1.continuousAt.continuousWithinAt)
  intro t ht
  have htIcc := interior_subset ht
  rw [(hSlope t htIcc).1.deriv]
  exact hε.trans_le (hSlope t htIcc).2

/-- Every actual neat neighborhood disk has an actual common annulus on which
all fixed-direction norm functions are strictly increasing, with uniform slope. -/
theorem neatDisk_exists_radialNorm_strictMono_collar (D : NeighborhoodNeatImmersedDisk K) :
    ∃ r ε : ℝ, 0 < r ∧ r < 1 ∧ 0 < ε ∧
      (∀ p : E2, r ≤ ‖p‖ → ‖p‖ ≤ 1 →
        0 < ‖D.map p‖ ∧ ε ≤ radialPairing D.map p ∧ ε ≤ radialNormDerivative D.map p) ∧
      ∀ z : Circle,
        StrictMonoOn (fun t : ℝ => ‖D.map (t • circlePoint z)‖) (Icc r 1) := by
  obtain ⟨r, ε, hr, hr1, hε, hBound⟩ := neatDisk_exists_uniform_radial_collar D
  refine ⟨r, ε, hr, hr1, hε, hBound, ?_⟩
  intro z
  exact strictMonoOn_radialNorm_of_uniform_slope D.toNeighborhoodProperImmersedDisk hr hε
    (fun p hpr hp1 => ⟨(hBound p hpr hp1).1, (hBound p hpr hp1).2.2⟩) z

end KnotHolonomy.Geometry.NeatDiskBoundaryCollar
