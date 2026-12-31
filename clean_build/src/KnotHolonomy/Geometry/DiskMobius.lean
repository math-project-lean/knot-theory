import KnotHolonomy.Geometry.CircleMobius
import KnotHolonomy.Geometry.StandardDiskAmbientSmooth
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Literal rational Mobius maps of the actual standard disk

The rational map is smooth on its actual positive-denominator open domain.
Its boundary restriction is the frozen CircleMobius map. All disk and inverse
claims below concern these literal formulas and the unchanged shared carrier.
-/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace KnotHolonomy.Geometry.DiskMobius
open KnotHolonomy.Dots.SharedGeometry StandardDiskManifold
attribute [local instance] diskChartedSpace disk_isManifold diskCompactSpace diskPathConnectedSpace

/-- Fixed actual coordinate projections of the Euclidean source. -/
def coordinate (i : Fin 2) : E2 →L[ℝ] ℝ := EuclideanSpace.proj i

@[simp] theorem coordinate_apply (i : Fin 2) (p : E2) : coordinate i p = p i := rfl

/-- The actual denominator of the rational formula. -/
def denominator (c : ℝ) (p : E2) : ℝ := 1 - c * p 0

/-- The genuine open region on which the rational formula has positive denominator. -/
def domain (c : ℝ) : Set E2 := {p | 0 < denominator c p}

/-- The literal rational map, with no clamping at the pole. -/
def map (c s : ℝ) (p : E2) : E2 :=
  ((p 0 - c) / denominator c p) • basis2 0 +
    (s * p 1 / denominator c p) • basis2 1

@[simp] theorem map_zero_coordinate (c s : ℝ) (p : E2) :
    map c s p 0 = (p 0 - c) / denominator c p := by
  simp [map, basis2]

@[simp] theorem map_one_coordinate (c s : ℝ) (p : E2) :
    map c s p 1 = s * p 1 / denominator c p := by
  simp [map, basis2]

theorem denominator_smooth (c : ℝ) : ContDiff ℝ ∞ (denominator c) :=
  contDiff_const.sub (contDiff_const.mul (coordinate 0).contDiff)

theorem domain_isOpen (c : ℝ) : IsOpen (domain c) :=
  isOpen_lt continuous_const (denominator_smooth c).continuous

theorem closedD2_subset_domain (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (hs : 0 < s) :
    closedD2 ⊆ domain c := by
  intro p hp
  have hp' : ‖p‖ ≤ 1 := by simpa [closedD2] using hp
  have hx0 : |p 0| ≤ ‖p‖ := by simpa using PiLp.norm_apply_le p (0 : Fin 2)
  have hx : |p 0| ≤ 1 := hx0.trans hp'
  have hc := CircleMobius.parameter_abs_lt c s hcs hs
  have hm : |c * p 0| < 1 := by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg c) hx) hc
  dsimp [domain, denominator]
  linarith [le_abs_self (c * p 0)]

theorem map_contDiffOn (c s : ℝ) : ContDiffOn ℝ ∞ (map c s) (domain c) := by
  have h0 : ContDiffOn ℝ ∞ (fun p : E2 => p 0) (domain c) := (coordinate 0).contDiff.contDiffOn
  have h1 : ContDiffOn ℝ ∞ (fun p : E2 => p 1) (domain c) := (coordinate 1).contDiff.contDiffOn
  have hd : ContDiffOn ℝ ∞ (denominator c) (domain c) := (denominator_smooth c).contDiffOn
  have hn : ∀ p ∈ domain c, denominator c p ≠ 0 := fun p hp => hp.ne'
  exact ((h0.sub contDiffOn_const).div hd hn).smul contDiffOn_const |>.add
    (((contDiffOn_const.mul h1).div hd hn).smul contDiffOn_const)

theorem map_contDiffAt (c s : ℝ) (p : E2) (hp : p ∈ domain c) :
    ContDiffAt ℝ ∞ (map c s) p :=
  (map_contDiffOn c s p hp).contDiffAt ((domain_isOpen c).mem_nhds hp)

theorem norm_sq_coordinates (p : E2) : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
  simpa [Fin.sum_univ_two] using EuclideanSpace.real_norm_sq_eq p

/-- The actual Euclidean norm identity, valid away from the genuine pole. -/
theorem norm_identity (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (p : E2)
    (hd : denominator c p ≠ 0) :
    ‖map c s p‖ ^ 2 - 1 = s ^ 2 * (‖p‖ ^ 2 - 1) / denominator c p ^ 2 := by
  rw [norm_sq_coordinates, norm_sq_coordinates]
  simp only [map_zero_coordinate, map_one_coordinate]
  field_simp [hd]
  dsimp [denominator]
  linear_combination (1 - (p 0) ^ 2) * hcs

/-- The inverse denominator is positive on the image of the positive domain. -/
theorem denominator_inverse (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (p : E2)
    (hd : denominator c p ≠ 0) :
    denominator (-c) (map c s p) = s ^ 2 / denominator c p := by
  simp only [denominator, map_zero_coordinate]
  dsimp [denominator] at hd
  field_simp [hd]
  nlinarith [hcs]

theorem map_mem_domain (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (hs : 0 < s)
    (p : E2) (hp : p ∈ domain c) : map c s p ∈ domain (-c) := by
  change 0 < denominator (-c) (map c s p)
  rw [denominator_inverse c s hcs p hp.ne']
  exact div_pos (sq_pos_of_pos hs) hp

/-- The actual inverse formula; no circle or disk restriction is used. -/
theorem map_inverse (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (hs : 0 < s)
    (p : E2) (hd : denominator c p ≠ 0) : map (-c) s (map c s p) = p := by
  ext i
  fin_cases i
  · change map (-c) s (map c s p) 0 = p 0
    simp only [map_zero_coordinate, denominator_inverse c s hcs p hd]
    rw [sub_neg_eq_add, div_div_eq_mul_div]
    apply (div_eq_iff (pow_ne_zero 2 hs.ne')).mpr
    rw [add_mul, div_mul_cancel₀ _ hd]
    dsimp [denominator]
    linear_combination -(p 0) * hcs
  · change map (-c) s (map c s p) 1 = p 1
    simp only [map_one_coordinate, denominator_inverse c s hcs p hd]
    field_simp [hd, hs.ne']

theorem map_injOn_domain (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (hs : 0 < s) :
    InjOn (map c s) (domain c) := by
  intro p hp q hq h
  have h' := congrArg (map (-c) s) h
  simpa only [map_inverse c s hcs hs p hp.ne', map_inverse c s hcs hs q hq.ne'] using h'

theorem map_mem_closedD2_iff (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (hs : 0 < s)
    (p : E2) (hp : p ∈ domain c) : map c s p ∈ closedD2 ↔ p ∈ closedD2 := by
  have hn := norm_identity c s hcs p hp.ne'
  have hfactor : 0 < s ^ 2 / denominator c p ^ 2 := div_pos (sq_pos_of_pos hs) (sq_pos_of_pos hp)
  have he : 1 - ‖map c s p‖ ^ 2 = (s ^ 2 / denominator c p ^ 2) * (1 - ‖p‖ ^ 2) := by
    calc
      1 - ‖map c s p‖ ^ 2 = -(‖map c s p‖ ^ 2 - 1) := by ring
      _ = -(s ^ 2 * (‖p‖ ^ 2 - 1) / denominator c p ^ 2) := by rw [hn]
      _ = (s ^ 2 / denominator c p ^ 2) * (1 - ‖p‖ ^ 2) := by ring
  have hsign : 0 ≤ 1 - ‖map c s p‖ ^ 2 ↔ 0 ≤ 1 - ‖p‖ ^ 2 := by
    rw [he, mul_nonneg_iff_of_pos_left hfactor]
  simp only [closedD2, Metric.mem_closedBall, dist_zero_right]
  constructor
  · intro h
    have hh := hsign.mp (by nlinarith [norm_nonneg (map c s p)])
    nlinarith [norm_nonneg p]
  · intro h
    have hh := hsign.mpr (by nlinarith [norm_nonneg p])
    nlinarith [norm_nonneg (map c s p)]

theorem map_mem_interiorD2_iff (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (hs : 0 < s)
    (p : E2) (hp : p ∈ domain c) : map c s p ∈ interiorD2 ↔ p ∈ interiorD2 := by
  have hn := norm_identity c s hcs p hp.ne'
  have hfactor : 0 < s ^ 2 / denominator c p ^ 2 := div_pos (sq_pos_of_pos hs) (sq_pos_of_pos hp)
  have he : 1 - ‖map c s p‖ ^ 2 = (s ^ 2 / denominator c p ^ 2) * (1 - ‖p‖ ^ 2) := by
    calc
      1 - ‖map c s p‖ ^ 2 = -(‖map c s p‖ ^ 2 - 1) := by ring
      _ = -(s ^ 2 * (‖p‖ ^ 2 - 1) / denominator c p ^ 2) := by rw [hn]
      _ = (s ^ 2 / denominator c p ^ 2) * (1 - ‖p‖ ^ 2) := by ring
  have hsign : 0 < 1 - ‖map c s p‖ ^ 2 ↔ 0 < 1 - ‖p‖ ^ 2 := by
    rw [he, mul_pos_iff_of_pos_left hfactor]
  simp only [interiorD2, Metric.mem_ball, dist_zero_right]
  constructor
  · intro h
    have hh := hsign.mp (by nlinarith [norm_nonneg (map c s p)])
    nlinarith [norm_nonneg p]
  · intro h
    have hh := hsign.mpr (by nlinarith [norm_nonneg p])
    nlinarith [norm_nonneg (map c s p)]

theorem map_mapsTo_closedD2 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (hs : 0 < s) :
    MapsTo (map c s) closedD2 closedD2 := by
  intro p hp
  exact (map_mem_closedD2_iff c s hcs hs p (closedD2_subset_domain c s hcs hs hp)).mpr hp

theorem map_mapsTo_interiorD2 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (hs : 0 < s) :
    MapsTo (map c s) interiorD2 interiorD2 := by
  intro p hp
  have hpc : p ∈ closedD2 := Metric.ball_subset_closedBall hp
  exact (map_mem_interiorD2_iff c s hcs hs p (closedD2_subset_domain c s hcs hs hpc)).mpr hp

theorem map_image_closedD2 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (hs : 0 < s) :
    map c s '' closedD2 = closedD2 := by
  apply Subset.antisymm (map_mapsTo_closedD2 c s hcs hs).image_subset
  intro p hp
  refine ⟨map (-c) s p, map_mapsTo_closedD2 (-c) s (by simpa using hcs) hs hp, ?_⟩
  simpa only [neg_neg] using map_inverse (-c) s (by simpa using hcs) hs p
    (closedD2_subset_domain (-c) s (by simpa using hcs) hs hp).ne'

theorem map_image_interiorD2 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (hs : 0 < s) :
    map c s '' interiorD2 = interiorD2 := by
  apply Subset.antisymm (map_mapsTo_interiorD2 c s hcs hs).image_subset
  intro p hp
  refine ⟨map (-c) s p, map_mapsTo_interiorD2 (-c) s (by simpa using hcs) hs hp, ?_⟩
  simpa only [neg_neg] using map_inverse (-c) s (by simpa using hcs) hs p
    (closedD2_subset_domain (-c) s (by simpa using hcs) hs (Metric.ball_subset_closedBall hp)).ne'

@[simp] theorem circlePoint_zero_coordinate (z : Circle) : circlePoint z 0 = (z : ℂ).re := by
  rw [circlePoint, KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_eq_re_im]
  rfl

@[simp] theorem circlePoint_one_coordinate (z : Circle) : circlePoint z 1 = (z : ℂ).im := by
  rw [circlePoint, KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_eq_re_im]
  rfl

/-- The boundary agrees pointwise with the frozen circle diffeomorphism. -/
theorem map_boundary (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (hs : 0 < s) (z : Circle) :
    map c s (circlePoint z) = circlePoint (CircleMobius.map c s hcs hs z) := by
  ext i
  fin_cases i <;> simp [denominator, CircleMobius.denominator]



/-- The actual derivative matrix in the fixed real coordinates. -/
def derivative (c s : ℝ) (p : E2) : E2 →L[ℝ] E2 :=
  ((s ^ 2 / denominator c p ^ 2) • (coordinate 0)).smulRight (basis2 0) +
    (((s * c * p 1 / denominator c p ^ 2) • (coordinate 0) +
      (s / denominator c p) • (coordinate 1)).smulRight (basis2 1))

theorem map_hasFDerivAt (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (p : E2)
    (hd : denominator c p ≠ 0) : HasFDerivAt (map c s) (derivative c s p) p := by
  have h0 := (coordinate 0).hasFDerivAt (x := p)
  have h1 := (coordinate 1).hasFDerivAt (x := p)
  have hden : HasFDerivAt (denominator c)
      (-c • coordinate 0) p := by
    change HasFDerivAt ((fun _ : E2 => (1 : ℝ)) - fun q => c * coordinate 0 q)
      (-c • coordinate 0) p
    apply ((hasFDerivAt_const (1 : ℝ) p).sub (h0.const_mul c)).congr_fderiv
    simp only [zero_sub]
    ext v
    change -(c * coordinate 0 v) = -c * coordinate 0 v
    ring
  have hi := (hasDerivAt_inv hd).comp_hasFDerivAt p hden
  have hx := ((h0.sub_const c).mul hi).smul_const (basis2 0)
  have hy := ((h1.const_mul s).mul hi).smul_const (basis2 1)
  convert hx.add hy using 1
  · funext q
    simp [map, div_eq_mul_inv]
  · ext v i
    fin_cases i <;> simp [derivative, basis2, coordinate]
    · field_simp [hd]
      dsimp [denominator]
      linear_combination (v 0) * hcs
    · field_simp [hd]

theorem map_fderiv_eq (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (p : E2)
    (hd : denominator c p ≠ 0) : fderiv ℝ (map c s) p = derivative c s p :=
  (map_hasFDerivAt c s hcs p hd).fderiv

/-- Actual source Jacobian in the fixed SharedGeometry basis. -/
def jacobian (F : E2 → E2) (p : E2) : ℝ :=
  Matrix.det (fun i j : Fin 2 => (fderiv ℝ F p (basis2 j)) i)

theorem map_jacobian (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (p : E2)
    (hd : denominator c p ≠ 0) : jacobian (map c s) p = s ^ 3 / denominator c p ^ 3 := by
  rw [jacobian, map_fderiv_eq c s hcs p hd, Matrix.det_fin_two]
  simp [derivative, basis2, coordinate]
  field_simp [hd]

theorem map_jacobian_pos (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (hs : 0 < s)
    (p : E2) (hp : p ∈ domain c) : 0 < jacobian (map c s) p := by
  rw [map_jacobian c s hcs p hp.ne']
  exact div_pos (pow_pos hs 3) (pow_pos hp 3)

theorem map_fderiv_injective (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (hs : 0 < s)
    (p : E2) (hp : p ∈ domain c) : Injective (fderiv ℝ (map c s) p) := by
  rw [map_fderiv_eq c s hcs p hp.ne']
  intro v w hvw
  have hd : denominator c p ≠ 0 := (show 0 < denominator c p from hp).ne'
  have hv0 : v 0 = w 0 := by
    have h0 := congrArg (fun q : E2 => q 0) hvw
    simpa [derivative, basis2, hs.ne', hd] using h0
  have hv1 : v 1 = w 1 := by
    have h1 := congrArg (fun q : E2 => q 1) hvw
    simpa [derivative, basis2, hv0, hs.ne', hd] using h1
  ext i
  fin_cases i
  · exact hv0
  · exact hv1
/-- Actual multiplication by u on the real two-plane. -/
def rotation (u : Circle) : E2 →L[ℝ] E2 :=
  (coordinate 0).smulRight
      ((u : ℂ).re • basis2 0 + (u : ℂ).im • basis2 1) +
    (coordinate 1).smulRight
      (-(u : ℂ).im • basis2 0 + (u : ℂ).re • basis2 1)

@[simp] theorem rotation_zero_coordinate (u : Circle) (p : E2) :
    rotation u p 0 = (u : ℂ).re * p 0 - (u : ℂ).im * p 1 := by
  simp [rotation, basis2, coordinate]
  ring

@[simp] theorem rotation_one_coordinate (u : Circle) (p : E2) :
    rotation u p 1 = (u : ℂ).im * p 0 + (u : ℂ).re * p 1 := by
  simp [rotation, basis2, coordinate]
  ring

theorem rotation_norm (u : Circle) (p : E2) : ‖rotation u p‖ = ‖p‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_coordinates, norm_sq_coordinates]
  simp only [rotation_zero_coordinate, rotation_one_coordinate]
  linear_combination ((p 0) ^ 2 + (p 1) ^ 2) * CircleMobius.coordinates_sq u

theorem rotation_inverse (u : Circle) (p : E2) : rotation u⁻¹ (rotation u p) = p := by
  ext i
  fin_cases i
  · change rotation u⁻¹ (rotation u p) 0 = p 0
    simp only [rotation_zero_coordinate, rotation_one_coordinate,
      Circle.coe_inv_eq_conj, Complex.conj_re, Complex.conj_im]
    linear_combination (p 0) * CircleMobius.coordinates_sq u
  · change rotation u⁻¹ (rotation u p) 1 = p 1
    simp only [rotation_zero_coordinate, rotation_one_coordinate,
      Circle.coe_inv_eq_conj, Complex.conj_re, Complex.conj_im]
    linear_combination (p 1) * CircleMobius.coordinates_sq u

theorem rotation_injective (u : Circle) : Injective (rotation u) := by
  intro p q h
  simpa only [rotation_inverse] using congrArg (rotation u⁻¹) h

/-- Literal compatibility with the frozen smooth circle rotation. -/
theorem rotation_boundary (u z : Circle) :
    rotation u (circlePoint z) = circlePoint (TauCeti.circleRotationHom u z) := by
  ext i
  fin_cases i <;> simp [Complex.mul_re, Complex.mul_im, add_comm]

def rotatedMap (c s : ℝ) (u : Circle) : E2 → E2 := map c s ∘ rotation u

def rotatedInverse (c s : ℝ) (u : Circle) : E2 → E2 := rotation u⁻¹ ∘ map (-c) s

def rotatedDomain (c : ℝ) (u : Circle) : Set E2 := rotation u ⁻¹' domain c

theorem rotatedDomain_isOpen (c : ℝ) (u : Circle) : IsOpen (rotatedDomain c u) :=
  (domain_isOpen c).preimage (rotation u).continuous

theorem rotatedDomain_contains_closedD2 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (hs : 0 < s) (u : Circle) : closedD2 ⊆ rotatedDomain c u := by
  intro p hp
  apply closedD2_subset_domain c s hcs hs
  simpa only [closedD2, Metric.mem_closedBall, dist_zero_right, rotation_norm] using hp

theorem rotatedMap_contDiffOn (c s : ℝ) (u : Circle) :
    ContDiffOn ℝ ∞ (rotatedMap c s u) (rotatedDomain c u) :=
  (map_contDiffOn c s).comp (rotation u).contDiff.contDiffOn (fun _ hp => hp)

theorem rotatedInverse_contDiffOn (c s : ℝ) (u : Circle) :
    ContDiffOn ℝ ∞ (rotatedInverse c s u) (domain (-c)) :=
  (rotation u⁻¹).contDiff.contDiffOn.comp (map_contDiffOn (-c) s) (fun _ _ => mem_univ _)

theorem rotatedMap_left_inverse (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (hs : 0 < s)
    (u : Circle) (p : E2) (hp : p ∈ rotatedDomain c u) :
    rotatedInverse c s u (rotatedMap c s u p) = p := by
  change rotation u⁻¹ (map (-c) s (map c s (rotation u p))) = p
  rw [map_inverse c s hcs hs (rotation u p) hp.ne', rotation_inverse]

theorem rotatedMap_right_inverse (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (hs : 0 < s)
    (u : Circle) (p : E2) (hp : p ∈ domain (-c)) :
    rotatedMap c s u (rotatedInverse c s u p) = p := by
  change map c s (rotation u (rotation u⁻¹ (map (-c) s p))) = p
  have hr := rotation_inverse u⁻¹ (map (-c) s p)
  simp only [inv_inv] at hr
  rw [hr]
  simpa only [neg_neg] using map_inverse (-c) s (by simpa using hcs) hs p hp.ne'

theorem rotatedMap_mapsTo_closedD2 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (hs : 0 < s) (u : Circle) : MapsTo (rotatedMap c s u) closedD2 closedD2 := by
  intro p hp
  apply map_mapsTo_closedD2 c s hcs hs
  simpa only [closedD2, Metric.mem_closedBall, dist_zero_right, rotation_norm] using hp

theorem rotatedMap_mem_interiorD2_iff (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (hs : 0 < s) (u : Circle) (p : E2) (hp : p ∈ rotatedDomain c u) :
    rotatedMap c s u p ∈ interiorD2 ↔ p ∈ interiorD2 := by
  change map c s (rotation u p) ∈ interiorD2 ↔ p ∈ interiorD2
  rw [map_mem_interiorD2_iff c s hcs hs (rotation u p) hp]
  simp only [interiorD2, Metric.mem_ball, dist_zero_right, rotation_norm]

theorem rotatedMap_fderiv_injective (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (hs : 0 < s) (u : Circle) (p : E2) (hp : p ∈ rotatedDomain c u) :
    Injective (fderiv ℝ (rotatedMap c s u) p) := by
  rw [rotatedMap, fderiv_comp p ((map_contDiffAt c s (rotation u p) hp).differentiableAt (by simp))
    (rotation u).differentiableAt, (rotation u).fderiv]
  exact (map_fderiv_injective c s hcs hs (rotation u p) hp).comp (rotation_injective u)

/-- Exact order: source rotation followed by the Mobius circle diffeomorphism. -/
theorem rotatedMap_boundary (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (hs : 0 < s) (u z : Circle) :
    rotatedMap c s u (circlePoint z) = circlePoint
      (((TauCeti.circleRotationHom u).trans (CircleMobius.diffeomorph c s hcs hs)) z) := by
  rw [rotatedMap, Function.comp_apply, rotation_boundary, map_boundary c s hcs hs]
  rfl



/-- Restriction to the unchanged disk carrier of an actual disk-preserving ambient map. -/
def diskRestriction (F : E2 → E2) (hF : MapsTo F closedD2 closedD2) : Disk → Disk :=
  fun p => ⟨F (p : E2), hF p.property⟩

/-- Actual open ambient smoothness restricts to native disk smoothness, including boundary. -/
theorem diskRestriction_contMDiff (F : E2 → E2) (U : Set E2) (hU : IsOpen U)
    (hDU : closedD2 ⊆ U) (hf : ContDiffOn ℝ ∞ F U)
    (hF : MapsTo F closedD2 closedD2) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (diskRestriction F hF) := by
  have hambient : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E2) ∞ (fun p : Disk => F (p : E2)) := by
    intro p
    exact ((hf (p : E2) (hDU p.property)).contDiffAt
      (hU.mem_nhds (hDU p.property))).contMDiffAt.comp p
        (StandardDiskAmbientSmooth.inclusion_contMDiff p)
  have hcontinuous : Continuous (diskRestriction F hF) :=
    hambient.continuous.subtype_mk (fun p => hF p.property)
  intro p
  let a := selectedIndex (diskRestriction F hF p)
  have hp : diskRestriction F hF p ∈ (actualChart a).source := selectedIndex_mem_source _
  let V : Set Disk := diskRestriction F hF ⁻¹' (actualChart a).source
  have hV : IsOpen V := (actualChart a).open_source.preimage hcontinuous
  have hpV : p ∈ V := hp
  have hcoord : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞
      (actualAmbientForward a ∘ (fun q : Disk => F (q : E2))) V := by
    apply (actualAmbientForward_contMDiffOn a).comp hambient.contMDiffOn
    intro q hq
    exact actualChart_source_ambient a (diskRestriction F hF q) hq
  have htarget : V ⊆ (actualAmbientForward a ∘ (fun q : Disk => F (q : E2))) ⁻¹'
      (actualChart a).target := by
    intro q hq
    change actualAmbientForward a ((diskRestriction F hF q : Disk) : E2) ∈ (actualChart a).target
    rw [← actualChart_ambient_formula a (diskRestriction F hF q) hq]
    exact (actualChart a).map_source hq
  have hinv : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ (actualChart a).symm (actualChart a).target :=
    contMDiffOn_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (StandardDiskAmbientSmooth.actualChart_mem_atlas a))
  have hcomp := hinv.comp hcoord htarget
  have hlocal : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ (diskRestriction F hF) V := by
    apply hcomp.congr
    intro q hq
    change diskRestriction F hF q = (actualChart a).symm
      (actualAmbientForward a ((diskRestriction F hF q : Disk) : E2))
    rw [← actualChart_ambient_formula a (diskRestriction F hF q) hq]
    exact ((actualChart a).left_inv hq).symm
  exact hlocal.contMDiffAt (hV.mem_nhds hpV)

/-- The actual native disk map with the literal Mobius formula. -/
def diskMap (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (hs : 0 < s) : Disk → Disk :=
  diskRestriction (map c s) (map_mapsTo_closedD2 c s hcs hs)

@[simp] theorem diskMap_coe (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (hs : 0 < s) (p : Disk) :
    (diskMap c s hcs hs p : E2) = map c s (p : E2) := rfl

theorem diskMap_contMDiff (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (hs : 0 < s) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (diskMap c s hcs hs) :=
  diskRestriction_contMDiff (map c s) (domain c) (domain_isOpen c)
    (closedD2_subset_domain c s hcs hs) (map_contDiffOn c s) (map_mapsTo_closedD2 c s hcs hs)

theorem diskMap_inverse (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (hs : 0 < s) (p : Disk) :
    diskMap (-c) s (by simpa using hcs) hs (diskMap c s hcs hs p) = p := by
  apply Subtype.ext
  exact map_inverse c s hcs hs (p : E2) (closedD2_subset_domain c s hcs hs p.property).ne'

/-- A genuine native standard-disk diffeomorphism, proved through the frozen actual atlas. -/
def diskDiffeomorph (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (hs : 0 < s) :
    Disk ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ Disk where
  toEquiv :=
    { toFun := diskMap c s hcs hs
      invFun := diskMap (-c) s (by simpa using hcs) hs
      left_inv := diskMap_inverse c s hcs hs
      right_inv := by
        intro p
        simpa only [neg_neg] using diskMap_inverse (-c) s (by simpa using hcs) hs p }
  contMDiff_toFun := diskMap_contMDiff c s hcs hs
  contMDiff_invFun := diskMap_contMDiff (-c) s (by simpa using hcs) hs

@[simp] theorem diskDiffeomorph_boundary (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (hs : 0 < s) (z : Circle) :
    diskDiffeomorph c s hcs hs (boundaryCircle z) =
      boundaryCircle (CircleMobius.diffeomorph c s hcs hs z) := by
  apply Subtype.ext
  exact map_boundary c s hcs hs z

theorem rotation_mapsTo_closedD2 (u : Circle) : MapsTo (rotation u) closedD2 closedD2 := by
  intro p hp
  simpa only [closedD2, Metric.mem_closedBall, dist_zero_right, rotation_norm] using hp

/-- The actual linear rotation restricted to the native disk. -/
def diskRotation (u : Circle) : Disk → Disk :=
  diskRestriction (rotation u) (rotation_mapsTo_closedD2 u)

theorem diskRotation_contMDiff (u : Circle) : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (diskRotation u) :=
  diskRestriction_contMDiff (rotation u) univ isOpen_univ (subset_univ _)
    (rotation u).contDiff.contDiffOn (rotation_mapsTo_closedD2 u)

/-- Native smooth rotation, obtained from the actual linear formula. -/
def diskRotationDiffeomorph (u : Circle) : Disk ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ Disk where
  toEquiv :=
    { toFun := diskRotation u
      invFun := diskRotation u⁻¹
      left_inv := fun p => Subtype.ext (rotation_inverse u (p : E2))
      right_inv := fun p => Subtype.ext (by
        change rotation u (rotation u⁻¹ (p : E2)) = (p : E2)
        simpa only [inv_inv] using rotation_inverse u⁻¹ (p : E2)) }
  contMDiff_toFun := diskRotation_contMDiff u
  contMDiff_invFun := diskRotation_contMDiff u⁻¹

@[simp] theorem diskRotationDiffeomorph_boundary (u z : Circle) :
    diskRotationDiffeomorph u (boundaryCircle z) =
      boundaryCircle (TauCeti.circleRotationHom u z) := by
  apply Subtype.ext
  exact rotation_boundary u z

/-- The literal rotation-followed-Mobius extension as a genuine native disk diffeomorphism. -/
def rotatedDiskDiffeomorph (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (hs : 0 < s) (u : Circle) :
    Disk ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ Disk :=
  (diskRotationDiffeomorph u).trans (diskDiffeomorph c s hcs hs)

@[simp] theorem rotatedDiskDiffeomorph_coe (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (hs : 0 < s) (u : Circle) (p : Disk) :
    (rotatedDiskDiffeomorph c s hcs hs u p : E2) = rotatedMap c s u (p : E2) := rfl

@[simp] theorem rotatedDiskDiffeomorph_symm_coe (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (hs : 0 < s) (u : Circle) (p : Disk) :
    ((rotatedDiskDiffeomorph c s hcs hs u).symm p : E2) = rotatedInverse c s u (p : E2) := rfl

@[simp] theorem rotatedDiskDiffeomorph_boundary (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (hs : 0 < s) (u z : Circle) :
    rotatedDiskDiffeomorph c s hcs hs u (boundaryCircle z) = boundaryCircle
      (((TauCeti.circleRotationHom u).trans (CircleMobius.diffeomorph c s hcs hs)) z) := by
  apply Subtype.ext
  exact rotatedMap_boundary c s hcs hs u z



theorem map_image_domain (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (hs : 0 < s) :
    map c s '' domain c = domain (-c) := by
  apply Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    exact map_mem_domain c s hcs hs p hp
  · intro p hp
    refine ⟨map (-c) s p, ?_, ?_⟩
    · simpa only [neg_neg] using map_mem_domain (-c) s (by simpa using hcs) hs p hp
    · simpa only [neg_neg] using map_inverse (-c) s (by simpa using hcs) hs p hp.ne'

/-- The actual linear source rotation has determinant one. -/
theorem rotation_jacobian (u : Circle) (p : E2) : jacobian (rotation u) p = 1 := by
  rw [jacobian, (rotation u).fderiv, Matrix.det_fin_two]
  simp [rotation, basis2, coordinate]
  nlinarith [CircleMobius.coordinates_sq u]

theorem rotatedMap_jacobian (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (u : Circle) (p : E2) (hp : p ∈ rotatedDomain c u) :
    jacobian (rotatedMap c s u) p = s ^ 3 / denominator c (rotation u p) ^ 3 := by
  rw [jacobian, rotatedMap, fderiv_comp p
    ((map_contDiffAt c s (rotation u p) hp).differentiableAt (by simp)) (rotation u).differentiableAt,
    (rotation u).fderiv, map_fderiv_eq c s hcs (rotation u p) hp.ne', Matrix.det_fin_two]
  simp only [derivative, smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, coordinate,
    PiLp.proj_apply]
  simp [basis2, rotation_zero_coordinate, rotation_one_coordinate]
  have hd : denominator c (rotation u p) ≠ 0 := (show 0 < denominator c (rotation u p) from hp).ne'
  field_simp [hd]
  linear_combination (s ^ 3 * denominator c (rotation u p)) * CircleMobius.coordinates_sq u

theorem rotatedMap_jacobian_pos (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (hs : 0 < s) (u : Circle) (p : E2) (hp : p ∈ rotatedDomain c u) :
    0 < jacobian (rotatedMap c s u) p := by
  rw [rotatedMap_jacobian c s hcs u p hp]
  exact div_pos (pow_pos hs 3) (pow_pos hp 3)

end KnotHolonomy.Geometry.DiskMobius





