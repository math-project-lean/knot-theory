import KnotHolonomy.Dots.SharedGeometry
import KnotHolonomy.Geometry.CrossingTrace
import KnotHolonomy.Geometry.DoublePointTransversality
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Module

/-!
# Actual Euclidean groundwork for attaching a collared crossing annulus

The inner map is an actual rescaling of an existing `ImmersedDisk`.
Polar coordinates are those of the existing complex unit circle and its fixed
real/imaginary Euclidean basis. Every geometric field of the existing actual
`ImmersedDisk` is proved for the literal piecewise extension, producing an
actual disk with exactly one new double image.
-/

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff EuclideanSpace InnerProductSpace
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace KnotHolonomy.Geometry.CollaredCrossingAttachment
open KnotHolonomy.Unknotting
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact

/-- Actual closed source disk of radius `a`. -/
def smallClosedDisk (a : ℝ) : Set E2 := Metric.closedBall (0 : E2) a

/-- Actual open source disk of radius `a`. -/
def smallInteriorDisk (a : ℝ) : Set E2 := Metric.ball (0 : E2) a

variable {K L : Representative}

/-- The literal globally defined Euclidean rescaling of a supplied actual disk. -/
def rescaledDiskMap (D : ImmersedDisk K) (a : ℝ) (p : E2) : E4 :=
  a • D.map (a⁻¹ • p)

theorem rescaledDiskMap_smooth (D : ImmersedDisk K) (a : ℝ) :
    ContDiff ℝ ∞ (rescaledDiskMap D a) := by
  have hs : ContDiff ℝ ∞ (fun p : E2 => a⁻¹ • p) :=
    (a⁻¹ • ContinuousLinearMap.id ℝ E2).contDiff
  exact (D.smooth.comp hs).const_smul a

theorem rescaledDiskMap_fderiv_apply (D : ImmersedDisk K) (a : ℝ) (p v : E2) :
    fderiv ℝ (rescaledDiskMap D a) p v = a • fderiv ℝ D.map (a⁻¹ • p) (a⁻¹ • v) := by
  have hs : HasFDerivAt (fun x : E2 => a⁻¹ • x)
      (a⁻¹ • ContinuousLinearMap.id ℝ E2) p :=
    (a⁻¹ • ContinuousLinearMap.id ℝ E2).hasFDerivAt
  have hd := (D.smooth.differentiable (by simp) (a⁻¹ • p)).hasFDerivAt
  have hf : fderiv ℝ (rescaledDiskMap D a) p =
      a • ((fderiv ℝ D.map (a⁻¹ • p)).comp (a⁻¹ • ContinuousLinearMap.id ℝ E2)) := by
    convert! ((hd.comp p hs).const_smul a).fderiv using 1
  rw [hf]
  rfl

theorem inv_smul_mem_closedD2_iff {a : ℝ} (ha : 0 < a) (p : E2) :
    a⁻¹ • p ∈ closedD2 ↔ p ∈ smallClosedDisk a := by
  simp only [closedD2, smallClosedDisk, Metric.mem_closedBall, dist_zero_right,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
  rw [← div_eq_inv_mul, div_le_one ha]

theorem inv_smul_mem_interiorD2_iff {a : ℝ} (ha : 0 < a) (p : E2) :
    a⁻¹ • p ∈ interiorD2 ↔ p ∈ smallInteriorDisk a := by
  simp only [interiorD2, smallInteriorDisk, Metric.mem_ball, dist_zero_right,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
  rw [← div_eq_inv_mul, div_lt_one ha]

/-- Actual differential regularity is preserved throughout the smaller closed source disk. -/
theorem rescaledDiskMap_regular (D : ImmersedDisk K) {a : ℝ} (ha : 0 < a)
    (p : E2) (hp : p ∈ smallClosedDisk a) :
    Injective (fderiv ℝ (rescaledDiskMap D a) p) := by
  intro u v huv
  simp only [rescaledDiskMap_fderiv_apply] at huv
  have hd := D.regular (a⁻¹ • p) ((inv_smul_mem_closedD2_iff ha p).mpr hp)
  exact smul_right_injective E2 (inv_ne_zero ha.ne')
    (hd (smul_right_injective E4 ha.ne' huv))

theorem rescaledDiskMap_interior_norm_lt (D : ImmersedDisk K) {a : ℝ} (ha : 0 < a)
    (p : E2) (hp : p ∈ smallInteriorDisk a) : ‖rescaledDiskMap D a p‖ < a := by
  have hd := D.interior_mem (a⁻¹ • p) ((inv_smul_mem_interiorD2_iff ha p).mpr hp)
  simp only [rescaledDiskMap, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  nlinarith

/-- The supplied actual collar rescales literally, with the same knot representative. -/
theorem rescaledDiskMap_collar (D : ImmersedDisk K) {a : ℝ} (ha : 0 < a)
    (ρ : ℝ) (hρ : ρ ∈ Icc (a * (1 - D.collarWidth)) a) (z : Circle) :
    rescaledDiskMap D a (ρ • circlePoint z) = ρ • ambientKnot K z := by
  have hc : a⁻¹ * ρ ∈ Icc (1 - D.collarWidth) 1 := by
    constructor
    · rw [← div_eq_inv_mul]
      apply (le_div_iff₀ ha).mpr
      nlinarith [hρ.1]
    · rw [← div_eq_inv_mul]
      exact (div_le_one ha).mpr hρ.2
  unfold rescaledDiskMap
  rw [smul_smul, D.collar_eq _ hc z, smul_smul]
  congr 1
  field_simp [ha.ne']

theorem rescaledDiskMap_boundary (D : ImmersedDisk K) {a : ℝ} (ha : 0 < a) (z : Circle) :
    rescaledDiskMap D a (a • circlePoint z) = a • ambientKnot K z := by
  apply rescaledDiskMap_collar D ha a _ z
  constructor
  · nlinarith [D.collarWidth_pos]
  · rfl

/-- Actual image points with two distinct preimages in the smaller open disk. -/
def smallDoubleImages (D : ImmersedDisk K) (a : ℝ) : Set E4 :=
  {x | ∃ p ∈ smallInteriorDisk a, ∃ q ∈ smallInteriorDisk a,
    p ≠ q ∧ rescaledDiskMap D a p = x ∧ rescaledDiskMap D a q = x}

/-- Rescaling transports the actual old double images, without creating a new one. -/
theorem smallDoubleImages_eq_image (D : ImmersedDisk K) {a : ℝ} (ha : 0 < a) :
    smallDoubleImages D a = (fun x : E4 => a • x) '' doubleImages D.map := by
  ext x
  constructor
  · rintro ⟨p, hp, q, hq, hpq, hpx, hqx⟩
    refine ⟨D.map (a⁻¹ • p), ?_, hpx⟩
    refine ⟨a⁻¹ • p, (inv_smul_mem_interiorD2_iff ha p).mpr hp,
      a⁻¹ • q, (inv_smul_mem_interiorD2_iff ha q).mpr hq, ?_, rfl, ?_⟩
    · intro h
      exact hpq (smul_right_injective E2 (inv_ne_zero ha.ne') h)
    · exact smul_right_injective E4 ha.ne' (hqx.trans hpx.symm)
  · rintro ⟨y, ⟨p, hp, q, hq, hpq, hpy, hqy⟩, rfl⟩
    refine ⟨a • p, ?_, a • q, ?_, ?_, ?_, ?_⟩
    · apply (inv_smul_mem_interiorD2_iff ha (a • p)).mp
      simpa only [smul_smul, inv_mul_cancel₀ ha.ne', one_smul] using hp
    · apply (inv_smul_mem_interiorD2_iff ha (a • q)).mp
      simpa only [smul_smul, inv_mul_cancel₀ ha.ne', one_smul] using hq
    · intro h
      exact hpq (smul_right_injective E2 ha.ne' h)
    · simp [rescaledDiskMap, smul_smul, ha.ne', hpy]
    · simp [rescaledDiskMap, smul_smul, ha.ne', hqy]

theorem smallDoubleImages_finite (D : ImmersedDisk K) {a : ℝ} (ha : 0 < a) :
    (smallDoubleImages D a).Finite := by
  rw [smallDoubleImages_eq_image D ha]
  exact D.finiteDoubleImages.image _

theorem smallDoubleImages_ncard (D : ImmersedDisk K) {a : ℝ} (ha : 0 < a) :
    (smallDoubleImages D a).ncard = totalDoublePointCount D := by
  rw [smallDoubleImages_eq_image D ha,
    Set.ncard_image_of_injective _ (smul_right_injective E4 ha.ne')]
  rfl

/-- Equal source/target rescaling cancels in the actual derivative. -/
theorem rescaledDiskMap_fderiv (D : ImmersedDisk K) {a : ℝ} (ha : a ≠ 0) (p : E2) :
    fderiv ℝ (rescaledDiskMap D a) p = fderiv ℝ D.map (a⁻¹ • p) := by
  ext v
  rw [rescaledDiskMap_fderiv_apply, map_smul, smul_smul, mul_inv_cancel₀ ha, one_smul]

/-- The real oriented determinant is literally preserved by equal Euclidean rescalings. -/
theorem rescaledDiskMap_doublePointDeterminant (D : ImmersedDisk K) {a : ℝ}
    (ha : a ≠ 0) (p q : E2) :
    doublePointDeterminant (rescaledDiskMap D a) p q =
      doublePointDeterminant D.map (a⁻¹ • p) (a⁻¹ • q) := by
  unfold doublePointDeterminant
  congr 1
  ext i j
  simp only [doublePointMatrix, rescaledDiskMap_fderiv D ha]

theorem rescaledDiskMap_noTriple (D : ImmersedDisk K) {a : ℝ} (ha : 0 < a)
    (p q r : E2) (hp : p ∈ smallInteriorDisk a) (hq : q ∈ smallInteriorDisk a)
    (hr : r ∈ smallInteriorDisk a)
    (hpq : rescaledDiskMap D a p = rescaledDiskMap D a q)
    (hpr : rescaledDiskMap D a p = rescaledDiskMap D a r) : p = q ∨ p = r ∨ q = r := by
  have heq₁ := smul_right_injective E4 ha.ne' hpq
  have heq₂ := smul_right_injective E4 ha.ne' hpr
  rcases D.noTriple (a⁻¹ • p) ((inv_smul_mem_interiorD2_iff ha p).mpr hp)
      (a⁻¹ • q) ((inv_smul_mem_interiorD2_iff ha q).mpr hq)
      (a⁻¹ • r) ((inv_smul_mem_interiorD2_iff ha r).mpr hr) heq₁ heq₂ with h | h | h
  · exact Or.inl (smul_right_injective E2 (inv_ne_zero ha.ne') h)
  · exact Or.inr (Or.inl (smul_right_injective E2 (inv_ne_zero ha.ne') h))
  · exact Or.inr (Or.inr (smul_right_injective E2 (inv_ne_zero ha.ne') h))

theorem rescaledDiskMap_transverse (D : ImmersedDisk K) {a : ℝ} (ha : 0 < a)
    (p q : E2) (hp : p ∈ smallInteriorDisk a) (hq : q ∈ smallInteriorDisk a)
    (hpq : p ≠ q) (heq : rescaledDiskMap D a p = rescaledDiskMap D a q) :
    doublePointDeterminant (rescaledDiskMap D a) p q ≠ 0 := by
  rw [rescaledDiskMap_doublePointDeterminant D ha.ne']
  apply D.transverse (a⁻¹ • p) ((inv_smul_mem_interiorD2_iff ha p).mpr hp)
    (a⁻¹ • q) ((inv_smul_mem_interiorD2_iff ha q).mpr hq)
  · intro h
    exact hpq (smul_right_injective E2 (inv_ne_zero ha.ne') h)
  · exact smul_right_injective E4 ha.ne' heq

theorem smallDoubleImages_norm_lt (D : ImmersedDisk K) {a : ℝ} (ha : 0 < a)
    {x : E4} (hx : x ∈ smallDoubleImages D a) : ‖x‖ < a := by
  obtain ⟨p, hp, q, hq, hpq, hpx, hqx⟩ := hx
  rw [← hpx]
  exact rescaledDiskMap_interior_norm_lt D ha p hp

/-- Complex Euclidean normalization in the existing ordered real/imaginary basis. -/
def normalizedComplex (p : E2) : ℂ :=
  ‖p‖⁻¹ • Complex.orthonormalBasisOneI.repr.symm p

theorem normalizedComplex_norm {p : E2} (hp : p ≠ 0) : ‖normalizedComplex p‖ = 1 := by
  simp only [normalizedComplex, norm_smul, Real.norm_eq_abs,
    Complex.orthonormalBasisOneI.repr.symm.norm_map, abs_inv, abs_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)

/-- Literal polar angle in the existing actual complex circle; its value at zero is unused. -/
def polarCircle (p : E2) : Circle :=
  if hp : p = 0 then 1 else
    ⟨normalizedComplex p, mem_sphere_zero_iff_norm.mpr (normalizedComplex_norm hp)⟩

theorem polarCircle_coe {p : E2} (hp : p ≠ 0) :
    (polarCircle p : ℂ) = normalizedComplex p := by simp [polarCircle, hp]

theorem circlePoint_polarCircle {p : E2} (hp : p ≠ 0) :
    circlePoint (polarCircle p) = ‖p‖⁻¹ • p := by
  change Complex.orthonormalBasisOneI.repr (polarCircle p : ℂ) = _
  rw [polarCircle_coe hp]
  change Complex.orthonormalBasisOneI.repr (‖p‖⁻¹ • Complex.orthonormalBasisOneI.repr.symm p) = _
  rw [map_smul, Complex.orthonormalBasisOneI.repr.apply_symm_apply]

theorem norm_smul_circlePoint_polarCircle {p : E2} (hp : p ≠ 0) :
    ‖p‖ • circlePoint (polarCircle p) = p := by
  rw [circlePoint_polarCircle hp, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hp), one_smul]

theorem polarCircle_radial {ρ : ℝ} (hρ : 0 < ρ) (z : Circle) :
    polarCircle (ρ • circlePoint z) = z := by
  have hp : ρ • circlePoint z ≠ 0 := by
    exact smul_ne_zero hρ.ne' (by intro h; have hn := circlePoint_norm z; rw [h, norm_zero] at hn; norm_num at hn)
  apply KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_injective
  change circlePoint (polarCircle (ρ • circlePoint z)) = circlePoint z
  rw [circlePoint_polarCircle hp]
  simp [norm_smul, Real.norm_eq_abs, abs_of_pos hρ, smul_smul, hρ.ne']

/-- The actual punctured Euclidean source plane, used only to prove local polar smoothness. -/
def puncturedPlane : TopologicalSpace.Opens E2 :=
  ⟨{p | p ≠ 0}, isOpen_ne⟩

theorem normalizedComplex_contDiffAt {p : E2} (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ normalizedComplex p := by
  have hn : ContDiffAt ℝ ∞ (fun p : E2 => ‖p‖⁻¹) p :=
    (contDiffAt_norm ℝ hp).inv (norm_ne_zero_iff.mpr hp)
  exact hn.smul Complex.orthonormalBasisOneI.repr.symm.contDiff.contDiffAt

/-- Polar normalization is actually manifold-smooth away from the Euclidean origin. -/
theorem polarCircle_contMDiffAt {p : E2} (hp : p ≠ 0) :
    ContMDiffAt 𝓘(ℝ, E2) (𝓡 1) ∞ polarCircle p := by
  let f : puncturedPlane → ℂ := fun x => normalizedComplex x
  have hf : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ f := by
    intro x
    exact (normalizedComplex_contDiffAt x.property).contMDiffAt.comp x
      (contMDiff_subtype_val (U := puncturedPlane) x)
  have hs := hf.codRestrict_sphere (n := 1)
    (fun x => mem_sphere_zero_iff_norm.mpr (normalizedComplex_norm x.property))
  have heq : (Set.codRestrict f (Metric.sphere (0 : ℂ) 1)
      (fun x => mem_sphere_zero_iff_norm.mpr (normalizedComplex_norm x.property))) =
      (fun x : puncturedPlane => polarCircle x) := by
    funext x
    apply Subtype.ext
    exact (polarCircle_coe x.property).symm
  rw [heq] at hs
  exact contMDiffAt_subtype_iff.mp (hs ⟨p, hp⟩)

/-- Actual Euclidean annulus map for a genuine scalar time parametrization. -/
def annulusMap (H : CrossingHomotopy K L) (σ : ℝ → ℝ) (p : E2) : E4 :=
  ‖p‖ • (H.family (σ ‖p‖) (polarCircle p) : E4)

/-- The actual polar annulus map is smooth at every nonzero Euclidean source point. -/
theorem annulusMap_contDiffAt (H : CrossingHomotopy K L) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) {p : E2} (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ (annulusMap H σ) p := by
  have hn : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (fun x : E2 => ‖x‖) p :=
    (contDiffAt_norm ℝ hp).contMDiffAt
  have ht := hσ.contMDiff.contMDiffAt.comp p hn
  have hz := polarCircle_contMDiffAt hp
  have hf := ((KnotHolonomy.Geometry.CrossingTrace.ambientFamily_smooth H)
    (σ ‖p‖, polarCircle p)).comp p (ht.prodMk hz)
  exact (hn.smul hf).contDiffAt

/-- Radius in the actual annulus source is exactly radius in its ambient image. -/
theorem annulusMap_norm (H : CrossingHomotopy K L) (σ : ℝ → ℝ) (p : E2) :
    ‖annulusMap H σ p‖ = ‖p‖ := by
  have hn : ‖(H.family (σ ‖p‖) (polarCircle p) : E4)‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (H.family (σ ‖p‖) (polarCircle p)).property
  simp [annulusMap, norm_smul, hn]

theorem annulusMap_radial (H : CrossingHomotopy K L) (σ : ℝ → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (z : Circle) :
    annulusMap H σ (ρ • circlePoint z) = ρ • (H.family (σ ρ) z : E4) := by
  simp [annulusMap, norm_smul, Real.norm_eq_abs, abs_of_pos hρ, polarCircle_radial hρ]

theorem annulusMap_source (H : CrossingHomotopy K L) (σ : ℝ → ℝ)
    {p : E2} (ht : σ ‖p‖ = -1) :
    annulusMap H σ p = ‖p‖ • ambientKnot K (polarCircle p) := by
  simp [annulusMap, ambientKnot, ht, H.source]

theorem annulusMap_target (H : CrossingHomotopy K L) (σ : ℝ → ℝ)
    {p : E2} (ht : σ ‖p‖ = 1) :
    annulusMap H σ p = ‖p‖ • ambientKnot L (polarCircle p) := by
  simp [annulusMap, ambientKnot, ht, H.target]

/-- Strict interior ball membership separates old disk images from all annulus images. -/
theorem rescaledDiskMap_ne_annulusMap (D : ImmersedDisk K) (H : CrossingHomotopy K L)
    (σ : ℝ → ℝ) {a : ℝ} (ha : 0 < a) (p q : E2)
    (hp : p ∈ smallInteriorDisk a) (hq : a ≤ ‖q‖) :
    rescaledDiskMap D a p ≠ annulusMap H σ q := by
  intro heq
  have hlt := rescaledDiskMap_interior_norm_lt D ha p hp
  rw [heq, annulusMap_norm] at hlt
  exact (not_lt_of_ge hq) hlt

/-- An explicit smooth time cutoff, constant near both desired radial collars. -/
def crossingTime (ρ : ℝ) : ℝ := 2 * Real.smoothTransition (4 * ρ - 5 / 2) - 1

theorem crossingTime_smooth : ContDiff ℝ ∞ crossingTime := by
  unfold crossingTime
  fun_prop

theorem crossingTime_mem_Icc (ρ : ℝ) : crossingTime ρ ∈ Icc (-1 : ℝ) 1 := by
  constructor <;> dsimp [crossingTime]
  · linarith [Real.smoothTransition.nonneg (4 * ρ - 5 / 2)]
  · linarith [Real.smoothTransition.le_one (4 * ρ - 5 / 2)]

theorem crossingTime_source {ρ : ℝ} (hρ : ρ ≤ 5 / 8) : crossingTime ρ = -1 := by
  have ht : 4 * ρ - 5 / 2 ≤ 0 := by linarith
  simp [crossingTime, Real.smoothTransition.zero_of_nonpos ht]

theorem crossingTime_target {ρ : ℝ} (hρ : 7 / 8 ≤ ρ) : crossingTime ρ = 1 := by
  have ht : 1 ≤ 4 * ρ - 5 / 2 := by linarith
  norm_num [crossingTime, Real.smoothTransition.one_of_one_le ht]

/-- The smooth transition attains its middle value at exactly the middle argument. -/
theorem smoothTransition_half_iff (x : ℝ) :
    Real.smoothTransition x = 1 / 2 ↔ x = 1 / 2 := by
  constructor
  · intro h
    have hx : 0 < x := by
      by_contra hnot
      have hz := Real.smoothTransition.zero_of_nonpos (not_lt.mp hnot)
      linarith
    have hy : x < 1 := by
      by_contra hnot
      have ho := Real.smoothTransition.one_of_one_le (not_lt.mp hnot)
      linarith
    have he : expNegInvGlue x = (1 / 2 : ℝ) * (expNegInvGlue x + expNegInvGlue (1 - x)) := by
      apply (div_eq_iff (Real.smoothTransition.pos_denom x).ne').mp
      exact h
    have hg : expNegInvGlue x = expNegInvGlue (1 - x) := by linarith
    simp only [expNegInvGlue, ite_eq_right (not_le.mpr hx), ite_eq_right (not_le.mpr (sub_pos.mpr hy))] at hg
    have hi : x⁻¹ = (1 - x)⁻¹ := neg_injective (Real.exp_injective hg)
    have hx' : x = 1 - x := inv_injective hi
    linarith
  · rintro rfl
    unfold Real.smoothTransition
    have he : expNegInvGlue (1 / 2 : ℝ) ≠ 0 :=
      (expNegInvGlue.pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).ne'
    norm_num
    field_simp
    ring

theorem crossingTime_zero_iff (ρ : ℝ) : crossingTime ρ = 0 ↔ ρ = 3 / 4 := by
  have he : crossingTime ρ = 0 ↔ Real.smoothTransition (4 * ρ - 5 / 2) = 1 / 2 := by
    unfold crossingTime
    constructor <;> intro h <;> linarith
  rw [he, smoothTransition_half_iff]
  constructor <;> intro h <;> linarith

/-- The actual cutoff is regular at its unique crossing event. -/
theorem smoothTransition_hasDerivAt_half :
    HasDerivAt Real.smoothTransition 2 (1 / 2 : ℝ) := by
  let A : ℝ := expNegInvGlue (1 / 2 : ℝ)
  have hA : A ≠ 0 := (expNegInvGlue.pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).ne'
  have hg : HasDerivAt expNegInvGlue (4 * A) (1 / 2 : ℝ) := by
    convert! expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) (1 / 2 : ℝ) using 1 <;> norm_num [A]
  have hg' : HasDerivAt expNegInvGlue (4 * A) (1 - (1 / 2 : ℝ)) := by
    norm_num
    exact hg
  have hc : HasDerivAt (fun x : ℝ => 1 - x) (-1) (1 / 2 : ℝ) := by
    simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_sub 1
  have hb : HasDerivAt (fun x : ℝ => expNegInvGlue (1 - x)) (-4 * A) (1 / 2 : ℝ) := by
    convert! hg'.comp (1 / 2 : ℝ) hc using 1; ring
  have hd := hg.div (hg.add hb) (Real.smoothTransition.pos_denom (1 / 2 : ℝ)).ne'
  convert! hd using 1
  norm_num only [Pi.add_apply, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  change 2 = (4 * A * (A + A) - A * (4 * A + -4 * A)) / (A + A) ^ 2
  field_simp
  ring

theorem crossingTime_hasDerivAt_event : HasDerivAt crossingTime 16 (3 / 4 : ℝ) := by
  have hg : HasDerivAt (fun ρ : ℝ => 4 * ρ - 5 / 2) 4 (3 / 4 : ℝ) := by
    convert! ((hasDerivAt_id (3 / 4 : ℝ)).const_mul 4).sub_const (5 / 2 : ℝ) using 1; ring
  have hf : HasDerivAt Real.smoothTransition 2 (4 * (3 / 4 : ℝ) - 5 / 2) := by
    norm_num
    exact smoothTransition_hasDerivAt_half
  convert! ((hf.comp (3 / 4 : ℝ) hg).const_mul (2 : ℝ)).sub_const 1 using 1
  norm_num

/-- The literal candidate extension: old disk inside radius one-half, crossing annulus outside. -/
def attachedMap (D : ImmersedDisk K) (H : CrossingHomotopy K L) (p : E2) : E4 :=
  if ‖p‖ ≤ (1 / 2 : ℝ) then rescaledDiskMap D (1 / 2) p
  else annulusMap H crossingTime p

/-- The inward disk collar equals the actual radial knot map in Euclidean coordinates. -/
theorem rescaledDiskMap_eq_radial (D : ImmersedDisk K) {a : ℝ} (ha : 0 < a)
    {p : E2} (hp : p ≠ 0) (hc : ‖p‖ ∈ Icc (a * (1 - D.collarWidth)) a) :
    rescaledDiskMap D a p = ‖p‖ • ambientKnot K (polarCircle p) := by
  have he := rescaledDiskMap_collar D ha ‖p‖ hc (polarCircle p)
  rwa [norm_smul_circlePoint_polarCircle hp] at he

/-- The selected piecewise map is literally radial on a neighborhood of its seam.
Only the supplied inward collar is used on the inward side. -/
theorem attachedMap_eventually_radial_at_seam (D : ImmersedDisk K)
    (H : CrossingHomotopy K L) {p : E2} (hp : ‖p‖ = 1 / 2) :
    attachedMap D H =ᶠ[𝓝 p] annulusMap H (fun _ => -1) := by
  have hlo : (1 / 2 : ℝ) * (1 - D.collarWidth) < ‖p‖ := by
    rw [hp]
    nlinarith [D.collarWidth_pos]
  have hhi : ‖p‖ < (5 / 8 : ℝ) := by rw [hp]; norm_num
  have hneigh : {x : E2 | (1 / 2 : ℝ) * (1 - D.collarWidth) < ‖x‖ ∧ ‖x‖ < 5 / 8} ∈ 𝓝 p :=
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hlo, hhi⟩
  filter_upwards [hneigh] with x hx
  have hx0 : x ≠ 0 := by
    have hb : 0 < (1 / 2 : ℝ) * (1 - D.collarWidth) := by nlinarith [D.collarWidth_lt_one]
    exact norm_pos_iff.mp (hb.trans hx.1)
  unfold attachedMap
  split_ifs with hinner
  · rw [rescaledDiskMap_eq_radial D (by norm_num) hx0 ⟨hx.1.le, hinner⟩]
    exact (annulusMap_source H (fun _ => -1) rfl).symm
  · rw [annulusMap_source H crossingTime (crossingTime_source hx.2.le),
      annulusMap_source H (fun _ => -1) rfl]

/-- The candidate is an actual globally smooth Euclidean extension across its radial seam. -/
theorem attachedMap_smooth (D : ImmersedDisk K) (H : CrossingHomotopy K L) :
    ContDiff ℝ ∞ (attachedMap D H) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  rcases lt_trichotomy ‖p‖ (1 / 2 : ℝ) with hp | hp | hp
  · apply (rescaledDiskMap_smooth D (1 / 2)).contDiffAt.congr_of_eventuallyEq
    have hneigh : {x : E2 | ‖x‖ < (1 / 2 : ℝ)} ∈ 𝓝 p :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds hp
    filter_upwards [hneigh] with x hx
    simp only [attachedMap, ite_eq_left hx.le]
  · have hp0 : p ≠ 0 := by apply norm_pos_iff.mp; rw [hp]; norm_num
    exact (annulusMap_contDiffAt H contDiff_const hp0).congr_of_eventuallyEq
      (attachedMap_eventually_radial_at_seam D H hp)
  · have hp0 : p ≠ 0 := norm_pos_iff.mp (by linarith)
    apply (annulusMap_contDiffAt H crossingTime_smooth hp0).congr_of_eventuallyEq
    have hneigh : {x : E2 | (1 / 2 : ℝ) < ‖x‖} ∈ 𝓝 p :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds hp
    filter_upwards [hneigh] with x hx
    simp only [attachedMap, ite_eq_right (not_le.mpr hx)]

/-- Literal outer radial collar for the eventual attached representative `L`. -/
theorem attachedMap_outer_collar (D : ImmersedDisk K) (H : CrossingHomotopy K L)
    (ρ : ℝ) (hρ : ρ ∈ Icc (7 / 8 : ℝ) 1) (z : Circle) :
    attachedMap D H (ρ • circlePoint z) = ρ • ambientKnot L z := by
  have hρpos : 0 < ρ := by linarith [hρ.1]
  have hnot : ¬ ‖ρ • circlePoint z‖ ≤ (1 / 2 : ℝ) := by
    simp only [norm_smul, Real.norm_eq_abs, circlePoint_norm, mul_one, abs_of_pos hρpos]
    linarith [hρ.1]
  rw [attachedMap, ite_eq_right hnot, annulusMap_radial H crossingTime hρpos,
    crossingTime_target hρ.1, H.target]
  rfl

/-- Actual sphere family under a smooth scalar time change. -/
def sphereReparam (H : CrossingHomotopy K L) (σ : ℝ → ℝ) (p : ℝ × Circle) : S3 :=
  H.family (σ p.1) p.2

def ambientReparam (H : CrossingHomotopy K L) (σ : ℝ → ℝ) (p : ℝ × Circle) : E4 :=
  sphereReparam H σ p

def cylinderRadial (H : CrossingHomotopy K L) (σ : ℝ → ℝ) (p : ℝ × Circle) : E4 :=
  p.1 • ambientReparam H σ p

theorem sphereReparam_smooth (H : CrossingHomotopy K L) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) :
    ContMDiff KnotHolonomy.Geometry.CrossingTrace.cylinderModel (𝓡 3) ∞ (sphereReparam H σ) :=
  H.smooth.comp ((hσ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)

theorem ambientReparam_smooth (H : CrossingHomotopy K L) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) :
    ContMDiff KnotHolonomy.Geometry.CrossingTrace.cylinderModel 𝓘(ℝ, E4) ∞ (ambientReparam H σ) :=
  contMDiff_coe_sphere.comp (sphereReparam_smooth H hσ)

theorem cylinderRadial_smooth (H : CrossingHomotopy K L) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) :
    ContMDiff KnotHolonomy.Geometry.CrossingTrace.cylinderModel 𝓘(ℝ, E4) ∞ (cylinderRadial H σ) :=
  contMDiff_fst.smul (ambientReparam_smooth H hσ)

theorem ambientReparam_deriv_orthogonal (H : CrossingHomotopy K L) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) (p : ℝ × Circle)
    (v : TangentSpace KnotHolonomy.Geometry.CrossingTrace.cylinderModel p) :
    ⟪ambientReparam H σ p,
      mvfderiv KnotHolonomy.Geometry.CrossingTrace.cylinderModel (ambientReparam H σ) p v⟫_ℝ = 0 := by
  have hf := (sphereReparam_smooth H hσ p).mdifferentiableAt (by simp)
  have hc := (contMDiff_coe_sphere (n := 3) (m := ∞) (sphereReparam H σ p)).mdifferentiableAt (by simp)
  have hcomp : mvfderiv KnotHolonomy.Geometry.CrossingTrace.cylinderModel (ambientReparam H σ) p =
      (mvfderiv (𝓡 3) (Subtype.val : S3 → E4) (sphereReparam H σ p)).comp
        (mfderiv KnotHolonomy.Geometry.CrossingTrace.cylinderModel (𝓡 3) (sphereReparam H σ) p) :=
    mvfderiv_comp p hc hf
  rw [hcomp]
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mp
  dsimp only [ambientReparam]
  rw [← range_mvfderiv_subtypeVal (n := 3) (sphereReparam H σ p)]
  exact ⟨_, rfl⟩

theorem cylinderRadial_mvfderiv_apply (H : CrossingHomotopy K L) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) (p : ℝ × Circle)
    (v : TangentSpace KnotHolonomy.Geometry.CrossingTrace.cylinderModel p) :
    mvfderiv KnotHolonomy.Geometry.CrossingTrace.cylinderModel (cylinderRadial H σ) p v =
      p.1 • mvfderiv KnotHolonomy.Geometry.CrossingTrace.cylinderModel (ambientReparam H σ) p v +
        v.1 • ambientReparam H σ p := by
  have hf := (ambientReparam_smooth H hσ p).mdifferentiableAt (by simp)
  change mvfderiv KnotHolonomy.Geometry.CrossingTrace.cylinderModel
    (fun q : ℝ × Circle => q.1 • ambientReparam H σ q) p v = _
  rw [mvfderiv_fun_smul mdifferentiableAt_fst hf]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  unfold mvfderiv
  rw [mfderiv_fst]
  rfl

theorem cylinderRadial_deriv_radial_pairing (H : CrossingHomotopy K L) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) (p : ℝ × Circle)
    (v : TangentSpace KnotHolonomy.Geometry.CrossingTrace.cylinderModel p) :
    ⟪ambientReparam H σ p,
      mvfderiv KnotHolonomy.Geometry.CrossingTrace.cylinderModel (cylinderRadial H σ) p v⟫_ℝ = v.1 := by
  have hn : ‖ambientReparam H σ p‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (sphereReparam H σ p).property
  rw [cylinderRadial_mvfderiv_apply H hσ, inner_add_right, real_inner_smul_right,
    ambientReparam_deriv_orthogonal H hσ, real_inner_smul_right, real_inner_self_eq_norm_sq, hn]
  ring

theorem ambientReparam_mvfderiv_zero_time (H : CrossingHomotopy K L) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) (p : ℝ × Circle)
    (v : TangentSpace KnotHolonomy.Geometry.CrossingTrace.cylinderModel p) (ht : v.1 = 0) :
    mvfderiv KnotHolonomy.Geometry.CrossingTrace.cylinderModel (ambientReparam H σ) p v =
      mvfderiv (𝓡 1) (fun z : Circle => (H.family (σ p.1) z : E4)) p.2 v.2 := by
  have hf := (ambientReparam_smooth H hσ p).mdifferentiableAt (by simp)
  unfold mvfderiv
  simp only [ContinuousLinearMap.comp_apply]
  rw [mfderiv_prod_eq_add_apply hf, ht, map_zero, zero_add]
  rfl

theorem cylinderRadial_mvfderiv_injective (H : CrossingHomotopy K L) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) (p : ℝ × Circle) (hρ : 0 < p.1)
    (ht : σ p.1 ∈ Icc (-1 : ℝ) 1) :
    Injective (mvfderiv KnotHolonomy.Geometry.CrossingTrace.cylinderModel (cylinderRadial H σ) p) := by
  have hker : ∀ v : TangentSpace KnotHolonomy.Geometry.CrossingTrace.cylinderModel p,
      mvfderiv KnotHolonomy.Geometry.CrossingTrace.cylinderModel (cylinderRadial H σ) p v = 0 → v = 0 := by
    intro v hv
    have hvρ := cylinderRadial_deriv_radial_pairing H hσ p v
    rw [hv, inner_zero_right] at hvρ
    have htime : v.1 = 0 := hvρ.symm
    rw [cylinderRadial_mvfderiv_apply H hσ, htime, zero_smul, add_zero,
      ambientReparam_mvfderiv_zero_time H hσ p v htime] at hv
    have hspace : v.2 = 0 :=
      KnotHolonomy.Geometry.CrossingTrace.ambientFamily_spatial_deriv_injective H (σ p.1) ht p.2
        (by simpa only [map_zero] using (smul_eq_zero_iff_right hρ.ne').mp hv)
    exact Prod.ext htime hspace
  intro u v huv
  have hz : mvfderiv KnotHolonomy.Geometry.CrossingTrace.cylinderModel (cylinderRadial H σ) p (u - v) = 0 := by
    rw [map_sub, huv, sub_self]
  exact sub_eq_zero.mp (hker (u - v) hz)

/-- Actual polar data of a Euclidean source point. -/
def polarData (p : E2) : ℝ × Circle := (‖p‖, polarCircle p)

/-- Actual Euclidean inverse to polar data on positive radii. -/
def polarReconstruct (p : ℝ × Circle) : E2 := p.1 • circlePoint p.2

theorem polarReconstruct_smooth :
    ContMDiff KnotHolonomy.Geometry.CrossingTrace.cylinderModel 𝓘(ℝ, E2) ∞ polarReconstruct :=
  contMDiff_fst.smul
    (KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_contMDiff.comp contMDiff_snd)

theorem polarReconstruct_polarData : polarReconstruct ∘ polarData = id := by
  funext p
  by_cases hp : p = 0
  · subst p
    simp [polarReconstruct, polarData]
  · exact norm_smul_circlePoint_polarCircle hp

theorem polarData_contMDiffAt {p : E2} (hp : p ≠ 0) :
    ContMDiffAt 𝓘(ℝ, E2) KnotHolonomy.Geometry.CrossingTrace.cylinderModel ∞ polarData p :=
  (contDiffAt_norm ℝ hp).contMDiffAt.prodMk (polarCircle_contMDiffAt hp)

/-- The actual polar source coordinate differential is injective, proved using its inverse. -/
theorem polarData_mfderiv_injective {p : E2} (hp : p ≠ 0) :
    Injective (mfderiv 𝓘(ℝ, E2) KnotHolonomy.Geometry.CrossingTrace.cylinderModel polarData p) := by
  have hR := (polarReconstruct_smooth (polarData p)).mdifferentiableAt (by simp)
  have hP := (polarData_contMDiffAt hp).mdifferentiableAt (by simp)
  have hinj : Injective (mvfderiv 𝓘(ℝ, E2) (polarReconstruct ∘ polarData) p) := by
    rw [polarReconstruct_polarData, mvfderiv_eq_fderiv, fderiv_id]
    exact (NormedSpace.fromTangentSpace p).injective
  rw [mvfderiv_comp p hR hP] at hinj
  intro u v heq
  exact hinj (congrArg (mvfderiv KnotHolonomy.Geometry.CrossingTrace.cylinderModel polarReconstruct (polarData p)) heq)

/-- Actual Euclidean regularity of the annulus, including constant portions of the cutoff. -/
theorem annulusMap_fderiv_injective (H : CrossingHomotopy K L) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) {p : E2} (hp : p ≠ 0) (ht : σ ‖p‖ ∈ Icc (-1 : ℝ) 1) :
    Injective (fderiv ℝ (annulusMap H σ) p) := by
  have hR := (cylinderRadial_smooth H hσ (polarData p)).mdifferentiableAt (by simp)
  have hP := (polarData_contMDiffAt hp).mdifferentiableAt (by simp)
  have hinj : Injective (mvfderiv 𝓘(ℝ, E2) (annulusMap H σ) p) := by
    change Injective (mvfderiv 𝓘(ℝ, E2) ((cylinderRadial H σ) ∘ polarData) p)
    rw [mvfderiv_comp p hR hP]
    exact (cylinderRadial_mvfderiv_injective H hσ (polarData p) (norm_pos_iff.mpr hp) ht).comp
      (polarData_mfderiv_injective hp)
  rw [mvfderiv_eq_fderiv] at hinj
  intro u v heq
  have ht := hinj (a₁ := (NormedSpace.fromTangentSpace p).symm u)
    (a₂ := (NormedSpace.fromTangentSpace p).symm v) (by simpa using heq)
  exact (NormedSpace.fromTangentSpace p).symm.injective ht

theorem attachedMap_eventually_rescaled_of_lt (D : ImmersedDisk K) (H : CrossingHomotopy K L)
    {p : E2} (hp : ‖p‖ < (1 / 2 : ℝ)) :
    attachedMap D H =ᶠ[𝓝 p] rescaledDiskMap D (1 / 2) := by
  have hneigh : {x : E2 | ‖x‖ < (1 / 2 : ℝ)} ∈ 𝓝 p :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds hp
  filter_upwards [hneigh] with x hx
  simp only [attachedMap, ite_eq_left hx.le]

theorem attachedMap_eventually_annulus_of_gt (D : ImmersedDisk K) (H : CrossingHomotopy K L)
    {p : E2} (hp : (1 / 2 : ℝ) < ‖p‖) :
    attachedMap D H =ᶠ[𝓝 p] annulusMap H crossingTime := by
  have hneigh : {x : E2 | (1 / 2 : ℝ) < ‖x‖} ∈ 𝓝 p :=
    (isOpen_lt continuous_const continuous_norm).mem_nhds hp
  filter_upwards [hneigh] with x hx
  simp only [attachedMap, ite_eq_right (not_le.mpr hx)]

/-- Actual differential regularity of the entire Euclidean extension. -/
theorem attachedMap_fderiv_injective (D : ImmersedDisk K) (H : CrossingHomotopy K L) (p : E2) :
    Injective (fderiv ℝ (attachedMap D H) p) := by
  rcases lt_trichotomy ‖p‖ (1 / 2 : ℝ) with hp | hp | hp
  · rw [(attachedMap_eventually_rescaled_of_lt D H hp).fderiv_eq]
    exact rescaledDiskMap_regular D (by norm_num) p
      (by simpa [smallClosedDisk, Metric.mem_closedBall, dist_zero_right] using hp.le)
  · rw [(attachedMap_eventually_radial_at_seam D H hp).fderiv_eq]
    have hp0 : p ≠ 0 := by apply norm_pos_iff.mp; rw [hp]; norm_num
    exact annulusMap_fderiv_injective H contDiff_const hp0 (by constructor <;> norm_num)
  · rw [(attachedMap_eventually_annulus_of_gt D H hp).fderiv_eq]
    have hp0 : p ≠ 0 := norm_pos_iff.mp (by linarith)
    exact annulusMap_fderiv_injective H crossingTime_smooth hp0 (crossingTime_mem_Icc ‖p‖)

theorem rescaledDiskMap_closed_norm_le (D : ImmersedDisk K) {a : ℝ} (ha : 0 < a)
    (p : E2) (hp : p ∈ smallClosedDisk a) : ‖rescaledDiskMap D a p‖ ≤ a := by
  have hd := D.map_closedD2_norm_le_one (a⁻¹ • p) ((inv_smul_mem_closedD2_iff ha p).mpr hp)
  simp only [rescaledDiskMap, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  nlinarith

theorem attachedMap_interior_norm_lt_one (D : ImmersedDisk K) (H : CrossingHomotopy K L)
    (p : E2) (hp : p ∈ interiorD2) : ‖attachedMap D H p‖ < 1 := by
  have hn : ‖p‖ < 1 := by simpa [interiorD2, Metric.mem_ball, dist_zero_right] using hp
  unfold attachedMap
  split_ifs with hi
  · have hs := rescaledDiskMap_closed_norm_le D (by norm_num : (0 : ℝ) < 1 / 2) p
      (by simpa [smallClosedDisk, Metric.mem_closedBall, dist_zero_right] using hi)
    linarith
  · simpa only [annulusMap_norm] using hn

/-- The two actual Euclidean source points of the new crossing event. -/
def annulusFirst (H : CrossingHomotopy K L) : E2 := (3 / 4 : ℝ) • circlePoint H.first

def annulusSecond (H : CrossingHomotopy K L) : E2 := (3 / 4 : ℝ) • circlePoint H.second

def annulusEventImage (H : CrossingHomotopy K L) : E4 :=
  (3 / 4 : ℝ) • KnotHolonomy.Geometry.CrossingTrace.eventBase H

@[simp] theorem annulusFirst_norm (H : CrossingHomotopy K L) : ‖annulusFirst H‖ = 3 / 4 := by
  norm_num [annulusFirst, norm_smul]

@[simp] theorem annulusSecond_norm (H : CrossingHomotopy K L) : ‖annulusSecond H‖ = 3 / 4 := by
  norm_num [annulusSecond, norm_smul]

@[simp] theorem annulusEventImage_norm (H : CrossingHomotopy K L) : ‖annulusEventImage H‖ = 3 / 4 := by
  norm_num [annulusEventImage, norm_smul]

theorem annulusFirst_ne_second (H : CrossingHomotopy K L) : annulusFirst H ≠ annulusSecond H := by
  intro h
  exact H.distinct (KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_injective
    (smul_right_injective E2 (by norm_num : (3 / 4 : ℝ) ≠ 0) h))

@[simp] theorem annulusMap_first (H : CrossingHomotopy K L) :
    annulusMap H crossingTime (annulusFirst H) = annulusEventImage H := by
  rw [annulusFirst, annulusMap_radial H crossingTime (by norm_num),
    (crossingTime_zero_iff (3 / 4)).mpr rfl]
  rfl

@[simp] theorem annulusMap_second (H : CrossingHomotopy K L) :
    annulusMap H crossingTime (annulusSecond H) = annulusEventImage H := by
  rw [annulusSecond, annulusMap_radial H crossingTime (by norm_num),
    (crossingTime_zero_iff (3 / 4)).mpr rfl, ← H.double_point]
  rfl

/-- Exact actual coincidence classification for the Euclidean polar crossing annulus. -/
theorem annulusMap_eq_iff (H : CrossingHomotopy K L) (p q : E2) :
    annulusMap H crossingTime p = annulusMap H crossingTime q ↔ p = q ∨
      (p = annulusFirst H ∧ q = annulusSecond H) ∨
      (p = annulusSecond H ∧ q = annulusFirst H) := by
  constructor
  · intro heq
    have hn : ‖p‖ = ‖q‖ := by simpa only [annulusMap_norm] using congrArg norm heq
    by_cases hp : p = 0
    · left
      have hq : q = 0 := by apply norm_eq_zero.mp; rw [← hn, hp, norm_zero]
      exact hp.trans hq.symm
    have hq : q ≠ 0 := by intro h; rw [h, norm_zero] at hn; exact hp (norm_eq_zero.mp hn)
    have hρ : 0 < ‖p‖ := norm_pos_iff.mpr hp
    have hf : H.family (crossingTime ‖p‖) (polarCircle p) =
        H.family (crossingTime ‖p‖) (polarCircle q) := by
      apply Subtype.ext
      exact smul_right_injective E4 hρ.ne' (by simpa only [annulusMap, ← hn] using heq)
    by_cases hz : polarCircle p = polarCircle q
    · left
      calc
        p = ‖p‖ • circlePoint (polarCircle p) := (norm_smul_circlePoint_polarCircle hp).symm
        _ = ‖q‖ • circlePoint (polarCircle q) := by rw [hn, hz]
        _ = q := norm_smul_circlePoint_polarCircle hq
    have ht : crossingTime ‖p‖ = 0 := by
      by_contra ht
      exact hz (H.injective_off_event _ (crossingTime_mem_Icc ‖p‖) ht hf)
    have hρ0 : ‖p‖ = 3 / 4 := (crossingTime_zero_iff ‖p‖).mp ht
    have hqρ : ‖q‖ = 3 / 4 := hn.symm.trans hρ0
    rcases H.only_double_pair (polarCircle p) (polarCircle q) hz (by simpa only [ht] using hf)
      with ⟨hp', hq'⟩ | ⟨hp', hq'⟩
    · right; left
      constructor
      · rw [← norm_smul_circlePoint_polarCircle hp, hρ0, hp']
        rfl
      · rw [← norm_smul_circlePoint_polarCircle hq, hqρ, hq']
        rfl
    · right; right
      constructor
      · rw [← norm_smul_circlePoint_polarCircle hp, hρ0, hp']
        rfl
      · rw [← norm_smul_circlePoint_polarCircle hq, hqρ, hq']
        rfl
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

/-- No triple preimages occur in the actual Euclidean annulus. -/
theorem annulusMap_noTriple (H : CrossingHomotopy K L) (p q r : E2)
    (hpq : annulusMap H crossingTime p = annulusMap H crossingTime q)
    (hpr : annulusMap H crossingTime p = annulusMap H crossingTime r) :
    p = q ∨ p = r ∨ q = r := by
  rcases (annulusMap_eq_iff H p q).mp hpq with h | ⟨hp', hq'⟩ | ⟨hp', hq'⟩
  · exact Or.inl h
  · rcases (annulusMap_eq_iff H p r).mp hpr with h | ⟨hp'', hr'⟩ | ⟨hp'', hr'⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (hq'.trans hr'.symm))
    · exact (annulusFirst_ne_second H (hp'.symm.trans hp'')).elim
  · rcases (annulusMap_eq_iff H p r).mp hpr with h | ⟨hp'', hr'⟩ | ⟨hp'', hr'⟩
    · exact Or.inr (Or.inl h)
    · exact (annulusFirst_ne_second H (hp''.symm.trans hp')).elim
    · exact Or.inr (Or.inr (hq'.trans hr'.symm))

theorem attachedMap_eq_rescaled (D : ImmersedDisk K) (H : CrossingHomotopy K L)
    {p : E2} (hp : ‖p‖ ≤ (1 / 2 : ℝ)) :
    attachedMap D H p = rescaledDiskMap D (1 / 2) p := by
  simp only [attachedMap, ite_eq_left hp]

theorem attachedMap_eq_annulus (D : ImmersedDisk K) (H : CrossingHomotopy K L)
    {p : E2} (hp : (1 / 2 : ℝ) ≤ ‖p‖) :
    attachedMap D H p = annulusMap H crossingTime p := by
  by_cases hi : ‖p‖ ≤ (1 / 2 : ℝ)
  · have he : ‖p‖ = (1 / 2 : ℝ) := le_antisymm hi hp
    have hp0 : p ≠ 0 := by apply norm_pos_iff.mp; rw [he]; norm_num
    rw [attachedMap_eq_rescaled D H hi,
      rescaledDiskMap_eq_radial D (by norm_num) hp0,
      annulusMap_source H crossingTime (crossingTime_source (by rw [he]; norm_num))]
    constructor
    · rw [he]
      nlinarith [D.collarWidth_pos]
    · exact hi
  · simp only [attachedMap, ite_eq_right hi]

/-- Equal actual images always lie in the same side of the seam. -/
theorem attachedMap_same_region (D : ImmersedDisk K) (H : CrossingHomotopy K L)
    (p q : E2) (heq : attachedMap D H p = attachedMap D H q) :
    ‖p‖ < (1 / 2 : ℝ) ↔ ‖q‖ < (1 / 2 : ℝ) := by
  have implication : ∀ x y : E2, attachedMap D H x = attachedMap D H y →
      ‖x‖ < (1 / 2 : ℝ) → ‖y‖ < (1 / 2 : ℝ) := by
    intro x y he hx
    by_contra hy
    rw [attachedMap_eq_rescaled D H hx.le, attachedMap_eq_annulus D H (not_lt.mp hy)] at he
    exact rescaledDiskMap_ne_annulusMap D H crossingTime (by norm_num) x y
      (by simpa [smallInteriorDisk, Metric.mem_ball, dist_zero_right] using hx) (not_lt.mp hy) he
  exact ⟨implication p q heq, implication q p heq.symm⟩

/-- No triple preimages occur in the actual attached disk extension. -/
theorem attachedMap_noTriple (D : ImmersedDisk K) (H : CrossingHomotopy K L)
    (p q r : E2)
    (hpq : attachedMap D H p = attachedMap D H q)
    (hpr : attachedMap D H p = attachedMap D H r) : p = q ∨ p = r ∨ q = r := by
  by_cases hi : ‖p‖ < (1 / 2 : ℝ)
  · have hqi := (attachedMap_same_region D H p q hpq).mp hi
    have hri := (attachedMap_same_region D H p r hpr).mp hi
    rw [attachedMap_eq_rescaled D H hi.le, attachedMap_eq_rescaled D H hqi.le] at hpq
    rw [attachedMap_eq_rescaled D H hi.le, attachedMap_eq_rescaled D H hri.le] at hpr
    exact rescaledDiskMap_noTriple D (by norm_num) p q r
      (by simpa [smallInteriorDisk, Metric.mem_ball, dist_zero_right] using hi)
      (by simpa [smallInteriorDisk, Metric.mem_ball, dist_zero_right] using hqi)
      (by simpa [smallInteriorDisk, Metric.mem_ball, dist_zero_right] using hri) hpq hpr
  · have hqi : (1 / 2 : ℝ) ≤ ‖q‖ := not_lt.mp
      (fun h => hi ((attachedMap_same_region D H p q hpq).mpr h))
    have hri : (1 / 2 : ℝ) ≤ ‖r‖ := not_lt.mp
      (fun h => hi ((attachedMap_same_region D H p r hpr).mpr h))
    rw [attachedMap_eq_annulus D H (not_lt.mp hi), attachedMap_eq_annulus D H hqi] at hpq
    rw [attachedMap_eq_annulus D H (not_lt.mp hi), attachedMap_eq_annulus D H hri] at hpr
    exact annulusMap_noTriple H p q r hpq hpr

/-- The actual double-image set is the disjoint union of rescaled old images and one new image. -/
theorem attachedMap_doubleImages (D : ImmersedDisk K) (H : CrossingHomotopy K L) :
    doubleImages (attachedMap D H) = smallDoubleImages D (1 / 2) ∪ {annulusEventImage H} := by
  ext x
  constructor
  · rintro ⟨p, hp, q, hq, hpq, hpx, hqx⟩
    have heq : attachedMap D H p = attachedMap D H q := hpx.trans hqx.symm
    by_cases hi : ‖p‖ < (1 / 2 : ℝ)
    · have hqi := (attachedMap_same_region D H p q heq).mp hi
      left
      refine ⟨p, ?_, q, ?_, hpq, ?_, ?_⟩
      · simpa [smallInteriorDisk, Metric.mem_ball, dist_zero_right] using hi
      · simpa [smallInteriorDisk, Metric.mem_ball, dist_zero_right] using hqi
      · rwa [attachedMap_eq_rescaled D H hi.le] at hpx
      · rwa [attachedMap_eq_rescaled D H hqi.le] at hqx
    · have hqi : (1 / 2 : ℝ) ≤ ‖q‖ := not_lt.mp
        (fun h => hi ((attachedMap_same_region D H p q heq).mpr h))
      rw [attachedMap_eq_annulus D H (not_lt.mp hi), attachedMap_eq_annulus D H hqi] at heq
      rcases (annulusMap_eq_iff H p q).mp heq with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hpq h).elim
      · right
        apply Set.mem_singleton_iff.mpr
        rw [attachedMap_eq_annulus D H (by rw [annulusFirst_norm]; norm_num), annulusMap_first] at hpx
        exact hpx.symm
      · right
        apply Set.mem_singleton_iff.mpr
        rw [attachedMap_eq_annulus D H (by rw [annulusSecond_norm]; norm_num), annulusMap_second] at hpx
        exact hpx.symm
  · rintro (hx | hx)
    · obtain ⟨p, hp, q, hq, hpq, hpx, hqx⟩ := hx
      have hpi : ‖p‖ < (1 / 2 : ℝ) := by simpa [smallInteriorDisk, Metric.mem_ball, dist_zero_right] using hp
      have hqi : ‖q‖ < (1 / 2 : ℝ) := by simpa [smallInteriorDisk, Metric.mem_ball, dist_zero_right] using hq
      refine ⟨p, ?_, q, ?_, hpq, ?_, ?_⟩
      · simpa [interiorD2, Metric.mem_ball, dist_zero_right] using (show ‖p‖ < 1 by linarith)
      · simpa [interiorD2, Metric.mem_ball, dist_zero_right] using (show ‖q‖ < 1 by linarith)
      · rw [attachedMap_eq_rescaled D H hpi.le]
        exact hpx
      · rw [attachedMap_eq_rescaled D H hqi.le]
        exact hqx
    · obtain rfl := Set.mem_singleton_iff.mp hx
      refine ⟨annulusFirst H, ?_, annulusSecond H, ?_, annulusFirst_ne_second H, ?_, ?_⟩
      · norm_num [interiorD2, Metric.mem_ball, dist_zero_right]
      · norm_num [interiorD2, Metric.mem_ball, dist_zero_right]
      · rw [attachedMap_eq_annulus D H (by rw [annulusFirst_norm]; norm_num), annulusMap_first]
      · rw [attachedMap_eq_annulus D H (by rw [annulusSecond_norm]; norm_num), annulusMap_second]

theorem attachedMap_doubleImages_disjoint (D : ImmersedDisk K) (H : CrossingHomotopy K L) :
    Disjoint (smallDoubleImages D (1 / 2)) {annulusEventImage H} := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain rfl := Set.mem_singleton_iff.mp hy
  have hlt := smallDoubleImages_norm_lt D (by norm_num : (0 : ℝ) < 1 / 2) hx
  rw [annulusEventImage_norm] at hlt
  norm_num at hlt

theorem attachedMap_doubleImages_finite (D : ImmersedDisk K) (H : CrossingHomotopy K L) :
    (doubleImages (attachedMap D H)).Finite := by
  rw [attachedMap_doubleImages]
  exact (smallDoubleImages_finite D (by norm_num)).union (Set.finite_singleton _)

/-- The actual attached map has exactly one more double image than the supplied disk. -/
theorem attachedMap_doubleImages_ncard (D : ImmersedDisk K) (H : CrossingHomotopy K L) :
    (doubleImages (attachedMap D H)).ncard = totalDoublePointCount D + 1 := by
  rw [attachedMap_doubleImages,
    Set.ncard_union_eq (attachedMap_doubleImages_disjoint D H)
      (smallDoubleImages_finite D (by norm_num)) (Set.finite_singleton _),
    smallDoubleImages_ncard D (by norm_num), Set.ncard_singleton]

/-- The actual radial event derivatives in first-sheet then second-sheet order. -/
def annulusEventVectors (H : CrossingHomotopy K L) : Fin 4 → E4 :=
  ![KnotHolonomy.Geometry.CrossingTrace.eventBase H + (12 : ℝ) • H.firstVelocity,
    (3 / 4 : ℝ) • H.firstTangent,
    KnotHolonomy.Geometry.CrossingTrace.eventBase H + (12 : ℝ) • H.secondVelocity,
    (3 / 4 : ℝ) • H.secondTangent]

theorem annulusMap_time_deriv (H : CrossingHomotopy K L) (z : Circle) (v : E4)
    (hv : HasDerivAt (fun t => (H.family t z : E4)) v 0) :
    HasDerivAt (fun ρ => annulusMap H crossingTime (ρ • circlePoint z))
      ((H.family 0 z : E4) + (12 : ℝ) • v) (3 / 4 : ℝ) := by
  have ho : HasDerivAt (fun t => (H.family t z : E4)) v (crossingTime (3 / 4)) := by
    rw [(crossingTime_zero_iff (3 / 4)).mpr rfl]
    exact hv
  have hi := ho.scomp (3 / 4 : ℝ) crossingTime_hasDerivAt_event
  have hm := (hasDerivAt_id (3 / 4 : ℝ)).smul hi
  have ht : HasDerivAt (fun ρ => ρ • (H.family (crossingTime ρ) z : E4))
      ((H.family 0 z : E4) + (12 : ℝ) • v) (3 / 4 : ℝ) := by
    convert! hm using 1
    dsimp only [Function.comp_apply, id]
    rw [(crossingTime_zero_iff (3 / 4)).mpr rfl]
    module
  apply ht.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 3 / 4)] with ρ hρ
  exact annulusMap_radial H crossingTime hρ z

theorem annulusMap_curve_deriv (H : CrossingHomotopy K L) (γ : ℝ → Circle) (v : E4)
    (hv : HasDerivAt (fun s => (H.family 0 (γ s) : E4)) v 0) :
    HasDerivAt (fun s => annulusMap H crossingTime ((3 / 4 : ℝ) • circlePoint (γ s)))
      ((3 / 4 : ℝ) • v) 0 := by
  convert! hv.const_smul (3 / 4 : ℝ) using 1
  funext s
  rw [annulusMap_radial H crossingTime (by norm_num),
    (crossingTime_zero_iff (3 / 4)).mpr rfl]
  rfl

theorem annulusEventVectors_first_time (H : CrossingHomotopy K L) :
    HasDerivAt (fun ρ => annulusMap H crossingTime (ρ • circlePoint H.first))
      (annulusEventVectors H 0) (3 / 4 : ℝ) := by
  convert! annulusMap_time_deriv H H.first H.firstVelocity H.firstVelocity_deriv using 1

theorem annulusEventVectors_first_curve (H : CrossingHomotopy K L) :
    HasDerivAt (fun s => annulusMap H crossingTime ((3 / 4 : ℝ) • circlePoint (H.firstCurve s)))
      (annulusEventVectors H 1) 0 := by
  convert! annulusMap_curve_deriv H H.firstCurve H.firstTangent H.firstTangent_deriv using 1

theorem annulusEventVectors_second_time (H : CrossingHomotopy K L) :
    HasDerivAt (fun ρ => annulusMap H crossingTime (ρ • circlePoint H.second))
      (annulusEventVectors H 2) (3 / 4 : ℝ) := by
  convert! annulusMap_time_deriv H H.second H.secondVelocity H.secondVelocity_deriv using 1
  simp [annulusEventVectors, KnotHolonomy.Geometry.CrossingTrace.eventBase, ← H.double_point]

theorem annulusEventVectors_second_curve (H : CrossingHomotopy K L) :
    HasDerivAt (fun s => annulusMap H crossingTime ((3 / 4 : ℝ) • circlePoint (H.secondCurve s)))
      (annulusEventVectors H 3) 0 := by
  convert! annulusMap_curve_deriv H H.secondCurve H.secondTangent H.secondTangent_deriv using 1

/-- The explicit smooth cutoff preserves actual rank-four event transversality. -/
theorem annulusEventVectors_linearIndependent (H : CrossingHomotopy K L) :
    LinearIndependent ℝ (annulusEventVectors H) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have hc' :
      c 0 • (KnotHolonomy.Geometry.CrossingTrace.eventBase H + (12 : ℝ) • H.firstVelocity) +
      c 1 • ((3 / 4 : ℝ) • H.firstTangent) +
      c 2 • (KnotHolonomy.Geometry.CrossingTrace.eventBase H + (12 : ℝ) • H.secondVelocity) +
      c 3 • ((3 / 4 : ℝ) • H.secondTangent) = 0 := by
    simpa [Fin.sum_univ_succ, annulusEventVectors, add_assoc] using hc
  obtain ⟨ha, hb, hv, hw⟩ := KnotHolonomy.Geometry.CrossingTrace.event_tangent_orthogonality H
  have hn : ⟪KnotHolonomy.Geometry.CrossingTrace.eventBase H,
      KnotHolonomy.Geometry.CrossingTrace.eventBase H⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, KnotHolonomy.Geometry.CrossingTrace.eventBase_norm]
    norm_num
  have hr := congrArg (fun x : E4 => ⟪KnotHolonomy.Geometry.CrossingTrace.eventBase H, x⟫_ℝ) hc'
  simp only [inner_add_right, real_inner_smul_right, inner_zero_right,
    ha, hb, hv, hw, hn, mul_zero, add_zero, mul_one] at hr
  have h2 : c 2 = -c 0 := by linarith
  have h3 :
      (c 1 * (3 / 4 : ℝ)) • H.firstTangent +
      (c 3 * (3 / 4 : ℝ)) • H.secondTangent +
      (c 0 * (12 : ℝ)) • (H.firstVelocity - H.secondVelocity) = 0 := by
    calc
      _ = c 0 • (KnotHolonomy.Geometry.CrossingTrace.eventBase H + (12 : ℝ) • H.firstVelocity) +
          c 1 • ((3 / 4 : ℝ) • H.firstTangent) +
          (-c 0) • (KnotHolonomy.Geometry.CrossingTrace.eventBase H + (12 : ℝ) • H.secondVelocity) +
          c 3 • ((3 / 4 : ℝ) • H.secondTangent) := by module
      _ = 0 := by simpa only [h2] using hc'
  have hsum : ∑ j : Fin 3,
      (![c 1 * (3 / 4 : ℝ), c 3 * (3 / 4 : ℝ), c 0 * (12 : ℝ)] : Fin 3 → ℝ) j •
      (![H.firstTangent, H.secondTangent, H.firstVelocity - H.secondVelocity] : Fin 3 → E4) j
      = 0 := by
    simpa [Fin.sum_univ_succ, add_assoc] using h3
  have hcoeff := Fintype.linearIndependent_iff.mp H.transverse _ hsum
  have h0 : c 0 = 0 := by have hh := hcoeff 2; simp at hh; linarith
  have h1 : c 1 = 0 := by have hh := hcoeff 0; simp at hh; linarith
  have h3' : c 3 = 0 := by have hh := hcoeff 1; simp at hh; linarith
  have h2' : c 2 = 0 := by rw [h2, h0, neg_zero]
  fin_cases i <;> assumption

/-- A literal path derivative belongs to the actual Euclidean annulus tangent range. -/
theorem curve_deriv_mem_annulus_range (H : CrossingHomotopy K L) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) {γ : ℝ → E2} {t : ℝ} (hγ : DifferentiableAt ℝ γ t)
    {p : E2} (hp : p ≠ 0) (hγp : γ t = p) {v : E4}
    (hv : HasDerivAt (fun s => annulusMap H σ (γ s)) v t) :
    v ∈ (fderiv ℝ (annulusMap H σ) p).range := by
  subst p
  have hf := (annulusMap_contDiffAt H hσ hp).differentiableAt (by simp)
  refine ⟨fderiv ℝ γ t 1, ?_⟩
  have hc : HasDerivAt (fun s => annulusMap H σ (γ s))
      (fderiv ℝ (annulusMap H σ) (γ t) (fderiv ℝ γ t 1)) t := by
    convert! (hf.hasFDerivAt.comp t hγ.hasFDerivAt).hasDerivAt using 1
  exact hc.unique hv

/-- The actual Euclidean event vectors lie in the two actual Euclidean sheet derivative ranges. -/
theorem annulusEventVectors_mem_ranges (H : CrossingHomotopy K L) :
    (annulusEventVectors H 0 ∈ (fderiv ℝ (annulusMap H crossingTime) (annulusFirst H)).range) ∧
    (annulusEventVectors H 1 ∈ (fderiv ℝ (annulusMap H crossingTime) (annulusFirst H)).range) ∧
    (annulusEventVectors H 2 ∈ (fderiv ℝ (annulusMap H crossingTime) (annulusSecond H)).range) ∧
    (annulusEventVectors H 3 ∈ (fderiv ℝ (annulusMap H crossingTime) (annulusSecond H)).range) := by
  have hp : annulusFirst H ≠ 0 := norm_pos_iff.mp (by rw [annulusFirst_norm]; norm_num)
  have hq : annulusSecond H ≠ 0 := norm_pos_iff.mp (by rw [annulusSecond_norm]; norm_num)
  have hf : ContDiff ℝ ∞ (fun s => (3 / 4 : ℝ) • circlePoint (H.firstCurve s)) :=
    (KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_contMDiff.comp H.firstCurve_smooth).contDiff.const_smul _
  have hg : ContDiff ℝ ∞ (fun s => (3 / 4 : ℝ) • circlePoint (H.secondCurve s)) :=
    (KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_contMDiff.comp H.secondCurve_smooth).contDiff.const_smul _
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact curve_deriv_mem_annulus_range H crossingTime_smooth
      ((hasDerivAt_id (3 / 4 : ℝ)).smul_const (circlePoint H.first)).differentiableAt hp rfl
      (annulusEventVectors_first_time H)
  · exact curve_deriv_mem_annulus_range H crossingTime_smooth
      (hf.differentiable (by simp) 0) hp (by simp [annulusFirst, H.firstCurve_zero])
      (annulusEventVectors_first_curve H)
  · exact curve_deriv_mem_annulus_range H crossingTime_smooth
      ((hasDerivAt_id (3 / 4 : ℝ)).smul_const (circlePoint H.second)).differentiableAt hq rfl
      (annulusEventVectors_second_time H)
  · exact curve_deriv_mem_annulus_range H crossingTime_smooth
      (hg.differentiable (by simp) 0) hq (by simp [annulusSecond, H.secondCurve_zero])
      (annulusEventVectors_second_curve H)

/-- The actual two Euclidean annulus tangent planes span ℝ⁴ at their double image. -/
theorem annulusMap_event_range_sup_eq_top (H : CrossingHomotopy K L) :
    (fderiv ℝ (annulusMap H crossingTime) (annulusFirst H)).range ⊔
      (fderiv ℝ (annulusMap H crossingTime) (annulusSecond H)).range = ⊤ := by
  have hspan : Submodule.span ℝ (Set.range (annulusEventVectors H)) = ⊤ :=
    (annulusEventVectors_linearIndependent H).span_eq_top_of_card_eq_finrank (by simp)
  apply top_unique
  rw [← hspan]
  apply Submodule.span_le.mpr
  rintro x ⟨i, rfl⟩
  obtain ⟨h0, h1, h2, h3⟩ := annulusEventVectors_mem_ranges H
  fin_cases i
  · exact Submodule.mem_sup_left h0
  · exact Submodule.mem_sup_left h1
  · exact Submodule.mem_sup_right h2
  · exact Submodule.mem_sup_right h3

/-- Actual transversality of every distinct coincident Euclidean annulus pair. -/
theorem annulusMap_transverse (H : CrossingHomotopy K L) (p q : E2)
    (hpq : p ≠ q) (heq : annulusMap H crossingTime p = annulusMap H crossingTime q) :
    doublePointDeterminant (annulusMap H crossingTime) p q ≠ 0 := by
  have hfirst := KnotHolonomy.Geometry.DoublePointTransversality.doublePointDeterminant_ne_zero_of_range_sup_eq_top
    (annulusMap H crossingTime) (annulusFirst H) (annulusSecond H) (annulusMap_event_range_sup_eq_top H)
  rcases (annulusMap_eq_iff H p q).mp heq with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (hpq h).elim
  · exact hfirst
  · intro hz
    apply hfirst
    rw [doublePointDeterminant_swap _ (annulusFirst H) (annulusSecond H)]
    exact hz

/-- Equality of actual differentials on both sheets preserves the literal shared determinant. -/
theorem doublePointDeterminant_eq_of_fderiv_eq {f g : E2 → E4} (p q : E2)
    (hp : fderiv ℝ f p = fderiv ℝ g p) (hq : fderiv ℝ f q = fderiv ℝ g q) :
    doublePointDeterminant f p q = doublePointDeterminant g p q := by
  unfold doublePointDeterminant
  congr 1
  ext i j
  simp only [doublePointMatrix, hp, hq]

/-- Every actual distinct coincident pair of the attached map is transverse. -/
theorem attachedMap_transverse (D : ImmersedDisk K) (H : CrossingHomotopy K L) (p q : E2)
    (hpq : p ≠ q) (heq : attachedMap D H p = attachedMap D H q) :
    doublePointDeterminant (attachedMap D H) p q ≠ 0 := by
  by_cases hi : ‖p‖ < (1 / 2 : ℝ)
  · have hqi := (attachedMap_same_region D H p q heq).mp hi
    rw [doublePointDeterminant_eq_of_fderiv_eq p q
      (attachedMap_eventually_rescaled_of_lt D H hi).fderiv_eq
      (attachedMap_eventually_rescaled_of_lt D H hqi).fderiv_eq]
    rw [attachedMap_eq_rescaled D H hi.le, attachedMap_eq_rescaled D H hqi.le] at heq
    exact rescaledDiskMap_transverse D (by norm_num) p q
      (by simpa [smallInteriorDisk, Metric.mem_ball, dist_zero_right] using hi)
      (by simpa [smallInteriorDisk, Metric.mem_ball, dist_zero_right] using hqi) hpq heq
  · have hqi : (1 / 2 : ℝ) ≤ ‖q‖ := not_lt.mp
      (fun h => hi ((attachedMap_same_region D H p q heq).mpr h))
    rw [attachedMap_eq_annulus D H (not_lt.mp hi), attachedMap_eq_annulus D H hqi] at heq
    have hn : ‖p‖ = 3 / 4 ∧ ‖q‖ = 3 / 4 := by
      rcases (annulusMap_eq_iff H p q).mp heq with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hpq h).elim
      · exact ⟨annulusFirst_norm H, annulusSecond_norm H⟩
      · exact ⟨annulusSecond_norm H, annulusFirst_norm H⟩
    have hpgt : (1 / 2 : ℝ) < ‖p‖ := by rw [hn.1]; norm_num
    have hqgt : (1 / 2 : ℝ) < ‖q‖ := by rw [hn.2]; norm_num
    rw [doublePointDeterminant_eq_of_fderiv_eq p q
      (attachedMap_eventually_annulus_of_gt D H hpgt).fderiv_eq
      (attachedMap_eventually_annulus_of_gt D H hqgt).fderiv_eq]
    exact annulusMap_transverse H p q hpq heq

/-- A genuinely constructed collared immersed disk after one actual crossing event. -/
def attachedDisk (D : ImmersedDisk K) (H : CrossingHomotopy K L) : ImmersedDisk L where
  map := attachedMap D H
  smooth := attachedMap_smooth D H
  regular := fun p _ => attachedMap_fderiv_injective D H p
  interior_mem := attachedMap_interior_norm_lt_one D H
  collarWidth := 1 / 8
  collarWidth_pos := by norm_num
  collarWidth_lt_one := by norm_num
  collar_eq := by
    intro ρ hρ z
    apply attachedMap_outer_collar D H ρ _ z
    norm_num at hρ ⊢
    exact hρ
  noTriple := fun p _ q _ r _ hpq hpr => attachedMap_noTriple D H p q r hpq hpr
  transverse := fun p _ q _ hpq heq => attachedMap_transverse D H p q hpq heq
  finiteDoubleImages := attachedMap_doubleImages_finite D H

/-- The constructed actual disk adds exactly one actual double image. -/
theorem attachedDisk_totalDoublePointCount (D : ImmersedDisk K) (H : CrossingHomotopy K L) :
    totalDoublePointCount (attachedDisk D H) = totalDoublePointCount D + 1 :=
  attachedMap_doubleImages_ncard D H

/-- The concrete one-crossing step available for the final unknotting-number bound. -/
theorem exists_disk_after_crossing (D : ImmersedDisk K) (H : CrossingHomotopy K L) :
    ∃ D' : ImmersedDisk L, totalDoublePointCount D' = totalDoublePointCount D + 1 :=
  ⟨attachedDisk D H, attachedDisk_totalDoublePointCount D H⟩

end KnotHolonomy.Geometry.CollaredCrossingAttachment










