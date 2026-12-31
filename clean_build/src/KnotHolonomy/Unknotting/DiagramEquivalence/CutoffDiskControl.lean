import KnotHolonomy.Unknotting.DiagramEquivalence.UniformCutoffMotions

/-!
# Actual cutoff inverse control on the whole fixed model disk

One compact rectangle contains the full closed raw attachment arcs and all
explicit vertical inverse images of the fixed disk. A single actual joint
ambient family realizes the forward map there. Its genuine bijectivity then
identifies its inverse on every disk point.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.CutoffDiskControl
open PlanarMovieJets Reidemeister UniformCutoffMotions

/-- An explicit compact rectangle for both generators, including the whole
raw parabola arcs and every vertical inverse image of the model disk. -/
def controlRectangle : Set Plane := Set.pi univ (fun _ : Fin 2 => Icc (-200 : ℝ) 200)

theorem controlRectangle_isCompact : IsCompact controlRectangle :=
  isCompact_univ_pi (fun _ => isCompact_Icc)

theorem mem_controlRectangle_of_abs (z : Plane) (hz : ∀ i, |z i| ≤ 200) :
    z ∈ controlRectangle := fun i _ => abs_le.mp (hz i)

/-- Uniform positive lower and upper bounds for the genuine RIII unit. -/
theorem riii_unit_bounds (τ : ℝ) (ht : τ ∈ cutoffInterval) (x : ℝ) :
    (1/2 : ℝ) ≤ TripleCutoffMotion.cutoffUnit τ x ∧ TripleCutoffMotion.cutoffUnit τ x ≤ 2 := by
  by_cases hx : |x| ≤ 1
  · rw [TripleCutoffMotion.cutoffUnit_one τ hx]
    constructor <;> norm_num
  · have hx' : 1 < |x| := lt_of_not_ge hx
    have hτ : |τ| ≤ 1/4 := abs_le.mpr ht
    have hb : |τ*cutoff x| ≤ (1/4 : ℝ) := by
      rw [abs_mul,abs_of_nonneg (cutoff_nonneg x)]
      calc |τ| * cutoff x ≤ (1/4 : ℝ)*cutoff x := mul_le_mul_of_nonneg_right hτ (cutoff_nonneg x)
           _ ≤ 1/4 := by nlinarith [cutoff_le_one x]
    obtain ⟨hτlo,hτhi⟩ := abs_le.mp hτ
    obtain ⟨hblo,hbhi⟩ := abs_le.mp hb
    rcases lt_abs.mp hx' with hxpos | hxneg
    · have hd : 0 < x+τ := by linarith
      rw [TripleCutoffMotion.cutoffUnit_eq_ratio hd.ne']
      constructor
      · apply (le_div_iff₀ hd).mpr
        linarith
      · apply (div_le_iff₀ hd).mpr
        linarith
    · have hd : x+τ < 0 := by linarith
      rw [TripleCutoffMotion.cutoffUnit_eq_ratio hd.ne]
      constructor
      · apply (le_div_iff_of_neg hd).mpr
        linarith
      · apply (div_le_iff_of_neg hd).mpr
        linarith

/-- Uniform positive lower and upper bounds for the genuine RII unit. -/
theorem rii_unit_bounds (τ : ℝ) (ht : τ ∈ cutoffInterval) (x : ℝ) :
    (1/2 : ℝ) ≤ TangencyMoveLocalization.cutoffUnit τ x ∧ TangencyMoveLocalization.cutoffUnit τ x ≤ 2 := by
  by_cases hx : |x| ≤ 1
  · rw [TangencyMoveLocalization.cutoffUnit_one hx]
    constructor <;> norm_num
  · have hx2 : (1 : ℝ) ≤ x^2 := by nlinarith [sq_abs x,lt_of_not_ge hx]
    have hd : 0 < x^2-τ := TangencyMoveLocalization.cutoff_denominator_pos ht.2 (lt_of_not_ge hx).le
    have hτ : |τ| ≤ 1/4 := abs_le.mpr ht
    have hb : |τ*cutoff x| ≤ (1/4 : ℝ) := by
      rw [abs_mul,abs_of_nonneg (cutoff_nonneg x)]
      calc |τ| * cutoff x ≤ (1/4 : ℝ)*cutoff x := mul_le_mul_of_nonneg_right hτ (cutoff_nonneg x)
           _ ≤ 1/4 := by nlinarith [cutoff_le_one x]
    obtain ⟨hτlo,hτhi⟩ := abs_le.mp hτ
    obtain ⟨hblo,hbhi⟩ := abs_le.mp hb
    have he : TangencyMoveLocalization.cutoffUnit τ x = (x^2-τ*cutoff x)/(x^2-τ) := by
      unfold TangencyMoveLocalization.cutoffUnit
      field_simp [hd.ne']
      ring
    rw [he]
    constructor
    · apply (le_div_iff₀ hd).mpr
      linarith
    · apply (div_le_iff₀ hd).mpr
      linarith

/-- Every point of the actual Euclidean model disk has both coordinates
strictly smaller than five in absolute value. -/
theorem modelDisk_coordinate_bounds (z : Plane) (hz : z ∈ modelDisk) : ∀ i, |z i| < 5 := by
  change z 0^2+z 1^2 < 25 at hz
  intro i
  fin_cases i
  · change |z 0| < 5
    apply abs_lt.mpr
    constructor <;> nlinarith [sq_nonneg (z 0),sq_nonneg (z 1),sq_nonneg (z 0-5),sq_nonneg (z 0+5)]
  · change |z 1| < 5
    apply abs_lt.mpr
    constructor <;> nlinarith [sq_nonneg (z 0),sq_nonneg (z 1),sq_nonneg (z 1-5),sq_nonneg (z 1+5)]

/-- The explicit actual vertical inverse formula. -/
def inversePoint (v : ℝ × ℝ → ℝ) (τ : ℝ) (z : Plane) : Plane := ![z 0,z 1/v (τ,z 0)]

theorem inversePoint_bounds (v : ℝ × ℝ → ℝ) (τ : ℝ) (z : Plane)
    (hz : z ∈ modelDisk) (hlower : (1/2 : ℝ) ≤ v (τ,z 0)) :
    |inversePoint v τ z 0| < 5 ∧ |inversePoint v τ z 1| < 10 := by
  have hcoord := modelDisk_coordinate_bounds z hz
  have hv : 0 < v (τ,z 0) := by linarith
  refine ⟨hcoord 0,?_⟩
  change |z 1/v (τ,z 0)| < 10
  rw [abs_div,abs_of_pos hv]
  apply (div_lt_iff₀ hv).mpr
  linarith [hcoord 1]

theorem inversePoint_mem_rectangle (v : ℝ × ℝ → ℝ) (τ : ℝ) (z : Plane)
    (hz : z ∈ modelDisk) (hlower : (1/2 : ℝ) ≤ v (τ,z 0)) : inversePoint v τ z ∈ controlRectangle := by
  have hb := inversePoint_bounds v τ z hz hlower
  apply mem_controlRectangle_of_abs
  intro i
  fin_cases i
  · change |inversePoint v τ z 0| ≤ 200
    linarith [hb.1]
  · change |inversePoint v τ z 1| ≤ 200
    linarith [hb.2]

/-- All actual closed raw RII attachment arcs lie in the explicit rectangle
for every fixed model time. -/
theorem rii_raw_mem_rectangle (τ : ℝ) (ht : τ ∈ cutoffInterval) (i : Fin 2)
    (s : ℝ) (hs : s ∈ Icc (-10 : ℝ) 10) :
    TangencyMoveLocalization.uncutModel τ i s ∈ controlRectangle := by
  apply mem_controlRectangle_of_abs
  intro j
  have hs2 : s^2 ≤ 100 := by
    have hh := (sq_le_sq₀ (abs_nonneg s) (by norm_num : (0 : ℝ) ≤ 10)).mpr (abs_le.mpr hs)
    norm_num [sq_abs] at hh
    exact hh
  fin_cases i <;> fin_cases j <;> norm_num [TangencyMoveLocalization.uncutModel] <;>
    apply abs_le.mpr <;> constructor <;> nlinarith [ht.1,ht.2,hs.1,hs.2,sq_nonneg s]

/-- All actual closed raw RIII attachment arcs lie in the explicit rectangle
for every fixed model time. -/
theorem riii_raw_mem_rectangle (τ : ℝ) (ht : τ ∈ cutoffInterval) (i : Fin 3)
    (s : ℝ) (hs : s ∈ Icc (-10 : ℝ) 10) :
    TripleCutoffMotion.uncutModel τ i s ∈ controlRectangle := by
  apply mem_controlRectangle_of_abs
  intro j
  fin_cases i <;> fin_cases j <;> norm_num [TripleCutoffMotion.uncutModel] <;>
    apply abs_le.mpr <;> constructor <;> linarith [ht.1,ht.2,hs.1,hs.2]

/-- Realizing the actual forward vertical map on the explicit rectangle
also proves the actual inverse formula on the WHOLE model disk. -/
theorem exists_vertical_rectangle_disk_control (v : ℝ × ℝ → ℝ)
    (hv : ContDiffOn ℝ ∞ v (timeBand ×ˢ univ)) (hp : ∀ t ∈ timeBand, ∀ x, 0 < v (t,x))
    (hz : ∀ x, v (0,x) = 1) (hlower : ∀ τ ∈ cutoffInterval, ∀ x, (1/2 : ℝ) ≤ v (τ,x)) :
    ∃ (ρ : ℝ → Plane ≃ₘ[ℝ] Plane) (L : Set Plane),
      IsCompact L ∧
      ContDiff ℝ ∞ (fun p : ℝ × Plane => ρ p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × Plane => (ρ p.1).symm p.2) ∧
      (∀ x, ρ 0 x = x) ∧ (∀ t x, x ∉ L → ρ t x = x) ∧
      (∀ τ ∈ cutoffInterval, ∀ z ∈ controlRectangle, ρ τ z = ![z 0,v (τ,z 0)*z 1]) ∧
      (∀ τ ∈ cutoffInterval, ∀ z ∈ modelDisk,
        (ρ τ).symm z = inversePoint v τ z ∧ (ρ τ).symm z ∈ controlRectangle ∧
        |(ρ τ).symm z 0| < 5 ∧ |(ρ τ).symm z 1| < 10) ∧
      ∀ t, ∃ Φ : TauCeti.Diffeotopy 𝓘(ℝ, Plane) ∞ Plane,
        (∀ s : unitInterval, ∀ x, x ∉ L → Φ (s,x) = x) ∧ ∀ x, Φ.final x = ρ t x := by
  obtain ⟨ρ,L,hL,hs,hi,hzero,hfix,hmove,hpath⟩ := exists_uniform_vertical_motion v hv hp hz
    controlRectangle controlRectangle_isCompact
  refine ⟨ρ,L,hL,hs,hi,hzero,hfix,hmove,?_,hpath⟩
  intro τ ht z hzk
  let w := inversePoint v τ z
  have hlow := hlower τ ht (z 0)
  have hvpos : 0 < v (τ,z 0) := by linarith
  have hw : w ∈ controlRectangle := inversePoint_mem_rectangle v τ z hzk hlow
  have hscale : ![w 0,v (τ,w 0)*w 1] = z := by
    ext i
    fin_cases i
    · rfl
    · change v (τ,z 0)*(z 1/v (τ,z 0)) = z 1
      exact mul_div_cancel₀ _ hvpos.ne'
  have hforward : ρ τ w = z := (hmove τ ht w hw).trans hscale
  have hinverse : (ρ τ).symm z = w := by
    calc (ρ τ).symm z = (ρ τ).symm (ρ τ w) := congrArg (ρ τ).symm hforward.symm
         _ = w := (ρ τ).symm_apply_apply w
  have hbounds := inversePoint_bounds v τ z hzk hlow
  rw [hinverse]
  exact ⟨rfl,hw,hbounds.1,hbounds.2⟩


/-- Actual inverse control bounds the complete preimage of the whole model
disk, rather than only the model branch images. -/
theorem preimage_modelDisk_subset_rectangle (ρ : Plane ≃ₘ[ℝ] Plane)
    (hinverse : ∀ z ∈ modelDisk, ρ.symm z ∈ controlRectangle) :
    ρ ⁻¹' modelDisk ⊆ controlRectangle := by
  intro x hx
  have h := hinverse (ρ x) hx
  simpa only [ρ.symm_apply_apply] using h

/-- One joint actual RII family controls all raw closed arcs AND the inverse
of EVERY point in the fixed disk, with explicit bounded preimage. -/
theorem exists_uniform_rii_cutoff_disk_control :
    ∃ (ρ : ℝ → Plane ≃ₘ[ℝ] Plane) (L : Set Plane),
      IsCompact L ∧
      ContDiff ℝ ∞ (fun p : ℝ × Plane => ρ p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × Plane => (ρ p.1).symm p.2) ∧
      (∀ x, ρ 0 x = x) ∧ (∀ t x, x ∉ L → ρ t x = x) ∧
      (∀ τ ∈ cutoffInterval, ∀ (i : Fin 2) s, s ∈ Icc (-10 : ℝ) 10 →
        ρ τ (TangencyMoveLocalization.uncutModel τ i s) = riiTemplate τ i s) ∧
      (∀ τ ∈ cutoffInterval, ∀ z ∈ modelDisk,
        (ρ τ).symm z = ![z 0,z 1/TangencyMoveLocalization.cutoffUnit τ (z 0)] ∧
        (ρ τ).symm z ∈ controlRectangle ∧ |(ρ τ).symm z 0| < 5 ∧ |(ρ τ).symm z 1| < 10) ∧
      (∀ τ ∈ cutoffInterval, (ρ τ) ⁻¹' modelDisk ⊆ controlRectangle) ∧
      ∀ t, ∃ Φ : TauCeti.Diffeotopy 𝓘(ℝ, Plane) ∞ Plane,
        (∀ s : unitInterval, ∀ x, x ∉ L → Φ (s,x) = x) ∧ ∀ x, Φ.final x = ρ t x := by
  let v : ℝ × ℝ → ℝ := fun p => TangencyMoveLocalization.cutoffUnit p.1 p.2
  have hv : ContDiffOn ℝ ∞ v (timeBand ×ˢ univ) :=
    fun p hp => (rii_unit_contDiffAt (abs_lt.mpr hp.1)).contDiffWithinAt
  have hp : ∀ t ∈ timeBand, ∀ x, 0 < v (t,x) :=
    fun t ht x => rii_unit_pos t x (abs_lt.mpr ht)
  have hz : ∀ x, v (0,x) = 1 := by intro x; simp [v,TangencyMoveLocalization.cutoffUnit]
  have hlower : ∀ τ ∈ cutoffInterval, ∀ x, (1/2 : ℝ) ≤ v (τ,x) :=
    fun τ ht x => (rii_unit_bounds τ ht x).1
  obtain ⟨ρ,L,hL,hs,hi,hzero,hfix,hmove,hinverse,hpath⟩ :=
    exists_vertical_rectangle_disk_control v hv hp hz hlower
  refine ⟨ρ,L,hL,hs,hi,hzero,hfix,?_,hinverse,?_,hpath⟩
  · intro τ ht i s hs
    have hm := hmove τ ht _ (rii_raw_mem_rectangle τ ht i s hs)
    exact hm.trans (TangencyMoveLocalization.cutoff_scale_model τ ht.2 i s)
  · intro τ ht
    exact preimage_modelDisk_subset_rectangle (ρ τ) (fun z hz => (hinverse τ ht z hz).2.1)

/-- One joint actual RIII family controls all three raw closed arcs AND the
inverse of EVERY point in the fixed disk, with explicit bounded preimage. -/
theorem exists_uniform_riii_cutoff_disk_control :
    ∃ (ρ : ℝ → Plane ≃ₘ[ℝ] Plane) (L : Set Plane),
      IsCompact L ∧
      ContDiff ℝ ∞ (fun p : ℝ × Plane => ρ p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × Plane => (ρ p.1).symm p.2) ∧
      (∀ x, ρ 0 x = x) ∧ (∀ t x, x ∉ L → ρ t x = x) ∧
      (∀ τ ∈ cutoffInterval, ∀ (i : Fin 3) s, s ∈ Icc (-10 : ℝ) 10 →
        ρ τ (TripleCutoffMotion.uncutModel τ i s) = riiiTemplate τ i s) ∧
      (∀ τ ∈ cutoffInterval, ∀ z ∈ modelDisk,
        (ρ τ).symm z = ![z 0,z 1/TripleCutoffMotion.cutoffUnit τ (z 0)] ∧
        (ρ τ).symm z ∈ controlRectangle ∧ |(ρ τ).symm z 0| < 5 ∧ |(ρ τ).symm z 1| < 10) ∧
      (∀ τ ∈ cutoffInterval, (ρ τ) ⁻¹' modelDisk ⊆ controlRectangle) ∧
      ∀ t, ∃ Φ : TauCeti.Diffeotopy 𝓘(ℝ, Plane) ∞ Plane,
        (∀ s : unitInterval, ∀ x, x ∉ L → Φ (s,x) = x) ∧ ∀ x, Φ.final x = ρ t x := by
  let v : ℝ × ℝ → ℝ := fun p => TripleCutoffMotion.cutoffUnit p.1 p.2
  have hv : ContDiffOn ℝ ∞ v (timeBand ×ˢ univ) :=
    fun p hp => (riii_unit_contDiffAt (abs_lt.mpr hp.1)).contDiffWithinAt
  have hp : ∀ t ∈ timeBand, ∀ x, 0 < v (t,x) :=
    fun t ht x => riii_unit_pos t x (abs_lt.mpr ht)
  have hz : ∀ x, v (0,x) = 1 := by intro x; simp [v,TripleCutoffMotion.cutoffUnit]
  have hlower : ∀ τ ∈ cutoffInterval, ∀ x, (1/2 : ℝ) ≤ v (τ,x) :=
    fun τ ht x => (riii_unit_bounds τ ht x).1
  obtain ⟨ρ,L,hL,hs,hi,hzero,hfix,hmove,hinverse,hpath⟩ :=
    exists_vertical_rectangle_disk_control v hv hp hz hlower
  refine ⟨ρ,L,hL,hs,hi,hzero,hfix,?_,hinverse,?_,hpath⟩
  · intro τ ht i s hs
    have hm := hmove τ ht _ (riii_raw_mem_rectangle τ ht i s hs)
    exact hm.trans (TripleCutoffMotion.cutoff_scale_model τ (abs_le.mpr ht) i s)
  · intro τ ht
    exact preimage_modelDisk_subset_rectangle (ρ τ) (fun z hz => (hinverse τ ht z hz).2.1)
end KnotHolonomy.Unknotting.DiagramEquivalence.CutoffDiskControl


