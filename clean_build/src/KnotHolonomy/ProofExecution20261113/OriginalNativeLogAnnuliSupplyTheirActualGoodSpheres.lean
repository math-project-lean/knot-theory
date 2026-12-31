import KnotHolonomy.Dots.Development.SphereIntegration.NativeMeasure
import Mathlib.MeasureTheory.Function.JacobianOneDim

noncomputable section

open Set Function MeasureTheory
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SphereIntegration
open scoped ENNReal NNReal Pointwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeLogAnnuliSupplyTheirActualGoodSpheres

def ExpectedWholeB2725 : Prop :=
  ∀ (center : E4) (density : E4 → ℝ≥0∞), Measurable density →
    let sphereMass := fun r : ℝ =>
      ∫⁻ p : S3, density (center + r • (p : E4)) ∂sphereSurfaceMeasure
    let annulus := fun a b : ℝ => {x : E4 | ‖x - center‖ ∈ Ioo (Real.exp a) (Real.exp b)}
    Measurable sphereMass ∧
    (∀ a b : ℝ, a < b →
      (∫⁻ x in annulus a b, density x) =
        ∫⁻ s in Ioo a b, ENNReal.ofReal ((Real.exp s) ^ 4) * sphereMass (Real.exp s)) ∧
    ∀ (a : ℝ) (N : ℕ) (δ C : ℝ≥0) (trace : ℝ × S3 → ℝ≥0∞),
      Measurable trace →
      (∀ s : ℝ, ∀ p : S3, trace (s,p) ≤
        (C : ℝ≥0∞) * ENNReal.ofReal ((Real.exp s) ^ 4) *
          density (center + Real.exp s • (p : E4))) →
      (∀ j : Fin N, (∫⁻ x in annulus (a + (j.val : ℝ)) (a + (j.val : ℝ) + 1), density x) ≤ δ) →
      let slice := fun s : ℝ => ∫⁻ p : S3, trace (s,p) ∂sphereSurfaceMeasure
      Measurable slice ∧
      (∀ j : Fin N,
        (∫⁻ s in Ioo (a + (j.val : ℝ)) (a + (j.val : ℝ) + 1), slice s) ≤
          (C : ℝ≥0∞) * (δ : ℝ≥0∞)) ∧
      ∃ t : Fin N → ℝ,
        (∀ j, t j ∈ Ioo (a + (j.val : ℝ)) (a + (j.val : ℝ) + 1)) ∧
        StrictMono t ∧
        (∀ j, slice (t j) ≤ (C : ℝ≥0∞) * (δ : ℝ≥0∞)) ∧
        (∀ i j, j.val = i.val + 1 →
          1 < Real.exp (t j) / Real.exp (t i) ∧
          Real.exp (t j) / Real.exp (t i) < Real.exp 2)

private theorem native_sphere_mass_measurable
    (center : E4) (density : E4 → ℝ≥0∞) (hDensity : Measurable density) :
    Measurable (fun r : ℝ =>
      ∫⁻ p : S3, density (center + r • (p : E4)) ∂sphereSurfaceMeasure) := by
  apply Measurable.lintegral_prod_right
  change Measurable (fun z : ℝ × S3 => density (center + z.1 • (z.2 : E4)))
  exact hDensity.comp (by fun_prop)

private theorem native_annulus_radial_integral
    (center : E4) (density : E4 → ℝ≥0∞) (hDensity : Measurable density)
    (a b : ℝ) :
    (∫⁻ x in {x : E4 | ‖x - center‖ ∈ Ioo (Real.exp a) (Real.exp b)}, density x) =
      ∫⁻ r in Ioo (Real.exp a) (Real.exp b),
        ENNReal.ofReal (r ^ 3) *
          (∫⁻ p : S3, density (center + r • (p : E4)) ∂sphereSurfaceMeasure) := by
  let mass (r : ℝ) := ∫⁻ p : S3, density (center + r • (p : E4)) ∂sphereSurfaceMeasure
  have hMass : Measurable mass := native_sphere_mass_measurable center density hDensity
  let I := Ioo (Real.exp a) (Real.exp b)
  let punctured : Set E4 := ({0} : Set E4)ᶜ
  let positive : Set ℝ := Ioi 0
  let radii : Set positive := (Subtype.val : positive → ℝ) ⁻¹' I
  let region : Set (S3 × positive) := univ ×ˢ radii
  let originAnnulus : Set E4 := {x | ‖x‖ ∈ I}
  let centeredAnnulus : Set E4 := {x | ‖x - center‖ ∈ I}
  let translate : E4 ≃ₜ E4 := Homeomorph.addLeft center
  let polar := homeomorphUnitSphereProd E4
  let f (z : S3 × positive) := density (center + (z.2 : ℝ) • (z.1 : E4))
  let μ : Measure punctured := (volume : Measure E4).comap Subtype.val
  let ρ : Measure positive := Measure.volumeIoiPow 3
  have hSetCentered : MeasurableSet centeredAnnulus :=
    (continuous_id.sub continuous_const).norm.measurable measurableSet_Ioo
  have hTranslate : MeasurePreserving translate (volume : Measure E4) volume :=
    measurePreserving_add_left volume center
  have hTranslatePreimage : translate ⁻¹' centeredAnnulus = originAnnulus := by
    ext x
    change ‖center + x - center‖ ∈ I ↔ ‖x‖ ∈ I
    simp
  have hPunctured : MeasurableSet punctured := (measurableSet_singleton (0 : E4)).compl
  have hRadii : MeasurableSet radii := measurable_subtype_coe measurableSet_Ioo
  have hRegion : MeasurableSet region := MeasurableSet.univ.prod hRadii
  have hOrigin : (Subtype.val : punctured → E4) '' (polar ⁻¹' region) = originAnnulus := by
    ext x
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hr : ((polar x).2 : ℝ) ∈ I := hx.2
      change ‖(x : E4)‖ ∈ I
      simpa only [polar, homeomorphUnitSphereProd_apply_snd_coe] using hr
    · intro hx
      have hr : ‖x‖ ∈ I := hx
      have hne : x ≠ 0 := norm_pos_iff.mp ((Real.exp_pos a).trans hr.1)
      let y : punctured := ⟨x, by simpa [punctured] using hne⟩
      refine ⟨y, ⟨mem_univ _, ?_⟩, rfl⟩
      change ((polar y).2 : ℝ) ∈ I
      simpa only [polar, homeomorphUnitSphereProd_apply_snd_coe] using hr
  have hDim : Module.finrank ℝ E4 - 1 = 3 := by simp [E4]
  have hPolar : MeasurePreserving polar μ (sphereSurfaceMeasure.prod ρ) := by
    have h := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure E4)
    rw [← sphereSurfaceMeasure_eq_toSphere, hDim] at h
    exact h
  have hf : Measurable f := hDensity.comp (by fun_prop)
  have hPull (x : punctured) : f (polar x) = density (center + (x : E4)) := by
    change density (center + ((polar x).2 : ℝ) • ((polar x).1 : E4)) = _
    rw [← homeomorphUnitSphereProd_symm_apply_coe (E := E4) (polar x)]
    change density (center + ((polar.symm (polar x) : punctured) : E4)) = _
    rw [polar.symm_apply_apply]
  have hImage : (Subtype.val : positive → ℝ) '' radii = I := by
    ext r
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact hr
    · intro hr
      exact ⟨⟨r, (Real.exp_pos a).trans hr.1⟩, hr, rfl⟩
  have hCube : Measurable (fun r : positive => ENNReal.ofReal ((r : ℝ) ^ 3)) := by fun_prop
  have hRadiusMass : Measurable (fun r : positive => mass r) :=
    hMass.comp measurable_subtype_coe
  change (∫⁻ x in centeredAnnulus, density x) =
    ∫⁻ r in I, ENNReal.ofReal (r ^ 3) * mass r
  calc
    (∫⁻ x in centeredAnnulus, density x) =
        ∫⁻ x in originAnnulus, density (center + x) := by
      have h := (hTranslate.setLIntegral_comp_preimage hSetCentered hDensity).symm
      rw [hTranslatePreimage] at h
      exact h
    _ = ∫⁻ x in polar ⁻¹' region, density (center + (x : E4)) ∂μ := by
      rw [show μ = (volume : Measure E4).comap (Subtype.val : punctured → E4) from rfl]
      rw [setLIntegral_subtype hPunctured (polar ⁻¹' region) (fun x => density (center + x)), hOrigin]
    _ = ∫⁻ z in region, f z ∂sphereSurfaceMeasure.prod ρ := by
      rw [← hPolar.setLIntegral_comp_preimage hRegion hf]
      exact lintegral_congr fun x => (hPull x).symm
    _ = ∫⁻ r in radii, mass r ∂ρ := by
      rw [show region = univ ×ˢ radii from rfl, setLIntegral_prod_symm f hf.aemeasurable]
      simp only [Measure.restrict_univ, f, mass]
    _ = ∫⁻ r in I, ENNReal.ofReal (r ^ 3) * mass r := by
      rw [show ρ = Measure.volumeIoiPow 3 from rfl, Measure.volumeIoiPow,
        setLIntegral_withDensity_eq_setLIntegral_mul _ hCube hRadiusMass hRadii]
      change (∫⁻ r in radii, (fun t : ℝ => ENNReal.ofReal (t ^ 3) * mass t) r
        ∂(volume : Measure ℝ).comap (Subtype.val : positive → ℝ)) = _
      rw [setLIntegral_subtype measurableSet_Ioi radii
        (fun t : ℝ => ENNReal.ofReal (t ^ 3) * mass t), hImage]

private theorem native_unit_log_cell_has_bounded_slice
    (slice : ℝ → ℝ≥0∞) (hSlice : Measurable slice) (a : ℝ) (B : ℝ≥0∞) (hB : B ≠ ⊤)
    (hInt : (∫⁻ s in Ioo a (a + 1), slice s) ≤ B) :
    ∃ s ∈ Ioo a (a + 1), slice s ≤ B := by
  by_contra! hBad
  let cell := Ioo a (a + 1)
  let μ := (volume : Measure ℝ).restrict cell
  have hVol : volume cell = (1 : ℝ≥0∞) := by simp [cell, Real.volume_Ioo]
  have hμ : μ cell ≠ 0 := by
    rw [show μ cell = volume cell from Measure.restrict_apply_self (volume : Measure ℝ) cell, hVol]
    exact one_ne_zero
  have hConst : (∫⁻ _ : ℝ, B ∂μ) = B := by
    rw [lintegral_const, show μ univ = volume cell from Measure.restrict_apply_univ cell, hVol, mul_one]
  have hStrict : ∀ᵐ s ∂μ, B < slice s :=
    (ae_restrict_mem measurableSet_Ioo).mono (fun s hs => hBad s hs)
  have hLt := lintegral_strict_mono_of_ae_le_of_ae_lt_on
    (μ := μ) (s := cell) (f := fun _ : ℝ => B) (g := slice)
    hSlice.aemeasurable (hConst.trans_ne hB) (hStrict.mono fun _ hs => hs.le) hμ
    (hStrict.mono fun _ hs _ => hs)
  rw [hConst] at hLt
  exact (not_lt_of_ge hInt) hLt

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem the_same_native_log_annuli_supply_their_actual_good_spheres :
    ExpectedWholeB2725 := by
  intro center density hDensity sphereMass annulus
  have hSphereMass : Measurable sphereMass := native_sphere_mass_measurable center density hDensity
  have hLog (a b : ℝ) (_hab : a < b) :
      (∫⁻ x in annulus a b, density x) =
        ∫⁻ s in Ioo a b, ENNReal.ofReal ((Real.exp s) ^ 4) * sphereMass (Real.exp s) := by
    let g := fun r : ℝ => ENNReal.ofReal (r ^ 3) * sphereMass r
    have hExp := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioo a b) (f := Real.exp) (f' := Real.exp)
      measurableSet_Ioo (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
      Real.exp_injective.injOn g
    rw [Real.image_exp_Ioo a b] at hExp
    calc
      (∫⁻ x in annulus a b, density x) =
          ∫⁻ r in Ioo (Real.exp a) (Real.exp b), g r :=
        native_annulus_radial_integral center density hDensity a b
      _ = ∫⁻ s in Ioo a b, ENNReal.ofReal (|Real.exp s|) * g (Real.exp s) := hExp
      _ = ∫⁻ s in Ioo a b, ENNReal.ofReal ((Real.exp s) ^ 4) * sphereMass (Real.exp s) := by
        apply setLIntegral_congr_fun measurableSet_Ioo
        intro s _
        change ENNReal.ofReal (|Real.exp s|) *
            (ENNReal.ofReal ((Real.exp s) ^ 3) * sphereMass (Real.exp s)) =
          ENNReal.ofReal ((Real.exp s) ^ 4) * sphereMass (Real.exp s)
        rw [abs_of_pos (Real.exp_pos s), ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos s).le,
          ← pow_succ']
  refine ⟨hSphereMass, hLog, ?_⟩
  intro a N δ C trace hTrace hComparison hAnnulus slice
  have hSlice : Measurable slice := hTrace.lintegral_prod_right'
  let weight (s : ℝ) := ENNReal.ofReal ((Real.exp s) ^ 4) * sphereMass (Real.exp s)
  have hWeight : Measurable weight := by
    have hComp : Measurable (fun s => sphereMass (Real.exp s)) :=
      hSphereMass.comp Real.continuous_exp.measurable
    exact (by fun_prop : Measurable (fun s : ℝ => ENNReal.ofReal ((Real.exp s) ^ 4))).mul hComp
  have hPoint (s : ℝ) : slice s ≤ (C : ℝ≥0∞) * weight s := by
    have hSphere : Measurable (fun p : S3 => density (center + Real.exp s • (p : E4))) :=
      hDensity.comp (by fun_prop)
    calc
      slice s ≤ ∫⁻ p : S3, ((C : ℝ≥0∞) * ENNReal.ofReal ((Real.exp s) ^ 4)) *
          density (center + Real.exp s • (p : E4)) ∂sphereSurfaceMeasure :=
        lintegral_mono (hComparison s)
      _ = (C : ℝ≥0∞) * weight s := by
        rw [lintegral_const_mul _ hSphere]
        exact mul_assoc _ _ _
  let cell (j : Fin N) := Ioo (a + (j.val : ℝ)) (a + (j.val : ℝ) + 1)
  have hCell (j : Fin N) :
      (∫⁻ s in cell j, slice s) ≤ (C : ℝ≥0∞) * (δ : ℝ≥0∞) := by
    have hInterval : a + (j.val : ℝ) < a + (j.val : ℝ) + 1 := by linarith
    calc
      (∫⁻ s in cell j, slice s) ≤ ∫⁻ s in cell j, (C : ℝ≥0∞) * weight s :=
        lintegral_mono hPoint
      _ = (C : ℝ≥0∞) * (∫⁻ s in cell j, weight s) := lintegral_const_mul _ hWeight
      _ = (C : ℝ≥0∞) * (∫⁻ x in annulus (a + (j.val : ℝ)) (a + (j.val : ℝ) + 1),
            density x) :=
        congrArg ((C : ℝ≥0∞) * ·) (hLog _ _ hInterval).symm
      _ ≤ (C : ℝ≥0∞) * (δ : ℝ≥0∞) := by
        gcongr
        exact hAnnulus j
  have hFinite : (C : ℝ≥0∞) * (δ : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top
  have hGood (j : Fin N) :
      ∃ s ∈ cell j, slice s ≤ (C : ℝ≥0∞) * (δ : ℝ≥0∞) :=
    native_unit_log_cell_has_bounded_slice slice hSlice (a + (j.val : ℝ)) _ hFinite (hCell j)
  choose t htMem htSmall using hGood
  have hMono : StrictMono t := by
    intro i j hij
    have hStep : i.val + 1 ≤ j.val := Nat.succ_le_of_lt hij
    have hCast : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hStep
    calc
      t i < a + (i.val : ℝ) + 1 := (htMem i).2
      _ ≤ a + (j.val : ℝ) := by linarith
      _ < t j := (htMem j).1
  refine ⟨hSlice, hCell, t, htMem, hMono, htSmall, ?_⟩
  intro i j hij
  have hCast : (j.val : ℝ) = (i.val : ℝ) + 1 := by exact_mod_cast hij
  have hOrder : i < j := by exact Nat.lt_of_succ_le (by rw [hij])
  have hGap : t j - t i < 2 := by
    have hLeft := (htMem i).1
    have hRight := (htMem j).2
    linarith
  rw [← Real.exp_sub]
  exact ⟨by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (sub_pos.mpr (hMono hOrder)),
    Real.exp_lt_exp.mpr hGap⟩

end KnotHolonomy.ProofExecution20261113.OriginalNativeLogAnnuliSupplyTheirActualGoodSpheres
