import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereCapsHaveTheirActualCollarJacobian
import KnotHolonomy.ProofExecution20261113.OriginalAdjointCoulombNeumannInverseOnItsActualCompleteSpaces
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian

noncomputable section
open MeasureTheory Set Filter Function Metric WithLp
open scoped ContDiff ENNReal NNReal Topology BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereCapsHaveTheirActualAreaAndVolume

private abbrev X := S4StereographicMetric.E4
private abbrev Y := EuclideanSpace ℝ (Fin 3)
private abbrev UnitSphere := ↥(sphere (0 : X) 1)
private abbrev radiusSpace := ↥(Ioi (0 : ℝ))
private abbrev Rad := Ioo (1 / 2 : ℝ) 1
private abbrev Time := Ioo (0 : ℝ) (1 / 2)
private abbrev radDensity (r : ℝ) : ℝ≥0∞ := ENNReal.ofReal (r ^ 3)
private abbrev radialMass : ℝ≥0∞ := ∫⁻ r in Rad, radDensity r

private def splitCoordinates (i : Fin 4) : X ≃ᵐ ℝ × Y :=
  (((MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) i)).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)))

private theorem splitCoordinates_preserves_volume (i : Fin 4) :
    MeasurePreserving (splitCoordinates i) volume (volume : Measure (ℝ × Y)) := by
  have h₁ := PiLp.volume_preserving_ofLp (Fin 4)
  have h₂ := volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) i
  have h₃ := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (PiLp.volume_preserving_toLp (Fin 3))
  exact h₃.comp (h₂.comp h₁)

private theorem reflected_radial_mass :
    (∫⁻ t in Time, radDensity (1 - t)) = radialMass := by
  have hP := (volume : Measure ℝ).measurePreserving_sub_left 1
  have hPre : (fun t : ℝ => 1 - t) ⁻¹' Rad = Time := by
    ext t
    change ((1 / 2 : ℝ) < 1 - t ∧ 1 - t < 1) ↔ (0 < t ∧ t < 1 / 2)
    constructor
    · rintro ⟨a,b⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨a,b⟩
      exact ⟨by linarith, by linarith⟩
  have hh := hP.setLIntegral_comp_preimage (s := Rad) measurableSet_Ioo
    ((continuous_id.pow 3).measurable.ennreal_ofReal)
  rwa [hPre] at hh

private theorem radial_mass_value : radialMass = ENNReal.ofReal (15 / 64 : ℝ) := by
  let s := (volume : Measure ℝ).restrict Rad
  have hi : Integrable (fun r : ℝ => r ^ 3) s :=
    (continuous_id.pow 3).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hn : 0 ≤ᵐ[s] fun r : ℝ => r ^ 3 := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Rad) measurableSet_Ioo] with r hr
    exact pow_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) hr.1.le) 3
  change (∫⁻ r : ℝ, ENNReal.ofReal (r ^ (3 : ℕ)) ∂s) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn]
  change ENNReal.ofReal (∫ r in Rad, r ^ (3 : ℕ)) = _
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    integral_pow]
  norm_num

private theorem positive_radius_collar_measure :
    Measure.volumeIoiPow 3 ((Subtype.val : radiusSpace → ℝ) ⁻¹' Rad) = radialMass := by
  have hMeas : MeasurableSet ((Subtype.val : radiusSpace → ℝ) ⁻¹' Rad) :=
    measurableSet_Ioo.preimage measurable_subtype_coe
  rw [Measure.volumeIoiPow, withDensity_apply _ hMeas]
  have hImage : Subtype.val '' ((Subtype.val : radiusSpace → ℝ) ⁻¹' Rad) = Rad := by
    ext r
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact hv
    · intro hr
      exact ⟨⟨r, (by norm_num : (0 : ℝ) < 1 / 2).trans hr.1⟩, hr, rfl⟩
  have hEq := setLIntegral_subtype (μ := (volume : Measure ℝ)) (s := Ioi (0 : ℝ))
    measurableSet_Ioi ((Subtype.val : radiusSpace → ℝ) ⁻¹' Rad) (fun r : ℝ => ENNReal.ofReal (r ^ 3))
  rw [hImage] at hEq
  exact hEq

private theorem same_polar_volume (W : Set X) (C : Set UnitSphere) (hC : MeasurableSet C)
    (hW0 : (0 : X) ∉ W)
    (hW : ∀ y : ↥(({0} : Set X)ᶜ),
      y.val ∈ W ↔ (homeomorphUnitSphereProd X y).1 ∈ C ∧
        (homeomorphUnitSphereProd X y).2.val ∈ Rad) :
    (volume : Measure X) W = (volume : Measure X).toSphere C * radialMass := by
  let e := homeomorphUnitSphereProd X
  let R := (Subtype.val : radiusSpace → ℝ) ⁻¹' Rad
  let A := C ×ˢ R
  have hA : MeasurableSet A := hC.prod (measurableSet_Ioo.preimage measurable_subtype_coe)
  have hDim : Module.finrank ℝ X = 4 := by simp [X, S4StereographicMetric.E4]
  have hP := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure X)
  rw [hDim] at hP
  have h := hP.measure_preimage hA.nullMeasurableSet
  change (volume : Measure X).comap Subtype.val (e ⁻¹' A) =
    ((volume : Measure X).toSphere.prod (Measure.volumeIoiPow 3)) (C ×ˢ R) at h
  rw [comap_subtype_coe_apply (measurableSet_singleton (0 : X)).compl, Measure.prod_prod] at h
  have hImage : Subtype.val '' (e ⁻¹' A) = W := by
    ext y
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact (hW p).mpr hp
    · intro hy
      have hy0 : y ≠ 0 := by
        intro eq
        exact hW0 (eq ▸ hy)
      let p : ↥(({0} : Set X)ᶜ) := ⟨y, hy0⟩
      exact ⟨p,(hW p).mp hy,rfl⟩
  rw [hImage, positive_radius_collar_measure] at h
  exact h

private theorem product_collar_integral (A : Set Y) (hA : MeasurableSet A)
    (q : Y → ℝ≥0∞) (hq : Measurable q) :
    (∫⁻ x in Time ×ˢ A, radDensity (1 - x.1) * q x.2 ∂(volume : Measure (ℝ × Y))) =
      radialMass * ∫⁻ z in A, q z := by
  change (∫⁻ x in Time ×ˢ A, radDensity (1 - x.1) * q x.2
    ∂((volume : Measure ℝ).prod (volume : Measure Y))) = _
  rw [← Measure.prod_restrict]
  have hRad : Measurable (fun t : ℝ => radDensity (1 - t)) :=
    ((continuous_const.sub continuous_id).pow 3).measurable.ennreal_ofReal
  let f (x : ℝ × Y) := radDensity (1 - x.1) * q x.2
  have hf : Measurable f := (hRad.comp measurable_fst).mul (hq.comp measurable_snd)
  calc
    _ = ∫⁻ t in Time, (∫⁻ z in A, radDensity (1 - t) * q z) :=
      lintegral_prod f hf.aemeasurable
    _ = (∫⁻ t in Time, radDensity (1 - t)) * ∫⁻ z in A, q z :=
      lintegral_lintegral_mul hRad.aemeasurable hq.aemeasurable
    _ = _ := by rw [reflected_radial_mass]


theorem the_same_unit_ball_p3_sphere_caps_have_their_actual_area_and_volume :
  let E4 := S4StereographicMetric.E4
  let E3 := EuclideanSpace ℝ (Fin 3)
  let sign := fun s : Bool => if s then (1 : ℝ) else -1
  let P := fun (i : Fin 4) (x : E4) => (WithLp.toLp 2 (fun j : Fin 3 => x (i.succAbove j)) : E3)
  let put := fun (i : Fin 4) (t : ℝ) (z : E3) =>
    (WithLp.toLp 2 (i.insertNth t (fun j : Fin 3 => z j)) : E4)
  let head := fun (s : Bool) (z : E3) => sign s * Real.sqrt (1 - ‖z‖ ^ 2)
  let Φ := fun (i : Fin 4) (s : Bool) (z : E3) => put i (head s z) z
  let U := fun (i : Fin 4) => {x : E4 | ‖P i x‖ ^ 2 < 15 / 16 ∧ x i ∈ Set.Ioo (0 : ℝ) (1 / 2)}
  let N := fun (y : E4) => ‖y‖⁻¹ • y
  let V := fun (i : Fin 4) (s : Bool) =>
    {y : E4 | ‖y‖ ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧ 1 / 4 < sign s * N y i}
  let F := fun (i : Fin 4) (s : Bool) (x : E4) => (1 - x i) • Φ i s (P i x)
  let G := fun (i : Fin 4) (y : E4) => put i (1 - ‖y‖) (P i (N y))
  let S := ↥(Metric.sphere (0 : E4) 1)
  let σ : Measure S := (volume : Measure E4).toSphere
  let Cap := fun (i : Fin 4) (s : Bool) => {q : S | 1 / 4 < sign s * (q : E4) i}
  let D := {z : E3 | ‖z‖ ^ 2 < 15 / 16}
  let J := fun (i : Fin 4) (s : Bool) (x : E4) =>
    ENNReal.ofReal ((1 - x i) ^ 3 / |head s (P i x)|)
  let Jσ := fun (s : Bool) (z : E3) => ENNReal.ofReal (|head s z|⁻¹)
  ∀ (i : Fin 4) (s : Bool),
    Measure.map (F i s) (((volume : Measure E4).restrict (U i)).withDensity (J i s)) =
      (volume : Measure E4).restrict (V i s) ∧
    Measure.map (fun q : S => P i (q : E4)) (σ.restrict (Cap i s)) =
      ((volume : Measure E3).restrict D).withDensity (Jσ s) ∧
    (∀ z ∈ D, (1 : ℝ≥0∞) ≤ Jσ s z ∧ Jσ s z ≤ 4) ∧
    ∀ x ∈ U i, ENNReal.ofReal (1 / 8) ≤ J i s x ∧ J i s x ≤ 4 := by
  intro E4 E3 sign P put head Φ U N V F G S σ Cap D J Jσ i s
  have hChart := OriginalUnitBallP3SphereCapsHaveTheirActualCollarJacobian.the_same_unit_ball_p3_sphere_caps_have_their_actual_collar_jacobian i s
  obtain ⟨hU, hV, hSmooth, _, hForward, hBackward, _, hDet⟩ := hChart
  have hInj : InjOn (F i s) (U i) := by
    intro x hx y hy h
    exact (hForward x hx).2.1.symm.trans ((congrArg (G i) h).trans (hForward y hy).2.1)
  have hImage : F i s '' U i = V i s := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (hForward x hx).1
    · intro hy
      exact ⟨G i y,(hBackward y hy).1,(hBackward y hy).2⟩
  have hD (x : E4) (hx : x ∈ U i) :
      HasFDerivWithinAt (F i s) (fderiv ℝ (F i s) x) (U i) x := by
    have hDiff := ((hSmooth x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    exact hDiff.hasFDerivAt.hasFDerivWithinAt
  have hDensity :
      (((volume : Measure E4).restrict (U i)).withDensity
        (fun x => ENNReal.ofReal |LinearMap.det (fderiv ℝ (F i s) x).toLinearMap|)) =
      (((volume : Measure E4).restrict (U i)).withDensity (J i s)) := by
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) hU.measurableSet] with x hx
    exact congrArg ENNReal.ofReal (hDet x hx)
  have hJac := map_withDensity_abs_det_fderiv_eq_addHaar (volume : Measure E4)
    hU.measurableSet.nullMeasurableSet hD hInj
  rw [hDensity, hImage] at hJac
  have hHeadBound (z : E3) (hz : z ∈ D) : (1 / 4 : ℝ) < |head s z| ∧ |head s z| ≤ 1 := by
    have hd : ‖z‖ ^ 2 < (15 / 16 : ℝ) := hz
    have hAbs : |head s z| = Real.sqrt (1 - ‖z‖ ^ 2) := by
      cases s <;> simp [head, sign, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hSq : |head s z| ^ 2 = 1 - ‖z‖ ^ 2 := by
      rw [hAbs, Real.sq_sqrt (by linarith only [hd])]
    exact ⟨(sq_lt_sq₀ (by norm_num) (abs_nonneg _)).mp (by linarith only [hd, hSq]),
      (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by linarith only [hSq, sq_nonneg ‖z‖])⟩
  refine ⟨hJac, ?_, ?_, ?_⟩
  · let e := splitCoordinates i
    have hPMeas : Measurable (P i) :=
      measurable_snd.comp e.measurable
    have hNMeas : Measurable N :=
      (continuous_norm.measurable.inv).smul measurable_id
    have hHead : Continuous (head s) :=
      continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2)))
    have hJσMeas : Measurable (Jσ s) :=
      (hHead.abs.measurable.inv).ennreal_ofReal
    have hFMeas : Measurable (F i s) :=
      (measurable_const.sub (measurable_fst.comp e.measurable)).smul
        (e.symm.measurable.comp ((hHead.measurable.comp hPMeas).prodMk hPMeas))
    have hCoord : Measurable (fun q : S => P i (q : E4)) := hPMeas.comp measurable_subtype_coe
    have hCap : MeasurableSet (Cap i s) := by
      exact measurableSet_lt measurable_const (measurable_const.mul
        ((measurable_fst.comp e.measurable).comp measurable_subtype_coe))
    have hDisk : MeasurableSet D :=
      measurableSet_lt (continuous_norm.pow 2).measurable measurable_const
    have hDelete (y : E4) : P i (G i y) = P i (N y) := by
      apply WithLp.ofLp_injective
      funext j
      exact Fin.insertNth_apply_succAbove (α := fun _ : Fin 4 => ℝ) i (1 - ‖y‖)
        (fun j : Fin 3 => N y (i.succAbove j)) j
    have hproj (x : E4) (hx : x ∈ U i) : P i (N (F i s x)) = P i x :=
      (hDelete (F i s x)).symm.trans (congrArg (P i) (hForward x hx).2.1)
    apply Measure.ext
    intro A hA
    let C := (fun q : S => P i (q : E4)) ⁻¹' A ∩ Cap i s
    let W := V i s ∩ (P i ∘ N) ⁻¹' A
    let L := Time ×ˢ (A ∩ D)
    have hC : MeasurableSet C := (hA.preimage hCoord).inter hCap
    have hW : MeasurableSet W := hV.measurableSet.inter (hA.preimage (hPMeas.comp hNMeas))
    have hL : MeasurableSet L := measurableSet_Ioo.prod (hA.inter hDisk)
    have hW0 : (0 : E4) ∉ W := by
      intro h
      have hz : (1 / 2 : ℝ) < ‖(0 : E4)‖ := h.1.1.1
      norm_num at hz
    have hPolar : (volume : Measure E4) W = σ C * radialMass := by
      apply same_polar_volume W C hC hW0
      intro y
      let p := homeomorphUnitSphereProd X y
      change ((‖(y : E4)‖ ∈ Rad ∧ 1 / 4 < sign s * N y.val i) ∧ P i (N y.val) ∈ A) ↔
        (P i (p.1 : E4) ∈ A ∧ 1 / 4 < sign s * (p.1 : E4) i) ∧ (p.2 : ℝ) ∈ Rad
      dsimp only [p, N]
      rw [homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe]
      tauto
    have hPre : F i s ⁻¹' W ∩ U i = e ⁻¹' L := by
      ext x
      constructor
      · rintro ⟨hxw, hx⟩
        have hp : P i x ∈ A := by
          rw [← hproj x hx]
          exact hxw.2
        exact ⟨hx.2, hp, hx.1⟩
      · rintro ⟨ht, ha, hd⟩
        have hx : x ∈ U i := ⟨hd, ht⟩
        refine ⟨⟨(hForward x hx).1, ?_⟩, hx⟩
        change P i (N (F i s x)) ∈ A
        rwa [hproj x hx]
    have hPush : (volume : Measure E4) W =
        ∫⁻ x in e ⁻¹' L, J i s x ∂(volume : Measure E4) := by
      have hEval := congrArg (fun m : Measure E4 => m W) hJac
      change (Measure.map (F i s) (((volume : Measure E4).restrict (U i)).withDensity (J i s))) W =
        ((volume : Measure E4).restrict (V i s)) W at hEval
      rw [Measure.map_apply hFMeas hW, withDensity_apply _ (hW.preimage hFMeas),
        Measure.restrict_restrict (hW.preimage hFMeas), hPre,
        Measure.restrict_apply hW, inter_eq_left.mpr inter_subset_left] at hEval
      exact hEval.symm
    let q (p : ℝ × Y) := radDensity (1 - p.1) * Jσ s p.2
    have hValue (x : E4) : J i s x = q (e x) := by
      change ENNReal.ofReal ((1 - x i) ^ 3 / |head s (P i x)|) =
        ENNReal.ofReal ((1 - x i) ^ 3) * ENNReal.ofReal (|head s (P i x)|⁻¹)
      rw [div_eq_mul_inv, ENNReal.ofReal_mul' (inv_nonneg.mpr (abs_nonneg _))]
    have hProd :
        (volume : Measure E4) W = radialMass *
          ∫⁻ z in A ∩ D, Jσ s z ∂(volume : Measure E3) := by
      rw [hPush]
      calc
        _ = ∫⁻ x in e ⁻¹' L, q (e x) ∂(volume : Measure E4) :=
          lintegral_congr_ae (Eventually.of_forall hValue)
        _ = ∫⁻ y in L, q y ∂(volume : Measure (ℝ × Y)) :=
          (splitCoordinates_preserves_volume i).setLIntegral_comp_preimage_emb
            e.measurableEmbedding q L
        _ = _ := product_collar_integral (A ∩ D) (hA.inter hDisk) (Jσ s) hJσMeas
    have hEq : radialMass * σ C = radialMass * ∫⁻ z in A ∩ D, Jσ s z := by
      rw [mul_comm radialMass (σ C), ← hPolar, hProd]
    have hc0 : radialMass ≠ 0 := by rw [radial_mass_value]; norm_num
    have hcTop : radialMass ≠ (⊤ : ℝ≥0∞) := by rw [radial_mass_value]; exact ENNReal.ofReal_ne_top
    have h := (ENNReal.mul_right_inj hc0 hcTop).mp hEq
    rw [Measure.map_apply hCoord hA, Measure.restrict_apply (hA.preimage hCoord),
      withDensity_apply _ hA, Measure.restrict_restrict hA]
    exact h
  · intro z hz
    obtain ⟨hLower,hUpper⟩ := hHeadBound z hz
    constructor
    · change (1 : ℝ≥0∞) ≤ ENNReal.ofReal (|head s z|⁻¹)
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      simpa only [inv_one] using
        (inv_le_inv₀ zero_lt_one ((by norm_num : (0 : ℝ) < 1 / 4).trans hLower)).2 hUpper
    · change ENNReal.ofReal (|head s z|⁻¹) ≤ (4 : ℝ≥0∞)
      rw [← show ENNReal.ofReal (4 : ℝ) = (4 : ℝ≥0∞) by norm_num]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (1 / 4 : ℝ)⁻¹ :=
          (inv_le_inv₀ ((by norm_num : (0 : ℝ) < 1 / 4).trans hLower) (by norm_num)).2 hLower.le
        _ = _ := by norm_num
  · intro x hx
    have ht : x i ∈ Time := hx.2
    have hLowR : (1 / 2 : ℝ) ≤ 1 - x i := by linarith only [ht.2]
    have hHighR : 1 - x i ≤ 1 := by linarith only [ht.1]
    have hPowLow : (1 / 8 : ℝ) ≤ (1 - x i) ^ 3 := by
      calc
        _ = (1 / 2 : ℝ) ^ 3 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) hLowR 3
    have hPowHigh : (1 - x i) ^ 3 ≤ 1 := by
      exact pow_le_one₀ ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans hLowR) hHighR
    let a := |head s (P i x)|
    obtain ⟨hLower,hUpper⟩ := hHeadBound (P i x) hx.1
    have hPos : 0 < a := (by norm_num : (0 : ℝ) < 1 / 4).trans hLower
    constructor
    · apply ENNReal.ofReal_le_ofReal
      change (1 / 8 : ℝ) ≤ (1 - x i) ^ 3 / a
      apply (le_div_iff₀ hPos).mpr
      exact (mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 1 / 8) hUpper).trans hPowLow
    · change ENNReal.ofReal ((1 - x i) ^ 3 / a) ≤ (4 : ℝ≥0∞)
      rw [← show ENNReal.ofReal (4 : ℝ) = (4 : ℝ≥0∞) by norm_num]
      apply ENNReal.ofReal_le_ofReal
      apply (div_le_iff₀ hPos).mpr
      have hFour : (1 : ℝ) ≤ 4 * a := by linarith only [hLower]
      exact hPowHigh.trans hFour

#print axioms the_same_unit_ball_p3_sphere_caps_have_their_actual_area_and_volume

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereCapsHaveTheirActualAreaAndVolume
