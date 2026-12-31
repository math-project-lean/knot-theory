import KnotHolonomy.ProofExecution20261113.S4RoundVolume
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import KnotHolonomy.ProofExecution20261113.OriginalSphereAngularQuotientCommutesWithItsTwoNativeCharts
import KnotHolonomy.ProofExecution20261113.OriginalRadiusPreservingAngularMapHasPositiveCoverJacobian
import KnotHolonomy.ProofExecution20261113.OriginalAngularCoverHasItsActualDisjointFullMeasureSheets

noncomputable section
open Set MeasureTheory Function KnotHolonomy.ProofExecution20261113
open scoped BigOperators _root_.Topology ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalCyclicCoverTransfersTheActualRoundCurvatureIntegral

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B844:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_8f7d382cfeb9_B844_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B844" then
    IO.FS.withFile "B844_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private abbrev E4 := S4StereographicMetric.E4
private abbrev E5 := S4StereographicMetric.E5
private abbrev S := S4StereographicMetric.S4

private def z4 (x : E4) : ℂ := (x 2 : ℂ) + (x 3 : ℂ) * Complex.I
private def z5 (x : E5) : ℂ := (x 3 : ℂ) + (x 4 : ℂ) * Complex.I
private def angularNormal (n : ℕ) (z : ℂ) : ℂ := (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) ^ n
private def angular (n : ℕ) (x : E4) : E4 :=
  !₂[x 0, x 1, (angularNormal n (z4 x)).re, (angularNormal n (z4 x)).im]

private abbrev ρ := S4RoundVolume.density
private abbrev weighted : Measure E4 := (volume : Measure E4).withDensity ρ
private def slit : Set E4 := {x | z4 x ∈ Complex.slitPlane}
private def sheets (n : ℕ) (j : Fin n) : Set E4 :=
  let ζ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ))
  {x | z4 x ≠ 0 ∧ Complex.arg ((ζ ^ (j : ℕ))⁻¹ * z4 x) ∈
    Set.Ioo (-(Real.pi / (n : ℝ))) (Real.pi / (n : ℝ))}

private theorem z4_continuous : Continuous z4 := by
  have hp (i : Fin 4) : Continuous (fun x : E4 => x i) :=
    (PiLp.proj 2 (fun _ : Fin 4 => ℝ) i : E4 →L[ℝ] ℝ).continuous
  exact (Complex.continuous_ofReal.comp (hp 2)).add
    ((Complex.continuous_ofReal.comp (hp 3)).mul continuous_const)

private theorem restrict_weighted_of_null_compl {s : Set E4}
    (hs : (volume : Measure E4) sᶜ = 0) : weighted.restrict s = weighted :=
  Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr
    (withDensity_absolutelyContinuous (volume : Measure E4) ρ hs))

private theorem sheet_lintegral {n : ℕ} (hMeas : Measurable (angular n))
    {s : Set E4} (hs : MeasurableSet s) (hSlit : MeasurableSet slit)
    (hImage : angular n '' s = slit) (hInj : InjOn (angular n) s)
    (hDiff : ∀ x ∈ s, HasFDerivAt (angular n) (fderiv ℝ (angular n) x) x)
    (hDet : ∀ x ∈ s, (fderiv ℝ (angular n) x).det = (n : ℝ))
    (hWeight : ∀ x, ρ (angular n x) = ρ x)
    {test : E4 → ℝ≥0∞} (htest : Measurable test) :
    (∫⁻ x in slit, test x ∂weighted) =
      (n : ℝ≥0∞) * ∫⁻ x in s, test (angular n x) ∂weighted := by
  have hCOV := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (volume : Measure E4) hs (fun x hx => (hDiff x hx).hasFDerivWithinAt)
    hInj (fun x => ρ x * test x)
  rw [hImage] at hCOV
  calc
    _ = ∫⁻ x in slit, ρ x * test x ∂volume :=
      setLIntegral_withDensity_eq_setLIntegral_mul _ S4RoundVolume.density_measurable htest hSlit
    _ = ∫⁻ x in s, ENNReal.ofReal |(fderiv ℝ (angular n) x).det| *
        (ρ (angular n x) * test (angular n x)) ∂volume := hCOV
    _ = ∫⁻ x in s, (n : ℝ≥0∞) * (ρ x * test (angular n x)) ∂volume := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hs] with x hx
      rw [hDet x hx, abs_of_nonneg (Nat.cast_nonneg n), ENNReal.ofReal_natCast, hWeight x]
    _ = (n : ℝ≥0∞) * ∫⁻ x in s, ρ x * test (angular n x) ∂volume :=
      lintegral_const_mul _ (S4RoundVolume.density_measurable.mul (htest.comp hMeas))
    _ = _ := congrArg ((n : ℝ≥0∞) * ·)
      (setLIntegral_withDensity_eq_setLIntegral_mul _ S4RoundVolume.density_measurable
        (htest.comp hMeas) hs).symm

run_cmd recordBoundary "SAME_POSITIVE_WEIGHTED_CHANGE_OF_VARIABLES_ON_ONE_SHEET"

private theorem angular_preserves_weighted (n ell : ℕ) (hEll : 0 < 2 * ell) (hLt : 2 * ell < n)
    (hMeas : Measurable (angular n)) : MeasurePreserving (angular n) weighted weighted := by
  have hn := lt_trans hEll hLt
  obtain ⟨hNormSmooth, hJac⟩ :=
    OriginalRadiusPreservingAngularMapHasPositiveCoverJacobian.the_original_angular_map_has_its_positive_cover_jacobian
  obtain ⟨hSlit, hSlitNull, hSheet, hDisjoint, hUnion, hSourceNull⟩ :=
    OriginalAngularCoverHasItsActualDisjointFullMeasureSheets.the_original_angular_cover_has_its_disjoint_full_measure_sheets
      n ell hEll hLt
  have hOpenReg : IsOpen {x : E4 | z4 x ≠ 0} := isOpen_ne_fun z4_continuous continuous_const
  have hSheetOpen (j : Fin n) : IsOpen (sheets n j) := (hSheet j).1
  have hSheetImage (j : Fin n) : angular n '' sheets n j = slit := (hSheet j).2.1
  have hSheetInj (j : Fin n) : InjOn (angular n) (sheets n j) := (hSheet j).2.2
  have hUnion' : (⋃ j : Fin n, sheets n j) = angular n ⁻¹' slit := hUnion
  have hDis : Pairwise (fun j k : Fin n => Disjoint (sheets n j) (sheets n k)) := hDisjoint
  have hSlitMeas : MeasurableSet slit := hSlit.measurableSet
  have hSourceRestr : weighted.restrict (angular n ⁻¹' slit) = weighted :=
    restrict_weighted_of_null_compl hSourceNull
  have hSlitRestr : weighted.restrict slit = weighted := restrict_weighted_of_null_compl hSlitNull
  have hDiff (x : E4) (hx : z4 x ≠ 0) :
      HasFDerivAt (angular n) (fderiv ℝ (angular n) x) x := by
    have hs := ((hNormSmooth n).1 x hx).contDiffAt (hOpenReg.mem_nhds hx)
    exact (hs.differentiableAt (by simp)).hasFDerivAt
  have hDet (x : E4) (hx : z4 x ≠ 0) : (fderiv ℝ (angular n) x).det = (n : ℝ) := by
    obtain ⟨hFirst, hSecond, _, _⟩ := (hJac n hn).2 x hx
    exact hFirst.trans hSecond
  have hWeight (x : E4) : ρ (angular n x) = ρ x := by
    have hNorm : ‖angular n x‖ = ‖x‖ := (hNormSmooth n).2 x
    simp only [S4RoundVolume.density, hNorm]
  refine ⟨hMeas, Measure.ext_of_lintegral _ ?_⟩
  intro test hTest
  rw [lintegral_map hTest hMeas]
  have hEach (j : Fin n) :
      (∫⁻ x, test x ∂weighted) = (n : ℝ≥0∞) *
        ∫⁻ x in sheets n j, test (angular n x) ∂weighted := by
    have h := sheet_lintegral hMeas (hSheetOpen j).measurableSet hSlitMeas
      (hSheetImage j) (hSheetInj j) (fun x hx => hDiff x hx.1)
      (fun x hx => hDet x hx.1) hWeight hTest
    simpa only [hSlitRestr] using h
  have hTotal : (∫⁻ x, test (angular n x) ∂weighted) =
      ∑ j : Fin n, ∫⁻ x in sheets n j, test (angular n x) ∂weighted := by
    calc
      _ = ∫⁻ x in angular n ⁻¹' slit, test (angular n x) ∂weighted :=
        (congrArg (fun μ : Measure E4 => ∫⁻ x, test (angular n x) ∂μ) hSourceRestr).symm
      _ = _ := by
        rw [← hUnion', lintegral_iUnion (fun j => (hSheetOpen j).measurableSet) hDis,
          tsum_fintype]
  have hSums :
      (∑ _ : Fin n, ∫⁻ x, test x ∂weighted) =
        ∑ j : Fin n, (n : ℝ≥0∞) * ∫⁻ x in sheets n j, test (angular n x) ∂weighted :=
    Finset.sum_congr rfl (fun j _ => hEach j)
  rw [← Finset.mul_sum, ← hTotal, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hSums
  exact (ENNReal.mul_right_inj (by exact_mod_cast hn.ne') (by simp)).mp hSums.symm

run_cmd recordBoundary "ACTUAL_FINITE_SHEETS_PRESERVE_WEIGHTED_STEREOGRAPHIC_MEASURE"


private theorem angular_eq (n : ℕ) (u x : E4) (h0 : u 0 = x 0) (h1 : u 1 = x 1)
    (hz : z4 u = angularNormal n (z4 x)) : u = angular n x := by
  have hr : (z4 u).re = (angularNormal n (z4 x)).re := congrArg Complex.re hz
  have hi : (z4 u).im = (angularNormal n (z4 x)).im := congrArg Complex.im hz
  simp only [z4, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    mul_one, mul_zero, sub_zero, add_zero, zero_add] at hr hi
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact hr
  · exact hi

private def axis : Set S := {p | z5 (p : E5) = 0}

section RoundMeasure

open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume

private abbrev sigma0 := S4StereographicMetric.sphereMap false
private abbrev round := S4RoundVolume.roundVolume

private theorem sigma0_measurable : Measurable sigma0 :=
  (S4StereographicMetric.sphereMap_smooth false 0).continuous.measurable

private theorem round_is_pushforward : round = Measure.map sigma0 weighted :=
  S4RoundVolume.roundVolume_full_value

private theorem round_preserved {n : ℕ} (q : ContinuousMap S S)
    (hCover : MeasurePreserving (angular n) weighted weighted)
    (hComm : ∀ x : E4, q (sigma0 x) = sigma0 (angular n x)) :
    MeasurePreserving q round round := by
  have hq := q.continuous.measurable
  refine ⟨hq, ?_⟩
  have hComp : (q ∘ sigma0) = sigma0 ∘ (angular n) := funext hComm
  rw [round_is_pushforward, Measure.map_map hq sigma0_measurable, hComp,
    ← Measure.map_map sigma0_measurable hCover.measurable, hCover.map_eq]

private theorem last_coordinate_null :
    (volume : Measure E4) {x : E4 | x 3 = 0} = 0 := by
  let L : E4 →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin 4 => ℝ) 3
  change (volume : Measure E4) (L.ker : Set E4) = 0
  apply Measure.addHaar_submodule
  intro hTop
  have hMem : S4StereographicMetric.basis 3 ∈ L.ker := by
    rw [hTop]
    exact Submodule.mem_top
  have hZero : S4StereographicMetric.basis 3 3 = 0 := LinearMap.mem_ker.mp hMem
  simpa [S4StereographicMetric.basis, PiLp.single_apply] using hZero

private theorem axis_measurable : MeasurableSet axis := by
  have hp (i : Fin 5) : Continuous (fun x : E5 => x i) :=
    (PiLp.proj 2 (fun _ : Fin 5 => ℝ) i : E5 →L[ℝ] ℝ).continuous
  have hz : Continuous z5 :=
    (Complex.continuous_ofReal.comp (hp 3)).add
      ((Complex.continuous_ofReal.comp (hp 4)).mul continuous_const)
  exact (isClosed_eq (hz.comp continuous_subtype_val) continuous_const).measurableSet

private theorem round_axis_null : round axis = 0 := by
  rw [round_is_pushforward, Measure.map_apply sigma0_measurable axis_measurable]
  apply withDensity_absolutelyContinuous (volume : Measure E4) ρ
  apply measure_mono_null _ last_coordinate_null
  intro x hx
  have hh : (z5 (sigma0 x : E5)).im = 0 := by
    change z5 (sigma0 x : E5) = 0 at hx
    rw [hx, Complex.zero_im]
  have hCoord : (z5 (sigma0 x : E5)).im = 2 * x 3 / S4StereographicMetric.denominator x := by
    change (z5 (S4StereographicMetric.sigmaZero x)).im = _
    simp only [z5, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
    rfl
  rw [hCoord] at hh
  change x 3 = 0
  have hD := (S4StereographicMetric.denominator_positive x).ne'
  have hCancel := div_mul_cancel₀ (2 * x 3) hD
  rw [hh, zero_mul] at hCancel
  linarith

end RoundMeasure

run_cmd recordBoundary "SAME_NATIVE_ROUND_MEASURE_AND_FIXED_AXIS_NULL"



theorem the_original_cyclic_cover_transfers_its_actual_round_curvature_integral :
let E4 := S4StereographicMetric.E4;
let E5 := S4StereographicMetric.E5;
let S := S4StereographicMetric.S4;
letI : MeasurableSpace S := S4RoundVolume.borelMeasurableSpace;
letI : BorelSpace S := S4RoundVolume.borelSpace;
let μ := S4RoundVolume.roundVolume;
let z4 := fun x : E4 => (x 2 : ℂ) + (x 3 : ℂ) * Complex.I;
let z5 := fun x : E5 => (x 3 : ℂ) + (x 4 : ℂ) * Complex.I;
let normal := fun (n : ℕ) (z : ℂ) => (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) ^ n;
let Q := fun (n : ℕ) (x : E4) =>
  (!₂[x 0, x 1, (normal n (z4 x)).re, (normal n (z4 x)).im] : E4);
let A := {p : S | z5 p = 0};
∀ (ν ell : ℕ), 0 < 2 * ell → 2 * ell < ν →
  ∃ q : ContinuousMap S S,
    IsOpenMap q ∧ Surjective q ∧ (∀ p ∈ A, q p = p) ∧
    (∀ p : S, (q p : E5) 0 = (p : E5) 0 ∧ (q p : E5) 1 = (p : E5) 1 ∧
      (q p : E5) 2 = (p : E5) 2 ∧ z5 (q p) = normal ν (z5 p)) ∧
    (∀ (c : Bool) (x : E4), q (S4StereographicMetric.sphereMap c x) =
      S4StereographicMetric.sphereMap c (Q ν x)) ∧
    μ A = 0 ∧ MeasurePreserving q μ μ ∧
    ∀ (up down : S → ℂ), AEStronglyMeasurable down μ →
      (∀ p ∈ Aᶜ, up p = (ν : ℂ) * down (q p)) →
      (Integrable up μ ↔ Integrable down μ) ∧
      (1 / (8 * (Real.pi : ℂ)^2)) * (∫ p, up p ∂μ) =
        (ν : ℂ) * ((1 / (8 * (Real.pi : ℂ)^2)) * (∫ p, down p ∂μ)) := by
  intro E4₀ E5₀ S₀
  let _ : MeasurableSpace S₀ := S4RoundVolume.borelMeasurableSpace
  let _ : BorelSpace S₀ := S4RoundVolume.borelSpace
  intro μ z4₀ z5₀ normal Q A ν ell hEll hLt
  obtain ⟨Q4, Q5, _, q, _, _, _, _, h4, h5, _, _, _, hq5,
      _, _, hOpen, hSurj, hCharts, _, hFixed, _, _⟩ :=
    OriginalSphereAngularQuotientCommutesWithItsTwoNativeCharts.the_original_sphere_angular_quotient_commutes_with_its_two_native_charts
      ν ell hEll hLt
  have hQ4 : (Q4 : E4 → E4) = angular ν := by
    funext x
    exact angular_eq ν (Q4 x) x (h4 x).1 (h4 x).2.1 (h4 x).2.2.1
  have hCoord (p : S₀) : (q p : E5₀) 0 = (p : E5₀) 0 ∧
      (q p : E5₀) 1 = (p : E5₀) 1 ∧ (q p : E5₀) 2 = (p : E5₀) 2 ∧
      z5₀ (q p) = normal ν (z5₀ p) := by
    rw [hq5 p]
    exact ⟨(h5 p).1, (h5 p).2.1, (h5 p).2.2.1, (h5 p).2.2.2.1⟩
  have hCharts' (c : Bool) (x : E4₀) : q (S4StereographicMetric.sphereMap c x) =
      S4StereographicMetric.sphereMap c (angular ν x) :=
    (hCharts c x).trans (congrArg (S4StereographicMetric.sphereMap c) (congrFun hQ4 x))
  have hMeas : Measurable (angular ν) := by
    rw [← hQ4]
    exact Q4.continuous.measurable
  have hPres : MeasurePreserving q μ μ :=
    round_preserved q (angular_preserves_weighted ν ell hEll hLt hMeas) (hCharts' false)
  have hAxis : μ A = 0 := round_axis_null
  refine ⟨q, hOpen, hSurj, fun p hp => hFixed p hp, hCoord, hCharts', hAxis, hPres, ?_⟩
  intro up down hDown hOff
  have hOutside : ∀ᵐ p ∂μ, p ∈ Aᶜ := ae_iff.mpr (by simpa using hAxis)
  have hAE : up =ᵐ[μ] (fun p => (ν : ℂ) * down (q p)) := by
    filter_upwards [hOutside] with p hp
    exact hOff p hp
  have hNonzero : (ν : ℂ) ≠ 0 := by
    exact_mod_cast (lt_trans hEll hLt).ne'
  have hScale : Integrable (fun p => (ν : ℂ) * down (q p)) μ ↔ Integrable (down ∘ q) μ :=
    integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hNonzero) (down ∘ q)
  refine ⟨(integrable_congr hAE).trans (hScale.trans (hPres.integrable_comp hDown)), ?_⟩
  have hDownMap : AEStronglyMeasurable down (Measure.map q μ) := by
    rwa [hPres.map_eq]
  have hInt : (∫ p, down (q p) ∂μ) = ∫ p, down p ∂μ := by
    calc
      _ = ∫ p, down p ∂Measure.map q μ :=
        (integral_map hPres.measurable.aemeasurable hDownMap).symm
      _ = _ := by rw [hPres.map_eq]
  rw [integral_congr_ae hAE, integral_const_mul, hInt]
  ring


run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalCyclicCoverTransfersTheActualRoundCurvatureIntegral
