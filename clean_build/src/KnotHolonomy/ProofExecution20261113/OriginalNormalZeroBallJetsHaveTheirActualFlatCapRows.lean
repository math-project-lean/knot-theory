import Mathlib.MeasureTheory.Function.Holder
import KnotHolonomy.ProofExecution20261113.OriginalNormalZeroHalfSpaceJetsHaveTheirActualReflection
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereCapsHaveTheirActualAreaAndVolume

noncomputable section

open Set Filter MeasureTheory Metric Function WithLp
open scoped _root_.Topology ENNReal ContDiff BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalZeroBallJetsHaveTheirActualFlatCapRows

open OriginalNormalZeroHalfSpaceJetsHaveTheirActualReflection (E3 E half plane atBoundary flatBasis)

abbrev E4 := S4StereographicMetric.E4
abbrev V := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel

def boundaryCap (axis : Fin 4) (side : Bool) (z : E3) : E4 :=
  let sign : ℝ := if side then 1 else -1
  WithLp.toLp 2 (axis.insertNth (sign * Real.sqrt (1 - ‖z‖ ^ 2)) (fun j : Fin 3 => z j))

def flatCollar (axis : Fin 4) (side : Bool) (x : E) : E4 :=
  (1 - x.1) • boundaryCap axis side x.2

def extendedStrip : Set E :=
  {x | |x.1| < (1 / 2 : ℝ) ∧ ‖x.2‖ ^ 2 < 15 / 16}

set_option synthInstance.maxHeartbeats 200000

private abbrev Sphere := ↥(sphere (0 : E4) 1)
private abbrev ballSet := ball (0 : E4) 1
private abbrev μ := (volume : Measure E4).restrict ballSet
private abbrev σ : Measure Sphere := (volume : Measure E4).toSphere
private abbrev ν := (volume : Measure E).restrict half
private abbrev face := (volume : Measure E3)

private abbrev sign (side : Bool) : ℝ := if side then 1 else -1
private abbrev disk : Set E3 := {z | ‖z‖ ^ 2 < 15 / 16}
private abbrev cap (axis : Fin 4) (side : Bool) : Set Sphere :=
  {q | 1 / 4 < sign side * (q : E4) axis}

private abbrev strip : Set E := half ∩ extendedStrip
private abbrev capProject (axis : Fin 4) (q : E4) : E3 :=
  WithLp.toLp 2 (fun j : Fin 3 => q (axis.succAbove j))

private abbrev tDerivative (axis : Fin 4) (side : Bool) (j i : Fin 4) (x : E) : ℝ :=
  fderiv ℝ (flatCollar axis side) x (flatBasis j) i

private abbrev dc (f : E → ℝ) (k : Fin 4) (x : E) : ℝ := fderiv ℝ f x (flatBasis k)

private theorem disk_open : IsOpen disk :=
  isOpen_lt (continuous_norm.pow 2) continuous_const

private theorem extended_open : IsOpen extendedStrip :=
  (isOpen_lt (continuous_fst.abs) continuous_const).inter (disk_open.preimage continuous_snd)

private theorem half_open : IsOpen half :=
  isOpen_lt continuous_const continuous_fst

private theorem strip_open : IsOpen strip := half_open.inter extended_open

private theorem strip_membership (x : E) :
    x ∈ strip ↔ x.1 ∈ Ioo (0 : ℝ) (1 / 2) ∧ x.2 ∈ disk := by
  constructor
  · rintro ⟨hx, habs,hz⟩
    exact ⟨⟨hx, (le_abs_self x.1).trans_lt habs⟩, hz⟩
  · rintro ⟨⟨ht,hr⟩,hz⟩
    refine ⟨ht, ?_, hz⟩
    simpa [abs_of_pos ht] using hr

private theorem face_in_extended (z : E3) (hz : z ∈ disk) :
    atBoundary z ∈ extendedStrip := by
  refine ⟨by norm_num [atBoundary], hz⟩

private theorem cap_continuous (axis : Fin 4) (side : Bool) :
    Continuous (boundaryCap axis side) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  refine Fin.succAboveCases (α := fun k : Fin 4 => Continuous (fun z : E3 =>
    Fin.insertNth (α := fun _ : Fin 4 => ℝ) axis (sign side * Real.sqrt (1 - ‖z‖ ^ 2))
      (fun j : Fin 3 => z j) k))
    axis ?_ (fun j => ?_) i
  · simp only [Fin.insertNth_apply_same]
    exact continuous_const.mul ((continuous_const.sub (continuous_norm.pow 2)).sqrt)
  · simp only [Fin.insertNth_apply_succAbove]
    exact PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j

private abbrev actualCap :=
  OriginalUnitBallP3SphereHasItsActualFiniteCoordinateCaps.the_same_unit_ball_p3_sphere_has_its_actual_finite_coordinate_caps

private theorem boundaryCap_smooth (axis : Fin 4) (side : Bool) :
    ContDiffOn ℝ ∞ (boundaryCap axis side) disk :=
  (actualCap.1 axis side).2

private theorem collar_continuous (axis : Fin 4) (side : Bool) :
    Continuous (flatCollar axis side) :=
  (continuous_const.sub continuous_fst).smul ((cap_continuous axis side).comp continuous_snd)

private theorem collar_smooth (axis : Fin 4) (side : Bool) :
    ContDiffOn ℝ ∞ (flatCollar axis side) extendedStrip := by
  have hRadius : ContDiff ℝ ∞ (fun x : E => 1 - x.1) := contDiff_const.sub contDiff_fst
  exact hRadius.contDiffOn.smul
    ((boundaryCap_smooth axis side).comp contDiff_snd.contDiffOn
      (fun _ (h : _ ∈ extendedStrip) => h.2))

private theorem coord_clm (i : Fin 4) :
    ∃ f : E4 →L[ℝ] ℝ, ⇑f = fun x : E4 => x i :=
  ⟨PiLp.proj 2 (fun _ : Fin 4 => ℝ) i, rfl⟩

private theorem cap_column_smooth (axis : Fin 4) (side : Bool) (j i : Fin 4) :
    ContDiffOn ℝ ∞ (tDerivative axis side j i) extendedStrip := by
  obtain ⟨f, hf⟩ := coord_clm i
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ (flatCollar axis side)) extendedStrip :=
    (collar_smooth axis side).fderiv_of_isOpen extended_open (by simp)
  have hEval : ContDiffOn ℝ ∞ (fun x => fderiv ℝ (flatCollar axis side) x (flatBasis j))
      extendedStrip := hD.clm_apply contDiffOn_const
  have h := f.contDiff.comp_contDiffOn hEval
  change ContDiffOn ℝ ∞ (fun x => f (fderiv ℝ (flatCollar axis side) x (flatBasis j)))
    extendedStrip at h
  rw [hf] at h
  exact h

private theorem cap_column_derivative_smooth (axis : Fin 4) (side : Bool) (k j i : Fin 4) :
    ContDiffOn ℝ ∞ (dc (tDerivative axis side j i) k) extendedStrip :=
  ((cap_column_smooth axis side j i).fderiv_of_isOpen extended_open (by simp)).clm_apply
    contDiffOn_const

private theorem boundaryCap_mem (axis : Fin 4) (side : Bool) (z : E3) (hz : z ∈ disk) :
    boundaryCap axis side z ∈ sphere (0 : E4) 1 := by
  rw [mem_sphere, dist_zero_right]
  exact (actualCap.2.2.2.1 axis side z hz).1

private theorem normal_column (axis : Fin 4) (side : Bool) (z : E3) (hz : z ∈ disk) :
    fderiv ℝ (flatCollar axis side) (atBoundary z) (flatBasis 0) = -boundaryCap axis side z := by
  let line : ℝ → E := fun t => (t,z)
  have hl : HasDerivAt line ((1 : ℝ), (0 : E3)) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) z)
  have hC := ((collar_smooth axis side).contDiffAt
    (extended_open.mem_nhds (face_in_extended z hz))).differentiableAt (by simp)
  have hL := hC.hasFDerivAt.comp_hasDerivAt 0 hl
  have hw : HasDerivAt (fun t : ℝ => (1 - t) • boundaryCap axis side z)
      (-boundaryCap axis side z) 0 := by
    have hRadius : HasDerivAt (fun t : ℝ => 1 - t) (-1) 0 := by
      have ht := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)
      change HasDerivAt (fun t : ℝ => 1 - t) (0 - 1) 0 at ht
      rwa [zero_sub] at ht
    have ht := hRadius.smul (hasDerivAt_const (0 : ℝ) (boundaryCap axis side z))
    change HasDerivAt (fun t : ℝ => (1 - t) • boundaryCap axis side z)
      ((1 - 0 : ℝ) • (0 : E4) + (-1 : ℝ) • boundaryCap axis side z) 0 at ht
    simpa only [smul_zero, zero_add, neg_one_smul] using ht
  change HasDerivAt (fun t : ℝ => (1 - t) • boundaryCap axis side z)
    (fderiv ℝ (flatCollar axis side) (atBoundary z) (flatBasis 0)) 0 at hL
  exact hL.unique hw

private theorem cutoff_zero_outside {χ : E → ℝ} {x : E} (hx : x ∉ tsupport χ) :
    χ x = 0 := by
  by_contra h
  exact hx (subset_tsupport χ h)

private theorem cutoff_derivative_zero_outside {χ : E → ℝ} {x : E} (hx : x ∉ tsupport χ)
    (k : Fin 4) : dc χ k x = 0 := by
  apply cutoff_zero_outside
  exact fun h => hx (tsupport_fderiv_apply_subset ℝ (flatBasis k) h)

private theorem localized_smooth {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ extendedStrip)
    {f : E → W} (hf : ContDiffOn ℝ ∞ f extendedStrip) :
    ContDiff ℝ ∞ (fun x => χ x • f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ extendedStrip
  · exact (hχ.contDiffAt).smul (hf.contDiffAt (extended_open.mem_nhds hx))
  · have hn := (isClosed_tsupport χ).isOpen_compl.mem_nhds
      (show x ∈ (tsupport χ)ᶜ from fun hy => hx (hχs hy))
    apply (contDiffAt_const (c := (0 : W))).congr_of_eventuallyEq
    filter_upwards [hn] with y hy
    simp only [cutoff_zero_outside hy, zero_smul]

private theorem localized_support {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {χ : E → ℝ} (hχ : HasCompactSupport χ) (f : E → W) :
    HasCompactSupport (fun x => χ x • f x) := hχ.smul_right

open private splitCoordinates splitCoordinates_preserves_volume from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereCapsHaveTheirActualAreaAndVolume

private abbrev capMeasure :=
  OriginalUnitBallP3SphereCapsHaveTheirActualAreaAndVolume.the_same_unit_ball_p3_sphere_caps_have_their_actual_area_and_volume

private abbrev split (axis : Fin 4) : E4 ≃ᵐ E := splitCoordinates axis
private abbrev sourceCollar (axis : Fin 4) : Set E4 :=
  {x | capProject axis x ∈ disk ∧ x axis ∈ Ioo (0 : ℝ) (1 / 2)}

private abbrev imageCollar (axis : Fin 4) (side : Bool) : Set E4 :=
  {y | ‖y‖ ∈ Ioo (1 / 2 : ℝ) 1 ∧ 1 / 4 < sign side * (‖y‖⁻¹ • y) axis}

private abbrev jacobian (axis : Fin 4) (side : Bool) (x : E4) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 - x axis) ^ 3 / |sign side * Real.sqrt (1 - ‖capProject axis x‖ ^ 2)|)

private theorem sourceCollar_eq (axis : Fin 4) : (split axis) ⁻¹' strip = sourceCollar axis := by
  ext x
  change split axis x ∈ strip ↔ _
  exact (strip_membership (split axis x)).trans and_comm

private theorem lower_density {B : Type*} [MeasurableSpace B] {m : Measure B} {J : B → ℝ≥0∞}
    {c : ℝ≥0∞} (h : ∀ᵐ x ∂m, c ≤ J x) :
    c • m ≤ m.withDensity J := by
  rw [← withDensity_const]
  exact withDensity_mono h

private theorem flatCollar_map_le (axis : Fin 4) (side : Bool) :
    Measure.map (flatCollar axis side) ((volume : Measure E).restrict strip) ≤ (8 : ℝ≥0∞) • μ := by
  let base := (volume : Measure E4).restrict (sourceCollar axis)
  let F := flatCollar axis side ∘ split axis
  have hSource : MeasurableSet (sourceCollar axis) := by
    rw [← sourceCollar_eq]
    exact (strip_open.measurableSet.preimage (split axis).measurable)
  have hSplit : Measure.map (split axis) base = (volume : Measure E).restrict strip := by
    have h := (splitCoordinates_preserves_volume axis).restrict_preimage strip_open.measurableSet
    rw [sourceCollar_eq axis] at h
    exact h.map_eq
  have hDensity := (capMeasure axis side).1
  change Measure.map F (base.withDensity (jacobian axis side)) =
    (volume : Measure E4).restrict (imageCollar axis side) at hDensity
  have hLow : ∀ᵐ x ∂base, ENNReal.ofReal (1 / 8 : ℝ) ≤ jacobian axis side x := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E4)) hSource] with x hx
    exact ((capMeasure axis side).2.2.2 x hx).1
  have hLower := lower_density hLow
  have hDom0 : (8 : ℝ≥0∞) • (ENNReal.ofReal (1 / 8 : ℝ) • base) ≤
      (8 : ℝ≥0∞) • base.withDensity (jacobian axis side) := by gcongr
  have hNum : (8 : ℝ≥0∞) * ENNReal.ofReal (1 / 8 : ℝ) = 1 := by
    have hEq : ENNReal.ofReal (1 / 8 : ℝ) = (8 : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    rw [hEq]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  have hDom : base ≤ (8 : ℝ≥0∞) • base.withDensity (jacobian axis side) := by
    rwa [smul_smul, hNum, one_smul] at hDom0
  have hMeas := (collar_continuous axis side).measurable
  have hMF : Measurable F := hMeas.comp (split axis).measurable
  calc
    _ = Measure.map F base := by
      rw [← hSplit, Measure.map_map hMeas (split axis).measurable]
    _ ≤ Measure.map F ((8 : ℝ≥0∞) • base.withDensity (jacobian axis side)) :=
      Measure.map_mono hDom hMF
    _ = (8 : ℝ≥0∞) • (volume : Measure E4).restrict (imageCollar axis side) := by
      rw [Measure.map_smul (8 : ℝ≥0∞) hMF.aemeasurable, hDensity]
    _ ≤ _ := by
      have hSub : imageCollar axis side ⊆ ballSet :=
        fun _ hy => mem_ball_zero_iff.mpr hy.1.2
      have hRestr := Measure.restrict_mono hSub (le_rfl : (volume : Measure E4) ≤ volume)
      gcongr

private def capOrigin : Sphere :=
  ⟨S4StereographicMetric.basis 0, by
    rw [mem_sphere,dist_zero_right]
    simp [S4StereographicMetric.basis]⟩

private def capPoint (axis : Fin 4) (side : Bool) (z : E3) : Sphere := by
  classical
  exact if h : boundaryCap axis side z ∈ sphere (0 : E4) 1 then ⟨boundaryCap axis side z,h⟩
    else capOrigin

private theorem capPoint_lit (axis : Fin 4) (side : Bool) {z : E3}
    (h : boundaryCap axis side z ∈ sphere (0 : E4) 1) :
    capPoint axis side z = ⟨boundaryCap axis side z,h⟩ := by
  simp only [capPoint, dite_eq_left h]

private theorem capPoint_measurable (axis : Fin 4) (side : Bool) : Measurable (capPoint axis side) := by
  classical
  have hSet : MeasurableSet {z | boundaryCap axis side z ∈ sphere (0 : E4) 1} :=
    (isClosed_sphere.measurableSet.preimage ((cap_continuous axis side).measurable))
  have hFun : Measurable (fun z => if boundaryCap axis side z ∈ sphere (0 : E4) 1 then
      boundaryCap axis side z else (capOrigin : E4)) :=
    ((cap_continuous axis side).measurable).ite hSet measurable_const
  have hSphere (z : E3) : (if boundaryCap axis side z ∈ sphere (0 : E4) 1 then
      boundaryCap axis side z else (capOrigin : E4)) ∈ sphere (0 : E4) 1 := by
    split_ifs with hz
    · exact hz
    · exact capOrigin.2
  convert hFun.subtype_mk (h := hSphere) using 1
  funext z
  by_cases hz : boundaryCap axis side z ∈ sphere (0 : E4) 1
  · rw [capPoint_lit axis side hz]
    apply Subtype.ext
    exact (ite_eq_left hz).symm
  · have hp : capPoint axis side z = capOrigin := by
      simp only [capPoint, dite_eq_right hz]
    rw [hp]
    apply Subtype.ext
    exact (ite_eq_right hz).symm

private theorem capPoint_map_le (axis : Fin 4) (side : Bool) :
    Measure.map (capPoint axis side) (face.restrict disk) ≤ σ := by
  let P := fun q : Sphere => capProject axis (q : E4)
  let capSurface := σ.restrict (cap axis side)
  let J : E3 → ℝ≥0∞ := fun z => ENNReal.ofReal (|sign side * Real.sqrt (1 - ‖z‖ ^ 2)|⁻¹)
  have hP : Measurable P := (split axis).measurable.snd.comp measurable_subtype_coe
  have hCap : IsOpen (cap axis side) := (actualCap.1 axis side).1
  have hMap := (capMeasure axis side).2.1
  change Measure.map P capSurface = (face.restrict disk).withDensity J at hMap
  have hLow : ∀ᵐ z ∂face.restrict disk, 1 ≤ J z := by
    filter_upwards [ae_restrict_mem (μ := face) disk_open.measurableSet] with z hz
    exact ((capMeasure axis side).2.2.1 z hz).1
  have hDom := lower_density hLow
  rw [one_smul] at hDom
  have hMeas := capPoint_measurable axis side
  have hComp : (capPoint axis side ∘ P) =ᵐ[capSurface] id := by
    filter_upwards [ae_restrict_mem (μ := σ) hCap.measurableSet] with q hq
    have h := (actualCap.2.2.1 axis side q hq).2
    have hz := (actualCap.2.2.1 axis side q hq).1
    change boundaryCap axis side (P q) = (q : E4) at h
    have hp := boundaryCap_mem axis side (P q) hz
    apply Subtype.ext
    simp only [Function.comp_apply, capPoint_lit axis side hp, id_eq]
    exact h
  calc
    _ ≤ Measure.map (capPoint axis side) ((face.restrict disk).withDensity J) :=
      Measure.map_mono hDom hMeas
    _ = capSurface := by
      rw [← hMap, Measure.map_map hMeas hP, Measure.map_congr hComp, Measure.map_id]
    _ ≤ σ := Measure.restrict_le_self

private theorem half_as_product :
    ν = ((volume : Measure ℝ).restrict (Ioi 0)).prod face := by
  have hSet : half = Ioi (0 : ℝ) ×ˢ (univ : Set E3) := by
    ext x
    simp [half]
  rw [show ν = ((volume : Measure ℝ).prod face).restrict half from rfl, hSet]
  exact (Measure.restrict_prod_eq_prod_univ (Ioi 0)).symm

private theorem normal_slice_support {F : E → V} (hF : HasCompactSupport F) (z : E3) :
    HasCompactSupport (fun t : ℝ => F (t,z)) := by
  refine HasCompactSupport.intro (hF.image continuous_fst) (fun t ht => ?_)
  by_contra h
  exact ht ⟨(t,z), subset_tsupport F h, rfl⟩

private theorem tangent_slice_support {W : Type*} [Zero W] {F : E → W} (hF : HasCompactSupport F) (t : ℝ) :
    HasCompactSupport (fun z : E3 => F (t,z)) := by
  refine HasCompactSupport.intro (hF.image continuous_snd) (fun z hz => ?_)
  by_contra h
  exact hz ⟨(t,z), subset_tsupport F h, rfl⟩

private theorem smooth_flat_green {F : E → V} (hF : ContDiff ℝ ∞ F)
    (hFc : HasCompactSupport F) (k : Fin 4) :
    (∫ x : E, fderiv ℝ F x (flatBasis k) ∂ν) =
      if k = 0 then -(∫ z : E3, F (atBoundary z) ∂face) else 0 := by
  have hInt (v : E) : Integrable (fun x : E => fderiv ℝ F x v) ν :=
    ((hF.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hFc.fderiv_apply ℝ v)
  refine Fin.cases ?_ (fun l => ?_) k
  · simp only [↓reduceIte]
    have hInt0 := hInt (flatBasis 0)
    rw [half_as_product] at hInt0 ⊢
    rw [integral_prod_symm _ hInt0, ← integral_neg]
    apply integral_congr_ae
    filter_upwards with z
    let G : ℝ → V := fun t => F (t,z)
    have hG : ContDiff ℝ 1 G :=
      (hF.of_le (by simp)).comp (contDiff_id.prodMk contDiff_const)
    have hDiff (t : ℝ) : deriv G t = fderiv ℝ F (t,z) (flatBasis 0) := by
      have H : HasDerivAt (fun s : ℝ => (s,z)) ((1 : ℝ), (0 : E3)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
      exact ((hF.differentiable (by simp) (t,z)).hasFDerivAt.comp_hasDerivAt t H).deriv
    simp only [← hDiff]
    exact (normal_slice_support hFc z).integral_Ioi_deriv_eq hG 0
  · simp only [Fin.succ_ne_zero, ↓reduceIte]
    have hInt0 := hInt (flatBasis l.succ)
    rw [half_as_product] at hInt0 ⊢
    rw [integral_prod _ hInt0]
    calc
      _ = ∫ _ : ℝ, (0 : V) ∂((volume : Measure ℝ).restrict (Ioi 0)) := by
        apply integral_congr_ae
        filter_upwards with t
        let G : E3 → V := fun z => F (t,z)
        let v : E3 := EuclideanSpace.single l 1
        have hG : ContDiff ℝ ∞ G := hF.comp (contDiff_const.prodMk contDiff_id)
        have hGc : HasCompactSupport G := tangent_slice_support hFc t
        have hd (z : E3) : fderiv ℝ G z v = fderiv ℝ F (t,z) (flatBasis l.succ) := by
          have H := (hasFDerivAt_const (𝕜 := ℝ) t z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z)
          have H' := ((hF.differentiable (by simp) (t,z)).hasFDerivAt.comp z H).fderiv
          change fderiv ℝ (F ∘ Prod.mk t) z v = _
          rw [H']
          rfl
        have hdI : Integrable (fun z => fderiv ℝ G z v) face :=
          ((hG.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
            (hGc.fderiv_apply ℝ v)
        have hGI : Integrable G face := hG.continuous.integrable_of_hasCompactSupport hGc
        have hi := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
          (μ := face) (f := fun _ : E3 => (1 : ℝ)) (g := G) (v := v)
          (by
            have hZero : (fun z : E3 => fderiv ℝ (fun _ : E3 => (1 : ℝ)) z v • G z) = 0 := by
              funext z
              simp only [fderiv_const_apply, zero_apply, zero_smul, Pi.zero_apply]
            rw [hZero]
            exact integrable_zero _ _ _)
          (by simpa only [one_smul] using hdI) (by simpa only [one_smul] using hGI)
          (fun _ _ => differentiableAt_const _) (fun z _ => hG.differentiable (by simp) z)
        simpa [hd] using hi
      _ = 0 := integral_zero _ _

private theorem smooth_local_green {F : E → V} (hF : ContDiff ℝ ∞ F)
    (hFc : HasCompactSupport F) {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (k : Fin 4) :
    (∫ x : E, ψ x • fderiv ℝ F x (flatBasis k) ∂ν) +
      (∫ x : E, dc ψ k x • F x ∂ν) =
      if k = 0 then -(∫ z : E3, ψ (atBoundary z) • F (atBoundary z) ∂face) else 0 := by
  have hA : Integrable (fun x => ψ x • fderiv ℝ F x (flatBasis k)) ν :=
    (hψ.continuous.smul ((hF.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport ((hFc.fderiv_apply ℝ (flatBasis k)).smul_left)
  have hB : Integrable (fun x => dc ψ k x • F x) ν :=
    (((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).smul hF.continuous).integrable_of_hasCompactSupport hFc.smul_left
  rw [← integral_add hA hB]
  calc
    _ = ∫ x : E, fderiv ℝ (fun y => ψ y • F y) x (flatBasis k) ∂ν := by
      apply integral_congr_ae
      filter_upwards with x
      rw [fderiv_fun_smul (hψ.differentiable (by simp) x) (hF.differentiable (by simp) x)]
      rfl
    _ = _ := smooth_flat_green (hψ.smul hF) hFc.smul_left k

section LpTransport

universe uα uβ
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable {A : Type uα} {B : Type uβ} [MeasurableSpace A] [MeasurableSpace B]
variable {νa : Measure A} {μb : Measure B} {f : A → B}

private def pullLp (hf : Measurable f) {c : ℝ≥0∞} (hc : c ≠ (⊤ : ℝ≥0∞))
    (h : Measure.map f νa ≤ c • μb) : Lp V p μb →L[ℝ] Lp V p νa :=
  ((Lp.compMeasurePreservingₗᵢ ℝ f
    (show MeasurePreserving f νa (Measure.map f νa) from ⟨hf,rfl⟩)).toContinuousLinearMap).comp
    (Lp.LpToLpOfMeasureLeSMul hc h)

private theorem pullLp_read (hf : Measurable f) {c : ℝ≥0∞} (hc : c ≠ (⊤ : ℝ≥0∞))
    (h : Measure.map f νa ≤ c • μb) (u : Lp V p μb) :
    (fun x : A => pullLp hf hc h u x) =ᵐ[νa] fun x => u (f x) := by
  let hp : MeasurePreserving f νa (Measure.map f νa) := ⟨hf,rfl⟩
  let w : Lp V p (Measure.map f νa) := Lp.LpToLpOfMeasureLeSMul hc h u
  have hw : (fun y => w y) =ᵐ[Measure.map f νa] fun y => u y :=
    Lp.coeFn_LpToLpOfMeasureLeSMul hc h u
  exact (Lp.coeFn_compMeasurePreserving w hp).trans (hp.quasiMeasurePreserving.ae_eq_comp hw)

private theorem pull_aeeq {G : Type*} (hf : Measurable f) {c : ℝ≥0∞}
    (h : Measure.map f νa ≤ c • μb) {δ δ' : B → G} (hδ : δ =ᵐ[μb] δ') :
    (fun x : A => δ (f x)) =ᵐ[νa] fun x => δ' (f x) :=
  ((hf.quasiMeasurePreserving νa).mono_right (Measure.absolutelyContinuous_of_le_smul h)).ae_eq_comp hδ

private abbrev mulLp {w : A → ℝ} (hw : MemLp w (⊤ : ℝ≥0∞) νa) : Lp V p νa →L[ℝ] Lp V p νa :=
  (ContinuousLinearMap.lsmul ℝ ℝ).holderL νa (⊤ : ℝ≥0∞) p p (hw.toLp w)

private theorem mulLp_read {w : A → ℝ} (hw : MemLp w (⊤ : ℝ≥0∞) νa) (g : Lp V p νa) :
    (fun x : A => mulLp hw g x) =ᵐ[νa] fun x => w x • g x := by
  let R : ℝ →L[ℝ] V →L[ℝ] V := ContinuousLinearMap.lsmul ℝ ℝ
  have hv : (fun x : A => mulLp hw g x) =ᵐ[νa]
      fun x => (hw.toLp w) x • g x := R.coeFn_holder _ _
  filter_upwards [hv, hw.coeFn_toLp] with x hx hwx
  rw [hx, hwx]

private abbrev partner (p : ℝ≥0∞) := ENNReal.conjExponent p
local instance : Fact (1 ≤ partner p) := ⟨ENNReal.HolderConjugate.one_le (partner p) p⟩

private def localPair {w : A → ℝ} (hw : MemLp w (partner p) νa) : Lp V p νa →L[ℝ] V :=
  (ContinuousLinearMap.lsmul ℝ ℝ).lpPairing νa (partner p) p (hw.toLp w)

private theorem localPair_apply {w : A → ℝ} (hw : MemLp w (partner p) νa) (g : Lp V p νa) :
    localPair hw g = ∫ x, w x • g x ∂νa := by
  rw [localPair, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hw.coeFn_toLp] with x hx
  change (hw.toLp w) x = w x at hx
  change (hw.toLp w) x • g x = w x • g x
  rw [hx]

private theorem localPair_integrable {w : A → ℝ} (hw : MemLp w (partner p) νa) (g : Lp V p νa) :
    Integrable (fun x => w x • g x) νa := by
  have h := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V).memLp_of_bilin
    1 hw (Lp.memLp g)
  exact memLp_one_iff_integrable.mp h

omit [Fact (1 ≤ p)] in
private theorem memLp_of_indicator_ae {S : Set A} (hS : MeasurableSet S) {δ : A → V}
    (hδ : MemLp δ p (νa.restrict S)) (h0 : S.indicator δ =ᵐ[νa] δ) :
    MemLp δ p νa := by
  have h : MemLp (S.indicator δ) p νa := (memLp_indicator_iff_restrict hS).mpr hδ
  exact MemLp.ae_eq h0 h

private theorem integrable_of_indicator_ae {S : Set A} (hS : MeasurableSet S) {δ : A → V}
    (hδ : Integrable δ (νa.restrict S)) (h0 : S.indicator δ =ᵐ[νa] δ) :
    Integrable δ νa :=
  ((integrable_indicator_iff hS).mpr hδ).congr h0

private theorem integral_of_indicator_ae {S : Set A} (hS : MeasurableSet S) {δ : A → V}
    (h0 : S.indicator δ =ᵐ[νa] δ) :
    (∫ x, δ x ∂νa) = ∫ x in S, δ x ∂νa := by
  rw [← integral_indicator hS]
  exact integral_congr_ae h0.symm

end LpTransport

private abbrev originalBasis := S4StereographicMetric.basis

private abbrev valueSlot (axis : Fin 4) (side : Bool) (χ : E → ℝ)
    (g : Fin 4 → E4 → V) (j : Fin 4) (x : E) : V :=
  χ x • ∑ i : Fin 4, tDerivative axis side j i x • g i (flatCollar axis side x)

private abbrev jetSlot (axis : Fin 4) (side : Bool) (χ : E → ℝ)
    (g : Fin 4 → E4 → V) (dg : Fin 4 → Fin 4 → E4 → V)
    (k j : Fin 4) (x : E) : V :=
  dc χ k x • (∑ i : Fin 4, tDerivative axis side j i x • g i (flatCollar axis side x)) +
    χ x • ∑ i : Fin 4, (dc (tDerivative axis side j i) k x • g i (flatCollar axis side x) +
      tDerivative axis side j i x •
        (∑ l : Fin 4, tDerivative axis side k l x • dg i l (flatCollar axis side x)))

private abbrev faceSlot (axis : Fin 4) (side : Bool) (χ : E → ℝ)
    (g : Fin 4 → Sphere → V) (j : Fin 4) (z : E3) : V :=
  letI : Decidable (boundaryCap axis side z ∈ sphere (0 : E4) 1) := Classical.propDecidable _
  if h : boundaryCap axis side z ∈ sphere (0 : E4) 1 then
    χ (atBoundary z) • ∑ i : Fin 4,
      tDerivative axis side j i (atBoundary z) • g i ⟨boundaryCap axis side z,h⟩
  else 0

private lemma value_support (axis : Fin 4) (side : Bool) (χ : E → ℝ)
    (g : Fin 4 → E4 → V) (j : Fin 4) : Function.support (valueSlot axis side χ g j) ⊆ tsupport χ := by
  intro x hx
  by_contra h
  have hz := cutoff_zero_outside h
  exact hx (by simp only [valueSlot, hz, zero_smul])

private lemma jet_support (axis : Fin 4) (side : Bool) (χ : E → ℝ)
    (g : Fin 4 → E4 → V) (dg : Fin 4 → Fin 4 → E4 → V)
    (k j : Fin 4) : Function.support (jetSlot axis side χ g dg k j) ⊆ tsupport χ := by
  intro x hx
  by_contra h
  have hz := cutoff_zero_outside h
  have hdz := cutoff_derivative_zero_outside h k
  exact hx (by simp only [jetSlot, hz, hdz, zero_smul, add_zero])

private lemma face_support (axis : Fin 4) (side : Bool) {χ : E → ℝ}
    (hχs : tsupport χ ⊆ extendedStrip) (g : Fin 4 → Sphere → V) (j : Fin 4) :
    Function.support (faceSlot axis side χ g j) ⊆ disk := by
  intro z hz
  by_contra hn
  have h0 : χ (atBoundary z) = 0 :=
    cutoff_zero_outside (fun h => hn ((hχs h).2))
  apply hz
  unfold faceSlot
  split <;> simp only [h0, zero_smul]

private theorem value_smooth (axis : Fin 4) (side : Bool) {χ : E → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ extendedStrip) {F : Fin 4 → E4 → V}
    (hF : ∀ i, ContDiff ℝ ∞ (F i)) (j : Fin 4) : ContDiff ℝ ∞ (valueSlot axis side χ F j) :=
  localized_smooth hχ hχs
    (ContDiffOn.sum fun i _ => (cap_column_smooth axis side j i).smul
      ((hF i).comp_contDiffOn (collar_smooth axis side)))

private theorem derivative_in_basis (F : E4 → V) (x v : E4) :
    fderiv ℝ F x v = ∑ l : Fin 4, v l • fderiv ℝ F x (originalBasis l) := by
  have hExpand : (∑ l : Fin 4, v l • originalBasis l) = v := by
    simpa only [originalBasis, S4StereographicMetric.basis, ← EuclideanSpace.basisFun_apply,
      EuclideanSpace.basisFun_repr] using (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v
  calc
    _ = fderiv ℝ F x (∑ l : Fin 4, v l • originalBasis l) := congrArg _ hExpand.symm
    _ = _ := by simp only [map_sum, map_smul]

set_option backward.isDefEq.respectTransparency false in
private theorem smooth_jet_formula (axis : Fin 4) (side : Bool) {χ : E → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ extendedStrip) {F : Fin 4 → E4 → V}
    (hF : ∀ i, ContDiff ℝ ∞ (F i)) (k j : Fin 4) (x : E) :
    fderiv ℝ (valueSlot axis side χ F j) x (flatBasis k) =
      jetSlot axis side χ F (fun i l y => fderiv ℝ (F i) y (originalBasis l)) k j x := by
  by_cases hx : x ∈ extendedStrip
  · let φ := flatCollar axis side
    let f i : E → V := fun y => F i (φ y)
    let w i := tDerivative axis side j i
    have hxd : ∀ i, DifferentiableAt ℝ (w i) x := fun i =>
      ((cap_column_smooth axis side j i).contDiffAt (extended_open.mem_nhds hx)).differentiableAt (by simp)
    have hφd : DifferentiableAt ℝ φ x :=
      ((collar_smooth axis side).contDiffAt (extended_open.mem_nhds hx)).differentiableAt (by simp)
    have hfd : ∀ i, DifferentiableAt ℝ (f i) x := fun i =>
      ((hF i).differentiable (by simp) (φ x)).comp x hφd
    have hchain (i : Fin 4) : fderiv ℝ (f i) x (flatBasis k) =
        ∑ l : Fin 4, tDerivative axis side k l x • fderiv ℝ (F i) (φ x) (originalBasis l) := by
      change fderiv ℝ (F i ∘ φ) x (flatBasis k) = _
      rw [fderiv_comp x ((hF i).differentiable (by simp) (φ x)) hφd]
      exact derivative_in_basis (F i) (φ x) (fderiv ℝ φ x (flatBasis k))
    let _ : NormedSpace ℝ V := inferInstance
    have hterms (i : Fin 4) : DifferentiableAt ℝ (fun y => w i y • f i y) x :=
      DifferentiableAt.smul (𝕜' := ℝ) (c := w i) (f := f i) (hxd i) (hfd i)
    have hsum : DifferentiableAt ℝ (fun y => ∑ i : Fin 4, w i y • f i y) x :=
      DifferentiableAt.fun_sum fun i _ => hterms i
    have heach (i : Fin 4) : fderiv ℝ (fun y => w i y • f i y) x (flatBasis k) =
        dc (w i) k x • f i x + w i x •
          (∑ l : Fin 4, tDerivative axis side k l x • fderiv ℝ (F i) (φ x) (originalBasis l)) := by
      rw [fderiv_fun_smul (𝕜' := ℝ) (c := w i) (f := f i) (hxd i) (hfd i)]
      change w i x • fderiv ℝ (f i) x (flatBasis k) + dc (w i) k x • f i x = _
      rw [hchain, add_comm]
    change fderiv ℝ (fun y => χ y • ∑ i : Fin 4, w i y • f i y) x (flatBasis k) = _
    rw [fderiv_fun_smul (𝕜' := ℝ) (hχ.differentiable (by simp) x) hsum,
      fderiv_fun_sum (fun i _ => hterms i)]
    simp only [add_apply, smul_apply,
      sum_apply, heach]
    exact add_comm _ _
  · have ht : x ∉ tsupport χ := fun h => hx (hχs h)
    have hN := (isClosed_tsupport χ).isOpen_compl.mem_nhds (show x ∈ (tsupport χ)ᶜ from ht)
    have he : valueSlot axis side χ F j =ᶠ[nhds x] fun _ => (0 : V) := by
      filter_upwards [hN] with y hy
      exact notMem_support.mp (fun h => hy (value_support axis side χ F j h))
    rw [he.fderiv_eq, fderiv_const_apply, zero_apply]
    exact (notMem_support.mp (fun h => ht (jet_support axis side χ _ _ k j h))).symm

private theorem normal_face_zero {χ : E → ℝ}
    (hχs : tsupport χ ⊆ extendedStrip) {axis : Fin 4} {side : Bool}
    {h : Fin 4 → Sphere → V}
    (hn : (fun q : Sphere => ∑ i : Fin 4, (q : E4) i • h i q) =ᵐ[σ] (0 : Sphere → V)) :
    faceSlot axis side χ h 0 =ᵐ[face] (0 : E3 → V) := by
  have hdom : Measure.map (capPoint axis side) (face.restrict disk) ≤ (1 : ℝ≥0∞) • σ := by
    simpa only [one_smul] using capPoint_map_le axis side
  have hn' := pull_aeeq (capPoint_measurable axis side) hdom hn
  have hOn := (ae_restrict_iff' disk_open.measurableSet).mp hn'
  filter_upwards [hOn] with z hz
  by_cases hd : z ∈ disk
  · have hm := boundaryCap_mem axis side z hd
    have hc := hz hd
    rw [capPoint_lit axis side hm] at hc
    change (∑ i : Fin 4, (boundaryCap axis side z) i • h i ⟨_,hm⟩) = 0 at hc
    unfold faceSlot
    rw [dite_eq_left hm]
    simp only [tDerivative, normal_column axis side z hd, PiLp.neg_apply, neg_smul,
      Finset.sum_neg_distrib, hc, neg_zero, smul_zero, Pi.zero_apply]
  · exact notMem_support.mp (fun h => hd (face_support axis side hχs _ 0 h))

private abbrev νstrip := ν.restrict strip

private theorem half_strip_eq : νstrip = (volume : Measure E).restrict strip := by
  rw [νstrip,ν, Measure.restrict_restrict strip_open.measurableSet,
    inter_eq_left.mpr inter_subset_left]

private theorem νstrip_map_le (axis : Fin 4) (side : Bool) :
    Measure.map (flatCollar axis side) νstrip ≤ (8 : ℝ≥0∞) • μ := by
  rw [half_strip_eq]
  exact flatCollar_map_le axis side
private abbrev νdisk := face.restrict disk

private abbrev valueCoeff (axis : Fin 4) (side : Bool) (χ : E → ℝ) (j i : Fin 4) (x : E) : ℝ :=
  χ x * tDerivative axis side j i x

private abbrev valueJetCoeff (axis : Fin 4) (side : Bool) (χ : E → ℝ)
    (k j i : Fin 4) (x : E) : ℝ :=
  dc χ k x * tDerivative axis side j i x + χ x * dc (tDerivative axis side j i) k x

private abbrev jetCoeff (axis : Fin 4) (side : Bool) (χ : E → ℝ)
    (k j i l : Fin 4) (x : E) : ℝ :=
  χ x * (tDerivative axis side j i x * tDerivative axis side k l x)

private theorem compact_smooth_weight {χ f : E → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ extendedStrip)
    (hf : ContDiffOn ℝ ∞ f extendedStrip) :
    Continuous (fun x => χ x * f x) ∧ HasCompactSupport (fun x => χ x * f x) :=
  ⟨(localized_smooth hχ hχs hf).continuous, localized_support hχc f⟩

private theorem weight_memLp (axis : Fin 4) (side : Bool) {χ : E → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ extendedStrip) :
    (∀ j i, MemLp (valueCoeff axis side χ j i) (⊤ : ℝ≥0∞) νstrip ∧
      MemLp (fun z : E3 => valueCoeff axis side χ j i (atBoundary z)) (⊤ : ℝ≥0∞) νdisk) ∧
    (∀ k j i, MemLp (valueJetCoeff axis side χ k j i) (⊤ : ℝ≥0∞) νstrip) ∧
    (∀ k j i l, MemLp (jetCoeff axis side χ k j i l) (⊤ : ℝ≥0∞) νstrip) := by
  have hVal (j i : Fin 4) := compact_smooth_weight hχ hχc hχs (cap_column_smooth axis side j i)
  refine ⟨fun j i => ⟨(hVal j i).1.memLp_of_hasCompactSupport (hVal j i).2, ?_⟩, ?_, ?_⟩
  · have hb : Continuous atBoundary := continuous_const.prodMk continuous_id
    have hs : HasCompactSupport (fun z => valueCoeff axis side χ j i (atBoundary z)) :=
      tangent_slice_support (hVal j i).2 0
    exact ((hVal j i).1.comp hb).memLp_of_hasCompactSupport hs
  · intro k j i
    have hd : ContDiff ℝ ∞ (dc χ k) := (hχ.fderiv_right (by simp)).clm_apply contDiff_const
    have hD1 := compact_smooth_weight hd (hχc.fderiv_apply ℝ (flatBasis k))
      ((tsupport_fderiv_apply_subset ℝ (flatBasis k)).trans hχs) (cap_column_smooth axis side j i)
    have hD2 := compact_smooth_weight hχ hχc hχs (cap_column_derivative_smooth axis side k j i)
    exact (hD1.1.add hD2.1).memLp_of_hasCompactSupport (hD1.2.add hD2.2)
  · intro k j i l
    have h := compact_smooth_weight hχ hχc hχs
      ((cap_column_smooth axis side j i).mul (cap_column_smooth axis side k l))
    exact h.1.memLp_of_hasCompactSupport h.2

section SlotMaps

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

private abbrev U := Lp V p μ
private abbrev B₀ := Lp V p σ
private abbrev Jets := (U (p := p)) × (Fin 4 → U (p := p))
private abbrev Gᵢ := Lp V p νstrip
private abbrev Gₛ := Lp V p νdisk

private abbrev selectColumn (X : Submodule ℝ (Jets (p := p))) (i : Fin 4) :
    (Fin 4 → X) →L[ℝ] X :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => X) i

private abbrev readValue (X : Submodule ℝ (Jets (p := p))) (i : Fin 4) :
    (Fin 4 → X) →L[ℝ] U (p := p) :=
  (ContinuousLinearMap.fst ℝ (U (p := p)) (Fin 4 → U (p := p))).comp
    (X.subtypeL.comp (selectColumn X i))

private abbrev readJet (X : Submodule ℝ (Jets (p := p))) (i l : Fin 4) :
    (Fin 4 → X) →L[ℝ] U (p := p) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => U (p := p)) l).comp
    ((ContinuousLinearMap.snd ℝ (U (p := p)) (Fin 4 → U (p := p))).comp
      (X.subtypeL.comp (selectColumn X i)))

private abbrev bulkPull (axis : Fin 4) (side : Bool) : U (p := p) →L[ℝ] Gᵢ (p := p) :=
  pullLp (collar_continuous axis side).measurable (by norm_num) (νstrip_map_le axis side)

private abbrev surfPull (axis : Fin 4) (side : Bool) : B₀ (p := p) →L[ℝ] Gₛ (p := p) :=
  pullLp (capPoint_measurable axis side) ENNReal.one_ne_top (by simpa only [one_smul] using capPoint_map_le axis side)

omit [Fact (1 ≤ p)] in
private theorem sum_lp_read {A : Type*} [MeasurableSpace A] {m : Measure A}
    (u : Fin 4 → Lp V p m) (g : Fin 4 → A → V)
    (hg : ∀ i, (fun x => u i x) =ᵐ[m] g i) :
    (fun x => (∑ i : Fin 4, u i) x) =ᵐ[m] fun x => ∑ i : Fin 4, g i x := by
  filter_upwards [Lp.coeFn_finsetSum Finset.univ u, Filter.eventually_all.2 hg] with x hx h
  rw [hx]
  simp only [Finset.sum_apply, h]

private theorem mul_pull_read {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {m : Measure A} {n : Measure B} {f : A → B} (hf : Measurable f) {c : ℝ≥0∞} (hc : c ≠ (⊤ : ℝ≥0∞))
    (hDom : Measure.map f m ≤ c • n) {w : A → ℝ} (hw : MemLp w (⊤ : ℝ≥0∞) m)
    (u : Lp V p n) :
    (fun x : A => (mulLp hw (pullLp hf hc hDom u)) x) =ᵐ[m] fun x => w x • u (f x) := by
  filter_upwards [mulLp_read hw (pullLp hf hc hDom u), pullLp_read hf hc hDom u] with x h h'
  exact h.trans (congrArg (w x • ·) h')

private theorem combine_strip_slots (axis : Fin 4) (side : Bool) {χ : E → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ extendedStrip)
    (X : Submodule ℝ (Jets (p := p))) (tr : X →L[ℝ] B₀ (p := p)) :
    ∃ (v : Fin 4 → (Fin 4 → X) →L[ℝ] Gᵢ (p := p))
      (dj : Fin 4 → Fin 4 → (Fin 4 → X) →L[ℝ] Gᵢ (p := p))
      (τ : Fin 4 → (Fin 4 → X) →L[ℝ] Gₛ (p := p)),
      (∀ a j, (fun x => v j a x) =ᵐ[νstrip]
        valueSlot axis side χ (fun i x => (a i).val.1 x) j) ∧
      (∀ a k j, (fun x => dj k j a x) =ᵐ[νstrip]
        jetSlot axis side χ (fun i x => (a i).val.1 x) (fun i l x => (a i).val.2 l x) k j) ∧
      (∀ a j, (fun z => τ j a z) =ᵐ[νdisk]
        faceSlot axis side χ (fun i z => tr (a i) z) j) := by
  obtain ⟨hVal,hJ₀,hJ₁⟩ := weight_memLp axis side hχ hχc hχs
  let VB (j i : Fin 4) : (Fin 4 → X) →L[ℝ] Gᵢ (p := p) := ((mulLp (hVal j i).1).comp (bulkPull axis side)).comp (readValue X i)
  let JB (k j i : Fin 4) : (Fin 4 → X) →L[ℝ] Gᵢ (p := p) := ((mulLp (hJ₀ k j i)).comp (bulkPull axis side)).comp (readValue X i)
  let JD (k j i l : Fin 4) : (Fin 4 → X) →L[ℝ] Gᵢ (p := p) := ((mulLp (hJ₁ k j i l)).comp (bulkPull axis side)).comp (readJet X i l)
  let FB (j i : Fin 4) : (Fin 4 → X) →L[ℝ] Gₛ (p := p) := ((mulLp (hVal j i).2).comp (surfPull axis side)).comp
    (tr.comp (selectColumn X i))
  let v (j : Fin 4) := ∑ i : Fin 4, VB j i
  let dj (k j : Fin 4) := ∑ i : Fin 4, (JB k j i + ∑ l : Fin 4, JD k j i l)
  let τ (j : Fin 4) := ∑ i : Fin 4, FB j i
  have hMF := (collar_continuous axis side).measurable
  have hDom := νstrip_map_le axis side
  refine ⟨v,dj,τ,?_,?_,?_⟩
  · intro a j
    have he := sum_lp_read (fun i => VB j i a)
      (fun i x => valueCoeff axis side χ j i x • (a i).val.1 (flatCollar axis side x))
      (fun i => mul_pull_read hMF (by norm_num) hDom (hVal j i).1 ((a i).val.1))
    filter_upwards [he] with x hx
    simpa only [v, sum_apply, valueSlot, Finset.smul_sum, valueCoeff, mul_smul] using hx
  · intro a k j
    let g₀ (i : Fin 4) (x : E) := valueJetCoeff axis side χ k j i x • (a i).val.1 (flatCollar axis side x)
    let g₁ (i l : Fin 4) (x : E) := jetCoeff axis side χ k j i l x • (a i).val.2 l (flatCollar axis side x)
    have hB (i : Fin 4) : (fun x => JB k j i a x) =ᵐ[νstrip] g₀ i :=
      mul_pull_read hMF (by norm_num) hDom (hJ₀ k j i) (a i).val.1
    have hD (i : Fin 4) : (fun x => (∑ l : Fin 4, JD k j i l a) x) =ᵐ[νstrip] fun x => ∑ l : Fin 4, g₁ i l x :=
      sum_lp_read (fun l => JD k j i l a) (g₁ i)
        (fun l => mul_pull_read hMF (by norm_num) hDom (hJ₁ k j i l) ((a i).val.2 l))
    have hA (i : Fin 4) : (fun x => (JB k j i a + (∑ l : Fin 4, JD k j i l a)) x) =ᵐ[νstrip]
        fun x => g₀ i x + (∑ l : Fin 4, g₁ i l x) :=
      (Lp.coeFn_add _ _).trans ((hB i).add (hD i))
    have he := sum_lp_read (fun i => JB k j i a + (∑ l : Fin 4, JD k j i l a))
      (fun i x => g₀ i x + (∑ l : Fin 4, g₁ i l x)) hA
    filter_upwards [he] with x hx
    simp only [dj, sum_apply, add_apply]
    rw [hx]
    simp only [g₀, g₁, valueJetCoeff, jetCoeff, jetSlot, add_smul, mul_smul,
      Finset.smul_sum, Finset.sum_add_distrib, smul_add, add_assoc]
  · intro a j
    have hFDom : Measure.map (capPoint axis side) νdisk ≤ (1 : ℝ≥0∞) • σ := by
      simpa only [one_smul] using capPoint_map_le axis side
    have he := sum_lp_read (fun i => FB j i a)
      (fun i z => valueCoeff axis side χ j i (atBoundary z) • tr (a i) (capPoint axis side z))
      (fun i => mul_pull_read (capPoint_measurable axis side) ENNReal.one_ne_top hFDom
        (hVal j i).2 (tr (a i)))
    filter_upwards [he, ae_restrict_mem (μ := face) disk_open.measurableSet] with z hz hd
    simp only [τ, sum_apply]
    rw [hz]
    have hm := boundaryCap_mem axis side z hd
    simp only [faceSlot, dite_eq_left hm, capPoint_lit axis side hm, valueCoeff, mul_smul, Finset.smul_sum]

end SlotMaps

private theorem bulk_indicator {F : E → V} (h : Function.support F ⊆ extendedStrip) :
    strip.indicator F =ᵐ[ν] F := by
  filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) half_open.measurableSet] with x hx
  by_cases he : x ∈ extendedStrip
  · exact indicator_of_mem (show x ∈ strip from ⟨hx,he⟩) F
  · have hn : x ∉ strip := fun h => he h.2
    rw [indicator_of_notMem hn]
    exact (notMem_support.mp (fun h' => he (h h'))).symm

private theorem face_indicator {F : E3 → V} (h : Function.support F ⊆ disk) :
    disk.indicator F =ᵐ[face] F := by
  apply ae_of_all
  intro x
  by_cases hx : x ∈ disk
  · exact indicator_of_mem hx F
  · rw [indicator_of_notMem hx]
    exact (notMem_support.mp (fun hx' => hx (h hx'))).symm

section PassageToLimit

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

private abbrev Agrees (a : Jets (p := p)) (F : E4 → V) : Prop :=
  (fun x : E4 => a.1 x) =ᵐ[μ] F ∧
    ∀ i : Fin 4, (fun x : E4 => a.2 i x) =ᵐ[μ] fun x => fderiv ℝ F x (originalBasis i)

private abbrev TraceAgreement (X : Submodule ℝ (Jets (p := p))) (tr : X →L[ℝ] B₀ (p := p)) : Prop :=
  ∀ (a : X) (F : E4 → V), ContDiff ℝ ∞ F → HasCompactSupport F → Agrees a.val F →
    (fun θ : Sphere => tr a θ) =ᵐ[σ] fun θ => F (θ : E4)

private abbrev TraceApproximation (X : Submodule ℝ (Jets (p := p))) : Prop :=
  ∀ a : X, ∃ (F : ℕ → E4 → V) (v : ℕ → X),
    (∀ m, ContDiff ℝ ∞ (F m) ∧ HasCompactSupport (F m) ∧ Agrees (v m).val (F m)) ∧
    Tendsto v atTop (nhds a)

private theorem smooth_slot_reads (axis : Fin 4) (side : Bool) {χ : E → ℝ}
    (X : Submodule ℝ (Jets (p := p))) (tr : X →L[ℝ] B₀ (p := p))
    (hTr : TraceAgreement X tr) (a : Fin 4 → X)
    (F : Fin 4 → E4 → V) (hF : ∀ i, ContDiff ℝ ∞ (F i) ∧ HasCompactSupport (F i) ∧ Agrees (a i).val (F i)) :
    (∀ j, valueSlot axis side χ (fun i x => (a i).val.1 x) j =ᵐ[νstrip] valueSlot axis side χ F j) ∧
    (∀ k j, jetSlot axis side χ (fun i x => (a i).val.1 x) (fun i l x => (a i).val.2 l x) k j
      =ᵐ[νstrip] jetSlot axis side χ F (fun i l x => fderiv ℝ (F i) x (originalBasis l)) k j) ∧
    (∀ j, faceSlot axis side χ (fun i q => tr (a i) q) j =ᵐ[νdisk]
      fun z => valueSlot axis side χ F j (atBoundary z)) := by
  have hC := (collar_continuous axis side).measurable
  have hD := νstrip_map_le axis side
  have hValue : ∀ᵐ x ∂νstrip, ∀ i : Fin 4, (a i).val.1 (flatCollar axis side x) = F i (flatCollar axis side x) :=
    Filter.eventually_all.2 fun i => pull_aeeq hC hD (hF i).2.2.1
  have hJet : ∀ᵐ x ∂νstrip, ∀ i l : Fin 4, (a i).val.2 l (flatCollar axis side x) =
      fderiv ℝ (F i) (flatCollar axis side x) (originalBasis l) :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun l => pull_aeeq hC hD ((hF i).2.2.2 l)
  refine ⟨?_, ?_, ?_⟩
  · intro j
    filter_upwards [hValue] with x hx
    simp only [valueSlot, hx]
  · intro k j
    filter_upwards [hValue,hJet] with x hx hy
    simp only [jetSlot, hx, hy]
  · intro j
    have hDom : Measure.map (capPoint axis side) νdisk ≤ (1 : ℝ≥0∞) • σ := by
      simpa only [one_smul] using capPoint_map_le axis side
    have hh : ∀ᵐ z ∂νdisk, ∀ i : Fin 4, tr (a i) (capPoint axis side z) =
        F i (capPoint axis side z : E4) :=
      Filter.eventually_all.2 fun i => pull_aeeq (capPoint_measurable axis side) hDom
        (hTr (a i) (F i) (hF i).1 (hF i).2.1 (hF i).2.2)
    filter_upwards [ae_restrict_mem (μ := face) disk_open.measurableSet, hh] with z hz he
    have hm := boundaryCap_mem axis side z hz
    simp only [capPoint_lit axis side hm] at he
    simp only [faceSlot, valueSlot, dite_eq_left hm, he, flatCollar, atBoundary,
      sub_zero, one_smul]

private theorem test_pair {A : Type*} [MeasurableSpace A] {m : Measure A} {s : Set A}
    (hs : MeasurableSet s) {w : A → ℝ} (hw : MemLp w (partner p) (m.restrict s))
    (v : Lp V p (m.restrict s)) {F : A → V} (hv : (fun x => v x) =ᵐ[m.restrict s] F)
    (hF : s.indicator F =ᵐ[m] F) :
    Integrable (fun x => w x • F x) m ∧ localPair hw v = ∫ x, w x • F x ∂m := by
  have hV : (fun x => w x • v x) =ᵐ[m.restrict s] fun x => w x • F x :=
    hv.mono fun x h => congrArg (w x • ·) h
  have hEq : s.indicator (fun x => w x • F x) =ᵐ[m] fun x => w x • F x := by
    filter_upwards [hF] with x hx
    by_cases h : x ∈ s
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h] at hx ⊢
      rw [← hx, smul_zero]
  exact ⟨integrable_of_indicator_ae hs ((localPair_integrable hw v).congr hV) hEq,
    (localPair_apply hw v).trans
      ((integral_congr_ae hV).trans (integral_of_indicator_ae hs hEq).symm)⟩

private theorem flat_cap_rows_exact :
  let S := Sphere
  let σ := σ
  let μhalf := ν
  let σ₀ := face
  ∀ (X : Submodule ℝ (Jets (p := p))) (tr : X →L[ℝ] B₀ (p := p)),
    TraceAgreement X tr → TraceApproximation X →
    ∀ (a : Fin 4 → X),
      (fun θ : S => ∑ i : Fin 4, (θ : E4) i • tr (a i) θ) =ᵐ[σ] (0 : S → V) →
      ∀ (axis : Fin 4) (side : Bool) (χ : E → ℝ),
        ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ extendedStrip →
        let val := valueSlot axis side χ (fun i x => (a i).val.1 x)
        let jet := jetSlot axis side χ (fun i x => (a i).val.1 x) (fun i l x => (a i).val.2 l x)
        let trace := faceSlot axis side χ (fun i q => tr (a i) q)
        (∀ j, MemLp (val j) p μhalf ∧ MemLp (trace j) p σ₀) ∧
        (∀ k j, MemLp (jet k j) p μhalf) ∧
        (∀ (ψ : E → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ k j : Fin 4,
          Integrable (fun x : E => ψ x • jet k j x) μhalf ∧
          Integrable (fun x : E => dc ψ k x • val j x) μhalf ∧
          Integrable (fun z : E3 => ψ (atBoundary z) • trace j z) σ₀ ∧
          (∫ x : E, ψ x • jet k j x ∂μhalf) + (∫ x : E, dc ψ k x • val j x ∂μhalf) =
            if k = 0 then -(∫ z : E3, ψ (atBoundary z) • trace j z ∂σ₀) else 0) ∧
        (trace 0 =ᵐ[σ₀] (0 : E3 → V)) ∧
        (∀ j, Function.support (val j) ∩ half ⊆ tsupport χ) ∧
        ∀ k j, Function.support (jet k j) ∩ half ⊆ tsupport χ := by
  dsimp only
  intro X tr hTr hApprox a hNormal axis side χ hχ hχc hχs
  let val (a : Fin 4 → X) := valueSlot axis side χ (fun i x => (a i).val.1 x)
  let jet (a : Fin 4 → X) := jetSlot axis side χ (fun i x => (a i).val.1 x) (fun i l x => (a i).val.2 l x)
  let trace (a : Fin 4 → X) := faceSlot axis side χ (fun i q => tr (a i) q)
  obtain ⟨v,jets,τ,hv,hj,hτ⟩ := combine_strip_slots axis side hχ hχc hχs X tr
  have hsV (a : Fin 4 → X) (j : Fin 4) : Function.support (val a j) ⊆ tsupport χ :=
    value_support axis side χ _ j
  have hsJ (a : Fin 4 → X) (k j : Fin 4) : Function.support (jet a k j) ⊆ tsupport χ :=
    jet_support axis side χ _ _ k j
  have hsF (a : Fin 4 → X) (j : Fin 4) : Function.support (trace a j) ⊆ disk :=
    face_support axis side hχs _ j
  refine ⟨fun j => ⟨?_,?_⟩, ?_, ?_, normal_face_zero hχs hNormal,
    fun j _ hx => hsV a j hx.1, fun k j _ hx => hsJ a k j hx.1⟩
  · apply memLp_of_indicator_ae strip_open.measurableSet _ (bulk_indicator ((hsV a j).trans hχs))
    exact MemLp.ae_eq (hv a j) (Lp.memLp (v j a))
  · exact memLp_of_indicator_ae disk_open.measurableSet (MemLp.ae_eq (hτ a j) (Lp.memLp (τ j a)))
      (face_indicator (hsF a j))
  · intro k j
    apply memLp_of_indicator_ae strip_open.measurableSet _ (bulk_indicator ((hsJ a k j).trans hχs))
    exact MemLp.ae_eq (hj a k j) (Lp.memLp (jets k j a))
  · intro ψ hψ hψc k j
    have hψD : Continuous (dc ψ k) := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hψB : Continuous (fun z => ψ (atBoundary z)) :=
      hψ.continuous.comp (continuous_const.prodMk continuous_id)
    have hψBc : HasCompactSupport (fun z => ψ (atBoundary z)) :=
      tangent_slice_support hψc 0
    have hwA : MemLp ψ (partner p) (ν.restrict strip) :=
      hψ.continuous.memLp_of_hasCompactSupport hψc
    have hwB : MemLp (dc ψ k) (partner p) (ν.restrict strip) :=
      hψD.memLp_of_hasCompactSupport (hψc.fderiv_apply ℝ (flatBasis k))
    have hwC : MemLp (fun z => ψ (atBoundary z)) (partner p) νdisk :=
      hψB.memLp_of_hasCompactSupport hψBc
    let LA := (localPair hwA).comp (jets k j)
    let LB := (localPair hwB).comp (v j)
    let LC := (localPair hwC).comp (τ j)
    have evalA (u : Fin 4 → X) : Integrable (fun x => ψ x • jet u k j x) ν ∧
        LA u = ∫ x : E, ψ x • jet u k j x ∂ν := by
      exact test_pair strip_open.measurableSet hwA (jets k j u) (hj u k j)
        (bulk_indicator ((hsJ u k j).trans hχs))
    have evalB (u : Fin 4 → X) : Integrable (fun x => dc ψ k x • val u j x) ν ∧
        LB u = ∫ x : E, dc ψ k x • val u j x ∂ν := by
      exact test_pair strip_open.measurableSet hwB (v j u) (hv u j)
        (bulk_indicator ((hsV u j).trans hχs))
    have evalC (u : Fin 4 → X) : Integrable (fun z => ψ (atBoundary z) • trace u j z) face ∧
        LC u = ∫ z : E3, ψ (atBoundary z) • trace u j z ∂face :=
      test_pair disk_open.measurableSet hwC (τ j u) (hτ u j)
        (face_indicator (hsF u j))
    refine ⟨(evalA a).1,(evalB a).1,(evalC a).1,?_⟩
    choose F c hc hL using fun i => hApprox (a i)
    let seq (n : ℕ) (i : Fin 4) := c i n
    have hl : Tendsto seq atTop (nhds a) :=
      tendsto_pi_nhds.mpr fun i => hL i
    have seqRow (n : ℕ) : LA (seq n) + LB (seq n) = if k = 0 then -LC (seq n) else 0 := by
      let Fn (i : Fin 4) := F i n
      let G := valueSlot axis side χ Fn j
      let dFn (i l : Fin 4) (x : E4) := fderiv ℝ (Fn i) x (originalBasis l)
      let eqVal := jetSlot axis side χ Fn dFn k j
      have hSmooth : ContDiff ℝ ∞ G := value_smooth axis side hχ hχs (fun i => (hc i n).1) j
      have hCompact : HasCompactSupport G :=
        localized_support (W := V) hχc
          (fun x : E => ∑ i : Fin 4, tDerivative axis side j i x • Fn i (flatCollar axis side x))
      have hNative := smooth_local_green (F := G) hSmooth hCompact hψ k
      have hRead := smooth_slot_reads axis side (χ := χ) X tr hTr (seq n) Fn (fun i => hc i n)
      have hD (x : E) : fderiv ℝ G x (flatBasis k) = eqVal x :=
        smooth_jet_formula axis side hχ hχs (fun i => (hc i n).1) k j x
      simp only [hD] at hNative
      have hsAdjV : Function.support G ⊆ tsupport χ := value_support axis side χ Fn j
      have hsAdjJ : Function.support eqVal ⊆ tsupport χ := jet_support axis side χ Fn dFn k j
      have hsAdjC : Function.support (fun z => G (atBoundary z)) ⊆ disk := by
        intro z hz
        exact (hχs (hsAdjV hz)).2
      have ea : LA (seq n) = ∫ x : E, ψ x • eqVal x ∂ν := by
        have h₀ := (hj (seq n) k j).trans (hRead.2.1 k j)
        exact (test_pair strip_open.measurableSet hwA (jets k j (seq n)) h₀
          (bulk_indicator (hsAdjJ.trans hχs))).2
      have eb : LB (seq n) = ∫ x : E, dc ψ k x • G x ∂ν := by
        have h₀ := (hv (seq n) j).trans (hRead.1 j)
        exact (test_pair strip_open.measurableSet hwB (v j (seq n)) h₀
          (bulk_indicator (hsAdjV.trans hχs))).2
      have ec : LC (seq n) = ∫ z : E3, ψ (atBoundary z) • G (atBoundary z) ∂face :=
        (test_pair disk_open.measurableSet hwC (τ j (seq n)) ((hτ (seq n) j).trans (hRead.2.2 j))
          (face_indicator hsAdjC)).2
      rwa [ea, eb, ec]
    have hLeft := ((LA.continuous.tendsto a).comp hl).add ((LB.continuous.tendsto a).comp hl)
    have hRight : Tendsto (fun n => if k = 0 then -LC (seq n) else 0) atTop
        (nhds (if k = 0 then -LC a else 0)) := by
      by_cases hk : k = 0
      · simp only [ite_eq_left hk]
        exact ((LC.continuous.tendsto a).comp hl).neg
      · simp only [ite_eq_right hk]
        exact tendsto_const_nhds
    have h := tendsto_nhds_unique hLeft (hRight.congr' (Eventually.of_forall fun n => (seqRow n).symm))
    rwa [(evalA a).2, (evalB a).2, (evalC a).2] at h

end PassageToLimit

theorem the_same_normal_zero_ball_jets_have_their_actual_flat_cap_rows :
  let B := Metric.ball (0 : E4) 1
  let S := ↥(Metric.sphere (0 : E4) 1)
  let μ := (volume : Measure E4).restrict B
  let σ : Measure S := (volume : Measure E4).toSphere
  let μhalf := (volume : Measure E).restrict half
  let σ₀ : Measure E3 := volume
  let b := S4StereographicMetric.basis
  let dc := fun (f : E → ℝ) (k : Fin 4) (x : E) => fderiv ℝ f x (flatBasis k)
  ∀ p : ℝ≥0∞, ∀ [Fact (1 ≤ p)], (p = 2 ∨ p = 3) →
    let U := Lp V p μ
    let B₀ := Lp V p σ
    let Jets := U × (Fin 4 → U)
    let agrees := fun (a : Jets) (F : E4 → V) =>
      (fun x : E4 => a.1 x) =ᵐ[μ] F ∧
      ∀ i : Fin 4, (fun x : E4 => a.2 i x) =ᵐ[μ] fun x => fderiv ℝ F x (b i)
    ∀ (X : Submodule ℝ Jets) (tr : X →L[ℝ] B₀),
      (∀ (a : X) (F : E4 → V), ContDiff ℝ ∞ F → HasCompactSupport F → agrees a.val F →
        (fun θ : S => tr a θ) =ᵐ[σ] fun θ => F (θ : E4)) →
      (∀ a : X, ∃ (F : ℕ → E4 → V) (v : ℕ → X),
        (∀ m, ContDiff ℝ ∞ (F m) ∧ HasCompactSupport (F m) ∧ agrees (v m).val (F m)) ∧
        Tendsto v atTop (nhds a)) →
      ∀ (a : Fin 4 → X),
        (fun θ : S => ∑ i : Fin 4, (θ : E4) i • tr (a i) θ) =ᵐ[σ] (0 : S → V) →
        ∀ (axis : Fin 4) (side : Bool) (χ : E → ℝ),
          ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ extendedStrip →
          let φ := flatCollar axis side
          let T := fun (j i : Fin 4) (x : E) => fderiv ℝ φ x (flatBasis j) i
          let val := fun (j : Fin 4) (x : E) =>
            χ x • (∑ i : Fin 4, T j i x • (a i).val.1 (φ x))
          let jet := fun (k j : Fin 4) (x : E) =>
            dc χ k x • (∑ i : Fin 4, T j i x • (a i).val.1 (φ x)) +
              χ x • (∑ i : Fin 4, (dc (T j i) k x • (a i).val.1 (φ x) +
                T j i x • (∑ l : Fin 4, T k l x • (a i).val.2 l (φ x))))
          let trace := fun (j : Fin 4) (z : E3) =>
            letI : Decidable (boundaryCap axis side z ∈ Metric.sphere (0 : E4) 1) :=
              Classical.propDecidable _
            if h : boundaryCap axis side z ∈ Metric.sphere (0 : E4) 1 then
              χ (atBoundary z) •
                (∑ i : Fin 4, T j i (atBoundary z) • tr (a i) ⟨boundaryCap axis side z, h⟩)
            else 0
          (∀ j, MemLp (val j) p μhalf ∧ MemLp (trace j) p σ₀) ∧
          (∀ k j, MemLp (jet k j) p μhalf) ∧
          (∀ (ψ : E → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ k j : Fin 4,
            Integrable (fun x : E => ψ x • jet k j x) μhalf ∧
            Integrable (fun x : E => dc ψ k x • val j x) μhalf ∧
            Integrable (fun z : E3 => ψ (atBoundary z) • trace j z) σ₀ ∧
            (∫ x : E, ψ x • jet k j x ∂μhalf) + (∫ x : E, dc ψ k x • val j x ∂μhalf) =
              if k = 0 then -(∫ z : E3, ψ (atBoundary z) • trace j z ∂σ₀) else 0) ∧
          (trace 0 =ᵐ[σ₀] (0 : E3 → V)) ∧
          (∀ j, Function.support (val j) ∩ half ⊆ tsupport χ) ∧
          ∀ k j, Function.support (jet k j) ∩ half ⊆ tsupport χ
 := by
  dsimp only
  intro p hp _
  exact flat_cap_rows_exact

#print axioms the_same_normal_zero_ball_jets_have_their_actual_flat_cap_rows

end KnotHolonomy.ProofExecution20261113.OriginalNormalZeroBallJetsHaveTheirActualFlatCapRows
