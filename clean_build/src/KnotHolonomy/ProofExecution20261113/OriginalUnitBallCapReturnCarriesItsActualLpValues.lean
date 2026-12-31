import KnotHolonomy.ProofExecution20261113.OriginalUnitBallCapHasItsActualPaddedReturn
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereCapsHaveTheirActualAreaAndVolume

noncomputable section

open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal ContDiff

set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallCapReturnCarriesItsActualLpValues

open OriginalNormalZeroHalfSpaceJetsHaveTheirActualReflection (E half)
open OriginalNormalZeroBallJetsHaveTheirActualFlatCapRows (E4 V extendedStrip)
open OriginalUnitBallHasItsActualInteriorAndCapPartition (Cap)
open OriginalUnitBallCapHasItsActualPaddedReturn (uncollar physicalCap)

def actualCapVolume (j : Cap) : Measure E4 :=
  (volume : Measure E4).restrict (physicalCap j ∩ Metric.ball (0 : E4) 1)

def flatInnerVolume : Measure E := (volume : Measure E).restrict (half ∩ extendedStrip)

def actualReturnDensity (j : Cap) (q : E) : ℝ≥0∞ :=
  ENNReal.ofReal
    ((1 - q.1) ^ 3 / |(if j.2 then (1 : ℝ) else -1) * Real.sqrt (1 - ‖q.2‖ ^ 2)|)

open Metric
open OriginalNormalZeroBallJetsHaveTheirActualFlatCapRows (flatCollar)
open OriginalUnitBallHasItsActualInteriorAndCapPartition (signed radial)
open OriginalUnitBallCapHasItsActualPaddedReturn (ExpectedActualInverseCollar)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 100000

open private splitCoordinates splitCoordinates_preserves_volume from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereCapsHaveTheirActualAreaAndVolume

open private collar_continuous strip_open sourceCollar_eq from
  KnotHolonomy.ProofExecution20261113.OriginalNormalZeroBallJetsHaveTheirActualFlatCapRows

private abbrev inside : Set E := half ∩ extendedStrip
private abbrev split (axis : Fin 4) : E4 ≃ᵐ E := splitCoordinates axis

private abbrev projected (axis : Fin 4) (x : E4) := (split axis x).2
private abbrev sourceStrip (axis : Fin 4) : Set E4 :=
  {x | ‖projected axis x‖ ^ 2 < 15 / 16 ∧ x axis ∈ Ioo (0 : ℝ) (1 / 2)}

private abbrev collarImage (j : Cap) : Set E4 :=
  {x | ‖x‖ ∈ Ioo (1 / 2 : ℝ) 1 ∧ (1 / 4 : ℝ) < signed j (radial x)}

private abbrev volumeRows :=
  OriginalUnitBallP3SphereCapsHaveTheirActualAreaAndVolume.the_same_unit_ball_p3_sphere_caps_have_their_actual_area_and_volume

private theorem image_eq (j : Cap) : physicalCap j ∩ ball (0 : E4) 1 = collarImage j := by
  ext x
  change ((|1 - ‖x‖| < (1 / 2 : ℝ) ∧ (1 / 4 : ℝ) < signed j (radial x)) ∧
    x ∈ ball (0 : E4) 1) ↔
    (‖x‖ ∈ Ioo (1 / 2 : ℝ) 1 ∧ (1 / 4 : ℝ) < signed j (radial x))
  rw [mem_ball, dist_zero_right, mem_Ioo, abs_lt]
  constructor
  · rintro ⟨⟨⟨_, hUpper⟩, hSign⟩, hNorm⟩
    exact ⟨⟨by linarith only [hUpper], hNorm⟩, hSign⟩
  · rintro ⟨⟨hLow, hNorm⟩, hSign⟩
    exact ⟨⟨⟨by linarith only [hNorm], by linarith only [hLow]⟩,hSign⟩,hNorm⟩

private theorem uncollar_measurable (axis : Fin 4) : Measurable (uncollar axis) := by
  have hNorm : Measurable (fun x : E4 => ‖x‖) := continuous_norm.measurable
  have hRadial : Measurable radial := hNorm.inv.smul measurable_id
  have hProj : Measurable (projected axis) := (split axis).measurable.snd
  exact (measurable_const.sub hNorm).prodMk (hProj.comp hRadial)

private theorem split_on_strip (axis : Fin 4) :
    MeasurePreserving (split axis) ((volume : Measure E4).restrict (sourceStrip axis)) flatInnerVolume := by
  have H := (splitCoordinates_preserves_volume axis).restrict_preimage strip_open.measurableSet
  rw [sourceCollar_eq axis] at H
  exact H

private theorem split_density (j : Cap) :
    Measure.map (split j.1)
      (((volume : Measure E4).restrict (sourceStrip j.1)).withDensity
        (actualReturnDensity j ∘ split j.1)) =
      flatInnerVolume.withDensity (actualReturnDensity j) := by
  let e := split j.1
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (hs.preimage e.measurable),
    withDensity_apply _ hs]
  exact (split_on_strip j.1).setLIntegral_comp_preimage_emb e.measurableEmbedding
    (actualReturnDensity j) s

private theorem forward_volume (j : Cap) :
    Measure.map (flatCollar j.1 j.2) (flatInnerVolume.withDensity (actualReturnDensity j)) =
      actualCapVolume j := by
  let e := split j.1
  let F := flatCollar j.1 j.2
  have hF : Measurable F := (collar_continuous j.1 j.2).measurable
  have h := (volumeRows j.1 j.2).1
  change Measure.map (F ∘ e)
    (((volume : Measure E4).restrict (sourceStrip j.1)).withDensity (actualReturnDensity j ∘ e)) =
      (volume : Measure E4).restrict (collarImage j) at h
  rw [← Measure.map_map hF e.measurable, split_density j, ← image_eq j] at h
  exact h

private theorem density_bounds (j : Cap) (q : E) (hq : q ∈ inside) :
    ENNReal.ofReal (1 / 8 : ℝ) ≤ actualReturnDensity j q ∧ actualReturnDensity j q ≤ 4 := by
  let e := split j.1
  have he : e (e.symm q) = q := e.apply_symm_apply q
  have h : e.symm q ∈ e ⁻¹' inside := by
    change e (e.symm q) ∈ inside
    rwa [he]
  have hx : e.symm q ∈ sourceStrip j.1 := by
    rwa [sourceCollar_eq j.1] at h
  have hB := (volumeRows j.1 j.2).2.2.2 (e.symm q) hx
  change ENNReal.ofReal (1 / 8 : ℝ) ≤ actualReturnDensity j (e (e.symm q)) ∧
    actualReturnDensity j (e (e.symm q)) ≤ 4 at hB
  rwa [he] at hB

private theorem density_le (j : Cap) :
    flatInnerVolume.withDensity (actualReturnDensity j) ≤ (4 : ℝ≥0∞) • flatInnerVolume := by
  rw [← withDensity_const]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) strip_open.measurableSet] with q hq
  exact (density_bounds j q hq).2

private theorem exact_return (inverse : ExpectedActualInverseCollar) (j : Cap) :
    Measure.map (uncollar j.1) (actualCapVolume j) =
      flatInnerVolume.withDensity (actualReturnDensity j) := by
  obtain ⟨_, _, _, _, _, _, hInverse, _, _, _, _⟩ := inverse j
  let R := uncollar j.1
  let F := flatCollar j.1 j.2
  let m := flatInnerVolume.withDensity (actualReturnDensity j)
  have hBase : (R ∘ F) =ᵐ[flatInnerVolume] id := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) strip_open.measurableSet] with q hq
    exact hInverse hq.2
  have hEq : (R ∘ F) =ᵐ[m] id :=
    (withDensity_absolutelyContinuous flatInnerVolume (actualReturnDensity j)).ae_eq hBase
  calc
    _ = Measure.map R (Measure.map F m) := by rw [forward_volume j]
    _ = Measure.map (R ∘ F) m :=
      Measure.map_map (uncollar_measurable j.1) (collar_continuous j.1 j.2).measurable
    _ = m := by rw [Measure.map_congr hEq, Measure.map_id]

private theorem volume_from_inverse (inverse : ExpectedActualInverseCollar) :
    ∀ j : Cap,
      Measure.map (uncollar j.1) (actualCapVolume j) =
        flatInnerVolume.withDensity (actualReturnDensity j) ∧
      (∀ q ∈ inside, ENNReal.ofReal (1 / 8 : ℝ) ≤ actualReturnDensity j q ∧ actualReturnDensity j q ≤ 4) ∧
      Measure.map (uncollar j.1) (actualCapVolume j) ≤ (4 : ℝ≥0∞) • flatInnerVolume := by
  intro j
  exact ⟨exact_return inverse j, density_bounds j, (exact_return inverse j).le.trans (density_le j)⟩

private theorem return_lp (j : Cap) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hDom : Measure.map (uncollar j.1) (actualCapVolume j) ≤ (4 : ℝ≥0∞) • flatInnerVolume) :
    let μ := actualCapVolume j
    let ν := flatInnerVolume
    (∀ {f g : E → V}, f =ᵐ[ν] g →
      (fun x => f (uncollar j.1 x)) =ᵐ[μ] fun x => g (uncollar j.1 x)) ∧
    ∃ P : Lp V p (volume : Measure E) →L[ℝ] Lp V p μ,
      (∀ h, (fun x => P h x) =ᵐ[μ] fun x => h (uncollar j.1 x)) ∧
      (∀ {f : E → V} (hf : MemLp f p (volume : Measure E)),
        (fun x => P (hf.toLp f) x) =ᵐ[μ] fun x => f (uncollar j.1 x)) ∧
      (∀ (h : Lp V p (volume : Measure E)) (hₙ : ℕ → Lp V p (volume : Measure E)),
        Tendsto hₙ atTop (𝓝 h) → Tendsto (fun n => P (hₙ n)) atTop (𝓝 (P h))) := by
  let μ := actualCapVolume j
  let R := uncollar j.1
  let σ := Measure.map R μ
  let m : Measure E := volume
  have hR : Measurable R := uncollar_measurable j.1
  let mp : MeasurePreserving R μ σ := ⟨hR,rfl⟩
  have hν : flatInnerVolume ≤ m := Measure.restrict_le_self
  have hD' : σ ≤ (4 : ℝ≥0∞) • m := hDom.trans (by gcongr)
  have h4 : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  let I : Lp V p m →L[ℝ] Lp V p σ := Lp.LpToLpOfMeasureLeSMul h4 hD'
  let P : Lp V p m →L[ℝ] Lp V p μ :=
    ((Lp.compMeasurePreservingₗᵢ ℝ R mp).toContinuousLinearMap).comp I
  have hRead (h : Lp V p m) : (fun x => P h x) =ᵐ[μ] fun x => h (R x) :=
    (Lp.coeFn_compMeasurePreserving (I h) mp).trans
      (mp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_LpToLpOfMeasureLeSMul h4 hD' h))
  have hAE {f g : E → V} (h : f =ᵐ[flatInnerVolume] g) :
      (fun x => f (R x)) =ᵐ[μ] fun x => g (R x) :=
    (mp.quasiMeasurePreserving.mono_right (Measure.absolutelyContinuous_of_le_smul hDom)).ae_eq_comp h
  refine ⟨hAE,P,hRead,?_,?_⟩
  · intro f hf
    exact (hRead (hf.toLp f)).trans
      (hAE ((Measure.absolutelyContinuous_of_le hν).ae_eq hf.coeFn_toLp))
  · intro h hₙ hlim
    exact (P.continuous.tendsto h).comp hlim

theorem the_same_cap_return_has_its_actual_volume_density :
  ∀ j : Cap,
    Measure.map (uncollar j.1) (actualCapVolume j) =
      flatInnerVolume.withDensity (actualReturnDensity j) ∧
    (∀ q ∈ half ∩ extendedStrip,
      ENNReal.ofReal (1 / 8 : ℝ) ≤ actualReturnDensity j q ∧ actualReturnDensity j q ≤ 4) ∧
    Measure.map (uncollar j.1) (actualCapVolume j) ≤ (4 : ℝ≥0∞) • flatInnerVolume :=
  volume_from_inverse
    OriginalUnitBallCapHasItsActualPaddedReturn.the_same_ball_cap_has_its_actual_smooth_inverse_and_normal_direction

theorem the_same_cap_return_carries_its_actual_lp_values :
  ∀ (j : Cap) (p : ℝ≥0∞) [Fact (1 ≤ p)], (p = 2 ∨ p = 3) →
    let μ := actualCapVolume j
    let ν := flatInnerVolume
    (∀ {f g : E → V}, f =ᵐ[ν] g →
      (fun x => f (uncollar j.1 x)) =ᵐ[μ] fun x => g (uncollar j.1 x)) ∧
    ∃ P : Lp V p (volume : Measure E) →L[ℝ] Lp V p μ,
      (∀ h, (fun x => P h x) =ᵐ[μ] fun x => h (uncollar j.1 x)) ∧
      (∀ {f : E → V} (hf : MemLp f p (volume : Measure E)),
        (fun x => P (hf.toLp f) x) =ᵐ[μ] fun x => f (uncollar j.1 x)) ∧
      (∀ (h : Lp V p (volume : Measure E)) (hₙ : ℕ → Lp V p (volume : Measure E)),
        Tendsto hₙ atTop (𝓝 h) → Tendsto (fun n => P (hₙ n)) atTop (𝓝 (P h))) := by
  intro j p _ _
  exact return_lp j p (the_same_cap_return_has_its_actual_volume_density j).2.2

#print axioms the_same_cap_return_has_its_actual_volume_density
#print axioms the_same_cap_return_carries_its_actual_lp_values

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallCapReturnCarriesItsActualLpValues
