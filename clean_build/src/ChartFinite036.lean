import ReadTop036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace Knot036.Tail

open Set
open Filter
open MeasureTheory
open Topology
open Knot036.Chart
open scoped ContDiff Manifold ENNReal

universe u v

variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold 𝓘(ℝ, Plane) ∞ M] {ι : Type v}
  (C : ι → Patch M) (ρ : ι → Plane → ℝ)
  [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- A chart ball about a point can be chosen inside a prescribed open set
with a positive lower bound and a finite upper bound on its volume. -/
private theorem chart_open_neighborhood (h : positive_coords C ρ) (μ : Measure M)
    (hv : volume_charts C ρ μ) (W : Set M) (hW : IsOpen W) (p : M) (hp : p ∈ W) :
    ∃ S : Set M, IsOpen S ∧ p ∈ S ∧ S ⊆ W ∧ 0 < μ S ∧ μ S < ⊤ := by
  obtain ⟨i, hi⟩ := h.1 p
  let e : Patch M := C i
  let z : Plane := e p
  let c : ℝ := ρ i z
  have hzp : z ∈ e.target := e.toPartialEquiv.map_source hi
  have hc : 0 < c := h.2.2.1 i z hzp
  let D := e.target ∩ ρ i ⁻¹' Ioo (c / 2) (c + 1)
  let V := e.target ∩ e.symm ⁻¹' W
  have hD : IsOpen D :=
    (h.2.1 i).isOpen_inter_preimage e.open_target isOpen_Ioo
  have hV : IsOpen V :=
    e.symm.contMDiffOn.continuousOn.isOpen_inter_preimage e.open_target hW
  have hzD : z ∈ D := by
    refine ⟨hzp, ?_⟩
    change c / 2 < c ∧ c < c + 1
    constructor <;> linarith
  have hzW : e.symm z ∈ W := by
    change e.symm (e p) ∈ W
    rwa [show e.symm (e p) = p from e.toPartialEquiv.left_inv hi]
  obtain ⟨ε, hε, hεsub⟩ :=
    Metric.mem_nhds_iff.mp ((hV.inter hD).mem_nhds (show z ∈ V ∩ D from ⟨⟨hzp, hzW⟩, hzD⟩))
  let r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  let B := Metric.ball z r
  have hBopen : IsOpen B := Metric.isOpen_ball
  have hClosed : Metric.closedBall z r ⊆ V ∩ D :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hεsub
  have hBsub : B ⊆ V ∩ D := Metric.ball_subset_closedBall.trans hClosed
  have hBt : B ⊆ e.target := fun _ hy ↦ (hBsub hy).1.1
  have hBounds (y : Plane) (hy : y ∈ B) : c / 2 < ρ i y ∧ ρ i y < c + 1 :=
    (hBsub hy).2.2
  let S := e.source ∩ e ⁻¹' B
  have hS : IsOpen S := e.contMDiffOn.continuousOn.isOpen_inter_preimage e.open_source hBopen
  have hpS : p ∈ S := ⟨hi, Metric.mem_ball_self hr⟩
  have hSW : S ⊆ W := by
    intro q hq
    have hqW : e.symm (e q) ∈ W := (hBsub hq.2).1.2
    rwa [show e.symm (e q) = q from e.toPartialEquiv.left_inv hq.1] at hqW

  let ν : Measure Plane := (volume.restrict e.target).withDensity (fun y ↦ ENNReal.ofReal (ρ i y))
  have hAC : ν ≪ (volume : Measure Plane).restrict e.target :=
    withDensity_absolutelyContinuous _ _
  have hMeas : AEMeasurable e.symm ν :=
    (e.symm.contMDiffOn.continuousOn.aemeasurable (μ := volume)
      e.open_target.measurableSet).mono_ac hAC
  have hTargetAE : ∀ᵐ y ∂ν, y ∈ e.target := by
    rw [ae_iff]
    exact hAC (ae_iff.mp (ae_restrict_mem (μ := (volume : Measure Plane))
      e.open_target.measurableSet))
  have hPre : e.symm ⁻¹' S =ᵐ[ν] B := by
    filter_upwards [hTargetAE] with y hy
    change (e.symm y ∈ S) = (y ∈ B)
    have hyS : e.symm y ∈ e.source := e.toPartialEquiv.map_target hy
    simp only [S, mem_inter_iff, mem_preimage, hyS, true_and, show e (e.symm y) = y from e.toPartialEquiv.right_inv hy]
  have hVolume : μ S = ∫⁻ y in B, ENNReal.ofReal (ρ i y) ∂volume := by
    calc
      μ S = (μ.restrict e.source) S := by
        rw [Measure.restrict_apply hS.measurableSet, inter_eq_left.mpr inter_subset_left]
      _ = Measure.map e.symm ν S := congrArg (fun η : Measure M ↦ η S) (hv i).symm
      _ = ν (e.symm ⁻¹' S) := Measure.map_apply_of_aemeasurable hMeas hS.measurableSet
      _ = ν B := measure_congr hPre
      _ = _ := by
        dsimp only [ν]
        rw [withDensity_apply _ hBopen.measurableSet,
          Measure.restrict_restrict hBopen.measurableSet, inter_eq_left.mpr hBt]

  have hBpos : 0 < (volume : Measure Plane) B :=
    hBopen.measure_pos volume ⟨z, Metric.mem_ball_self hr⟩
  have hBfinite : (volume : Measure Plane) B < ⊤ :=
    (measure_mono Metric.ball_subset_closedBall).trans_lt
      ((isCompact_closedBall z r).measure_lt_top (μ := volume))
  have hLower : ENNReal.ofReal (c / 2) * volume B ≤ μ S := by
    rw [hVolume]
    calc
      _ = ∫⁻ _ in B, ENNReal.ofReal (c / 2) ∂volume := by
        rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ _ := lintegral_mono_ae
        ((ae_restrict_mem (μ := (volume : Measure Plane)) hBopen.measurableSet).mono
          (fun y hy ↦ ENNReal.ofReal_le_ofReal (hBounds y hy).1.le))
  have hUpper : μ S ≤ ENNReal.ofReal (c + 1) * volume B := by
    rw [hVolume]
    calc
      _ ≤ ∫⁻ _ in B, ENNReal.ofReal (c + 1) ∂volume := lintegral_mono_ae
        ((ae_restrict_mem (μ := (volume : Measure Plane)) hBopen.measurableSet).mono
          (fun y hy ↦ ENNReal.ofReal_le_ofReal (hBounds y hy).2.le))
      _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]
  have hCpos : 0 < ENNReal.ofReal (c / 2) := ENNReal.ofReal_pos.mpr (half_pos hc)
  have hProd : 0 < ENNReal.ofReal (c / 2) * volume B := by
    first
    | exact mul_pos hCpos hBpos
    | exact ENNReal.mul_pos hCpos.ne' hBpos.ne'
  exact ⟨S, hS, hpS, hSW, hProd.trans_le hLower,
    hUpper.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBfinite)⟩

theorem chart_finite (h : positive_coords C ρ) (μ : Measure M)
    (hv : volume_charts C ρ μ) : IsFiniteMeasureOnCompacts μ := by
  letI : IsLocallyFiniteMeasure μ := by
    refine ⟨fun p ↦ ?_⟩
    obtain ⟨S, hS, hpS, _, _, hfinite⟩ :=
      chart_open_neighborhood C ρ h μ hv univ isOpen_univ p (mem_univ p)
    refine ⟨S, hS.mem_nhds hpS, ?_⟩
    first
    | exact hfinite
    | exact hfinite.ne
  infer_instance

theorem chart_positive (h : positive_coords C ρ) (μ : Measure M)
    (hv : volume_charts C ρ μ) : Measure.IsOpenPosMeasure μ := by
  refine ⟨?_⟩
  intro W hW hne
  obtain ⟨p, hp⟩ := hne
  obtain ⟨S, _, _, hSW, hpos, _⟩ := chart_open_neighborhood C ρ h μ hv W hW p hp
  exact (hpos.trans_le (measure_mono hSW)).ne'

#print axioms chart_finite
#print axioms chart_positive

end Knot036.Tail
