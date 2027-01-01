import DG07NormalFiberGeometry
import DG07OriginalThomNormalization

/-! Positive local normal fibres in the literal original positive charts.
The radii are constructed from openness of the actual tube, and no new
normal-chart or support-existence premise is added. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

open Set Filter CategoryTheory
open scoped Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG03
open DG07 DG01 DG01.RationalCap

theorem originalClamp_bounded :
    ∃ B : ℝ, 0 < B ∧ ∀ v : PD04.V 4, ‖PD06.clamped4 v‖ ≤ B := by
  let K : Set (PD04.V 4) :=
    (WithLp.toLp 2) '' (Icc (-1 : Fin 4 → ℝ) 1)
  have hK : IsCompact K :=
    isCompact_Icc.image (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ))
  obtain ⟨B, hB, bound⟩ := hK.isBounded.exists_pos_norm_le
  refine ⟨B, hB, fun v => bound _ ?_⟩
  refine ⟨fun i => PD06.unitClamp (v i), ?_, rfl⟩
  exact ⟨fun i => (PD06.unitClamp_bounds (v i)).1,
    fun i => (PD06.unitClamp_bounds (v i)).2⟩

/-- Every diagonal point admits a positive original chart-normal radius
whose entire clamped fibre lies in the actual open tube. -/
theorem positiveNormalRadius
    (Y : TopCat.{0}) (e : Y → OpenPartialHomeomorph Y (PD04.V 4))
    (ec : ∀ p, p ∈ (e p).source)
    (T : Set (Y × Y)) (hT : IsOpen T) (hdiag : ∀ p : Y, (p, p) ∈ T)
    (p : Y) :
    ∃ r : ℝ, 0 < r ∧
      (∀ v, normalCoordinate Y e p r v ∈ (e p).target) ∧
      (∀ v, (p, normalPoint Y e p r v) ∈ T) := by
  have hp : e p p ∈ (e p).target := (e p).map_source (ec p)
  have hc : ContinuousAt (fun z : PD04.V 4 => (p, (e p).symm z)) (e p p) :=
    continuousAt_const.prodMk
      ((e p).continuousOn_symm.continuousAt ((e p).open_target.mem_nhds hp))
  have htp : (p, (e p).symm (e p p)) ∈ T := by
    rw [(e p).left_inv (ec p)]
    exact hdiag p
  have hn : (e p).target ∩
      (fun z : PD04.V 4 => (p, (e p).symm z)) ⁻¹' T ∈ 𝓝 (e p p) :=
    inter_mem ((e p).open_target.mem_nhds hp)
      (hc.preimage_mem_nhds (hT.mem_nhds htp))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hn
  obtain ⟨B, hB, bound⟩ := originalClamp_bounded
  let r := ε / (2 * B)
  have hr : 0 < r := div_pos hε (mul_pos (by norm_num) hB)
  have hrB : r * B = ε / 2 := by
    dsimp [r]
    field_simp
    <;> ring
  have small (v : PD04.V 4) :
      normalCoordinate Y e p r v ∈ Metric.ball (e p p) ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [normalCoordinate, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos hr]
    calc
      r * ‖PD06.clamped4 v‖ ≤ r * B :=
        mul_le_mul_of_nonneg_left (bound v) hr.le
      _ = ε / 2 := hrB
      _ < ε := by linarith
  refine ⟨r, hr, fun v => (hball (small v)).1, fun v => ?_⟩
  exact (hball (small v)).2

/-- Construct the exact geometry field used by the normalized DG03 class. -/
def positiveNormalGeometry
    (Y : TopCat.{0}) (e : Y → OpenPartialHomeomorph Y (PD04.V 4))
    (ec : ∀ p, p ∈ (e p).source)
    (T : Set (Y × Y)) (hT : IsOpen T) (hdiag : ∀ p : Y, (p, p) ∈ T) :
    NormalFiberGeometry Y e T := by
  choose r hr hc ht using positiveNormalRadius Y e ec T hT hdiag
  exact ⟨r, hr, hc, ht⟩

open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

/-- Actual original-double specialization: the positive charts are exactly
the ones used by the existing PD11 fundamental class. -/
def originalPositiveNormalGeometry
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (T : Set (doubleTop x d n hn × doubleTop x d n hn))
    (hT : IsOpen T) (hdiag : ∀ p : doubleTop x d n hn, (p, p) ∈ T) :
    OriginalNormalFiberGeometry x d n hn T :=
  positiveNormalGeometry (doubleTop x d n hn) (originalPositiveChart x d n hn)
    (originalPositiveChart_mem x d n hn) T hT hdiag

#print axioms originalClamp_bounded
#print axioms positiveNormalRadius
#print axioms positiveNormalGeometry
#print axioms originalPositiveNormalGeometry
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG03
