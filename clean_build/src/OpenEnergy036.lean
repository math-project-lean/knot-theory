import ChartSubset036
import BallEnergy036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000

namespace Knot036.Tail

open Set Filter Function MeasureTheory Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace KnotHolonomy.P007I13.OperatorNormalization
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets NativeInvariantSmoothing P038Geometry
open SC01 Manifold
open scoped Manifold

universe u v

variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M]
local notation "eu" => 𝓘(ℝ, Plane)

variable [IsManifold eu ∞ M] {ι : Type v}
variable (C : ι → Patch M) (ρ : ι → Plane → ℝ)
variable (R : ι → Plane → Frame4)
variable [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  (μ : Measure M) [IsFiniteMeasureOnCompacts μ] [Measure.IsOpenPosMeasure μ]

theorem open_energy (h : energy_book C ρ R) (hv : volume_charts C ρ μ)
    (V : Set M) (ho : IsOpen V) (p : M) (hp : p ∈ V) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ IsCompact (closure U) ∧ closure U ⊆ V ∧
      ∃ L : ℝ, 0 ≤ L ∧ ∀ a : NForm M 0, ∃ c : ℂ,
        (∫ z in U, ‖signal a z - c‖ ^ 2 ∂μ) ≤
          L * ∫ z in closure U, field_pair C R (dForm a) (dForm a) z ∂μ := by
  obtain ⟨i, b, hb, hpEq⟩ := chart_cases C ρ h.1 p
  let e := C i
  let W : Set Plane := e.target ∩ e.symm ⁻¹' V
  have hW : IsOpen W :=
    e.symm.contMDiffOn.continuousOn.isOpen_inter_preimage e.open_target ho
  have hbW : b ∈ W := by
    refine ⟨hb, ?_⟩
    change (C i).symm b ∈ V
    rwa [← hpEq]
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.mp hW b hbW
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  let B := Metric.ball b r
  let K := Metric.closedBall b r
  have hKW : K ⊆ W :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hεW
  have hKt : K ⊆ e.target := fun _ hz ↦ (hKW hz).1
  have hBK : B ⊆ K := Metric.ball_subset_closedBall
  have hBt : B ⊆ e.target := hBK.trans hKt
  have hK : IsCompact K := isCompact_closedBall b r
  let U : Set M := e.source ∩ e ⁻¹' B
  have hU : IsOpen U :=
    e.contMDiffOn.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  have hImage : U = e.symm '' B := by
    ext q
    constructor
    · rintro ⟨hq, hqB⟩
      exact ⟨e q, hqB, e.toPartialEquiv.left_inv hq⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨e.toPartialEquiv.map_target (hBt hz), ?_⟩
      change e (e.symm z) ∈ B
      rw [show e (e.symm z) = z from e.toPartialEquiv.right_inv (hBt hz)]
      exact hz
  have hpU : p ∈ U := by
    rw [hImage, hpEq]
    exact ⟨b, Metric.mem_ball_self hr, rfl⟩
  have hCompact : IsCompact (e.symm '' K) :=
    hK.image_of_continuousOn (e.symm.contMDiffOn.continuousOn.mono hKt)
  have hClosure : closure U = e.symm '' K := by
    apply Subset.antisymm
    · apply closure_minimal ?_ hCompact.isClosed
      rw [hImage]
      exact image_mono hBK
    · rintro q ⟨z, hz, rfl⟩
      have hBallClosure : closure B = K := by
        first | exact Metric.closure_ball b hr.ne' | exact closure_ball b hr.ne'
      have hzb : z ∈ closure B := hBallClosure.symm ▸ hz
      have hez : ContinuousAt e.symm z :=
        e.symm.contMDiffOn.continuousOn.continuousAt (e.open_target.mem_nhds (hKt hz))
      apply mem_closure_iff_nhds.mpr
      intro N hN
      have hNpre : e.symm ⁻¹' N ∈ 𝓝 z := hez.tendsto hN
      obtain ⟨w, hw⟩ := mem_closure_iff_nhds.mp hzb (e.symm ⁻¹' N) hNpre
      refine ⟨e.symm w, hw.1, ?_⟩
      rw [hImage]
      exact ⟨w, hw.2, rfl⟩
  have hClosureCompact : IsCompact (closure U) := hClosure.symm ▸ hCompact
  have hClosureV : closure U ⊆ V := by
    rw [hClosure]
    rintro q ⟨z, hz, rfl⟩
    exact (hKW hz).2
  obtain ⟨L, hL, hEnergy⟩ := ball_energy C ρ R h i b hr hKt
  refine ⟨U, hU, hpU, hClosureCompact, hClosureV, L, hL, fun a ↦ ?_⟩
  obtain ⟨c, hc⟩ := hEnergy a
  refine ⟨c, ?_⟩
  let F (q : M) : ℝ := ‖signal a q - c‖ ^ 2
  let G : M → ℝ := field_pair C R (dForm a) (dForm a)
  have hF : Continuous F := ((signal_cont C ρ h.1 a).sub continuous_const).norm.pow 2
  have hG : Continuous G := field_cont C ρ R h (dForm a) (dForm a)
  have hInt : IntegrableOn F (closure U) μ :=
    hF.continuousOn.integrableOn_compact hClosureCompact
  have hMono : (∫ q in U, F q ∂μ) ≤ ∫ q in closure U, F q ∂μ :=
    setIntegral_mono_set hInt (Filter.Eventually.of_forall (fun _ ↦ sq_nonneg _))
      (Filter.Eventually.of_forall (fun _ hp' ↦ subset_closure hp'))
  have hρ := h.1.2.1 i
  have hρpos := h.1.2.2.1 i
  have hFchart : (∫ q in closure U, F q ∂μ) = ∫ z in K, ρ i z * F (e.symm z) := by
    rw [hClosure]
    exact chart_subset C ρ μ hv i hρ hρpos K hK.measurableSet hKt F hF
  have hGchart : (∫ q in closure U, G q ∂μ) = ∫ z in K, ρ i z * G (e.symm z) := by
    rw [hClosure]
    exact chart_subset C ρ μ hv i hρ hρpos K hK.measurableSet hKt G hG
  change (∫ q in U, F q ∂μ) ≤ L * ∫ q in closure U, G q ∂μ
  rw [hGchart]
  exact hMono.trans (hFchart.trans_le hc)

#print axioms open_energy

end Knot036.Tail
end
