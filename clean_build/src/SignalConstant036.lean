import Signal036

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

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M]
local notation "eu" => 𝓘(ℝ, Plane)

variable [IsManifold eu ∞ M]

/-- A closed zero-form has constant signal on a preconnected manifold. -/
theorem signal_constant [PreconnectedSpace M] (a : NForm M 0) (hd : dForm a = 0)
    (p q : M) : signal a p = signal a q := by
  have hLocal : IsLocallyConstant (signal a) := by
    apply (IsLocallyConstant.iff_exists_open (signal a)).2
    intro x
    let c := mainPatch x
    have hx : x ∈ c.source := mem_chart_source Plane x
    let z := c x
    have hz : z ∈ c.target := c.toPartialEquiv.map_source hx
    obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp c.open_target z hz
    let U := Metric.ball z ε
    let V := c.source ∩ c ⁻¹' U
    have hV : IsOpen V :=
      c.contMDiffOn.continuousOn.isOpen_inter_preimage c.open_source Metric.isOpen_ball
    have hzU : z ∈ U := Metric.mem_ball_self hε
    let F := signal a ∘ c.symm
    have hDiff (y : Plane) (hy : y ∈ U) : DifferentiableAt ℝ F y :=
      ((signal_smooth a c).contDiffAt (c.open_target.mem_nhds (hBall hy))).differentiableAt
        (by simp)
    have hZero (y : Plane) (hy : y ∈ U) : fderiv ℝ F y = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      change fderiv ℝ (signal a ∘ c.symm) y v = 0
      rw [← signal_deriv a c y (hBall hy) v, hd] <;> rfl
    have hBound (y : Plane) (hy : y ∈ U) : ‖fderiv ℝ F y‖ ≤ (0 : ℝ) := by
      rw [hZero y hy]
      simp
    refine ⟨V, hV, ⟨hx, hzU⟩, ?_⟩
    intro y hy
    have hNorm : ‖F (c y) - F z‖ ≤ 0 := by
      simpa only [zero_mul] using
        (convex_ball z ε).norm_image_sub_le_of_norm_fderiv_le hDiff hBound hzU hy.2
    have hValue : F (c y) = F z := sub_eq_zero.mp (norm_le_zero_iff.mp hNorm)
    change signal a (c.symm (c y)) = signal a (c.symm (c x)) at hValue
    rwa [show c.symm (c y) = y from c.toPartialEquiv.left_inv hy.1, show c.symm (c x) = x from c.toPartialEquiv.left_inv hx] at hValue
  obtain ⟨b, hb⟩ := hLocal.exists_eq_const
  exact (congrFun hb p).trans (congrFun hb q).symm

/-- An integrable squared signal from a closed zero-form vanishes when the
total measure is infinite. -/
theorem signal_l2_zero [PreconnectedSpace M] [MeasurableSpace M] (μ : Measure M)
    (hμ : μ Set.univ = ⊤) (a : NForm M 0) (hd : dForm a = 0)
    (hi : Integrable (fun p ↦ ‖signal a p‖ ^ 2) μ) : a = 0 := by
  apply signal_zero a
  intro p
  have hEq : (fun q : M ↦ ‖signal a q‖ ^ 2) = (fun _ : M ↦ ‖signal a p‖ ^ 2) := by
    funext q
    rw [signal_constant a hd q p]
  have hConst : Integrable (fun _ : M ↦ ‖signal a p‖ ^ 2) μ := hEq ▸ hi
  have hZero : ‖signal a p‖ ^ 2 = 0 := by
    rcases integrable_const_iff.mp hConst with hz | hFinite
    · exact hz
    · letI : IsFiniteMeasure μ := hFinite
      exact False.elim ((measure_lt_top μ Set.univ).ne hμ)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hZero)

#print axioms signal_constant
#print axioms signal_l2_zero

end Knot036.Tail
end
