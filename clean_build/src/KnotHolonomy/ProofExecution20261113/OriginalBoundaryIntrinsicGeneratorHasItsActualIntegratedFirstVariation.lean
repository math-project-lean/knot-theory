import KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualJointDiskDerivative
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory unitInterval
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.HolonomyPerturbation KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise _root_.Topology

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedFirstVariation

private def disk : Set ℂ := {z : ℂ | ‖z‖ ≤ 1}

private theorem disk_compact : IsCompact disk := by
  have hDisk : disk = Metric.closedBall (0 : ℂ) 1 := by
    ext z
    simp [disk, Metric.mem_closedBall, dist_zero_right]
  rw [hDisk]
  exact isCompact_closedBall _ _

private theorem integrable_of_disk_trace {Y : Type*} [NormedAddCommGroup Y] (f : ℂ → Y)
    (hTrace : Continuous (fun z : disk => f z.val)) (hZero : ∀ z ∉ disk, f z = 0) :
    Integrable f volume := by
  have hOn : ContinuousOn f disk := continuousOn_iff_continuous_domRestrict.mpr hTrace
  have hIndicator : disk.indicator f = f := by
    funext z
    by_cases hz : z ∈ disk
    · exact indicator_of_mem hz f
    · rw [indicator_of_notMem hz f, hZero z hz]
  rw [← hIndicator]
  exact (ContinuousOn.integrableOn_compact (μ := volume) disk_compact hOn).integrable_indicator
    disk_compact.measurableSet

private theorem continuous_disk_section {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X × disk → Y} {s : Set X} {x : X} (hx : x ∈ s)
    (hf : ContinuousOn f (s ×ˢ Set.univ)) :
    Continuous (fun z : disk => f (x, z)) :=
  continuousOn_univ.mp (hf.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ _ => ⟨hx, mem_univ _⟩))

/-- First variation of the original signed disk integral, using the same restricted holonomy rows. -/
theorem the_same_original_boundary_intrinsic_generator_has_its_actual_integrated_first_variation :
  ∀ (K : Representative) (P : IntrinsicGenerator K) (m : ℕ)
      (A : SmoothConnection K) (V : Fin m → SmoothConnection K),
      let row := fun (c : Fin m → ℝ) (z : ℂ) => intrinsicIntegrand P (affineConnection A V c) z
      let drow := fun (c : Fin m → ℝ) (z : ℂ) =>
        if ‖z‖ ≤ 1 then fderiv ℝ (fun u => row u z) c else 0
      let value := fun c : Fin m → ℝ => intrinsicValue P (affineConnection A V c)
      (∀ c z, HasFDerivAt (fun u => row u z) (drow c z) c) ∧
      (∀ c, Integrable (row c) volume ∧ Integrable (drow c) volume) ∧
      (∀ c, HasFDerivAt value (∫ z : ℂ, drow c z) c) ∧
      (∀ c v, (fderiv ℝ value c) v = ∫ z : ℂ, drow c z v) ∧
      ContDiff ℝ 1 value := by
  classical
  intro K P m A V row drow value
  obtain ⟨F, L, _hL, _hCompare, _hBoundF, hModel⟩ :=
    OriginalBoundaryIntrinsicGeneratorHasItsActualJointDiskDerivative.the_same_original_boundary_intrinsic_generator_has_its_actual_joint_disk_derivative K P
  let X := Fin m → ℝ
  let patch (c : X) : Set (X × disk) := Metric.closedBall c 1 ×ˢ Set.univ
  have hCenter (c : X) : c ∈ Metric.closedBall c 1 :=
    Metric.mem_closedBall_self zero_le_one
  have hDrowOn (c : X) (z : disk) : drow c z.val = fderiv ℝ (fun a => row a z.val) c :=
    ite_eq_left z.property
  have hRowZero (c : X) (z : ℂ) (hz : z ∉ disk) : row c z = 0 :=
    dite_eq_right (show ¬ ‖z‖ ≤ 1 from hz)
  have hDrowZero (c : X) (z : ℂ) (hz : z ∉ disk) : drow c z = 0 :=
    ite_eq_right (show ¬ ‖z‖ ≤ 1 from hz)
  have hPatch (c : X) :
      ContinuousOn (fun p : X × disk => row p.1 p.2.val) (patch c) ∧
      ContinuousOn (fun p : X × disk => drow p.1 p.2.val) (patch c) ∧
      (∀ p ∈ patch c, HasFDerivAt (fun a => row a p.2.val) (drow p.1 p.2.val) p.1) ∧
      ∃ M > (0 : ℝ), ∀ p ∈ patch c, ‖drow p.1 p.2.val‖ ≤ M := by
    obtain ⟨n, h, _hh, _hn, _hSmall, _hU, _hD, hRow, hDr, hPoint, M, hM, hBound⟩ :=
      hModel m A V c 1 zero_le_one
    have hLiteral (p : X × disk) (hp : p ∈ patch c) :=
      (hDrowOn p.1 p.2).trans (hPoint p hp).2.2.fderiv
    refine ⟨hRow, hDr.congr hLiteral, ?_, M, hM, ?_⟩
    · intro p hp
      rw [hLiteral p hp]
      exact (hPoint p hp).2.2
    · intro p hp
      rw [hLiteral p hp]
      exact hBound p hp
  have hPointwise (c : X) (z : ℂ) : HasFDerivAt (fun a => row a z) (drow c z) c := by
    by_cases hz : z ∈ disk
    · exact (hPatch c).2.2.1 (c, ⟨z, hz⟩) ⟨hCenter c, mem_univ _⟩
    · have hConstant : (fun a => row a z) = fun _ => 0 :=
        funext (fun a => hRowZero a z hz)
      rw [hConstant, hDrowZero c z hz]
      exact hasFDerivAt_const 0 c
  have hIntegrable (c : X) : Integrable (row c) volume ∧ Integrable (drow c) volume :=
    ⟨integrable_of_disk_trace (row c) (continuous_disk_section (hCenter c) (hPatch c).1) (hRowZero c),
     integrable_of_disk_trace (drow c) (continuous_disk_section (hCenter c) (hPatch c).2.1)
       (hDrowZero c)⟩
  have hDomination (c : X) :
      ∃ bound : ℂ → ℝ, Integrable bound volume ∧
        ∀ a ∈ Metric.ball c 1, ∀ z, ‖drow a z‖ ≤ bound z := by
    obtain ⟨M, _, hM⟩ := (hPatch c).2.2.2
    refine ⟨disk.indicator (fun _ => M),
      (ContinuousOn.integrableOn_compact (μ := volume) disk_compact
        continuous_const.continuousOn).integrable_indicator disk_compact.measurableSet, ?_⟩
    intro a ha z
    by_cases hz : z ∈ disk
    · rw [indicator_of_mem hz]
      exact hM (a, ⟨z, hz⟩) ⟨Metric.ball_subset_closedBall ha, mem_univ _⟩
    · rw [indicator_of_notMem hz, hDrowZero a z hz, norm_zero]
  have hDeriv (c : X) : HasFDerivAt value (∫ z : ℂ, drow c z) c := by
    obtain ⟨bound, hBoundIntegrable, hBound⟩ := hDomination c
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := row) (F' := drow) (μ := volume) (bound := bound)
      (Metric.ball_mem_nhds c zero_lt_one)
      (Eventually.of_forall fun a => (hIntegrable a).1.aestronglyMeasurable)
      (hIntegrable c).1 (hIntegrable c).2.aestronglyMeasurable
      (Eventually.of_forall fun z a ha => hBound a ha z)
      hBoundIntegrable (Eventually.of_forall fun z a _ => hPointwise a z)
  have hDrowContinuous (c : X) (z : ℂ) : ContinuousAt (fun a => drow a z) c := by
    by_cases hz : z ∈ disk
    · have hSection : ContinuousOn (fun a => drow a z) (Metric.closedBall c 1) :=
        (hPatch c).2.1.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun _ ha => ⟨ha, mem_univ (⟨z, hz⟩ : disk)⟩)
      exact (hSection c (hCenter c)).continuousAt (Metric.closedBall_mem_nhds c zero_lt_one)
    · have hConstant : (fun a => drow a z) = fun _ => 0 :=
        funext (fun a => hDrowZero a z hz)
      rw [hConstant]
      exact continuousAt_const
  have hContinuousIntegral : Continuous (fun c : X => ∫ z : ℂ, drow c z) := by
    rw [continuous_iff_continuousAt]
    intro c
    obtain ⟨bound, hBoundIntegrable, hBound⟩ := hDomination c
    apply MeasureTheory.continuousAt_of_dominated (F := drow) (μ := volume) (bound := bound)
    · exact Eventually.of_forall fun a => (hIntegrable a).2.aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds c (zero_lt_one : (0 : ℝ) < 1)] with a ha
      exact Eventually.of_forall (hBound a ha)
    · exact hBoundIntegrable
    · exact Eventually.of_forall (hDrowContinuous c)
  refine ⟨hPointwise, hIntegrable, hDeriv, ?_, ?_⟩
  · intro c v
    rw [(hDeriv c).fderiv]
    exact ContinuousLinearMap.integral_apply (hIntegrable c).2 v
  · apply contDiff_one_iff_fderiv.mpr
    refine ⟨fun c => (hDeriv c).differentiableAt, ?_⟩
    exact (funext fun c => (hDeriv c).fderiv).symm ▸ hContinuousIntegral

#print axioms the_same_original_boundary_intrinsic_generator_has_its_actual_integrated_first_variation

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedFirstVariation
