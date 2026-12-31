import Pro002V004.OriginalBoundaryMinimalGraphDensity

noncomputable section
open Set Function
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open Pro002V004.OriginalBoundaryMinimalGraphDensity
open scoped Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true

namespace Pro002V004.OriginalBoundaryMinimalGraphReturn
universe u v

/-- A uniform estimate for the actual native compact-core lift completes on
the unchanged minimal Hessian graph. No injectivity or norm on the smooth
parameter core is required: the bound factors through its actual L2 graph.
The estimate must be supplied by the same retained fixed-strip geometry. -/
theorem same_original_minimal_graph_completes_the_given_native_core_lift
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hNu : 0 < (nu : ℝ))
    (side : Bool) (anchor : Circle)
    (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    let Kb := ASDGeometry.endKnot (K := K) side
    let Core := FixedCone.compactSmoothCore Kb (nu : ℝ) anchor
    let H := FixedCone.H Kb (nu : ℝ)
    let T : H →ₗ.[ℝ] H := FixedCone.minimalHessian Kb hNu anchor
      (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
    let read := FixedCone.compactCoreToH Kb anchor hNu
    let B := FixedCone.compactCoreHessian Kb anchor hNu
      (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
    ∀ (lift : Core →ₗ[ℝ] X) (C : ℝ), 0 ≤ C →
      (∀ u, ‖lift u‖ ≤ C * (‖read u‖ + ‖read (B u)‖)) →
      ∃ (e : Core →ₗ[ℝ] T.graph) (returnNative : T.graph →L[ℝ] X),
        DenseRange e ∧
        (∀ u, (e u : H × H) = (read u,read (B u))) ∧
        (∀ u, returnNative (e u) = lift u) ∧
        (∀ g, ‖returnNative g‖ ≤ (2*C) * ‖g‖) := by
  intro Kb Core H T read B lift C hC hBound
  letI : AddCommGroup Core := Module.addCommMonoidToAddCommGroup ℝ
  obtain ⟨e,hDense,hValue⟩ :=
    same_original_compact_boundary_graph_has_its_dense_literal_parameterization S hNu side anchor
  have hCoreBound (u : Core) : ‖lift u‖ ≤ (2*C) * ‖e u‖ := by
    have h0 : ‖read u‖ ≤ ‖e u‖ := by
      change ‖read u‖ ≤ ‖(e u : H × H)‖
      rw [hValue u]
      exact norm_fst_le (read u,read (B u))
    have h1 : ‖read (B u)‖ ≤ ‖e u‖ := by
      change ‖read (B u)‖ ≤ ‖(e u : H × H)‖
      rw [hValue u]
      exact norm_snd_le (read u,read (B u))
    calc
      ‖lift u‖ ≤ C * (‖read u‖ + ‖read (B u)‖) := hBound u
      _ ≤ C * (2 * ‖e u‖) := mul_le_mul_of_nonneg_left (by linarith) hC
      _ = (2*C) * ‖e u‖ := by ring
  refine ⟨e,lift.extendOfNorm e,hDense,hValue,?_,?_⟩
  · exact fun u => LinearMap.extendOfNorm_eq hDense ⟨2*C,hCoreBound⟩ u
  · exact fun g => LinearMap.norm_extendOfNorm_apply_le hDense (2*C) hCoreBound g

end Pro002V004.OriginalBoundaryMinimalGraphReturn
