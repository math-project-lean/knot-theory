import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeDescent

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open scoped Topology ContDiff Manifold
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherClosedSupportDescent
universe u

/-- The literal descended full tensor is smooth whenever its zero extension
has closed support contained in the actual cover image. Compactness in the
punctured complement is unnecessary: a closed ambient support can meet the
surface axis. No preferred-frame measurability hypothesis is used. -/
theorem same_closed_cover_supported_descended_tensor_is_originally_smooth
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (s : Completion.Surface disk) (p : ℕ)
      (theta : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4)
        ASDAdjoint.AdjointModel),
      ContDiffOn ℝ ∞ theta
        (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart) →
      (∀ (j : ℤ) (z : Model 4) (v : Fin p → Model 4),
        theta (ASDAdjoint.deckCoordinates ν j z)
          (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) z (v o)) =
            (S.atlas.charts s).isotropy j (theta z v)) →
      ∀ (L : Set (ASDGeometry.Complement S.completion)), IsClosed L →
      L ⊆ Set.range (ASDAdjoint.coverPoint (G := S.completion) ν (S.atlas.charts s).chart) →
      (∀ q ∉ L, actualOriginalCoverTensorDescend S hGeom s p theta q = 0) →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel
        (actualOriginalCoverTensorDescend S hGeom s p theta) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro s p theta htheta hDeck L hL hLrange hZero
  intro a index z hz
  by_cases hImage : ∃ w0 : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart,
      ASDAdjoint.coverPoint ν (S.atlas.charts s).chart w0 = (extChartAt (𝓡 4) a).symm z
  · exact (actual_original_descended_tensor_native_coordinate_contDiffAt
      S hGeom s p theta htheta hDeck a z index hz.1 hz.2 hImage).contDiffWithinAt
  · have hqL : (extChartAt (𝓡 4) a).symm z ∉ L := fun hq => hImage (hLrange hq)
    let e := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a
    have hInverse := (contMDiffOn_extChartAt_symm (n := ∞) a z hz.1).contMDiffAt
      ((isOpen_extChartAt_target a).mem_nhds hz.1)
    have hNoL := hInverse.continuousAt (hL.isOpen_compl.mem_nhds hqL)
    have hJevent := hInverse.continuousAt (e.open_baseSet.mem_nhds hz.2)
    have hEq :
        (fun x => (e ⟨(extChartAt (𝓡 4) a).symm x,
          actualOriginalCoverTensorDescend S hGeom s p theta ((extChartAt (𝓡 4) a).symm x)
            (fun j => chartFrame a x (index j))⟩).2) =ᶠ[𝓝 z]
        (fun _ => (0 : ASDAdjoint.AdjointModel)) := by
      filter_upwards [hNoL,hJevent] with x hxL hxJ
      rw [hZero ((extChartAt (𝓡 4) a).symm x) hxL]
      change (e ⟨(extChartAt (𝓡 4) a).symm x,0⟩).2 = 0
      rw [←e.continuousLinearMapAt_apply_of_mem ℝ hxJ,map_zero]
    exact (contDiffAt_const.congr_of_eventuallyEq hEq).contDiffWithinAt

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherClosedSupportDescent
