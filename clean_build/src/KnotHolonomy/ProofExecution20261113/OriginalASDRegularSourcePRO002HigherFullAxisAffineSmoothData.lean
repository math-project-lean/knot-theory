import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisReferenceCoefficient

noncomputable section
open Set Function Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002HigherFullAxisReferenceCoefficient
open scoped Topology ContDiff Manifold
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 150000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisAffineSmoothData
universe u

/-- In the unchanged affine center/L, the actual original Christoffel map,
reference connection and original positive weight have their smooth literal
normalized coefficients, including the axis. No frame measurability enters. -/
theorem same_actual_affine_reference_christoffel_and_weight_coefficients_are_smooth
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ s : Completion.Surface disk,
    let chart := S.atlas.charts s
    let U := ASDGeometry.uniformizingSource S.completion nu chart.chart
    let gc := actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
    ∀ (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel),
      ASDAdjoint.CoverConnectionCondition S.bundle chart S.adjoint
        S.reference.val.val S.nativeAdjoint B →
    ∀ (f : Model 4 → ℝ), ContDiffOn ℝ ∞ f U → (∀ z ∈ U, 0 < f z) →
    ∀ (center : Model 4) (L : Model 4 ≃L[ℝ] Model 4)
      (hColor : Module.finrank ℝ ASDAdjoint.AdjointModel = 3),
    let coord := fun x => center + L x
    let Uhat := coord ⁻¹' U
    let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
    let b := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
    let idx := fun c : Fin 3 => Fin.cast hColor.symm c
    let Gamma := fun (x : Model 4) (j i o : Fin 4) =>
      (L.symm (originalCoverChristoffelLinear gc (coord x) (L (e j)) (L (e i)))).ofLp o
    let Aref := fun (x : Model 4) (c : Fin 3) (j : Fin 4) =>
      b.repr (originalModelAdjointCoefficientRecovery (B (coord x) (L (e j)))) (idx c)
    let phi := fun x => f (coord x)
    IsOpen Uhat ∧ ContDiffOn ℝ ∞ Gamma Uhat ∧
      ContDiffOn ℝ ∞ Aref Uhat ∧ ContDiffOn ℝ ∞ phi Uhat ∧
      (∀ x ∈ Uhat, 0 < phi x) ∧
      ∀ x ∈ Uhat, ∀ j : Fin 4,
        B (coord x) (L (e j)) = originalModelCommutatorBilinear
          (originalModelAdjointCoefficientRecovery (B (coord x) (L (e j)))) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro s chart U gc B hB f hf hPos center L hColor coord Uhat e b idx Gamma Aref phi
  have hCoord : ContDiff ℝ ∞ coord := contDiff_const.add L.contDiff
  have hUhat : IsOpen Uhat :=
    (ASDGeometry.uniformizingSource_isOpen S.completion nu chart.chart).preimage hCoord.continuous
  have hBSmooth : ContDiffOn ℝ ∞ (fun x => B (coord x)) Uhat :=
    hB.1.comp hCoord.contDiffOn (fun _ hx => hx)
  have hGamma : ContDiffOn ℝ ∞ Gamma Uhat := by
    apply contDiffOn_pi.mpr
    intro j
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro o
    have hValue : ContDiff ℝ ∞ (fun x =>
        originalCoverChristoffelLinear gc (coord x) (L (e j)) (L (e i))) :=
      (((original_cover_christoffel_linear_smooth gc).comp hCoord).clm_apply contDiff_const).clm_apply
        contDiff_const
    exact ((PiLp.proj 2 _ o).contDiff.comp (L.symm.contDiff.comp hValue)).contDiffOn
  have hA : ContDiffOn ℝ ∞ Aref Uhat := by
    apply contDiffOn_pi.mpr
    intro c
    apply contDiffOn_pi.mpr
    intro j
    have hRecover : ContDiffOn ℝ ∞ (fun x =>
        originalModelAdjointCoefficientRecovery (B (coord x) (L (e j)))) Uhat :=
      originalModelAdjointCoefficientRecovery.contDiff.comp_contDiffOn
        (hBSmooth.clm_apply contDiffOn_const)
    exact ((PiLp.proj 2 _ (idx c)).contDiff.comp b.repr.toContinuousLinearMap.contDiff).comp_contDiffOn
      hRecover
  refine ⟨hUhat,hGamma,hA,hf.comp hCoord.contDiffOn (fun _ hx => hx),
    (fun x hx => hPos (coord x) hx),?_⟩
  intro x hx j
  exact same_original_model_skew_map_is_its_recovered_adjoint_action _
    (hB.2.1 (coord x) hx (L (e j)))

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisAffineSmoothData
