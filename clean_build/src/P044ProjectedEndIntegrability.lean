import P044ProjectedSurfaceIntegrability

/-! Literal projected-curvature integrability on both finite signed ends,
including the t=0 seam through the original smooth collar extension. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
open Set Function Filter Bundle Manifold Topology MeasureTheory
open scoped Topology Manifold ContDiff Bundle
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P044ProjectedEnd
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference
open ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261025.NativeNormalFullSurfaceIntegrability
open KnotHolonomy.ContractRevision20261025.NativeOriginalEndOrientationDensity
open KnotHolonomy.ContractRevision20261029.ActualProjectedCurvatureThomForm
open P044Compensated P044ProjectedPullback
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

def projectedPullbackDensity (f : Model 2 → Surface d) (z : Model 2) : ℝ := by
  letI := S.completion.surfaceCharts
  exact physicalSurfaceProjectedCurvature S hS (f z)
    (fun i => mfderiv (𝓡 2) (𝓡 2) f z (EuclideanSpace.basisFun (Fin 2) ℝ i))

theorem projectedPullbackDensity_continuousOn
    (f : Model 2 → Surface d) (U : Set (Model 2)) (hU : IsOpen U)
    (hf : letI := S.completion.surfaceCharts; letI := S.completion.surfaceManifold;
      ∀ z ∈ U, ContMDiffAt (𝓡 2) (𝓡 2) ∞ f z) :
    ContinuousOn (projectedPullbackDensity S hS f) U := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.surfaceCharts
  letI := S.completion.surfaceManifold
  intro z hz
  have hfield (v : Model 2) : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun q => (TotalSpace.mk' (Model 2) q v : TangentBundle (𝓡 2) (Model 2))) z := by
    have hpair : ContMDiffAt (𝓡 2) 𝓘(ℝ,Model 2 × Model 2) ∞ (fun q => (q,v)) z :=
      contMDiffAt_id.prodMk_space contMDiffAt_const
    exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓡 2)).contMDiffAt.comp z hpair
  have hc := projectedPullback_continuousAt_surface (𝓡 2)
    S.completion S.bundle S.normalReduction S.ambientReference hS.ambient_smooth
    hS.ambient_su2 hS.parallelReduction (surfaceMap d ∘ f) U hU
    (fun q hq => S.completion.surfaceEmbedding.contMDiff.contMDiffAt.comp q (hf q hq))
    z hz (f z) rfl
    (fun _ => EuclideanSpace.basisFun (Fin 2) ℝ 0)
    (fun _ => EuclideanSpace.basisFun (Fin 2) ℝ 1) (hfield _) (hfield _)
  apply ContinuousAt.continuousWithinAt
  apply hc.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hz] with q hq
  unfold projectedPullback projectedPullbackDensity physicalSurfaceProjectedCurvature
  simp only [Function.comp_apply]
  split_ifs with hmem
  · have hd := mfderiv_comp q
      (S.completion.surfaceEmbedding.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
      ((hf q hq).mdifferentiableAt (by simp))
    let A := actualProjectedCurvatureTwoForm S.completion S.bundle S.ambientReference
      hS.ambient_smooth (surfaceMap d (f q)) (S.normalReduction.projection ⟨_,hmem⟩)
    let D := mfderiv (𝓡 2) (𝓡 4) (surfaceMap d) (f q)
    let L := mfderiv (𝓡 2) (𝓡 2) f q
    change A (fun i => D (L (EuclideanSpace.basisFun (Fin 2) ℝ i))) = _
    have hp : (fun i : Fin 2 => D (L (EuclideanSpace.basisFun (Fin 2) ℝ i))) =
        ![D (L (EuclideanSpace.basisFun (Fin 2) ℝ 0)),
          D (L (EuclideanSpace.basisFun (Fin 2) ℝ 1))] := by
      funext i
      fin_cases i <;> rfl
    rw [hp]
    change _ = A ![(mfderiv (𝓡 2) (𝓡 4) (surfaceMap d ∘ f) q)
      (EuclideanSpace.basisFun (Fin 2) ℝ 0),
      (mfderiv (𝓡 2) (𝓡 4) (surfaceMap d ∘ f) q) (EuclideanSpace.basisFun (Fin 2) ℝ 1)]
    rw [hd]
    rfl
  · exact (hmem (S.normalReduction.contains_surface (mem_range_self (f q)))).elim

def extendedProjectedSignedDensity (side : Bool) (z : Model 2) : ℝ :=
  endOrientationSign S.completion side (timeOnePoint z) *
    projectedPullbackDensity S hS (extendedSurfaceEndPoint side) z

theorem extendedProjectedSignedDensity_continuousOn_box (side : Bool) :
    ContinuousOn (extendedProjectedSignedDensity S hS side) endCompactBox := by
  let U : Set (Model 2) := {z | -globalCollarWidth d / 2 < z 1}
  have hU : IsOpen U := isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)
  have hF := projectedPullbackDensity_continuousOn S hS (extendedSurfaceEndPoint side) U hU
    (fun z hz => extendedSurfaceEndPoint_smoothAt S.completion side z hz)
  have hwidth : 0 < globalCollarWidth d := (globalCollarWidth_properties d).1
  have hsub : endCompactBox ⊆ U := by
    intro z hz
    have ht := hz.2.2.1
    dsimp [U]
    linarith
  exact (timeOne_sign_continuous S.completion side).continuousOn.mul (hF.mono hsub)

theorem extendedProjectedSignedDensity_eq_original (side : Bool) (z : Model 2)
    (hz : 0 < z 1) :
    extendedProjectedSignedDensity S hS side z =
      surfaceEndDensity S.completion (physicalSurfaceProjectedCurvature S hS) side z := by
  letI := S.completion.surfaceCharts
  have hsign : endOrientationSign S.completion side z =
      endOrientationSign S.completion side (timeOnePoint z) := by
    simpa only [timeOnePoint,model2_coordinate_eta] using
      original_endOrientationSign_time_eq S.completion side (z 0) (z 1) 1 hz (by norm_num)
  have he := extendedSurfaceEndPoint_eventuallyEq_original (d := d) side z hz
  unfold extendedProjectedSignedDensity projectedPullbackDensity surfaceEndDensity
  rw [hsign,he.eq_of_nhds,he.mfderiv_eq]
  rfl

theorem physicalSurfaceProjectedCurvature_finite_end_integrable (side : Bool) :
    IntegrableOn (surfaceEndDensity S.completion (physicalSurfaceProjectedCurvature S hS) side)
      (endRegion ∩ {z | z 1 ≤ 1}) volume := by
  have hI := (extendedProjectedSignedDensity_continuousOn_box S hS side).integrableOn_compact
    (μ := (volume : Measure (Model 2))) endCompactBox_isCompact
  have hsub : endRegion ∩ {z | z 1 ≤ 1} ⊆ endCompactBox := by
    intro z hz
    exact ⟨hz.1.1.le,hz.1.2.1.le,hz.1.2.2.le,hz.2⟩
  exact (hI.mono_set hsub).congr_fun
    (fun z hz => extendedProjectedSignedDensity_eq_original S hS side z hz.1.2.2)
    (endRegion_measurableSet.inter (isClosed_le (PiLp.continuous_apply 2 _ 1) continuous_const).measurableSet)
#print axioms physicalSurfaceProjectedCurvature_finite_end_integrable
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P044ProjectedEnd
