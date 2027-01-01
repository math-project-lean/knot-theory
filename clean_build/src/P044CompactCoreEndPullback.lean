import P044CompactSurfaceSourceGeometry

/-! Smooth actual compact-source and both actual signed-end maps.
The Jacobian equations use the original GP03 retained embedding and its
literal local open-domain derivative in both tangent slots. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open Set Function Bundle Manifold Filter
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P044CompactSource
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry EndpointIndexContracts
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261020 NativeSurfaceEndRegularity PositiveWeightSupply
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open GP031045V2 GP031047 GP031050 GP031052 P044SurfaceExtension
open _root_.Topology
attribute [local instance] quotientTopology
local notation "I2" => 𝓡 2
local notation "IHalf" => modelWithCornersEuclideanHalfSpace 2
local notation "V2" => EuclideanSpace ℝ (Fin 2)
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local instance : ChartedSpace (EuclideanHalfSpace 2) (PuncturedSource d.disk) :=
  puncturedSource_chartedSpace d.disk

theorem coreLift_smooth :
    letI := S.completion.surfaceCharts
    ContMDiff IHalf I2 ∞ (coreLift x d n S) := by
  letI := S.completion.surfaceCharts
  apply (ContMDiff.subtypeVal_comp_iff (originalSurfacePortion x d S.completion)
    (coreLift x d n S)).mp
  exact S.completion.surfaceCore_smooth

theorem coreInSigma_smooth :
    letI := originalSigmaChartedSpace x d S.completion
    ContMDiff IHalf I2 ∞ (coreInSigma x d n S) := by
  letI := S.completion.surfaceCharts
  letI := originalSigmaChartedSpace x d S.completion
  exact (retainedInSigma_smooth x d S.completion
    (GP031044Record.actual_same_completion x d n S)).comp (coreLift_smooth x d n S)

theorem coreInSigma_eq_local (z : Retained x d n S) :
    coreInSigma x d n S = localSurfaceInSigma x d n S z ∘ Completion.surfaceCore d.disk := by
  funext p
  exact (localSurfaceInSigma_at_retained x d n S z (coreLift x d n S p)).symm

/-- The full original compact-source Jacobian, including boundary
points, factors through the actual open retained surface derivative. -/
theorem coreInSigma_derivative (p : PuncturedSource d.disk) :
    letI := S.completion.surfaceCharts
    letI := originalSigmaChartedSpace x d S.completion
    mfderiv IHalf I2 (coreInSigma x d n S) p =
      (localSurfaceDerivative x d n S (coreLift x d n S p)).comp
        (mfderiv IHalf I2 (Completion.surfaceCore d.disk) p) := by
  letI := S.completion.surfaceCharts
  letI := originalSigmaChartedSpace x d S.completion
  have h := mfderiv_comp p
    ((localSurfaceInSigma_smoothAt x d n S (coreLift x d n S p)).mdifferentiableAt (by simp))
    (S.completion.surfaceCore_smooth.contMDiffAt.mdifferentiableAt (by simp))
  rw [← coreInSigma_eq_local x d n S (coreLift x d n S p)] at h
  exact h

/-- The original core pullback of the actual normalized compact form. -/
theorem normalized_core_pullback (Omega : SurfaceCurvature S.completion)
    (p : PuncturedSource d.disk) (v : Fin 2 → V2) :
    letI := S.completion.surfaceCharts
    letI := originalSigmaChartedSpace x d S.completion
    normalized x d n S Omega (coreInSigma x d n S p)
      (fun i => mfderiv IHalf I2 (coreInSigma x d n S) p (v i)) =
        Complex.I * -(Omega (Completion.surfaceCore d.disk p)
          (fun i => mfderiv IHalf I2 (Completion.surfaceCore d.disk) p (v i))) /
            (2 * (Real.pi : ℂ)) := by
  letI := S.completion.surfaceCharts
  letI := originalSigmaChartedSpace x d S.completion
  rw [coreInSigma_derivative]
  exact normalized_local_surface_pullback x d n S Omega (coreLift x d n S p)
    (fun i => mfderiv IHalf I2 (Completion.surfaceCore d.disk) p (v i))

/-- A literal local end parameter into the compact surface, on any
retained point of either original signed end. -/
def endInSigmaAround (side : Bool) (z : Model 2)
    (hz : surfaceEndParam d.disk side z ∈ originalSurfacePortion x d S.completion) :
    Model 2 → Sigma x d n S :=
  localSurfaceInSigma x d n S ⟨surfaceEndParam d.disk side z,hz⟩ ∘ surfaceEndParam d.disk side

theorem endInSigmaAround_at_retained (side : Bool) (z : Model 2)
    (hz : surfaceEndParam d.disk side z ∈ originalSurfacePortion x d S.completion)
    (w : Model 2) (hw : surfaceEndParam d.disk side w ∈ originalSurfacePortion x d S.completion) :
    endInSigmaAround x d n S side z hz w =
      retainedInDivisor x d S.completion ⟨surfaceEndParam d.disk side w,hw⟩ :=
  localSurfaceInSigma_at_retained x d n S
    ⟨surfaceEndParam d.disk side z,hz⟩ ⟨surfaceEndParam d.disk side w,hw⟩

theorem endInSigmaAround_smoothAt (side : Bool) (z : Model 2) (hzpos : 0 < z 1)
    (hz : surfaceEndParam d.disk side z ∈ originalSurfacePortion x d S.completion) :
    letI := originalSigmaChartedSpace x d S.completion
    ContMDiffAt I2 I2 ∞ (endInSigmaAround x d n S side z hz) z := by
  letI := S.completion.surfaceCharts
  letI := originalSigmaChartedSpace x d S.completion
  have hE : ContMDiffAt I2 I2 ∞ (surfaceEndParam d.disk side) z :=
    (surfaceEndParam_contMDiffOn S.completion side).contMDiffAt
      (positiveSurfaceParameter.isOpen.mem_nhds hzpos)
  exact (localSurfaceInSigma_smoothAt x d n S ⟨_,hz⟩).comp z hE

/-- The actual two-slot end Jacobian uses the unchanged original end
parameter map and the actual retained-to-Sigma differential. -/
theorem endInSigmaAround_derivative (side : Bool) (z : Model 2) (hzpos : 0 < z 1)
    (hz : surfaceEndParam d.disk side z ∈ originalSurfacePortion x d S.completion) :
    letI := S.completion.surfaceCharts
    letI := originalSigmaChartedSpace x d S.completion
    mfderiv I2 I2 (endInSigmaAround x d n S side z hz) z =
      (localSurfaceDerivative x d n S ⟨surfaceEndParam d.disk side z,hz⟩).comp
        (mfderiv I2 I2 (surfaceEndParam d.disk side) z) := by
  letI := S.completion.surfaceCharts
  letI := originalSigmaChartedSpace x d S.completion
  have hE : ContMDiffAt I2 I2 ∞ (surfaceEndParam d.disk side) z :=
    (surfaceEndParam_contMDiffOn S.completion side).contMDiffAt
      (positiveSurfaceParameter.isOpen.mem_nhds hzpos)
  exact mfderiv_comp z
    ((localSurfaceInSigma_smoothAt x d n S ⟨_,hz⟩).mdifferentiableAt (by simp))
    (hE.mdifferentiableAt (by simp))

/-- Both signed original end pullbacks of the actual normalized compact
surface form, at every retained positive time and all tangent pairs. -/
theorem normalized_end_pullback (Omega : SurfaceCurvature S.completion)
    (side : Bool) (z : Model 2) (hzpos : 0 < z 1)
    (hz : surfaceEndParam d.disk side z ∈ originalSurfacePortion x d S.completion)
    (v : Fin 2 → V2) :
    letI := S.completion.surfaceCharts
    letI := originalSigmaChartedSpace x d S.completion
    normalized x d n S Omega (endInSigmaAround x d n S side z hz z)
      (fun i => mfderiv I2 I2 (endInSigmaAround x d n S side z hz) z (v i)) =
        Complex.I * -(Omega (surfaceEndParam d.disk side z)
          (fun i => mfderiv I2 I2 (surfaceEndParam d.disk side) z (v i))) /
            (2 * (Real.pi : ℂ)) := by
  letI := S.completion.surfaceCharts
  letI := originalSigmaChartedSpace x d S.completion
  rw [endInSigmaAround_at_retained x d n S side z hz z hz,
    endInSigmaAround_derivative x d n S side z hzpos hz]
  exact normalized_local_surface_pullback x d n S Omega ⟨_,hz⟩
    (fun i => mfderiv I2 I2 (surfaceEndParam d.disk side) z (v i))

#print axioms coreInSigma_smooth
#print axioms coreInSigma_derivative
#print axioms normalized_core_pullback
#print axioms endInSigmaAround_derivative
#print axioms normalized_end_pullback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P044CompactSource
