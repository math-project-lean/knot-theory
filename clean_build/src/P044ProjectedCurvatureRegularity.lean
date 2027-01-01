import KnotHolonomy.ContractRevision20261029.ActualProjectedCurvatureClosed

/-! Local regularity of the SAME physical projected ambient curvature.
The local unit coefficient and its actual Cartan exterior derivative supply
regularity; no curvature continuity or new flatness premise is introduced. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P044ProjectedRegularity
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLineLocalCoordinates
open KnotHolonomy.ContractRevision20261029.ActualPhysicalReducedLocalCoefficient
open KnotHolonomy.ContractRevision20261029.ActualPhysicalReducedCoefficientRegularity
open KnotHolonomy.ContractRevision20261029.ActualPhysicalLineChartPullback
open KnotHolonomy.ContractRevision20261029.ActualProjectedCurvatureClosed
open KnotHolonomy.ContractRevision20261029.ActualProjectedCurvatureThomForm

universe u v
variable {K : Representative} {d : ImmersedDisk K} (G : Geometry d)

theorem vectorValueDerivative_smoothAt
    {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Ambient d → V)
    (X : letI := G.ambientCharts; (q : Ambient d) → TangentSpace (𝓡 4) q)
    (p : Ambient d)
    (hf : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiffAt (𝓡 4) 𝓘(ℝ,V) ∞ f p)
    (hX : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞ (T% X) p) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ContMDiffAt (𝓡 4) 𝓘(ℝ,V) ∞ (fun q => mvfderiv (𝓡 4) f q (X q)) p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hD : ContMDiffAt (𝓡 4) 𝓘(ℝ,V).tangent ∞
      (fun q => (TotalSpace.mk' V (f q) (mfderiv (𝓡 4) 𝓘(ℝ,V) f q (X q)) :
        TangentBundle 𝓘(ℝ,V) V)) p :=
    (hf.mfderiv_const (m := ∞) (by simp)).clm_apply_of_inCoordinates hX hf
  exact (contMDiff_snd_tangentBundle_modelSpace V 𝓘(ℝ,V)).contMDiffAt.comp p hD

variable (E : FramedSU2Bundle.{u} d G) (R : NormalReduction E)
  (B : AmbientConnection E)
  (hB : letI := G.ambientCharts; letI := G.ambientManifold;
    CovariantDerivative.ContMDiffCovariantDerivative B ∞)

def projectedContraction
    (X Y : letI := G.ambientCharts; (q : Ambient d) → TangentSpace (𝓡 4) q)
    (q : Ambient d) : ℝ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  classical
  exact if hq : q ∈ R.neighborhood then
    actualProjectedCurvatureTwoForm G E B hB q (R.projection ⟨q,hq⟩) ![X q,Y q]
  else 0

theorem projectedContraction_continuousAt_surface
    (hSU2 : AmbientSU2Condition E B) (hP : ParallelReduction E R B)
    (p : Surface d)
    (X Y : letI := G.ambientCharts; (q : Ambient d) → TangentSpace (𝓡 4) q)
    (hX : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞ (T% X) (surfaceMap d p))
    (hY : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞ (T% Y) (surfaceMap d p)) :
    ContinuousAt (projectedContraction G E R B hB X Y) (surfaceMap d p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let q0 := surfaceMap d p
  let e := trivializationAt SU2Model E.AmbientFiber q0
  obtain ⟨j,hj⟩ := actualGenericReducedFrameDomain_cover G E R e p
    (mem_baseSet_trivializationAt SU2Model E.AmbientFiber q0)
  let U := ambientReducedFrameDomain G E R e j
  have hu : q0 ∈ U := (ambientReducedFrameDomain_surface G E R e j p).mpr hj
  let phi := extChartAt (𝓡 4) q0
  let c := physicalAmbientChartImaginary G E R e B j q0
  have hphi : ContMDiffAt (𝓡 4) 𝓘(ℝ,Model 4) ∞ phi q0 :=
    contMDiffAt_extChartAt (I := 𝓡 4) (x := q0)
  have hc : ContDiffAt ℝ ∞ c (phi q0) :=
    physicalAmbientChartImaginary_smoothAt G E R e B j hB hP q0 (phi q0)
      (mem_extChartAt_target q0) (by simpa only [phi,extChartAt_to_inv] using hu)
  have hcD : ContinuousAt (fderiv ℝ c) (phi q0) :=
    hc.continuousAt_fderiv (by simp)
  let u := fun q => mvfderiv (𝓡 4) phi q (X q)
  let v := fun q => mvfderiv (𝓡 4) phi q (Y q)
  have huC : ContinuousAt u q0 :=
    (vectorValueDerivative_smoothAt G phi X q0 hphi hX).continuousAt
  have hvC : ContinuousAt v q0 :=
    (vectorValueDerivative_smoothAt G phi Y q0 hphi hY).continuousAt
  let H := fun q => (fderiv ℝ c (phi q) (u q)) (v q) -
    (fderiv ℝ c (phi q) (v q)) (u q)
  have hH : ContinuousAt H q0 :=
    (((hcD.comp hphi.continuousAt).clm_apply huC).clm_apply hvC).sub
      (((hcD.comp hphi.continuousAt).clm_apply hvC).clm_apply huC)
  have heq : H =ᶠ[𝓝 q0] projectedContraction G E R B hB X Y := by
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 4) q0,
      (ambientReducedFrameDomain_open G E R e j).mem_nhds hu] with q hq hqu
    unfold projectedContraction
    rw [dif_pos hqu.1]
    exact (physicalProjectedCurvature_eq_chartCartan G E R e B hB hSU2 hP
      j q0 q hq hqu (X q) (Y q)).symm
  exact hH.congr_of_eventuallyEq heq.symm

variable {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)

theorem originalProjected_continuousAt_surface
    (p : Surface d)
    (X Y : letI := S.completion.ambientCharts;
      (q : Ambient d) → TangentSpace (𝓡 4) q)
    (hX : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞ (T% X) (surfaceMap d p))
    (hY : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞ (T% Y) (surfaceMap d p)) :
    ContinuousAt
      (projectedContraction S.completion S.bundle S.normalReduction S.ambientReference
        hS.ambient_smooth X Y) (surfaceMap d p) :=
  projectedContraction_continuousAt_surface S.completion S.bundle S.normalReduction
    S.ambientReference hS.ambient_smooth hS.ambient_su2 hS.parallelReduction p X Y hX hY

#print axioms projectedContraction_continuousAt_surface
#print axioms originalProjected_continuousAt_surface
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P044ProjectedRegularity
