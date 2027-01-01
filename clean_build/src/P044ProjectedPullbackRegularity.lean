import P044ProjectedCurvatureRegularity

/-! Local regularity after actual pullback along a smooth surface/source map.
The two Jacobian slots are the literal mfderiv of that map. -/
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P044ProjectedPullback
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLineLocalCoordinates
open KnotHolonomy.ContractRevision20261029.ActualPhysicalReducedLocalCoefficient
open KnotHolonomy.ContractRevision20261029.ActualPhysicalReducedCoefficientRegularity
open KnotHolonomy.ContractRevision20261029.ActualPhysicalLineChartPullback
open KnotHolonomy.ContractRevision20261029.ActualProjectedCurvatureClosed
open KnotHolonomy.ContractRevision20261029.ActualProjectedCurvatureThomForm
universe u v w t
variable {E₀ : Type v} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  {H₀ : Type w} [TopologicalSpace H₀] (I : ModelWithCorners ℝ E₀ H₀)
  {M : Type t} [TopologicalSpace M] [ChartedSpace H₀ M] [IsManifold I ∞ M]

theorem vectorValueDerivative_smoothAt
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : M → V) (X : (q : M) → TangentSpace I q) (p : M)
    (hf : ContMDiffAt I 𝓘(ℝ,V) ∞ f p)
    (hX : ContMDiffAt I I.tangent ∞ (T% X) p) :
    ContMDiffAt I 𝓘(ℝ,V) ∞ (fun q => mvfderiv I f q (X q)) p := by
  have hD : ContMDiffAt I 𝓘(ℝ,V).tangent ∞
      (fun q => (TotalSpace.mk' V (f q) (mfderiv I 𝓘(ℝ,V) f q (X q)) :
        TangentBundle 𝓘(ℝ,V) V)) p :=
    (hf.mfderiv_const (m := ∞) (by simp)).clm_apply_of_inCoordinates hX hf
  exact (contMDiff_snd_tangentBundle_modelSpace V 𝓘(ℝ,V)).contMDiffAt.comp p hD

variable {K : Representative} {d : ImmersedDisk K} (G : Geometry d)
  (E : FramedSU2Bundle.{u} d G) (R : NormalReduction E) (B : AmbientConnection E)
  (hB : letI := G.ambientCharts; letI := G.ambientManifold;
    CovariantDerivative.ContMDiffCovariantDerivative B ∞)

def projectedPullback (f : M → Ambient d)
    (X Y : (q : M) → TangentSpace I q) (q : M) : ℝ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  classical
  exact if hq : f q ∈ R.neighborhood then
    actualProjectedCurvatureTwoForm G E B hB (f q) (R.projection ⟨f q,hq⟩)
      ![mfderiv I (𝓡 4) f q (X q),mfderiv I (𝓡 4) f q (Y q)]
  else 0

theorem projectedPullback_continuousAt_surface
    (hSU2 : AmbientSU2Condition E B) (hP : ParallelReduction E R B)
    (f : M → Ambient d) (U : Set M) (hU : IsOpen U)
    (hf : letI := G.ambientCharts; letI := G.ambientManifold;
      ∀ q ∈ U, ContMDiffAt I (𝓡 4) ∞ f q)
    (z0 : M) (hz0 : z0 ∈ U) (p : Surface d) (hfp : f z0 = surfaceMap d p)
    (X Y : (q : M) → TangentSpace I q)
    (hX : ContMDiffAt I I.tangent ∞ (T% X) z0)
    (hY : ContMDiffAt I I.tangent ∞ (T% Y) z0) :
    ContinuousAt (projectedPullback I G E R B hB f X Y) z0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let q0 := f z0
  let e := trivializationAt SU2Model E.AmbientFiber q0
  obtain ⟨j,hj⟩ := actualGenericReducedFrameDomain_cover G E R e p
    (by simpa only [← hfp] using mem_baseSet_trivializationAt SU2Model E.AmbientFiber q0)
  let A := ambientReducedFrameDomain G E R e j
  have ha : q0 ∈ A := by
    rw [show q0 = surfaceMap d p from hfp]
    exact (ambientReducedFrameDomain_surface G E R e j p).mpr hj
  let phi := extChartAt (𝓡 4) q0
  let c := physicalAmbientChartImaginary G E R e B j q0
  have hphi : ContMDiffAt (𝓡 4) 𝓘(ℝ,Model 4) ∞ phi q0 :=
    contMDiffAt_extChartAt (I := 𝓡 4) (x := q0)
  have hc : ContDiffAt ℝ ∞ c (phi q0) :=
    physicalAmbientChartImaginary_smoothAt G E R e B j hB hP q0 (phi q0)
      (mem_extChartAt_target q0) (by simpa only [phi,extChartAt_to_inv] using ha)
  have hcD : ContinuousAt (fderiv ℝ c) (phi q0) := hc.continuousAt_fderiv (by simp)
  have hcomp : ContMDiffAt I 𝓘(ℝ,Model 4) ∞ (phi ∘ f) z0 := hphi.comp z0 (hf z0 hz0)
  let u := fun q => mvfderiv I (phi ∘ f) q (X q)
  let v := fun q => mvfderiv I (phi ∘ f) q (Y q)
  have huC : ContinuousAt u z0 :=
    (vectorValueDerivative_smoothAt I (phi ∘ f) X z0 hcomp hX).continuousAt
  have hvC : ContinuousAt v z0 :=
    (vectorValueDerivative_smoothAt I (phi ∘ f) Y z0 hcomp hY).continuousAt
  let H := fun q => (fderiv ℝ c (phi (f q)) (u q)) (v q) -
    (fderiv ℝ c (phi (f q)) (v q)) (u q)
  have hH : ContinuousAt H z0 :=
    (((hcD.comp (x := z0) hcomp.continuousAt).clm_apply huC).clm_apply hvC).sub
      (((hcD.comp (x := z0) hcomp.continuousAt).clm_apply hvC).clm_apply huC)
  have heq : H =ᶠ[𝓝 z0] projectedPullback I G E R B hB f X Y := by
    filter_upwards [hU.mem_nhds hz0,
      (hf z0 hz0).continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓡 4) q0),
      (hf z0 hz0).continuousAt.preimage_mem_nhds
        ((ambientReducedFrameDomain_open G E R e j).mem_nhds ha)] with q hq hphiQ hqa
    have hdphi : MDifferentiableAt (𝓡 4) 𝓘(ℝ,Model 4) phi (f q) :=
      (contMDiffAt_extChartAt' (n := ∞) (by simpa only [mem_preimage, extChartAt_source] using hphiQ)).mdifferentiableAt (by simp)
    have hdf := (hf q hq).mdifferentiableAt (by simp)
    unfold projectedPullback
    rw [dif_pos hqa.1]
    have hcart := physicalProjectedCurvature_eq_chartCartan G E R e B hB hSU2 hP
      j q0 (f q) hphiQ hqa (mfderiv I (𝓡 4) f q (X q)) (mfderiv I (𝓡 4) f q (Y q))
    have huEq : u q = mvfderiv (𝓡 4) phi (f q) (mfderiv I (𝓡 4) f q (X q)) :=
      mfderiv_comp_apply q hdphi hdf (X q)
    have hvEq : v q = mvfderiv (𝓡 4) phi (f q) (mfderiv I (𝓡 4) f q (Y q)) :=
      mfderiv_comp_apply q hdphi hdf (Y q)
    change (fderiv ℝ c (phi (f q)) (u q)) (v q) -
      (fderiv ℝ c (phi (f q)) (v q)) (u q) = _
    rw [huEq,hvEq]
    exact hcart.symm
  exact hH.congr_of_eventuallyEq heq.symm
#print axioms projectedPullback_continuousAt_surface
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P044ProjectedPullback
