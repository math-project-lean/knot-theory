import KnotHolonomy.ContractRevision20261029.ActualPhysicalLineCoefficientCurvature
import KnotHolonomy.ContractRevision20261028.CanonicalReferenceStage06Bundle
import KnotHolonomy.ContractRevision20261027.NativeActualNormalEulerThomStage05Bundle

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261024.NativeTensorSectionRegularity
open KnotHolonomy.ContractRevision20261025Resume.NativeNormalThomCartanOnUnion
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLineLocalCoordinates
open KnotHolonomy.ContractRevision20261029.ActualPhysicalReducedLocalCoefficient
open KnotHolonomy.ContractRevision20261029.ActualPhysicalReducedCoefficientRegularity

namespace KnotHolonomy.ContractRevision20261029.ActualPhysicalLineChartPullback
universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G) (R : NormalReduction E)
variable (e : letI := G.ambientCharts;
  Trivialization SU2Model (TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber → Ambient d))
variable [e.IsLinear ℂ] [MemTrivializationAtlas e]
variable (B : AmbientConnection E) (j : Fin 2)
local notation "alpha" => physicalLocalCoefficient G E R e B j

local instance ambientTrivialScalarTopology :
    TopologicalSpace (TotalSpace ℂ (Bundle.Trivial (Ambient d) ℂ)) :=
  Bundle.Trivial.topologicalSpace (Ambient d) ℂ
local instance ambientScalarHomTopology :
    letI := G.ambientCharts; letI := G.ambientManifold;
    TopologicalSpace (TotalSpace (Model 4 →L[ℝ] ℂ)
      (fun y : Ambient d => TangentSpace (𝓡 4) y →L[ℝ] ℂ)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
    (Model 4) (TangentSpace (𝓡 4) (M := Ambient d)) ℂ (Bundle.Trivial (Ambient d) ℂ)

/-- The actual inverse ambient chart pulls back Im(alpha); no surrogate
curvature coefficient or normalized line connection is substituted. -/
def physicalAmbientChartImaginary (x : Ambient d) (z : Model 4) : Model 4 →L[ℝ] ℝ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let ψ := (extChartAt (𝓡 4) x).symm
  exact ((Complex.imCLM.comp (alpha (ψ z))).comp
    (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) ψ z)).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap

/-- Native smoothness of the already constructed physical one-form supplies
smoothness of its true ordinary chart coefficient at every relevant point. -/
theorem physicalAmbientChartImaginary_smoothAt
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (hP : ParallelReduction E R B)
    (x : Ambient d) (z : Model 4)
    (hz : letI := G.ambientCharts; z ∈ (extChartAt (𝓡 4) x).target)
    (hu : letI := G.ambientCharts;
      (extChartAt (𝓡 4) x).symm z ∈ ambientReducedFrameDomain G E R e j) :
    ContDiffAt ℝ ∞ (physicalAmbientChartImaginary G E R e B j x) z := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let ψ := (extChartAt (𝓡 4) x).symm
  have hψ : ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ ψ z :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) x z hz).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 4) x).mem_nhds hz)
  have ha : ContMDiffAt 𝓘(ℝ,Model 4) 𝓘(ℝ,Model 4 →L[ℝ] ℝ) ∞
      (physicalAmbientChartImaginary G E R e B j x) z := by
    apply smoothAt_linearMap_of_evaluations
    intro v
    let Y (w : Model 4) := (NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm v
    have hY : ContMDiffAt 𝓘(ℝ,Model 4) 𝓘(ℝ,Model 4).tangent ∞
        (fun w => (TotalSpace.mk' (Model 4) w (Y w) : TangentBundle 𝓘(ℝ,Model 4) (Model 4))) z :=
      contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const
    have hD : ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4).tangent ∞
        (fun w => (TotalSpace.mk' (Model 4) (ψ w)
          (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) ψ w (Y w)) : TangentBundle (𝓡 4) (Ambient d))) z :=
      (hψ.mfderiv_const (m := ∞) (by simp)).clm_apply_of_inCoordinates hY hψ
    have hA := ((physicalLocalCoefficient_smoothOn G E R e B hB hP j).contMDiffAt
      ((ambientReducedFrameDomain_open G E R e j).mem_nhds hu)).comp z hψ
    have hv := ContMDiffAt.clm_bundle_apply (F₂ := ℂ)
      (E₂ := Bundle.Trivial (Ambient d) ℂ) (b := ψ) hA hD
    simp only [contMDiffAt_totalSpace] at hv
    have hscalar := hv.2
    change ContMDiffAt 𝓘(ℝ,Model 4) 𝓘(ℝ,ℂ) ∞
      (fun w => alpha (ψ w) (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) ψ w (Y w))) z at hscalar
    exact Complex.imCLM.contMDiff.contMDiffAt.comp z hscalar
  exact ha.contDiffAt

/-- The actual inverse-chart derivative cancels the actual chart derivative.
Thus the ordinary coefficient is exactly the same Im(alpha) on every vector. -/
theorem physicalAmbientChartImaginary_pullback
    (x q : Ambient d)
    (hq : letI := G.ambientCharts; q ∈ (extChartAt (𝓡 4) x).source) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ v : TangentSpace (𝓡 4) q,
      scalarPullback (𝓡 4) (physicalAmbientChartImaginary G E R e B j x)
        (extChartAt (𝓡 4) x) q v = (alpha q v).im := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro v
  let φ := extChartAt (𝓡 4) x
  let T := NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ q)
  have hc := congrArg (fun D => D v)
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓡 4) (x := x) hq)
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hc
  change (alpha (φ.symm (φ q))
    (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) φ.symm (φ q)
      (T.symm (T (mfderiv (𝓡 4) 𝓘(ℝ,Model 4) φ q v))))).im = _
  rw [ContinuousLinearEquiv.symm_apply_apply, hc, φ.left_inv hq]
  rfl
end KnotHolonomy.ContractRevision20261029.ActualPhysicalLineChartPullback
end
