import KnotHolonomy.ContractRevision20261029.ActualPhysicalFourFormNormalization

/-! Continuity of the SAME actual ambient Chern--Weil four-form under an
arbitrary genuine smooth four-dimensional parameter, including the normal
axis. The native connection and its actual tangent derivative are used;
no curvature regularity or integrability hypothesis is inserted. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff Bundle

namespace KnotHolonomy.ContractRevision20261029.NativeAmbientFourFormParameters
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCurvatureFourForm
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientFourFormCoordinates

universe u
variable {K : Representative} {d : ImmersedDisk K}
  (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
local instance actualAmbientFiberCharts :
    ChartedSpace (ModelProd (Model 4) SU2Model) (TotalSpace SU2Model E.AmbientFiber) := by
  letI := G.ambientCharts
  exact FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)

def ambientParameterTangent (P : Model 4 → Ambient d) (z : Model 4) :
    letI := G.ambientCharts
    Model 4 →L[ℝ] TangentSpace (𝓡 4) (P z) := by
  letI := G.ambientCharts
  exact (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) P z).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap

def ambientC2ParameterForm (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (P : Model 4 → Ambient d) (z : Model 4) :
    (Model 4) [⋀^Fin 4]→L[ℝ] ℝ := by
  letI := G.ambientCharts
  exact (8*Real.pi^2)⁻¹ • (actualAmbientCurvatureFourForm G E B hB (P z)).compContinuousLinearMap
    (ambientParameterTangent G P z)

theorem ambientC2ParameterForm_continuousAt (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (hSU2 : AmbientSU2Condition E B) (P : Model 4 → Ambient d) (z : Model 4)
    (hP : letI := G.ambientCharts; letI := G.ambientManifold
      ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ P z) :
    ContinuousAt (ambientC2ParameterForm G E B hB P) z := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let e := trivializationAt SU2Model E.AmbientFiber (P z)
  let τ := trivializationAt (Model 4) (TangentSpace (𝓡 4)) (P z)
  let A := actualAmbientCurvatureCoordinateFourForm G E τ B hB
  let D := inTangentCoordinates 𝓘(ℝ,Model 4) (𝓡 4) id P
    (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) P) z
  have hA : ContinuousAt (fun y => A (P y)) z :=
    (actualAmbientCurvatureCoordinateFourForm_smoothAt G E e τ B hB hSU2 (P z)
      (FiberBundle.mem_baseSet_trivializationAt _ _ _)
      (FiberBundle.mem_baseSet_trivializationAt _ _ _)).continuousAt.comp hP.continuousAt
  have hD : ContinuousAt D z := (hP.mfderiv_const (m := 0) (by simp)).continuousAt
  have hL : ContinuousAt
      (fun y => ContinuousAlternatingMap.compContinuousLinearMapCLM (D y) :
        Model 4 → ((Model 4) [⋀^Fin 4]→L[ℝ] ℝ) →L[ℝ]
          ((Model 4) [⋀^Fin 4]→L[ℝ] ℝ)) z :=
    ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM.continuousAt.comp hD
  have hAP := hL.clm_apply hA
  have hC : ContinuousAt (fun y => (8*Real.pi^2)⁻¹ •
      (A (P y)).compContinuousLinearMap (D y)) z := by
    simpa only [ContinuousAlternatingMap.compContinuousLinearMapCLM_apply,Pi.smul_apply] using!
      ((continuousAt_const : ContinuousAt (fun _ : Model 4 => (8*Real.pi^2)⁻¹) z).smul hAP)
  apply hC.congr_of_eventuallyEq
  filter_upwards [hP.continuousAt.preimage_mem_nhds
    (τ.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt _ _ _))] with y hy
  change P y ∈ τ.baseSet at hy
  ext v
  simp only [ambientC2ParameterForm,ambientParameterTangent,A,D,
    actualAmbientCurvatureCoordinateFourForm,ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.smul_apply,Function.comp_apply,inTangentCoordinates,
    ContinuousLinearMap.inCoordinates,id_eq,ContinuousLinearMap.comp_apply,
    TangentBundle.symmL_model_space]
  apply congrArg (fun w => (8*Real.pi^2)⁻¹ • actualAmbientCurvatureFourForm G E B hB (P y) w)
  funext i
  change mfderiv 𝓘(ℝ,Model 4) (𝓡 4) P y
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (v i)) =
    τ.symmL ℝ (P y) (τ.continuousLinearMapAt ℝ (P y)
      (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) P y (v i)))
  rw [Trivialization.symmL_continuousLinearMapAt τ hy]
  rfl

theorem ambientC2ParameterCoefficient_continuousOn (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (hSU2 : AmbientSU2Condition E B) (P : Model 4 → Ambient d)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hP : letI := G.ambientCharts; letI := G.ambientManifold
      ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ P U) :
    ContinuousOn (fun z => ambientC2ParameterForm G E B hB P z
      (EuclideanSpace.basisFun (Fin 4) ℝ)) U := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro z hz
  exact ((continuous_eval_const _).continuousAt.comp
    (ambientC2ParameterForm_continuousAt G E B hB hSU2 P z
      ((hP z hz).contMDiffAt (hU.mem_nhds hz)))).continuousWithinAt

#print axioms ambientC2ParameterForm_continuousAt
#print axioms ambientC2ParameterCoefficient_continuousOn
end KnotHolonomy.ContractRevision20261029.NativeAmbientFourFormParameters
end
