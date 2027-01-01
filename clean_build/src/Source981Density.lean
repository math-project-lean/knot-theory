import KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral

import Actual809RegularTransitionV3
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06.Reentry981
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
open KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
variable {K:Representative} {d:ImmersedDisk K} (G:Geometry d)

theorem source910_chart_density (C:AdaptedNormalChart G) :
 ContDiffOn ℝ ∞ (normalAmbientOrientationCoefficient G C) C.chart.source ∧
 ∀z∈C.chart.source,normalAmbientOrientationCoefficient G C z≠0 :=
 ⟨normalAmbientOrientationCoefficient_contDiffOn G C,
   normalAmbientOrientationCoefficient_ne_zero G C⟩

theorem source910_cover_evaluated_density (n:ℕ) (C:AdaptedNormalChart G) :
 ContinuousOn (fun z=>normalAmbientOrientationCoefficient G C (normalUniformizingCoordinates n z))
   (uniformizingSource G n C) ∧
 ∀z∈uniformizingSource G n C,
   normalAmbientOrientationCoefficient G C (normalUniformizingCoordinates n z)≠0 := by
 constructor
 · exact (normalAmbientOrientationCoefficient_contDiffOn G C).continuousOn.comp
     (normalUniformizingCoordinates_continuous n).continuousOn (fun _ h=>h)
 · intro z hz
   exact normalAmbientOrientationCoefficient_ne_zero G C _ hz

theorem source910_density_literal (C:AdaptedNormalChart G) (z:Model 4) :
 letI:=G.ambientCharts
 letI:=G.ambientManifold
 letI:=G.ambientT2
 normalAmbientOrientationCoefficient G C z =
 G.ambientOrientation.topForm (C.chart z)
   (fun i=>mfderiv 𝓘(ℝ,Model 4) (𝓡 4) C.chart z
     ((NormedSpace.fromTangentSpace (𝕜:=ℝ) z).symm (EuclideanSpace.basisFun (Fin 4) ℝ i))) := by
 rfl
#print axioms source910_chart_density
#print axioms source910_cover_evaluated_density
#print axioms source910_density_literal
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06.Reentry981
