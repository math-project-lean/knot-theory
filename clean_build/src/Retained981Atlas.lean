import Retained981Full
noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry981
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
open KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open GG06 GG13
open GG06.Reentry981
universe u
variable {K:Representative} {d:ImmersedDisk K} {G:Geometry d}
 {E:FramedSU2Bundle.{u} d G} {n:ℕ} {omega:ℝ}

/-- Original atlas lifts at branch points already have exact calibrated density one. -/
theorem retained950_original_overlap_calibrated (atlas:OrbifoldAtlas E n omega)
 (s t:Completion.Surface d) (z w:Model 4)
 (hz:z∈uniformizingSource G n (atlas.charts s).chart)
 (hw:w∈uniformizingSource G n (atlas.charts t).chart)
 (same:uniformizingMap G n (atlas.charts s).chart z=uniformizingMap G n (atlas.charts t).chart w) :
 ∃ F:OrbifoldTransition E (atlas.charts s) (atlas.charts t),
 z∈F.change.source ∧ F.change z=w ∧
 ∀v∈F.change.source,
 (normalAmbientOrientationCoefficient G (atlas.charts t).chart
   (normalUniformizingCoordinates n (F.change v)) * (fderiv ℝ F.change v).det) /
 normalAmbientOrientationCoefficient G (atlas.charts s).chart (normalUniformizingCoordinates n v)=1 :=by
 obtain ⟨F,hzF,value⟩:=atlas.overlap s t z w hz hw same
 exact ⟨F,hzF,value,fun v hv=>retained950_calibrated_one F v hv⟩
#print axioms retained950_original_overlap_calibrated
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry981
