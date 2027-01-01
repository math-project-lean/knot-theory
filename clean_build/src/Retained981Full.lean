import Retained981Normal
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
 {E:FramedSU2Bundle.{u} d G} {n:ℕ} {omega:ℝ} {C C':OrbifoldChart E n omega}

/-- The original regular top-form identity extends to the branch plane by continuity. -/
theorem retained950_full_density (F:OrbifoldTransition E C C')
 (z:Model 4) (hz:z∈F.change.source) :
 normalAmbientOrientationCoefficient G C'.chart (normalUniformizingCoordinates n (F.change z)) *
   (fderiv ℝ F.change z).det =
 normalAmbientOrientationCoefficient G C.chart (normalUniformizingCoordinates n z) :=by
 let ws:=fun y=>normalAmbientOrientationCoefficient G C.chart (normalUniformizingCoordinates n y)
 let wt:=fun y=>normalAmbientOrientationCoefficient G C'.chart (normalUniformizingCoordinates n y)
 have cs:ContinuousOn ws F.change.source:=
  (source910_cover_evaluated_density G n C.chart).1.mono F.source_subset
 have ct:ContinuousOn (fun y=>wt (F.change y)) F.change.source:=
  (source910_cover_evaluated_density G n C'.chart).1.comp F.change.continuousOn
   (fun y hy=>F.target_subset (F.change.map_source hy))
 have cd:ContinuousOn (fun y=>(fderiv ℝ F.change y).det) F.change.source:=
  ContinuousLinearMap.continuous_det.comp_continuousOn
   (F.smooth.continuousOn_fderiv_of_isOpen F.change.open_source (by simp))
 have cont:ContinuousOn (fun y=>wt (F.change y)*(fderiv ℝ F.change y).det-ws y) F.change.source:=
  (ct.mul cd).sub cs
 have dense:F.change.source⊆closure (F.change.source∩{y:Model 4|normalProjection y≠0}):=
  (show Dense {y:Model 4|normalProjection y≠0} from retained950_normal_complement_dense).open_subset_closure_inter F.change.open_source
 have zero:wt (F.change z)*(fderiv ℝ F.change z).det-ws z∈closure ({0}:Set ℝ):=
  ((cont z hz).mono inter_subset_left).mem_closure (dense hz) (by
   intro y hy
   exact sub_eq_zero.mpr (retained950_regular_density F y hy.1 hy.2))
 rw [isClosed_singleton.closure_eq] at zero
 exact sub_eq_zero.mp zero

theorem retained950_calibrated_one (F:OrbifoldTransition E C C')
 (z:Model 4) (hz:z∈F.change.source) :
 (normalAmbientOrientationCoefficient G C'.chart (normalUniformizingCoordinates n (F.change z)) *
   (fderiv ℝ F.change z).det) /
 normalAmbientOrientationCoefficient G C.chart (normalUniformizingCoordinates n z)=1 :=by
 rw [retained950_full_density F z hz]
 exact div_self ((source910_cover_evaluated_density G n C.chart).2 z (F.source_subset hz))
#print axioms retained950_full_density
#print axioms retained950_calibrated_one
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry981
