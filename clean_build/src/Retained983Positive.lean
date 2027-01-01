import Retained983Coordinate
noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry983
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
open KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open GG06 GG13
open GG02.Reentry981 GG06.Reentry981
universe u
variable {K:Representative} {d:ImmersedDisk K} {G:Geometry d}
 {E:FramedSU2Bundle.{u} d G} {n:ℕ} {omega:ℝ} {C C':OrbifoldChart E n omega}

open GC03
/-- Original retained data supply the calibrated sign; only actual sign-component membership remains. -/
theorem retained950_normalized_positive (F:OrbifoldTransition E C C')
 (x:Coord 4) (hx:original891SourceFrame x∈F.change.source)
 (a b:ℝ)
 (hs:0<axis953Sign a * normalAmbientOrientationCoefficient G C.chart
   (normalUniformizingCoordinates n (original891SourceFrame x)))
 (ht:0<axis953Sign b * normalAmbientOrientationCoefficient G C'.chart
   (normalUniformizingCoordinates n (original891SourceFrame (retained950CoordinateTransition F x)))) :
 0<(fderiv ℝ (fun v=>axis953Frame b
  (retained950CoordinateTransition F ((axis953Frame a).symm v))) (axis953Frame a x)).det :=by
 let e:=original891SourceFrame
 have hp:DifferentiableAt ℝ F.change (e x):=
  (F.smooth.contDiffAt (F.change.open_source.mem_nhds hx)).differentiableAt (by simp)
 have diff:DifferentiableAt ℝ (retained950CoordinateTransition F) x:=
  e.symm.differentiableAt.comp x (hp.comp x e.differentiableAt)
 apply axis953_normalized_raw_positive a b (retained950CoordinateTransition F) x diff hs ht
 rw [retained950_coordinate_density F x hx]
 exact zero_lt_one
#print axioms retained950_normalized_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry983
