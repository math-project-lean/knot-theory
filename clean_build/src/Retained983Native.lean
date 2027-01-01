import Retained983Positive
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
/-- Same actual 953 gauges, conjugated through the original 891 source frame. -/
def retained950NativeGauge (a:ℝ):Model 4≃L[ℝ]Model 4:=
 original891SourceFrame.symm.trans ((axis953Frame a).trans original891SourceFrame)

def retained950NativeNormalized (F:OrbifoldTransition E C C') (a b:ℝ):Model 4→Model 4:=
 fun v=>original891SourceFrame (axis953Frame b (retained950CoordinateTransition F
  ((axis953Frame a).symm (original891SourceFrame.symm v))))

theorem retained950_native_normalized_readback (F:OrbifoldTransition E C C') (a b:ℝ) (z:Model 4):
 retained950NativeNormalized F a b (retained950NativeGauge a z)=
 retained950NativeGauge b (F.change z) :=by
 change original891SourceFrame (axis953Frame b (original891SourceFrame.symm
  (F.change (original891SourceFrame ((axis953Frame a).symm
   (original891SourceFrame.symm (original891SourceFrame (axis953Frame a (original891SourceFrame.symm z)))))))))=_
 simp only [ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.apply_symm_apply]
 rfl

theorem retained950_native_normalized_positive (F:OrbifoldTransition E C C')
 (z:Model 4) (hz:z∈F.change.source) (a b:ℝ)
 (hs:0<axis953Sign a * normalAmbientOrientationCoefficient G C.chart (normalUniformizingCoordinates n z))
 (ht:0<axis953Sign b * normalAmbientOrientationCoefficient G C'.chart
  (normalUniformizingCoordinates n (F.change z))) :
 0<(fderiv ℝ (retained950NativeNormalized F a b) (retained950NativeGauge a z)).det :=by
 let e:=original891SourceFrame
 let P:=retained950CoordinateTransition F
 let x:=e.symm z
 have hx:e x∈F.change.source:=by simpa only [x,e.apply_symm_apply] using hz
 have hp:DifferentiableAt ℝ F.change (e x):=
  (F.smooth.contDiffAt (F.change.open_source.mem_nhds hx)).differentiableAt (by simp)
 have dp:DifferentiableAt ℝ P x:=e.symm.differentiableAt.comp x (hp.comp x e.differentiableAt)
 let Q:=fun v=>axis953Frame b (P ((axis953Frame a).symm v))
 have dp':DifferentiableAt ℝ P ((axis953Frame a).symm (axis953Frame a x)):=by
  rw [ContinuousLinearEquiv.symm_apply_apply];exact dp
 have dq:DifferentiableAt ℝ Q (axis953Frame a x):=
  (axis953Frame b).differentiableAt.comp _ (dp'.comp _ (axis953Frame a).symm.differentiableAt)
 have det:=native950_frame_conjugate_det e Q (axis953Frame a x) dq
 change 0<(fderiv ℝ (fun v=>e (Q (e.symm v))) (e (axis953Frame a x))).det
 rw [det]
 apply retained950_normalized_positive F x hx a b
 · change 0<axis953Sign a * normalAmbientOrientationCoefficient G C.chart (normalUniformizingCoordinates n (e (e.symm z)))
   rw [e.apply_symm_apply]
   exact hs
 · have point:e (P x)=F.change z:=by
    change e (e.symm (F.change (e (e.symm z))))=F.change z
    simp only [e.apply_symm_apply]
   change 0<axis953Sign b * normalAmbientOrientationCoefficient G C'.chart (normalUniformizingCoordinates n (e (P x)))
   rw [point]
   exact ht
#print axioms retained950_native_normalized_readback
#print axioms retained950_native_normalized_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry983
