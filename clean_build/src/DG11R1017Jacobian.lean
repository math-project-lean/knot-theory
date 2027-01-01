import DG11R1017OriginalCharts
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Manifold
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1017
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open PD05 PD06 GC11 DG11R1013
local notation "V" => Model 2
local notation "E" => RawDoubleCoords
local notation "I2" => 𝓡 2
variable {Y Z T:Type} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace T]
 [ChartedSpace V Y] [ChartedSpace V Z] [IsManifold I2 ∞ Y] [IsManifold I2 ∞ Z]
 [T2Space Y] [T2Space Z]

def correctedDerivative (J:(V×V)≃L[ℝ]E)
 (O:SmoothOrientation (n:=2) Y) (P:SmoothOrientation (n:=2) Z) (p:Y) (q:Z)
 (s:ℝ) (hs:s^2=1) (L:E→L[ℝ]E) : E→L[ℝ]E :=
 (actualPointOrientationCorrectionIso s hs).toContinuousLinearMap.comp
   (L.comp (sourceCorrectionInFrame J O P p q).symm.toContinuousLinearMap)

theorem correctedNormal_hasFDerivAt (J:(V×V)≃L[ℝ]E)
 (O:SmoothOrientation (n:=2) Y) (P:SmoothOrientation (n:=2) Z) (p:Y) (q:Z)
 (b:OpenPartialHomeomorph T E) (s:ℝ) (hs:s^2=1) (f:Y→T) (g:Z→T)
 (u:E) (L:E→L[ℝ]E)
 (h:HasFDerivAt (nativeNormal J p q b f g) L ((sourceCorrectionInFrame J O P p q).symm u)) :
 HasFDerivAt (correctedNormal J O P p q b s hs f g)
   (correctedDerivative J O P p q s hs L) u := by
 have hh:=(actualPointOrientationCorrectionIso s hs).hasFDerivAt.comp u
   (h.comp u (sourceCorrectionInFrame J O P p q).symm.hasFDerivAt)
 convert hh using 1
 · funext v
   exact correctedNormal_readback J O P p q b s hs f g v
 · rfl

/-- The exact determinant chain rule, with the source inverse canceled by
its true inverse. In particular no determinant factor is silently set to +1. -/
theorem correctedDerivative_det (J:(V×V)≃L[ℝ]E)
 (O:SmoothOrientation (n:=2) Y) (P:SmoothOrientation (n:=2) Z) (p:Y) (q:Z)
 (s:ℝ) (hs:s^2=1) (L:E→L[ℝ]E) :
 LinearMap.det (correctedDerivative J O P p q s hs L).toLinearMap *
 LinearMap.det (sourceCorrectionInFrame J O P p q).toLinearMap =
 LinearMap.det (actualPointOrientationCorrectionIso s hs).toLinearMap*LinearMap.det L.toLinearMap := by
 let C:=sourceCorrectionInFrame J O P p q
 have hc:LinearMap.det C.symm.toLinearMap*LinearMap.det C.toLinearMap=1:=by
   rw [←LinearMap.det_comp]
   have he:C.symm.toLinearMap.comp C.toLinearMap=LinearMap.id:=by
     apply LinearMap.ext
     intro v
     exact C.symm_apply_apply v
   rw [he,LinearMap.det_id]
 change LinearMap.det ((actualPointOrientationCorrectionIso s hs).toLinearMap.comp
   (L.toLinearMap.comp C.symm.toLinearMap))*LinearMap.det C.toLinearMap=_
 rw [LinearMap.det_comp,LinearMap.det_comp]
 calc
  _=LinearMap.det (actualPointOrientationCorrectionIso s hs).toLinearMap*LinearMap.det L.toLinearMap*
    (LinearMap.det C.symm.toLinearMap*LinearMap.det C.toLinearMap):=by ring
  _= _:=by rw [hc,mul_one]

theorem correctedDerivative_signed_covariance (J:(V×V)≃L[ℝ]E)
 (O:SmoothOrientation (n:=2) Y) (P:SmoothOrientation (n:=2) Z) (p:Y) (q:Z)
 (s:ℝ) (hs:s^2=1) (L:E→L[ℝ]E) :
 SignType.sign (LinearMap.det (correctedDerivative J O P p q s hs L).toLinearMap)*
 SignType.sign (physicalSurfaceChartCoefficient O p p*physicalSurfaceChartCoefficient P q q) =
 SignType.sign s*SignType.sign (LinearMap.det L.toLinearMap) := by
 have hc:SignType.sign (LinearMap.det (sourceCorrectionInFrame J O P p q).toLinearMap)=
   SignType.sign (physicalSurfaceChartCoefficient O p p*physicalSurfaceChartCoefficient P q q):=by
   rw [sourceCorrectionInFrame_det]
   exact same_sign_of_mul_pos _ _ (sourceProductCorrection_positive O P p q)
 have hk:=same_sign_of_mul_pos _ _ (signedTarget_positive s hs)
 have hh:=congrArg SignType.sign (correctedDerivative_det J O P p q s hs L)
 simpa only [sign_mul,hc,hk] using hh
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1017
