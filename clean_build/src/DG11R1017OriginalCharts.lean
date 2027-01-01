import DG11R1017Joint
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

def sourceCorrectionInFrame (J:(V×V)≃L[ℝ]E)
 (O:SmoothOrientation (n:=2) Y) (P:SmoothOrientation (n:=2) Z) (p:Y) (q:Z) : E≃L[ℝ]E :=
 (J.symm.trans (sourceProductCorrection O P p q)).trans J

def nativeSourceChart (J:(V×V)≃L[ℝ]E) (p:Y) (q:Z) :=
 convertChartModel J ((chartAt V p).prod (chartAt V q))

def correctedSourceChart (J:(V×V)≃L[ℝ]E)
 (O:SmoothOrientation (n:=2) Y) (P:SmoothOrientation (n:=2) Z) (p:Y) (q:Z) :=
 convertChartModel J (sourceProductChart O P p q)

theorem correctedSource_inverse (J:(V×V)≃L[ℝ]E)
 (O:SmoothOrientation (n:=2) Y) (P:SmoothOrientation (n:=2) Z) (p:Y) (q:Z) (u:E) :
 (correctedSourceChart J O P p q).symm u=
 (nativeSourceChart J p q).symm ((sourceCorrectionInFrame J O P p q).symm u) := by
 change ((chartAt V p).prod (chartAt V q)).symm ((sourceProductCorrection O P p q).symm (J.symm u)) =
   ((chartAt V p).prod (chartAt V q)).symm (J.symm (J ((sourceProductCorrection O P p q).symm (J.symm u))))
 rw [J.symm_apply_apply]

theorem sourceCorrectionInFrame_det (J:(V×V)≃L[ℝ]E)
 (O:SmoothOrientation (n:=2) Y) (P:SmoothOrientation (n:=2) Z) (p:Y) (q:Z) :
 LinearMap.det (sourceCorrectionInFrame J O P p q).toLinearMap=
 LinearMap.det (sourceProductCorrection O P p q).toLinearMap := by
 change LinearMap.det (J.toLinearMap.comp
   ((sourceProductCorrection O P p q).toLinearMap.comp J.symm.toLinearMap))=_
 exact LinearMap.det_conj _ J.toLinearEquiv

def nativeNormal (J:(V×V)≃L[ℝ]E) (p:Y) (q:Z)
 (b:OpenPartialHomeomorph T E) (f:Y→T) (g:Z→T) (u:E) : E :=
 b (g ((nativeSourceChart J p q).symm u).2)-b (f ((nativeSourceChart J p q).symm u).1)

def correctedNormal (J:(V×V)≃L[ℝ]E)
 (O:SmoothOrientation (n:=2) Y) (P:SmoothOrientation (n:=2) Z) (p:Y) (q:Z)
 (b:OpenPartialHomeomorph T E) (s:ℝ) (hs:s^2=1) (f:Y→T) (g:Z→T) (u:E) : E :=
 signedNativePointChart b s hs (g ((correctedSourceChart J O P p q).symm u).2)-
 signedNativePointChart b s hs (f ((correctedSourceChart J O P p q).symm u).1)

/-- Actual original chart formulas, in any ONE fixed common reference frame.
No positivity of that frame or identity of independently chosen charts. -/
theorem correctedNormal_readback (J:(V×V)≃L[ℝ]E)
 (O:SmoothOrientation (n:=2) Y) (P:SmoothOrientation (n:=2) Z) (p:Y) (q:Z)
 (b:OpenPartialHomeomorph T E) (s:ℝ) (hs:s^2=1) (f:Y→T) (g:Z→T) (u:E) :
 correctedNormal J O P p q b s hs f g u =
 actualPointOrientationCorrectionIso s hs
   (nativeNormal J p q b f g ((sourceCorrectionInFrame J O P p q).symm u)) := by
 unfold correctedNormal nativeNormal
 rw [correctedSource_inverse]
 change actualPointOrientationCorrectionIso s hs _-actualPointOrientationCorrectionIso s hs _=
   actualPointOrientationCorrectionIso s hs (_-_)
 exact (map_sub (actualPointOrientationCorrectionIso s hs) _ _).symm
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1017
