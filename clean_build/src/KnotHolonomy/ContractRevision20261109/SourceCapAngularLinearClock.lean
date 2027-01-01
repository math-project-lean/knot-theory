import KnotHolonomy.ContractRevision20261109.SourceCapAngularNativeNeighborhood
import KnotHolonomy.ContractRevision20261109.SourceCapNormalClockWinding

/-! The actual angular derivative in the positive native normal coordinates
has the same internally generated kappa. A nonvanishing homotopy of this
actual linear map to identity/reflection is explicit, including order-two
and negative-orientation branches without any new sign choice. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Topology Manifold
open scoped Topology Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261109.SourceCapAngularLinearClock
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapPositiveNormalCoordinates SourceActualCapLocalNativeTube
open SourceActualCapNativeNormalOrientation SourceCapSourceNormalSign SourceCapNormalFrameHomotopy
open SourceCapNormalClockHomotopy SourceCapNormalClockWinding
open SourceCapAngularNormalDifferential SourceCapAngularNativeDifferential

def inverseTriangularVector (a b d k c : ℝ) (w : ℝ×ℝ) : ℝ×ℝ :=
  (a⁻¹*w.1-a⁻¹*b*k*(c*d⁻¹)*w.2,k*(c*d⁻¹)*w.2)

theorem inverseTriangularVector_reconstruction (a b d k c : ℝ) (ha : a≠0) (hd : d≠0)
    (hk : k^2=1) (w : ℝ×ℝ) :
    (a*(inverseTriangularVector a b d k c w).1+b*(inverseTriangularVector a b d k c w).2,
      k*d*(inverseTriangularVector a b d k c w).2)=(w.1,c*w.2) := by
  apply Prod.ext
  · change a*(a⁻¹*w.1-a⁻¹*b*k*(c*d⁻¹)*w.2)+b*(k*(c*d⁻¹)*w.2)=w.1
    field_simp [ha,hd]
    <;> ring
  · change k*d*(k*(c*d⁻¹)*w.2)=c*w.2
    calc
      k*d*(k*(c*d⁻¹)*w.2)=k^2*c*(d*d⁻¹)*w.2:=by ring
      _=c*w.2:=by rw [hk,mul_inv_cancel₀ hd];ring

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def angularNativeFirstScale (p : CapSurface x) : ℝ := (normalFirstScale x d p)⁻¹
def angularNativeSecondScale (p : CapSurface x) : ℝ :=
  angularQuotientScale x d p*(normalSecondScale x d p)⁻¹
def angularNativeShear (p : CapSurface x) : ℝ :=
  -(normalFirstScale x d p)⁻¹*normalShear x d p*sourceNormalSign x d*angularNativeSecondScale x d p

theorem angularNativeFirstScale_pos (p : CapSurface x) : 0<angularNativeFirstScale x d p :=
  inv_pos.mpr (normalFirstScale_pos x d p)
theorem angularNativeSecondScale_pos (p : CapSurface x) : 0<angularNativeSecondScale x d p :=
  mul_pos (angularQuotientScale_pos x d p) (inv_pos.mpr (normalSecondScale_pos x d p))

theorem angularNativeDerivative_coordinates (p : CapSurface x) (w : ℝ×ℝ) :
    nativeNormalPair (capAngularNativeDerivative x d p w)=
      (angularNativeFirstScale x d p*w.1+angularNativeShear x d p*w.2,
        sourceNormalSign x d*angularNativeSecondScale x d p*w.2) := by
  rw [capAngularNativeDerivative_apply,ContinuousLinearEquiv.apply_symm_apply]
  apply (capPositiveNormalFrame_bijective x d p).1
  rw [capPositiveNormalInverse_right,positiveNormalFrame_coordinates]
  change (w.1,angularQuotientScale x d p*w.2)=_
  have h:=inverseTriangularVector_reconstruction (normalFirstScale x d p) (normalShear x d p)
    (normalSecondScale x d p) (sourceNormalSign x d) (angularQuotientScale x d p)
    (normalFirstScale_pos x d p).ne' (normalSecondScale_pos x d p).ne'
    (capNormalOrientationSign_sq x d) w
  simpa only [inverseTriangularVector,angularNativeFirstScale,angularNativeShear,
    angularNativeSecondScale,neg_mul,sub_eq_add_neg] using h.symm

def angularNativeLinearHomotopy (p : CapSurface x) (s : I) (w : ℝ×ℝ) : ℝ×ℝ :=
  (positiveInterpolation (angularNativeFirstScale x d p) s*w.1+
      (1-(s:ℝ))*angularNativeShear x d p*w.2,
    sourceNormalSign x d*positiveInterpolation (angularNativeSecondScale x d p) s*w.2)

theorem angularNativeLinearHomotopy_zero (p : CapSurface x) (w : ℝ×ℝ) :
    angularNativeLinearHomotopy x d p 0 w=nativeNormalPair (capAngularNativeDerivative x d p w) := by
  rw [angularNativeDerivative_coordinates]
  simp [angularNativeLinearHomotopy,positiveInterpolation]

theorem angularNativeLinearHomotopy_one (p : CapSurface x) (w : ℝ×ℝ) :
    angularNativeLinearHomotopy x d p 1 w=(w.1,sourceNormalSign x d*w.2) := by
  simp [angularNativeLinearHomotopy,positiveInterpolation]

theorem angularNativeLinearHomotopy_continuous (p : CapSurface x) :
    Continuous (fun q:I×(ℝ×ℝ)=>angularNativeLinearHomotopy x d p q.1 q.2) := by
  have hs:Continuous (fun q:I×(ℝ×ℝ)=>(q.1:ℝ)):=continuous_subtype_val.comp continuous_fst
  have h1:Continuous (fun q:I×(ℝ×ℝ)=>positiveInterpolation (angularNativeFirstScale x d p) q.1):=
    ((continuous_const.sub hs).mul continuous_const).add hs
  have h2:Continuous (fun q:I×(ℝ×ℝ)=>positiveInterpolation (angularNativeSecondScale x d p) q.1):=
    ((continuous_const.sub hs).mul continuous_const).add hs
  exact ((h1.mul continuous_snd.fst).add
    (((continuous_const.sub hs).mul continuous_const).mul continuous_snd.snd)).prodMk
    ((continuous_const.mul h2).mul continuous_snd.snd)

theorem angularNativeLinearHomotopy_nonzero (p : CapSurface x) (s : I) (w : ℝ×ℝ)
    (hw : w≠0) : angularNativeLinearHomotopy x d p s w≠0 := by
  intro he
  have h2:=congrArg Prod.snd he
  change sourceNormalSign x d*positiveInterpolation (angularNativeSecondScale x d p) s*w.2=0 at h2
  have hk:sourceNormalSign x d≠0:=capNormalOrientationSign_ne_zero x d
  have hd:positiveInterpolation (angularNativeSecondScale x d p) s≠0:=
    (positiveInterpolation_pos (angularNativeSecondScale_pos x d p) s).ne'
  have hw2:w.2=0:=(mul_eq_zero.mp h2).resolve_left (mul_ne_zero hk hd)
  have h1:=congrArg Prod.fst he
  change positiveInterpolation (angularNativeFirstScale x d p) s*w.1+
      (1-(s:ℝ))*angularNativeShear x d p*w.2=0 at h1
  rw [hw2,mul_zero,add_zero] at h1
  have hw1:w.1=0:=(mul_eq_zero.mp h1).resolve_left
    (positiveInterpolation_pos (angularNativeFirstScale_pos x d p) s).ne'
  exact hw (Prod.ext hw1 hw2)

#print axioms angularNativeDerivative_coordinates
#print axioms angularNativeLinearHomotopy_nonzero
end KnotHolonomy.ContractRevision20261109.SourceCapAngularLinearClock
