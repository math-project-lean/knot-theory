import KnotHolonomy.ContractRevision20261109.SourceCapNativeReferenceOrientation

/-! The sign of the ACTUAL positive native normal frame in the original
SOURCE radial/positive-coorientation quotient frame.  It is internally
supplied by the already constructed native collar, and is one constant for
the whole cap.  No orientation of an ambient isotopy is inferred from a
knot-range equality.  No intersection pairing is defined by this sign. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Manifold
open scoped Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261109.SourceCapSourceNormalSign
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry.SurfaceLocalGeometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapCoorientation SourceActualCapNormalComplement
open SourceActualCapRelativeNormalMap SourceActualCapRelativeNormalMetric
open SourceActualCapNormalOrthonormalFrame SourceActualCapNativeNormalOrientation
open SourceActualCapPositiveNormalCoordinates SourceNativeProductOrientation
open SourceCapNativeReferenceOrientation SourceActualCapLocalNativeTube

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

/-- This is the already generated native collar sign, not a new choice. -/
def sourceNormalSign : ℝ := capNormalOrientationSign x d

theorem sourceNormalSign_cases : sourceNormalSign x d=1 ∨ sourceNormalSign x d= -1 := by
  have h : (sourceNormalSign x d)^2=1 := capNormalOrientationSign_sq x d
  by_cases hp : sourceNormalSign x d=1
  · exact Or.inl hp
  · right
    have hprod : (sourceNormalSign x d-1)*(sourceNormalSign x d+1)=0 := by nlinarith
    have hz : sourceNormalSign x d+1=0 :=
      (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hp)
    linarith

def sourceNormalScale (p : CapSurface x) : ℝ :=
  (Real.sqrt (capNormalGramFirst x d p))⁻¹ *
    (Real.sqrt (capNormalGramResidualSq x d p))⁻¹

theorem sourceNormalScale_pos (p : CapSurface x) : 0<sourceNormalScale x d p :=
  mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (capNormalGramFirst_pos x d p)))
    (inv_pos.mpr (Real.sqrt_pos.mpr (capNormalGramResidualSq_pos x d p)))

theorem positiveNormalFirst_source (p : CapSurface x) :
    capPositiveNormalFrame x d p normalFirst=
      ((Real.sqrt (capNormalGramFirst x d p))⁻¹,0) := by
  simp [capPositiveNormalFrame_apply,normalFirst,capNormalUnitFirst]

theorem positiveNormalSecond_source_second (p : CapSurface x) :
    (capPositiveNormalFrame x d p normalSecond).2=
      sourceNormalSign x d*(Real.sqrt (capNormalGramResidualSq x d p))⁻¹ := by
  simp [capPositiveNormalFrame_apply,normalSecond,capPositiveNormalSecond,
    capNormalUnitSecond,capNormalGramResidual_second,sourceNormalSign]

/-- Literal quotient of the zero-section differential of the same native tube. -/
def actualNativeSourceQuotient (p : CapSurface x) (v : E2) : ℝ×ℝ :=
  capNormalCoordinates x d p (capNativeReferenceEquiv x d p (0,v))

theorem actualNativeSourceQuotient_readback (p : CapSurface x) (v : E2) :
    actualNativeSourceQuotient x d p v=
      capPositiveNormalFrame x d p (nativeNormalPair v) := by
  simp only [actualNativeSourceQuotient,capNativeReferenceEquiv_apply,map_zero,
    zero_add,capRelativeNormalDerivative_quotient]

theorem actualNativeSourceQuotient_first (p : CapSurface x) :
    actualNativeSourceQuotient x d p (nativeNormalPair.symm normalFirst)=
      ((Real.sqrt (capNormalGramFirst x d p))⁻¹,0) := by
  rw [actualNativeSourceQuotient_readback,ContinuousLinearEquiv.apply_symm_apply,
    positiveNormalFirst_source]

theorem actualNativeSourceQuotient_second (p : CapSurface x) :
    (actualNativeSourceQuotient x d p (nativeNormalPair.symm normalSecond)).2=
      sourceNormalSign x d*(Real.sqrt (capNormalGramResidualSq x d p))⁻¹ := by
  rw [actualNativeSourceQuotient_readback,ContinuousLinearEquiv.apply_symm_apply,
    positiveNormalSecond_source_second]

/-- The oriented two-by-two determinant in (radial, actual SOURCE positive
normal) coordinates of the actual native tube derivative. -/
def actualNativeSourceDet (p : CapSurface x) : ℝ :=
  (actualNativeSourceQuotient x d p (nativeNormalPair.symm normalFirst)).1 *
    (actualNativeSourceQuotient x d p (nativeNormalPair.symm normalSecond)).2 -
  (actualNativeSourceQuotient x d p (nativeNormalPair.symm normalFirst)).2 *
    (actualNativeSourceQuotient x d p (nativeNormalPair.symm normalSecond)).1

theorem actualNativeSourceDet_eq (p : CapSurface x) :
    actualNativeSourceDet x d p=sourceNormalSign x d*sourceNormalScale x d p := by
  rw [actualNativeSourceDet,actualNativeSourceQuotient_first,
    actualNativeSourceQuotient_second]
  simp only [Prod.fst,Prod.snd,zero_mul,sub_zero]
  unfold sourceNormalScale
  ring

theorem actualNativeSourceDet_pos_iff (p : CapSurface x) :
    0<actualNativeSourceDet x d p ↔ sourceNormalSign x d=1 := by
  rw [actualNativeSourceDet_eq]
  rcases sourceNormalSign_cases x d with h|h
  · simp [h,sourceNormalScale_pos x d p]
  · rw [h]
    have hp := sourceNormalScale_pos x d p
    constructor <;> intro hh <;> norm_num at * <;> linarith

theorem actualNativeSourceDet_neg_iff (p : CapSurface x) :
    actualNativeSourceDet x d p<0 ↔ sourceNormalSign x d= -1 := by
  rw [actualNativeSourceDet_eq]
  rcases sourceNormalSign_cases x d with h|h
  · rw [h]
    have hp := sourceNormalScale_pos x d p
    constructor <;> intro hh <;> norm_num at * <;> linarith
  · simp [h,sourceNormalScale_pos x d p]

/-- One actual constant works before choosing a point, a band loop, or a
membrane. Its two possible values are both retained. -/
theorem actualSource_normal_uniform_dichotomy :
    (∀ p : CapSurface x,0<actualNativeSourceDet x d p) ∨
      (∀ p : CapSurface x,actualNativeSourceDet x d p<0) := by
  rcases sourceNormalSign_cases x d with hp|hn
  · exact Or.inl (fun p=>(actualNativeSourceDet_pos_iff x d p).mpr hp)
  · exact Or.inr (fun p=>(actualNativeSourceDet_neg_iff x d p).mpr hn)

#print axioms actualNativeSourceQuotient_readback
#print axioms actualNativeSourceDet_eq
#print axioms actualSource_normal_uniform_dichotomy
end KnotHolonomy.ContractRevision20261109.SourceCapSourceNormalSign
