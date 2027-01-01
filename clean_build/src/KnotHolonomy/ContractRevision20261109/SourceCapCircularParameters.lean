import KnotHolonomy.ContractRevision20261109.SourceCapFiniteAngularCircle

/-! Literal smooth clockwise circle and its two semicircles. The first
half is the outward normal arc, the second half is the inward slit arc.
These are a concrete replacement REPRESENTATIVE for the earlier polygonal
strip; no original cap, covering or orientation is changed. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Topology Real
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261109.SourceCapCircularParameters
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Topology.CircleFundamentalGroup
open SourceEndpointContracts SourceActualSeifertCap SourceCapNormalClockHomotopy SourceCapNormalClockWinding
open SourceCapAngularLinking SourceCapFiniteAngularCircle

theorem circleExp_continuous : Continuous Circle.exp := by
  apply continuous_induced_rng.mpr
  change Continuous (fun t : ℝ => ((Circle.exp t : Circle) : ℂ))
  have h:Continuous (fun t:ℝ=>Complex.exp ((t:ℂ)*Complex.I)):=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  simpa only [Circle.coe_exp] using h

theorem normalCirclePair_exp (t : ℝ) : normalCirclePair (Circle.exp t)=(cos t,sin t) := by
  apply Prod.ext
  · change ((Circle.exp t:Circle):ℂ).re=cos t
    rw [Circle.coe_exp]
    exact Complex.exp_ofReal_mul_I_re t
  · change ((Circle.exp t:Circle):ℂ).im=sin t
    rw [Circle.coe_exp]
    exact Complex.exp_ofReal_mul_I_im t

def quarterCircleRotation : C(Circle,Circle) := ⟨fun c=>Circle.exp (π/2)*c,continuous_const.mul continuous_id⟩

def quarterCircleHomotopy : (ContinuousMap.id Circle).Homotopy quarterCircleRotation where
  toFun q:=Circle.exp ((q.1:ℝ)*(π/2))*q.2
  continuous_toFun:=(circleExp_continuous.comp
    ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).mul continuous_snd
  map_zero_left:=by intro c;simp
  map_one_left:=by intro c;simp [quarterCircleRotation]

def clockwiseCircle : C(Circle,Circle) := quarterCircleRotation.comp inverseClock

def clockwiseParameter : C(I,Circle) := clockwiseCircle.comp positiveLoop.toContinuousMap

theorem clockwiseParameter_pair (t : I) :
    normalCirclePair (clockwiseParameter t)=(sin (2*π*(t:ℝ)),cos (2*π*(t:ℝ))) := by
  change normalCirclePair (Circle.exp (π/2)*(Circle.exp (2*π*(t:ℝ)))⁻¹)=_
  rw [←Circle.exp_neg,←Circle.exp_add,normalCirclePair_exp]
  rw [show π/2+-(2*π*(t:ℝ))=π/2-(2*π*(t:ℝ)) by ring]
  simp [cos_sub,sin_sub]

def halfPoint : I := ⟨1/2,by constructor <;> norm_num⟩
def outerHalfTime : C(I,I) where
  toFun s:=⟨(s:ℝ)/2,by constructor <;> linarith [s.property.1,s.property.2]⟩
  continuous_toFun:=((continuous_subtype_val:Continuous (fun s:I=>(s:ℝ))).div_const 2).subtype_mk
    (fun s => by constructor <;> linarith [s.property.1,s.property.2])
def innerHalfTime : C(I,I) where
  toFun s:=⟨(1+(s:ℝ))/2,by constructor <;> linarith [s.property.1,s.property.2]⟩
  continuous_toFun:=((continuous_const.add (continuous_subtype_val:Continuous (fun s:I=>(s:ℝ)))).div_const 2).subtype_mk
    (fun s => by change (1+(s:ℝ))/2 ∈ I; constructor <;> linarith [s.property.1,s.property.2])

theorem outerHalfTime_zero : outerHalfTime 0=0 := by apply Subtype.ext;norm_num [outerHalfTime]
theorem outerHalfTime_one : outerHalfTime 1=halfPoint := by apply Subtype.ext;norm_num [outerHalfTime,halfPoint]
theorem innerHalfTime_zero : innerHalfTime 0=halfPoint := by apply Subtype.ext;norm_num [innerHalfTime,halfPoint]
theorem innerHalfTime_one : innerHalfTime 1=1 := by apply Subtype.ext;norm_num [innerHalfTime]

theorem clockwiseParameter_outer (s : I) :
    normalCirclePair (clockwiseParameter (outerHalfTime s))=(sin (π*(s:ℝ)),cos (π*(s:ℝ))) := by
  rw [clockwiseParameter_pair]
  change (sin (2*π*((s:ℝ)/2)),cos (2*π*((s:ℝ)/2)))=_
  rw [show 2*π*((s:ℝ)/2)=π*(s:ℝ) by ring]

theorem clockwiseParameter_inner (s : I) :
    normalCirclePair (clockwiseParameter (innerHalfTime s))=(-sin (π*(s:ℝ)),-cos (π*(s:ℝ))) := by
  rw [clockwiseParameter_pair]
  change (sin (2*π*((1+(s:ℝ))/2)),cos (2*π*((1+(s:ℝ))/2)))=_
  rw [show 2*π*((1+(s:ℝ))/2)=π+π*(s:ℝ) by ring]
  simp [sin_add,cos_add]

theorem clockwiseParameter_outer_nonnegative (s : I) :
    0≤(normalCirclePair (clockwiseParameter (outerHalfTime s))).1 := by
  rw [clockwiseParameter_outer]
  exact sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le s.property.1)
    (by nlinarith [s.property.2,pi_pos])

theorem clockwiseParameter_inner_nonpositive (s : I) :
    (normalCirclePair (clockwiseParameter (innerHalfTime s))).1≤0 := by
  rw [clockwiseParameter_inner]
  exact neg_nonpos.mpr (sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le s.property.1)
    (by nlinarith [s.property.2,pi_pos]))

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capMapQuarterHomotopy (f : C(Circle,SourceCapComplement x d)) :
    f.Homotopy (f.comp quarterCircleRotation) where
  toFun q:=f (quarterCircleHomotopy q)
  continuous_toFun:=f.continuous.comp quarterCircleHomotopy.continuous
  map_zero_left:=fun c=>congrArg f (quarterCircleHomotopy.map_zero_left c)
  map_one_left:=fun c=>congrArg f (quarterCircleHomotopy.map_one_left c)

theorem capCircleLinking_clockwise (f : C(Circle,SourceCapComplement x d)) :
    capCircleLinking x d (f.comp clockwiseCircle)=(capCircleLinking x d f)⁻¹ := by
  change capCircleLinking x d ((f.comp quarterCircleRotation).comp inverseClock)=_
  rw [capCircleLinking_precomp_inverse]
  exact congrArg Inv.inv (capCircleLinking_homotopy x d (capMapQuarterHomotopy x d f)).symm

#print axioms clockwiseParameter_outer
#print axioms clockwiseParameter_inner
#print axioms capCircleLinking_clockwise
end KnotHolonomy.ContractRevision20261109.SourceCapCircularParameters
