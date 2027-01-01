import KnotHolonomy.ContractRevision20261109.SourceCapNormalFrameHomotopy

/-! The literal normal quotient circle clock has a based homotopy to the
identity or inversion, selected by the SAME internally generated kappa.
No global root of a boundary phase is selected. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Topology ContinuousMap
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261109.SourceCapNormalClockHomotopy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapLocalNativeTube SourceActualCapNormalOrthonormalFrame
open SourceCapSourceNormalSign SourceCapNormalFrameHomotopy
open SourcePuncturedComplexRadial SourceContractiblePairBoundary

def normalPairComplex (v : ℝ×ℝ) : ℂ := ⟨v.1,v.2⟩

theorem normalPairComplex_continuous : Continuous normalPairComplex := by
  have he:normalPairComplex=(fun v:ℝ×ℝ=>(v.1:ℂ)+Complex.I*(v.2:ℂ)) := by
    funext v
    apply Complex.ext <;> simp [normalPairComplex]
  rw [he]
  exact (Complex.continuous_ofReal.comp continuous_fst).add
    (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))

theorem normalPairComplex_nonzero (v : ℝ×ℝ) (hv : v≠0) : normalPairComplex v≠0 := by
  intro he
  apply hv
  exact Prod.ext (congrArg Complex.re he) (congrArg Complex.im he)

def normalCirclePair (c : Circle) : ℝ×ℝ := ((c:ℂ).re,(c:ℂ).im)

theorem normalCirclePair_continuous : Continuous normalCirclePair :=
  (Complex.continuous_re.comp continuous_subtype_val).prodMk
    (Complex.continuous_im.comp continuous_subtype_val)

theorem normalCirclePair_nonzero (c : Circle) : normalCirclePair c≠0 := by
  intro he
  apply circle_ne_zero c
  apply Complex.ext
  · exact congrArg Prod.fst he
  · exact congrArg Prod.snd he

theorem normalCirclePair_one : normalCirclePair (1:Circle)=normalFirst := rfl

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def normalClockPoint (p : CapSurface x) : C(I×Circle,complexPuncturedPair.snd) where
  toFun q:=⟨normalPairComplex (nativeSourceFrameHomotopy x d p q.1 (normalCirclePair q.2)),
    normalPairComplex_nonzero _ (nativeSourceFrameHomotopy_nonzero x d p q.1 _
      (normalCirclePair_nonzero q.2))⟩
  continuous_toFun:=by
    have hin:Continuous (fun q:I×Circle=>((p,q.1),normalCirclePair q.2)):=
      (continuous_const.prodMk continuous_fst).prodMk (normalCirclePair_continuous.comp continuous_snd)
    exact (normalPairComplex_continuous.comp
      ((nativeSourceFrameHomotopy_joint_continuous x d).comp hin)).subtype_mk _

def normalClockMap (p : CapSurface x) (s : I) : C(Circle,Circle) :=
  puncturedRadial.comp ((normalClockPoint x d p).comp
    (ContinuousMap.const Circle s |>.prodMk (ContinuousMap.id Circle)))

def normalSignClock : C(Circle,Circle) :=
  if sourceNormalSign x d=1 then ContinuousMap.id Circle else ⟨Inv.inv,continuous_inv⟩

theorem normalSignClock_one : normalSignClock x d 1=1 := by
  unfold normalSignClock
  split_ifs <;> simp

theorem normalClockMap_original (p : CapSurface x) (c : Circle) :
    (normalClockMap x d p 0 c:ℂ)=
      normalPairComplex (actualNativeSourceQuotient x d p
        (nativeNormalPair.symm (normalCirclePair c))) /
        (‖normalPairComplex (actualNativeSourceQuotient x d p
          (nativeNormalPair.symm (normalCirclePair c)))‖:ℂ) := by
  change normalPairComplex (nativeSourceFrameHomotopy x d p 0 (normalCirclePair c)) /
    (‖normalPairComplex (nativeSourceFrameHomotopy x d p 0 (normalCirclePair c))‖:ℂ)=_
  rw [nativeSourceFrameHomotopy_zero,actualNativeSourceQuotient_readback,
    ContinuousLinearEquiv.apply_symm_apply]

theorem normalClockMap_one (p : CapSurface x) :
    normalClockMap x d p 1=normalSignClock x d := by
  apply ContinuousMap.ext
  intro c
  change puncturedRadial (normalClockPoint x d p (1,c))=normalSignClock x d c
  rcases sourceNormalSign_cases x d with hk|hk
  · have he:(normalClockPoint x d p (1,c)).val=(1:ℂ)*(c:ℂ) := by
      change normalPairComplex (nativeSourceFrameHomotopy x d p 1 (normalCirclePair c))=_
      rw [nativeSourceFrameHomotopy_one,hk]
      apply Complex.ext <;> simp [normalPairComplex,normalCirclePair]
    rw [show normalSignClock x d=ContinuousMap.id Circle by simp [normalSignClock,hk]]
    exact puncturedRadial_scaled_unit 1 zero_lt_one c _ he
  · have he:(normalClockPoint x d p (1,c)).val=(1:ℂ)*((c⁻¹:Circle):ℂ) := by
      change normalPairComplex (nativeSourceFrameHomotopy x d p 1 (normalCirclePair c))=_
      rw [nativeSourceFrameHomotopy_one,hk]
      apply Complex.ext <;> simp [normalPairComplex,normalCirclePair]
    rw [show normalSignClock x d=(⟨Inv.inv,continuous_inv⟩:C(Circle,Circle)) by
      norm_num [normalSignClock,hk]]
    exact puncturedRadial_scaled_unit 1 zero_lt_one c⁻¹ _ he

theorem normalClockMap_basepoint (p : CapSurface x) (s : I) :
    normalClockMap x d p s 1=1 := by
  change puncturedRadial (normalClockPoint x d p (s,1))=1
  let r:=positiveInterpolation (normalFirstScale x d p) s
  have hr:0<r:=positiveInterpolation_pos (normalFirstScale_pos x d p) s
  apply puncturedRadial_scaled_unit r hr (1:Circle)
  change normalPairComplex (nativeSourceFrameHomotopy x d p s (normalCirclePair 1))=_
  rw [normalCirclePair_one]
  apply Complex.ext <;> simp [normalPairComplex,nativeSourceFrameHomotopy,normalFirst,r]

def actualNormalClockHomotopy (p : CapSurface x) :
    (normalClockMap x d p 0).Homotopy (normalSignClock x d) where
  toFun q:=normalClockMap x d p q.1 q.2
  continuous_toFun:=puncturedRadial.continuous.comp (normalClockPoint x d p).continuous
  map_zero_left:=fun _=>rfl
  map_one_left:=by intro c;exact congrFun (congrArg DFunLike.coe (normalClockMap_one x d p)) c

theorem actualNormalClockHomotopy_based (p : CapSurface x) (s : I) :
    actualNormalClockHomotopy x d p (s,1)=1 := normalClockMap_basepoint x d p s

#print axioms normalClockMap_original
#print axioms normalClockMap_one
#print axioms actualNormalClockHomotopy_based
end KnotHolonomy.ContractRevision20261109.SourceCapNormalClockHomotopy
