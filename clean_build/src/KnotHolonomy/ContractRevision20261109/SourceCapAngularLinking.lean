import KnotHolonomy.ContractRevision20261109.SourceCapAngularPhaseHomotopy

/-! The actual finite angular circle has linking kappa for the ORIGINAL
integral cap character. Both the varying cap coordinate and the moving
circle basepoint are treated by actual homotopies, not discarded. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Topology Manifold
open scoped Topology Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261109.SourceCapAngularLinking
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry SurfaceLocalGeometry
open KnotHolonomy.Topology.CircleFundamentalGroup
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapLocalNativeTube SourceActualCapLocalBaseRetraction
open SourceNativeProductAngleCover SourceNativeNormalWinding SourceNativeDiskRadial
open SourceCapPointMeridian SourceCapPointMeridianCharacter SourceCapLocalMeridianWinding
open SourceCapNormalClockHomotopy SourceCapNormalClockWinding SourceCapSourceNormalSign
open SourceCapAngularNormalBox SourceCapAngularNativeNeighborhood SourceCapAngularPhaseHomotopy

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capCircleLinking (f : C(Circle,SourceCapComplement x d)) : Multiplicative ℤ :=
  capLinkingCharacterAt x d (f 1) (FundamentalGroup.map f 1 positiveClass)

theorem capCircleLinking_homotopy {f g : C(Circle,SourceCapComplement x d)} (H : f.Homotopy g) :
    capCircleLinking x d f=capCircleLinking x d g := by
  have hn:=H.fundamentalGroupMulEquivOfPath_evalAt_map (1:Circle) positiveClass
  have hb:=capLinkingCharacterAt_baseChange x d (H.evalAt 1)
    (FundamentalGroup.map f 1 positiveClass)
  rw [hn] at hb
  exact hb.symm

theorem capCircleLinking_positive (p : CapSurface x) :
    capCircleLinking x d (capPointMeridian x d p)=Multiplicative.ofAdd (1:ℤ) :=
  capLinkingCharacterAt_positive x d p

theorem capCircleLinking_inverse (p : CapSurface x) :
    capCircleLinking x d ((capPointMeridian x d p).comp inverseClock)=Multiplicative.ofAdd (-1:ℤ) := by
  have hc:=FundamentalGroup.mapOfEq_comp (capPointMeridian x d p) inverseClock
    inverseClock_one rfl positiveClass
  have hi:FundamentalGroup.mapOfEq inverseClock inverseClock_one positiveClass=positiveClass⁻¹:=
    inverseClockPi1_positive
  rw [hi,FundamentalGroup.mapOfEq_rfl] at hc
  have hh:=congrArg (capLinkingCharacterAt x d (capPointMeridian x d p 1)) hc
  rw [capLinkingCharacterAt_mapOfEq] at hh
  change capLinkingCharacterAt x d (capPointMeridian x d p 1)
      (FundamentalGroup.map (capPointMeridian x d p) 1 positiveClass⁻¹)=
    capCircleLinking x d ((capPointMeridian x d p).comp inverseClock) at hh
  rw [←hh,map_inv,map_inv]
  change (capCircleLinking x d (capPointMeridian x d p))⁻¹=Multiplicative.ofAdd (-1:ℤ)
  rw [capCircleLinking_positive]
  rfl

theorem capCircleLinking_sign (p : CapSurface x) :
    capCircleLinking x d ((capPointMeridian x d p).comp (normalSignClock x d))=
      Multiplicative.ofAdd (sourceNormalInteger x d) := by
  by_cases hk:sourceNormalSign x d=1
  · have he:(capPointMeridian x d p).comp (normalSignClock x d)=capPointMeridian x d p:=by
      apply ContinuousMap.ext
      intro c
      simp [normalSignClock,hk]
    rw [he,capCircleLinking_positive]
    simp [sourceNormalInteger,hk]
  · have he:normalSignClock x d=inverseClock:=by simp [normalSignClock,hk,inverseClock]
    rw [he,capCircleLinking_inverse]
    simp [sourceNormalInteger,hk]

variable (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p)
variable (a : ℝ) (ha : 0<a) (har : a≤capAngularNativeRadius x d p hp)

def capAngularLocalCircle : C(Circle,CapLocalPuncturedParameters x d p) :=
  (capAngularNativePuncturedParameters x d p hp).comp (capAngularSmallCircle x d p hp a ha har)

def capActualAngularCircle : C(Circle,SourceCapComplement x d) :=
  (capLocalNativePuncturedTube x d p).comp (capAngularLocalCircle x d p hp a ha har)

theorem capActualAngularCircle_value (c : Circle) :
    ((capActualAngularCircle x d p hp a ha har c).val:E4)=
      capAngularNormalPoint x d p (a•normalCirclePair c) :=
  capAngularNativePuncturedParameters_actual x d p hp (capAngularSmallCircle x d p hp a ha har c)

def capAngularBoundedNormalCircle : C(Circle,puncturedNativeDisk (capLocalNativeRadius x d)) :=
  ContinuousMap.snd.comp (capAngularLocalCircle x d p hp a ha har)

def capAngularFixedPointCircle : C(Circle,SourceCapComplement x d) :=
  (capLocalFixedPointTube x d p).comp (capAngularBoundedNormalCircle x d p hp a ha har)

def capAngularBaseHomotopy :
    (capActualAngularCircle x d p hp a ha har).Homotopy (capAngularFixedPointCircle x d p hp a ha har) where
  toFun q:=capLocalTubeBaseHomotopy x d p (q.1,capAngularLocalCircle x d p hp a ha har q.2)
  continuous_toFun:=(capLocalTubeBaseHomotopy x d p).continuous.comp
    (continuous_fst.prodMk ((capAngularLocalCircle x d p hp a ha har).continuous.comp continuous_snd))
  map_zero_left:=fun c=>(capLocalTubeBaseHomotopy x d p).map_zero_left _
  map_one_left:=fun c=>(capLocalTubeBaseHomotopy x d p).map_one_left _

theorem capAngularBoundedNormalCircle_phase (c : Circle) :
    nativeDiskRelativePhase (capLocalMeridianNormal x d) (capAngularBoundedNormalCircle x d p hp a ha har c)=
      capAngularPhase x d p hp a ha har c := by
  change nativePhase (nativeDiskInclude (capLocalNativeRadius x d)
    (capAngularBoundedNormalCircle x d p hp a ha har c)) /
      nativePhase (nativeDiskInclude (capLocalNativeRadius x d) (capLocalMeridianNormal x d))=_
  rw [capLocalMeridianNormal_phase,div_one]
  rfl

def capAngularRadialHomotopy :
    ((capPointMeridian x d p).comp (capAngularPhase x d p hp a ha har)).Homotopy
      (capAngularFixedPointCircle x d p hp a ha har) where
  toFun q:=capLocalFixedPointTube x d p
    (nativeDiskRadialHomotopy (capLocalMeridianNormal x d)
      (q.1,capAngularBoundedNormalCircle x d p hp a ha har q.2))
  continuous_toFun:=(capLocalFixedPointTube x d p).continuous.comp
    ((nativeDiskRadialHomotopy (capLocalMeridianNormal x d)).continuous.comp
      (continuous_fst.prodMk ((capAngularBoundedNormalCircle x d p hp a ha har).continuous.comp continuous_snd)))
  map_zero_left:=by
    intro c
    have h0:nativeDiskRadialHomotopy (capLocalMeridianNormal x d)
        (0,capAngularBoundedNormalCircle x d p hp a ha har c)=
      nativeDiskCircleSection (capLocalMeridianNormal x d)
        (nativeDiskRelativePhase (capLocalMeridianNormal x d) (capAngularBoundedNormalCircle x d p hp a ha har c)):=
      (nativeDiskRadialHomotopy (capLocalMeridianNormal x d)).map_zero_left _
    change capLocalFixedPointTube x d p (nativeDiskRadialHomotopy (capLocalMeridianNormal x d)
      (0,capAngularBoundedNormalCircle x d p hp a ha har c))=_
    rw [h0]
    change capLocalFixedPointTube x d p (nativeDiskCircleSection (capLocalMeridianNormal x d)
      (nativeDiskRelativePhase (capLocalMeridianNormal x d) (capAngularBoundedNormalCircle x d p hp a ha har c)))=_
    rw [capAngularBoundedNormalCircle_phase]
    exact congrArg (fun f:C(Circle,SourceCapComplement x d)=>f (capAngularPhase x d p hp a ha har c))
      (capLocalFixedPointTube_section x d p)
  map_one_left:=by
    intro c
    exact congrArg (capLocalFixedPointTube x d p)
      ((nativeDiskRadialHomotopy (capLocalMeridianNormal x d)).map_one_left
        (capAngularBoundedNormalCircle x d p hp a ha har c))

def capAngularSignHomotopy :
    ((capPointMeridian x d p).comp (capAngularPhase x d p hp a ha har)).Homotopy
      ((capPointMeridian x d p).comp (normalSignClock x d)) where
  toFun q:=capPointMeridian x d p (capAngularActualPhaseHomotopy x d p hp a ha har q)
  continuous_toFun:=(capPointMeridian x d p).continuous.comp
    (capAngularActualPhaseHomotopy x d p hp a ha har).continuous
  map_zero_left:=fun c=>congrArg (capPointMeridian x d p)
    ((capAngularActualPhaseHomotopy x d p hp a ha har).map_zero_left c)
  map_one_left:=fun c=>congrArg (capPointMeridian x d p)
    ((capAngularActualPhaseHomotopy x d p hp a ha har).map_one_left c)

theorem capActualAngularCircle_linking :
    capCircleLinking x d (capActualAngularCircle x d p hp a ha har)=
      Multiplicative.ofAdd (sourceNormalInteger x d) := calc
  _=capCircleLinking x d (capAngularFixedPointCircle x d p hp a ha har):=
    capCircleLinking_homotopy x d (capAngularBaseHomotopy x d p hp a ha har)
  _=capCircleLinking x d ((capPointMeridian x d p).comp (capAngularPhase x d p hp a ha har)):=
    (capCircleLinking_homotopy x d (capAngularRadialHomotopy x d p hp a ha har)).symm
  _=capCircleLinking x d ((capPointMeridian x d p).comp (normalSignClock x d)):=
    capCircleLinking_homotopy x d (capAngularSignHomotopy x d p hp a ha har)
  _=Multiplicative.ofAdd (sourceNormalInteger x d):=capCircleLinking_sign x d p

#print axioms capCircleLinking_homotopy
#print axioms capActualAngularCircle_linking
end KnotHolonomy.ContractRevision20261109.SourceCapAngularLinking
