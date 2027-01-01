import KnotHolonomy.ContractRevision20261109.SourceCapAngularLinearClock

/-! The literal finite angular circle, read in the actual native tube,
has a supplied free circle homotopy to the internally selected kappa
clock. Its radius and all nonzero conditions come from the original data.
The moving basepoint is retained; no based-homotopy claim is substituted. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Topology Manifold
open scoped Topology Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261109.SourceCapAngularPhaseHomotopy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)
open KnotHolonomy.Geometry SurfaceLocalGeometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapLocalNativeTube SourceNativeAngleCovering SourceNativeNormalWinding
open SourceContractiblePairBoundary SourcePuncturedComplexRadial
open SourceCapSourceNormalSign SourceCapNormalClockHomotopy
open SourceCapAngularNormalBox SourceCapAngularNativeDifferential SourceCapAngularNativeNeighborhood
open SourceCapAngularLinearClock SourceNormalLinearization

theorem normalCirclePair_norm_le_one (c : Circle) : ‖normalCirclePair c‖≤1 := by
  change max |(c:ℂ).re| |(c:ℂ).im|≤1
  exact max_le ((Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe c))
    ((Complex.abs_im_le_norm _).trans_eq (Circle.norm_coe c))

theorem normalPairComplex_native (v : E2) : normalPairComplex (nativeNormalPair v)=normalComplexCLM v := by
  apply Complex.ext <;> rfl

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
variable (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p)
variable (a : ℝ) (ha : 0<a) (har : a≤capAngularNativeRadius x d p hp)

def capAngularSmallCircle : C(Circle,CapAngularNativePuncture x d p hp) where
  toFun c:=⟨a•normalCirclePair c,by
    refine ⟨?_,smul_ne_zero ha.ne' (normalCirclePair_nonzero c)⟩
    rw [norm_smul,Real.norm_of_nonneg ha.le]
    exact (mul_le_of_le_one_right ha.le (normalCirclePair_norm_le_one c)).trans har⟩
  continuous_toFun:=by
    have hc:Continuous (fun c:Circle=>a•normalCirclePair c):=
      (continuous_const:Continuous (fun _:Circle=>a)).smul normalCirclePair_continuous
    exact hc.subtype_mk _

def capAngularNativeCircle : C(Circle,PuncturedNativeNormal) where
  toFun c:=⟨capAngularNativeInverse x d p hp (capAngularSmallCircle x d p hp a ha har c).val,
    capAngularNativeInverse_nonzero x d p hp _
      (capAngularSmallCircle x d p hp a ha har c).property.1
      (capAngularSmallCircle x d p hp a ha har c).property.2⟩
  continuous_toFun:=by
    have hpar:Continuous (fun c:Circle=>(capAngularSmallCircle x d p hp a ha har c).val):=
      continuous_subtype_val.comp (capAngularSmallCircle x d p hp a ha har).continuous
    exact ((capAngularNativeInverse_continuousOn x d p hp).comp_continuous hpar
      (fun c=>(capAngularNativeRadius_domains x d p hp _
        (capAngularSmallCircle x d p hp a ha har c).property.1).1)).subtype_mk _

def capAngularPhase : C(Circle,Circle) := nativePhase.comp (capAngularNativeCircle x d p hp a ha har)

def capAngularLinearClockPoint : C(I×Circle,complexPuncturedPair.snd) where
  toFun q:=⟨normalPairComplex (angularNativeLinearHomotopy x d p q.1 (a•normalCirclePair q.2)),
    normalPairComplex_nonzero _ (angularNativeLinearHomotopy_nonzero x d p q.1 _
      (smul_ne_zero ha.ne' (normalCirclePair_nonzero q.2)))⟩
  continuous_toFun:=by
    have hin:Continuous (fun q:I×Circle=>(q.1,a•normalCirclePair q.2)):=
      continuous_fst.prodMk ((continuous_const:Continuous (fun _:I×Circle=>a)).smul
        (normalCirclePair_continuous.comp continuous_snd))
    exact (normalPairComplex_continuous.comp
      ((angularNativeLinearHomotopy_continuous x d p).comp hin)).subtype_mk _

def capAngularLinearPhase (s : I) : C(Circle,Circle) :=
  puncturedRadial.comp ((capAngularLinearClockPoint x d p a ha).comp
    (ContinuousMap.const Circle s |>.prodMk (ContinuousMap.id Circle)))

theorem capAngularLinearPhase_one : capAngularLinearPhase x d p a ha 1=normalSignClock x d := by
  apply ContinuousMap.ext
  intro c
  change puncturedRadial (capAngularLinearClockPoint x d p a ha (1,c))=normalSignClock x d c
  rcases sourceNormalSign_cases x d with hk|hk
  · have he:(capAngularLinearClockPoint x d p a ha (1,c)).val=(a:ℂ)*(c:ℂ):=by
      change normalPairComplex (angularNativeLinearHomotopy x d p 1 (a•normalCirclePair c))=_
      rw [angularNativeLinearHomotopy_one,hk]
      apply Complex.ext <;> simp [normalPairComplex,normalCirclePair]
    rw [show normalSignClock x d=ContinuousMap.id Circle by simp [normalSignClock,hk]]
    exact puncturedRadial_scaled_unit a ha c _ he
  · have he:(capAngularLinearClockPoint x d p a ha (1,c)).val=(a:ℂ)*((c⁻¹:Circle):ℂ):=by
      change normalPairComplex (angularNativeLinearHomotopy x d p 1 (a•normalCirclePair c))=_
      rw [angularNativeLinearHomotopy_one,hk]
      apply Complex.ext <;> simp [normalPairComplex,normalCirclePair]
    rw [show normalSignClock x d=(⟨Inv.inv,continuous_inv⟩:C(Circle,Circle)) by
      norm_num [normalSignClock,hk]]
    exact puncturedRadial_scaled_unit a ha c⁻¹ _ he

def capAngularLinearClockHomotopy :
    (capAngularLinearPhase x d p a ha 0).Homotopy (normalSignClock x d) where
  toFun q:=capAngularLinearPhase x d p a ha q.1 q.2
  continuous_toFun:=puncturedRadial.continuous.comp (capAngularLinearClockPoint x d p a ha).continuous
  map_zero_left:=fun _=>rfl
  map_one_left:=fun c=>congrFun (congrArg DFunLike.coe (capAngularLinearPhase_one x d p a ha)) c

def capAngularNativeBlendPoint : C(I×Circle,PuncturedNativeNormal) where
  toFun q:=⟨normalLinearBlend (capAngularNativeDerivative x d p) (capAngularNativeInverse x d p hp)
    q.1 (capAngularSmallCircle x d p hp a ha har q.2).val,
    capAngularNativeRadius_blend_nonzero x d p hp _
      (capAngularSmallCircle x d p hp a ha har q.2).property.1
      (capAngularSmallCircle x d p hp a ha har q.2).property.2 q.1⟩
  continuous_toFun:=by
    have hw:Continuous (fun q:I×Circle=>(capAngularSmallCircle x d p hp a ha har q.2).val):=
      continuous_subtype_val.comp ((capAngularSmallCircle x d p hp a ha har).continuous.comp continuous_snd)
    have hL:Continuous (fun q:I×Circle=>capAngularNativeDerivative x d p
        (capAngularSmallCircle x d p hp a ha har q.2).val):=
      (capAngularNativeDerivative x d p).continuous.comp hw
    have hf:Continuous (fun q:I×Circle=>capAngularNativeInverse x d p hp
        (capAngularSmallCircle x d p hp a ha har q.2).val):=
      continuous_subtype_val.comp ((capAngularNativeCircle x d p hp a ha har).continuous.comp continuous_snd)
    exact (hL.add ((continuous_subtype_val.comp continuous_fst).smul (hf.sub hL))).subtype_mk _

theorem capAngularNativeBlendPoint_zero (c : Circle) :
    nativePhase (capAngularNativeBlendPoint x d p hp a ha har (0,c))=
      capAngularLinearPhase x d p a ha 0 c := by
  have he:nativePuncturedComplex (capAngularNativeBlendPoint x d p hp a ha har (0,c))=
      capAngularLinearClockPoint x d p a ha (0,c):=by
    apply Subtype.ext
    change normalComplexCLM (normalLinearBlend _ _ 0 (a•normalCirclePair c))=
      normalPairComplex (angularNativeLinearHomotopy x d p 0 (a•normalCirclePair c))
    rw [normalLinearBlend_zero,angularNativeLinearHomotopy_zero,normalPairComplex_native]
  exact congrArg puncturedRadial he

theorem capAngularNativeBlendPoint_one (c : Circle) :
    nativePhase (capAngularNativeBlendPoint x d p hp a ha har (1,c))=
      capAngularPhase x d p hp a ha har c := by
  have he:capAngularNativeBlendPoint x d p hp a ha har (1,c)=capAngularNativeCircle x d p hp a ha har c:=by
    apply Subtype.ext
    exact normalLinearBlend_one _ _ _
  exact congrArg nativePhase he

def capAngularDerivativeHomotopy :
    (capAngularLinearPhase x d p a ha 0).Homotopy (capAngularPhase x d p hp a ha har) where
  toFun q:=nativePhase (capAngularNativeBlendPoint x d p hp a ha har q)
  continuous_toFun:=nativePhase.continuous.comp (capAngularNativeBlendPoint x d p hp a ha har).continuous
  map_zero_left:=capAngularNativeBlendPoint_zero x d p hp a ha har
  map_one_left:=capAngularNativeBlendPoint_one x d p hp a ha har

def capAngularActualPhaseHomotopy :
    (capAngularPhase x d p hp a ha har).Homotopy (normalSignClock x d) :=
  (capAngularDerivativeHomotopy x d p hp a ha har).symm.trans (capAngularLinearClockHomotopy x d p a ha)

#print axioms capAngularActualPhaseHomotopy
end KnotHolonomy.ContractRevision20261109.SourceCapAngularPhaseHomotopy
