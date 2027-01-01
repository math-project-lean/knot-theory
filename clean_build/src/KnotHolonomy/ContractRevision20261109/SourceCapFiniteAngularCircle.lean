import KnotHolonomy.ContractRevision20261109.SourceCapAngularLinking

/-! Extend the actual angular linking calculation to EVERY positive radius
in the original common box, using an actual complement homotopy. No common
lower bound on the pointwise inverse-chart radii is assumed or needed. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Topology Manifold
open scoped Topology Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261109.SourceCapFiniteAngularCircle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceCapInteriorMembrane SourceCapAngularNormalBox SourceCapAngularNativeNeighborhood
open SourceCapNormalClockHomotopy SourceCapNormalClockWinding SourceCapAngularPhaseHomotopy
open SourceCapAngularLinking SourceCapPointMeridianCharacter SourceCapLocalMeridianWinding
open KnotHolonomy.Topology.CircleFundamentalGroup

theorem capCircleLinking_precomp_inverse (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (f : C(Circle,SourceCapComplement x d)) :
    capCircleLinking x d (f.comp inverseClock)=(capCircleLinking x d f)⁻¹ := by
  have hc:=FundamentalGroup.mapOfEq_comp f inverseClock inverseClock_one rfl positiveClass
  have hi:FundamentalGroup.mapOfEq inverseClock inverseClock_one positiveClass=positiveClass⁻¹:=
    inverseClockPi1_positive
  rw [hi,FundamentalGroup.mapOfEq_rfl] at hc
  have hh:=congrArg (capLinkingCharacterAt x d (f 1)) hc
  rw [capLinkingCharacterAt_mapOfEq] at hh
  change capLinkingCharacterAt x d (f 1) (FundamentalGroup.map f 1 positiveClass⁻¹)=
    capCircleLinking x d (f.comp inverseClock) at hh
  rw [←hh,map_inv,map_inv]
  rfl

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capAngularBoxCircle (a : ℝ) (ha : 0<a) (haw : a≤capAngularBoxWidth x d) :
    C(Circle,CapAngularPuncturedBox x d) where
  toFun c:=⟨a•normalCirclePair c,by
    have hn:‖a•normalCirclePair c‖≤capAngularBoxWidth x d:=by
      rw [norm_smul,Real.norm_of_nonneg ha.le]
      exact (mul_le_of_le_one_right ha.le (normalCirclePair_norm_le_one c)).trans haw
    exact ⟨(norm_fst_le _).trans hn,(norm_snd_le _).trans hn,
      smul_ne_zero ha.ne' (normalCirclePair_nonzero c)⟩⟩
  continuous_toFun:=by
    have hc:Continuous (fun c:Circle=>a•normalCirclePair c):=
      (continuous_const:Continuous (fun _:Circle=>a)).smul normalCirclePair_continuous
    exact hc.subtype_mk _

def capFiniteAngularCircle (p : CapInteriorCore x d) (a : ℝ) (ha : 0<a)
    (haw : a≤capAngularBoxWidth x d) : C(Circle,SourceCapComplement x d) :=
  (capAngularNormalBoxMap x d).comp
    ((ContinuousMap.const Circle p).prodMk (capAngularBoxCircle x d a ha haw))

theorem capFiniteAngularCircle_value (p : CapInteriorCore x d) (a : ℝ) (ha : 0<a)
    (haw : a≤capAngularBoxWidth x d) (c : Circle) :
    ((capFiniteAngularCircle x d p a ha haw c).val:E4)=
      capAngularNormalPoint x d p.val (a•normalCirclePair c) := rfl

def positiveRadiusInterpolation (a b : ℝ) (s : I) : ℝ := (1-(s:ℝ))*a+(s:ℝ)*b

theorem positiveRadiusInterpolation_pos {a b : ℝ} (ha : 0<a) (hb : 0<b) (s : I) :
    0<positiveRadiusInterpolation a b s := by
  by_cases he:(s:ℝ)=1
  · simpa [positiveRadiusInterpolation,he] using hb
  · have hs:0<1-(s:ℝ):=sub_pos.mpr (lt_of_le_of_ne s.property.2 he)
    exact add_pos_of_pos_of_nonneg (mul_pos hs ha) (mul_nonneg s.property.1 hb.le)

theorem positiveRadiusInterpolation_le {a b r : ℝ} (ha : a≤r) (hb : b≤r) (s : I) :
    positiveRadiusInterpolation a b s≤r := calc
  _≤(1-(s:ℝ))*r+(s:ℝ)*r:=add_le_add
    (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr s.property.2))
    (mul_le_mul_of_nonneg_left hb s.property.1)
  _=r:=by ring

def capAngularRadiusHomotopy (p : CapInteriorCore x d) (a b : ℝ) (ha : 0<a) (hb : 0<b)
    (haw : a≤capAngularBoxWidth x d) (hbw : b≤capAngularBoxWidth x d) :
    (capFiniteAngularCircle x d p a ha haw).Homotopy (capFiniteAngularCircle x d p b hb hbw) where
  toFun q:=capFiniteAngularCircle x d p (positiveRadiusInterpolation a b q.1)
    (positiveRadiusInterpolation_pos ha hb q.1) (positiveRadiusInterpolation_le haw hbw q.1) q.2
  continuous_toFun:=by
    have hr:Continuous (fun q:I×Circle=>positiveRadiusInterpolation a b q.1):=
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
    have hv:Continuous (fun q:I×Circle=>positiveRadiusInterpolation a b q.1•normalCirclePair q.2):=
      hr.smul (normalCirclePair_continuous.comp continuous_snd)
    exact (capAngularNormalBoxMap x d).continuous.comp
      (continuous_const.prodMk (hv.subtype_mk _))
  map_zero_left:=by
    intro c
    apply Subtype.ext
    apply Subtype.ext
    change capAngularNormalPoint x d p.val (positiveRadiusInterpolation a b 0•normalCirclePair c)=_
    simp [positiveRadiusInterpolation]
    rfl
  map_one_left:=by
    intro c
    apply Subtype.ext
    apply Subtype.ext
    change capAngularNormalPoint x d p.val (positiveRadiusInterpolation a b 1•normalCirclePair c)=_
    simp [positiveRadiusInterpolation]
    rfl

theorem capFiniteAngularCircle_linking (p : CapInteriorCore x d) (a : ℝ) (ha : 0<a)
    (haw : a≤capAngularBoxWidth x d) :
    capCircleLinking x d (capFiniteAngularCircle x d p a ha haw)=
      Multiplicative.ofAdd (sourceNormalInteger x d) := by
  have hp:=capClampCore_interior x d p.val p.property
  let b:=min a (capAngularNativeRadius x d p.val hp)
  have hb:0<b:=lt_min ha (capAngularNativeRadius_pos x d p.val hp)
  have hbr:b≤capAngularNativeRadius x d p.val hp:=min_le_right _ _
  have hbw:b≤capAngularBoxWidth x d:=(min_le_left _ _).trans haw
  have he:capFiniteAngularCircle x d p b hb hbw=capActualAngularCircle x d p.val hp b hb hbr:=by
    apply ContinuousMap.ext
    intro c
    apply Subtype.ext
    apply Subtype.ext
    exact (capFiniteAngularCircle_value x d p b hb hbw c).trans
      (capActualAngularCircle_value x d p.val hp b hb hbr c).symm
  have h:=capCircleLinking_homotopy x d (capAngularRadiusHomotopy x d p a b ha hb haw hbw)
  rw [he] at h
  exact h.trans (capActualAngularCircle_linking x d p.val hp b hb hbr)

#print axioms capFiniteAngularCircle_linking
end KnotHolonomy.ContractRevision20261109.SourceCapFiniteAngularCircle
