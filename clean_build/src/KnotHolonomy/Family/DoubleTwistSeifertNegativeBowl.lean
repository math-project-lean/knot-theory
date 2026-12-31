import KnotHolonomy.Family.DoubleTwistSeifertOuterPlanarCarrier
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Actual signed defining function and negative bowl of the immutable outer carrier.
The same generated function supplies the genuine native atlas, strong inclusion,
whole original outer-Circle boundary, four physical folds and generated orientation.
No Shared.Disk diffeomorphism, full bands, whole knot-boundary gluing or genus is asserted. -/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option maxHeartbeats 200000
namespace KnotHolonomy.Family.DoubleTwistSeifertNegativeBowl
open SmoothTwistBox DoubleTwistLayout DoubleTwistCrossingIndex TwistCrossings
open DoubleTwistSeifertCircles DoubleTwistSeifertPermutation
open KnotHolonomy.Geometry.OrientedCrossingSmoothing
open KnotHolonomy.Unknotting.DiagramEquivalence
open DoubleTwistSeifertCarrierEndTrimming DoubleTwistSeifertOuterPlanarCarrier

abbrev Plane := Fin 2 → ℝ
abbrev Space := Fin 3 → ℝ
abbrev NativeHalfSpace := EuclideanHalfSpace 2

/-- Literal compact priority patch, including the full closed cap endpoints. -/
def portPriorityCompact (m : ℕ) (hm : 0<m) (a : Fin 4) : Set Plane :=
  endPlaneForward m hm a ''
    (Icc (-3*endRadius m hm a/2) (3*endRadius m hm a/2) ×ˢ Icc (-1/64 : ℝ) (1/64))

/-- Padded actual physical chart source. -/
def portSupportOpen (m : ℕ) (hm : 0<m) (a : Fin 4) : Set Plane :=
  endPlaneForward m hm a ''
    (Ioo (-7*endRadius m hm a/4) (7*endRadius m hm a/4) ×ˢ Ioo (-1/32 : ℝ) (1/32))

theorem endRadius_upper (m : ℕ) (hm : 0<m) (a : Fin 4) : endRadius m hm a≤1/64 :=
  targetRadius_le m (endRoot m hm a)

theorem portPriorityCompact_isCompact (m : ℕ) (hm : 0<m) (a : Fin 4) :
    IsCompact (portPriorityCompact m hm a) :=
  (isCompact_Icc.prod isCompact_Icc).image (endPlaneForward_smooth m hm a).continuous

theorem portSupportOpen_isOpen (m : ℕ) (hm : 0<m) (a : Fin 4) :
    IsOpen (portSupportOpen m hm a) :=
  (endPlaneDiffeomorph m hm a).toHomeomorph.isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo)

theorem portPriorityCompact_subset_support (m : ℕ) (hm : 0<m) (a : Fin 4) :
    portPriorityCompact m hm a⊆portSupportOpen m hm a := by
  apply image_mono
  intro q hq
  have hR:=endRadius_pos m hm a
  rcases hq with ⟨hy,hr⟩
  exact ⟨⟨by linarith [hy.1],by linarith [hy.2]⟩,
    ⟨by linarith [hr.1],by linarith [hr.2]⟩⟩

theorem portSupportOpen_mem_iff (m : ℕ) (hm : 0<m) (a : Fin 4) (p : Plane) :
    p∈portSupportOpen m hm a ↔
      endPlaneInverse m hm a p∈
        Ioo (-7*endRadius m hm a/4) (7*endRadius m hm a/4) ×ˢ Ioo (-1/32 : ℝ) (1/32) := by
  constructor
  · rintro ⟨q,hq,rfl⟩
    simpa only [endPlaneInverse_forward] using hq
  · intro hp
    exact ⟨endPlaneInverse m hm a p,hp,endPlaneForward_inverse m hm a p⟩

/-- A genuine ambient globally smooth signed physical normal. -/
def portSignedNormal (m : ℕ) (hm : 0<m) (a : Fin 4) (p : Plane) : ℝ :=
  insideSign a * (endPlaneInverse m hm a p).2

theorem portSignedNormal_smooth (m : ℕ) (hm : 0<m) (a : Fin 4) :
    ContDiff ℝ ∞ (portSignedNormal m hm a) :=
  contDiff_const.mul ((endPlaneInverse_smooth m hm a).snd)

@[simp] theorem portSignedNormal_forward (m : ℕ) (hm : 0<m) (a : Fin 4) (q : ℝ×ℝ) :
    portSignedNormal m hm a (endPlaneForward m hm a q)=insideSign a*q.2 := by
  simp only [portSignedNormal,endPlaneInverse_forward]

theorem portSupportOpen_carrier_iff (m : ℕ) (hm : 0<m) (a : Fin 4) (p : Plane)
    (hp : p∈portSupportOpen m hm a) :
    p∈outerPlanarCarrier m hm ↔ 0≤portSignedNormal m hm a p := by
  have hq:=(portSupportOpen_mem_iff m hm a p).mp hp
  have hR:=endRadius_pos m hm a
  have hy : |(endPlaneInverse m hm a p).1|<2*endRadius m hm a := by
    rw [abs_lt]
    constructor <;> linarith [hq.1.1,hq.1.2]
  have hr : |(endPlaneInverse m hm a p).2|<(1/8 : ℝ) := by
    rw [abs_lt]
    constructor <;> linarith [hq.2.1,hq.2.2]
  simpa only [Prod.mk.eta,endPlaneForward_inverse,portSignedNormal] using
    cap_local_iff m hm a (endPlaneInverse m hm a p).1 (endPlaneInverse m hm a p).2 hy hr


/-- Explicit vertical bound in the whole padded physical support. -/
theorem portSupportOpen_ybounds (m : ℕ) (hm : 0<m) (a : Fin 4) (p : Plane)
    (hp : p∈portSupportOpen m hm a) :
    physicalTranslation m (endBox m hm a) 1-7/256<p 1 ∧
      p 1<physicalTranslation m (endBox m hm a) 1+7/256 := by
  rcases hp with ⟨q,hq,rfl⟩
  have hR:=endRadius_upper m hm a
  simp only [endPlaneForward,Matrix.cons_val_one,Matrix.cons_val_zero]
  constructor <;> linarith [hq.1.1,hq.1.2]

/-- Literal horizontal root window; it does not use spatial disjointness. -/
theorem portSupportOpen_xbounds (m : ℕ) (hm : 0<m) (a : Fin 4) (p : Plane)
    (hp : p∈portSupportOpen m hm a) :
    physicalTranslation m (endBox m hm a) 0+rootParameter m (endRoot m hm a)-9/32<p 0 ∧
      p 0<physicalTranslation m (endBox m hm a) 0+rootParameter m (endRoot m hm a)+9/32 := by
  rcases hp with ⟨q,hq,rfl⟩
  have hc:=cosineChart_source_range m (endRoot m hm a) (endClock_mem_source m hm a q.1)
  simp only [endPlaneForward,Matrix.cons_val_zero]
  have hε : |strandSign (attachingSides a)|=(1 : ℝ) := by
    unfold strandSign
    split <;> norm_num
  have hr : |strandSign (attachingSides a)*q.2|<(1/32 : ℝ) := by
    rw [abs_mul,hε,one_mul]
    exact abs_lt.mpr ⟨by linarith [hq.2.1],hq.2.2⟩
  constructor <;> linarith [hc.1,hc.2,(abs_lt.mp hr).1,(abs_lt.mp hr).2]

/-- All six actual padded support pairs are disjoint. -/
theorem portSupport_pairwise_disjoint (m : ℕ) (hm : 0<m)
    (a b : Fin 4) (hab : a≠b) :
    Disjoint (portSupportOpen m hm a) (portSupportOpen m hm b) := by
  apply Set.disjoint_left.mpr
  intro p ha hb
  have hya:=portSupportOpen_ybounds m hm a p ha
  have hyb:=portSupportOpen_ybounds m hm b p hb
  have hxa:=portSupportOpen_xbounds m hm a p ha
  have hxb:=portSupportOpen_xbounds m hm b p hb
  have hf : rootParameter m (zeroHalf m hm)=(1/2 : ℝ):=firstClock_eq m hm
  have hl : rootParameter m (lastHalf m hm)=2*(m:ℝ)-1/2:=lastClock_eq m hm
  have hmR : (1 : ℝ)≤m:=by exact_mod_cast hm
  simp only [endBox_eq_vector,endRoot_eq_vector] at hxa hya hxb hyb
  fin_cases a <;> fin_cases b <;> norm_num at hab
  all_goals
    norm_num [physicalTranslation,hf,hl] at hya hyb hxa hxb
    linarith [hya.1,hya.2,hyb.1,hyb.2,hxa.1,hxa.2,hxb.1,hxb.2]

/-- Actual Euclidean normal halfplane; no Pi/L2 identification. -/
def normalHalfplane : Set (EuclideanSpace ℝ (Fin 2)) := {u | 0≤u 0}

theorem boundaryNormalCoordinate_surjective : Function.Surjective boundaryNormalCoordinate := by
  intro x
  exact ⟨WithLp.toLp 2 ![x,0],by simp⟩

theorem normalHalfplane_interior :
    interior normalHalfplane={u : EuclideanSpace ℝ (Fin 2) | 0<u 0} := by
  change interior (boundaryNormalCoordinate ⁻¹' Ici (0 : ℝ))=_
  rw [boundaryNormalCoordinate.interior_preimage boundaryNormalCoordinate_surjective,interior_Ici]
  rfl

theorem normalHalfplane_frontier :
    frontier normalHalfplane={u : EuclideanSpace ℝ (Fin 2) | u 0=0} := by
  change frontier (boundaryNormalCoordinate ⁻¹' Ici (0 : ℝ))=_
  rw [boundaryNormalCoordinate.frontier_preimage boundaryNormalCoordinate_surjective,frontier_Ici]
  ext u
  simp

/-- An actual inward ambient chart identifies strict inside and the whole local frontier. -/
theorem ambientChart_interior_iff (S : Set Plane)
    (κ : OpenPartialHomeomorph Plane (EuclideanSpace ℝ (Fin 2)))
    (hside : ∀q∈κ.source,q∈S ↔0≤κ q 0) (p : Plane) (hp : p∈κ.source) :
    p∈interior S ↔0<κ p 0 := by
  have hImage : κ.IsImage S normalHalfplane := fun q hq=>(hside q hq).symm
  have hi:=hImage.interior hp
  rw [normalHalfplane_interior] at hi
  exact hi.symm

theorem ambientChart_frontier_iff (S : Set Plane)
    (κ : OpenPartialHomeomorph Plane (EuclideanSpace ℝ (Fin 2)))
    (hside : ∀q∈κ.source,q∈S ↔0≤κ q 0) (p : Plane) (hp : p∈κ.source) :
    p∈frontier S ↔κ p 0=0 := by
  have hImage : κ.IsImage S normalHalfplane := fun q hq=>(hside q hq).symm
  have hi:=hImage.frontier hp
  rw [normalHalfplane_frontier] at hi
  exact hi.symm

/-- The derivative identity is proved from the literal local inverse, not assumed. -/
theorem ambientChart_fderiv_right_inverse
    (κ : OpenPartialHomeomorph Plane (EuclideanSpace ℝ (Fin 2)))
    (hκ : ContDiffOn ℝ ∞ κ κ.source)
    (hκi : ContDiffOn ℝ ∞ κ.symm κ.target) (p : Plane) (hp : p∈κ.source) :
    (fderiv ℝ κ p).comp (fderiv ℝ κ.symm (κ p))=ContinuousLinearMap.id ℝ _ := by
  have hd:=(hκ p hp).contDiffAt (κ.open_source.mem_nhds hp)
  have hi:=(hκi (κ p) (κ.map_source hp)).contDiffAt
    (κ.open_target.mem_nhds (κ.map_source hp))
  have hd' : HasFDerivAt κ (fderiv ℝ κ p) (κ.symm (κ p)) := by
    rw [κ.left_inv hp]
    exact (hd.differentiableAt (by simp)).hasFDerivAt
  have hcomp:=hd'.comp (κ p) (hi.differentiableAt (by simp)).hasFDerivAt
  have heq : (fun u : EuclideanSpace ℝ (Fin 2)=>u) =ᶠ[𝓝 (κ p)] (κ ∘ κ.symm) :=
    (κ.eventually_right_inverse (κ.map_source hp)).mono (fun u hu=>hu.symm)
  have hId:=hcomp.congr_of_eventuallyEq heq
  exact hId.unique (hasFDerivAt_id (κ p))

/-- Every actual chart normal covector is nonzero on its genuine source. -/
theorem ambientChart_normal_fderiv_nonzero
    (κ : OpenPartialHomeomorph Plane (EuclideanSpace ℝ (Fin 2)))
    (hκ : ContDiffOn ℝ ∞ κ κ.source)
    (hκi : ContDiffOn ℝ ∞ κ.symm κ.target) (p : Plane) (hp : p∈κ.source) :
    fderiv ℝ (fun q : Plane=>κ q 0) p≠0 := by
  have hd:=(hκ p hp).contDiffAt (κ.open_source.mem_nhds hp)
  have hg:=boundaryNormalCoordinate.hasFDerivAt.comp p
    (hd.differentiableAt (by simp)).hasFDerivAt
  have hg' : fderiv ℝ (fun q : Plane=>κ q 0) p=
      boundaryNormalCoordinate.comp (fderiv ℝ κ p) := by
    simpa only [Function.comp_def,boundaryNormalCoordinate_apply] using hg.fderiv
  intro hz
  rw [hz] at hg'
  have he:=congrArg (fun L=>L.comp (fderiv ℝ κ.symm (κ p))) hg'.symm
  rw [ContinuousLinearMap.comp_assoc,ambientChart_fderiv_right_inverse κ hκ hκi p hp] at he
  have hv:=congrArg (fun L=>L (WithLp.toLp 2 ![(1 : ℝ),0])) he
  norm_num [ContinuousLinearMap.comp_apply] at hv


/-- Literal Euclidean vectors; no conversion of the raw Pi norm to an L2 norm. -/
def normalUnit : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1,0]
def tangentUnit : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0,1]

theorem euclidean_two_decomposition (u : EuclideanSpace ℝ (Fin 2)) :
    u=u 0 • normalUnit+u 1 • tangentUnit := by
  ext i
  fin_cases i <;> simp [normalUnit,tangentUnit]

private theorem affineLine_hasDerivAt (x v : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun t : ℝ=>x+t • v) v 0 := by
  convert (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const v) using 1 <;>
    first | rfl | simp only [zero_add,one_smul]

/-- A genuine right-side sign germ forces a nonnegative actual derivative. -/
theorem hasDerivAt_nonneg_of_right_germ (g : ℝ→ℝ) (a : ℝ)
    (hg : HasDerivAt g a 0) (hzero : g 0=0)
    (hpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0<t →0≤g t) : 0≤a := by
  have hsub : Ioi (0 : ℝ)⊆({0} : Set ℝ)ᶜ := by
    intro t ht he
    simp only [mem_singleton_iff] at he
    subst t
    simp at ht
  have hlim:=hg.tendsto_slope.mono_left (nhdsWithin_mono (0 : ℝ) hsub)
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds hpos] with t ht hp
  rw [slope_def_field,hzero,sub_zero,sub_zero]
  exact div_nonneg (hp ht) (le_of_lt ht)

/-- The actual two-dimensional sign/axis data proves positive proportionality.
The generic local hypotheses are discharged from the genuine inward chart sources. -/
theorem positive_normal_covector_of_axis_side
    (g : EuclideanSpace ℝ (Fin 2)→ℝ) (U : Set (EuclideanSpace ℝ (Fin 2)))
    (hU : IsOpen U) (x : EuclideanSpace ℝ (Fin 2)) (hx : x∈U) (hx0 : x 0=0)
    (hg : DifferentiableAt ℝ g x)
    (haxis : ∀u∈U,u 0=0 →g u=0)
    (hpositive : ∀u∈U,0<u 0 →0<g u)
    (hregular : fderiv ℝ g x≠0) :
    ∃ a : ℝ, 0<a ∧ fderiv ℝ g x=a • boundaryNormalCoordinate := by
  have hzero : g x=0:=haxis x hx hx0
  have hD (v : EuclideanSpace ℝ (Fin 2)) :
      HasDerivAt (fun t : ℝ=>g (x+t • v)) (fderiv ℝ g x v) 0 := by
    simpa only [Function.comp_def] using hg.hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) (affineLine_hasDerivAt x v) (by simp)
  have hnear (v : EuclideanSpace ℝ (Fin 2)) :
      ∀ᶠ t in 𝓝 (0 : ℝ), x+t • v∈U := by
    have h:= (affineLine_hasDerivAt x v).continuousAt.tendsto.eventually
      (show U∈𝓝 (x+(0 : ℝ) • v) by simpa using hU.mem_nhds hx)
    exact h
  have haxisgerm : (fun t : ℝ=>g (x+t • tangentUnit)) =ᶠ[𝓝 (0 : ℝ)] (fun _=>0) := by
    filter_upwards [hnear tangentUnit] with t ht
    exact haxis _ ht (by simp [tangentUnit,hx0])
  have hDt : fderiv ℝ g x tangentUnit=0 :=
    ((hD tangentUnit).congr_of_eventuallyEq haxisgerm.symm).unique
      (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  let a:=fderiv ℝ g x normalUnit
  have ha0 : 0≤a := by
    apply hasDerivAt_nonneg_of_right_germ (fun t : ℝ=>g (x+t • normalUnit)) a (hD normalUnit)
    · simpa using hzero
    · filter_upwards [hnear normalUnit] with t ht hp
      exact (hpositive _ ht (by simpa [normalUnit,hx0] using hp)).le
  have heq : fderiv ℝ g x=a • boundaryNormalCoordinate := by
    ext u
    change fderiv ℝ g x u=a*boundaryNormalCoordinate u
    calc
      fderiv ℝ g x u=fderiv ℝ g x (u 0 • normalUnit+u 1 • tangentUnit) :=
        congrArg (fderiv ℝ g x) (euclidean_two_decomposition u)
      _=a*(u 0) := by
        rw [map_add,map_smul,map_smul,hDt]
        simp only [smul_eq_mul,mul_zero,add_zero]
        exact mul_comm _ _
      _=a*boundaryNormalCoordinate u := by rw [boundaryNormalCoordinate_apply]
  have haNe : a≠0 := by
    intro ha
    apply hregular
    rw [heq,ha,zero_smul]
  exact ⟨a,lt_of_le_of_ne ha0 haNe.symm,heq⟩


/-- The other derivative identity uses the actual left inverse germ. -/
theorem ambientChart_fderiv_left_inverse
    (κ : OpenPartialHomeomorph Plane (EuclideanSpace ℝ (Fin 2)))
    (hκ : ContDiffOn ℝ ∞ κ κ.source)
    (hκi : ContDiffOn ℝ ∞ κ.symm κ.target) (p : Plane) (hp : p∈κ.source) :
    (fderiv ℝ κ.symm (κ p)).comp (fderiv ℝ κ p)=ContinuousLinearMap.id ℝ Plane := by
  have hd:=(hκ p hp).contDiffAt (κ.open_source.mem_nhds hp)
  have hi:=(hκi (κ p) (κ.map_source hp)).contDiffAt
    (κ.open_target.mem_nhds (κ.map_source hp))
  have hcomp:=(hi.differentiableAt (by simp)).hasFDerivAt.comp p
    (hd.differentiableAt (by simp)).hasFDerivAt
  have heq : (fun q : Plane=>q) =ᶠ[𝓝 p] (κ.symm ∘ κ) :=
    (κ.eventually_left_inverse hp).mono (fun q hq=>hq.symm)
  exact (hcomp.congr_of_eventuallyEq heq).unique (hasFDerivAt_id p)

theorem ambientChart_normal_contDiffOn
    (κ : OpenPartialHomeomorph Plane (EuclideanSpace ℝ (Fin 2)))
    (hκ : ContDiffOn ℝ ∞ κ κ.source) :
    ContDiffOn ℝ ∞ (fun q : Plane=>κ q 0) κ.source := by
  simpa only [Function.comp_def,boundaryNormalCoordinate_apply] using
    boundaryNormalCoordinate.contDiff.comp_contDiffOn hκ

/-- Local normal is the actual inward chart coordinate, not a desired defining field. -/
def boundaryLocalNormal (m : ℕ) (hm : 0<m) (z : Circle) (p : Plane) : ℝ :=
  inwardBoundaryAmbientChart m hm z p 0

theorem boundaryLocalNormal_contDiffOn (m : ℕ) (hm : 0<m) (z : Circle) :
    ContDiffOn ℝ ∞ (boundaryLocalNormal m hm z) (inwardBoundaryAmbientChart m hm z).source :=
  ambientChart_normal_contDiffOn _ (inwardBoundaryAmbientChart_spec m hm z).2.2.1

theorem boundaryLocalNormal_nonneg_iff (m : ℕ) (hm : 0<m) (z : Circle) (p : Plane)
    (hp : p∈(inwardBoundaryAmbientChart m hm z).source) :
    0≤boundaryLocalNormal m hm z p ↔p∈outerPlanarCarrier m hm :=
  ((inwardBoundaryAmbientChart_spec m hm z).2.2.2.2 p hp).symm

theorem boundaryLocalNormal_pos_iff (m : ℕ) (hm : 0<m) (z : Circle) (p : Plane)
    (hp : p∈(inwardBoundaryAmbientChart m hm z).source) :
    0<boundaryLocalNormal m hm z p ↔p∈interior (outerPlanarCarrier m hm) :=
  (ambientChart_interior_iff _ _ (inwardBoundaryAmbientChart_spec m hm z).2.2.2.2 p hp).symm

theorem boundaryLocalNormal_zero_iff (m : ℕ) (hm : 0<m) (z : Circle) (p : Plane)
    (hp : p∈(inwardBoundaryAmbientChart m hm z).source) :
    boundaryLocalNormal m hm z p=0 ↔p∈frontier (outerPlanarCarrier m hm) :=
  (ambientChart_frontier_iff _ _ (inwardBoundaryAmbientChart_spec m hm z).2.2.2.2 p hp).symm

theorem boundaryLocalNormal_regular (m : ℕ) (hm : 0<m) (z : Circle) (p : Plane)
    (hp : p∈(inwardBoundaryAmbientChart m hm z).source) :
    fderiv ℝ (boundaryLocalNormal m hm z) p≠0 :=
  ambientChart_normal_fderiv_nonzero _ (inwardBoundaryAmbientChart_spec m hm z).2.2.1
    (inwardBoundaryAmbientChart_spec m hm z).2.2.2.1 p hp


/-- Positive proportionality follows from the TRUE overlap of two actual inward charts. -/
theorem ambientCharts_positive_covectors (S : Set Plane)
    (κ₁ κ₂ : OpenPartialHomeomorph Plane (EuclideanSpace ℝ (Fin 2)))
    (h₁ : ContDiffOn ℝ ∞ κ₁ κ₁.source) (hi₁ : ContDiffOn ℝ ∞ κ₁.symm κ₁.target)
    (h₂ : ContDiffOn ℝ ∞ κ₂ κ₂.source) (hi₂ : ContDiffOn ℝ ∞ κ₂.symm κ₂.target)
    (hs₁ : ∀q∈κ₁.source,q∈S ↔0≤κ₁ q 0)
    (hs₂ : ∀q∈κ₂.source,q∈S ↔0≤κ₂ q 0)
    (p : Plane) (hpf : p∈frontier S) (hp₁ : p∈κ₁.source) (hp₂ : p∈κ₂.source) :
    ∃ a : ℝ, 0<a ∧ fderiv ℝ (fun q : Plane=>κ₁ q 0) p=
      a • fderiv ℝ (fun q : Plane=>κ₂ q 0) p := by
  let x:=κ₂ p
  let U:=κ₂.target ∩ κ₂.symm ⁻¹' κ₁.source
  let g : EuclideanSpace ℝ (Fin 2)→ℝ:=fun u=>κ₁ (κ₂.symm u) 0
  have hU : IsOpen U:=κ₂.isOpen_inter_preimage_symm κ₁.open_source
  have hx : x∈U:=⟨κ₂.map_source hp₂,by simpa [x,κ₂.left_inv hp₂] using hp₁⟩
  have hx0 : x 0=0:=(ambientChart_frontier_iff S κ₂ hs₂ p hp₂).mp hpf
  have hd₁:=(ambientChart_normal_contDiffOn κ₁ h₁ p hp₁).contDiffAt
    (κ₁.open_source.mem_nhds hp₁)
  have hd₂:=(h₂ p hp₂).contDiffAt (κ₂.open_source.mem_nhds hp₂)
  have hdi₂:=(hi₂ x (κ₂.map_source hp₂)).contDiffAt
    (κ₂.open_target.mem_nhds (κ₂.map_source hp₂))
  have hbase : κ₂.symm x=p:=κ₂.left_inv hp₂
  have hd₁base : DifferentiableAt ℝ (fun q : Plane=>κ₁ q 0) (κ₂.symm x) := by
    rw [hbase]
    exact hd₁.differentiableAt (by simp)
  have hcomp:=hd₁base.hasFDerivAt.comp x (hdi₂.differentiableAt (by simp)).hasFDerivAt
  have hg : DifferentiableAt ℝ g x:=hcomp.differentiableAt
  have hfg : fderiv ℝ g x=(fderiv ℝ (fun q : Plane=>κ₁ q 0) p).comp
      (fderiv ℝ κ₂.symm x) := by
    simpa only [g,Function.comp_def,hbase] using hcomp.fderiv
  have hleft : (fderiv ℝ κ₂.symm x).comp (fderiv ℝ κ₂ p)=ContinuousLinearMap.id ℝ Plane :=
    ambientChart_fderiv_left_inverse κ₂ h₂ hi₂ p hp₂
  have hreg : fderiv ℝ g x≠0 := by
    intro hz
    have he:=congrArg (fun L=>L.comp (fderiv ℝ κ₂ p)) hfg
    rw [hz,ContinuousLinearMap.zero_comp,ContinuousLinearMap.comp_assoc,hleft,
      ContinuousLinearMap.comp_id] at he
    exact ambientChart_normal_fderiv_nonzero κ₁ h₁ hi₁ p hp₁ he.symm
  have haxis : ∀u∈U,u 0=0 →g u=0 := by
    intro u hu hu0
    have hfr : κ₂.symm u∈frontier S :=
      (ambientChart_frontier_iff S κ₂ hs₂ _ (κ₂.map_target hu.1)).mpr
        (by rw [κ₂.right_inv hu.1];exact hu0)
    exact (ambientChart_frontier_iff S κ₁ hs₁ _ hu.2).mp hfr
  have hpos : ∀u∈U,0<u 0 →0<g u := by
    intro u hu hu0
    have hint : κ₂.symm u∈interior S :=
      (ambientChart_interior_iff S κ₂ hs₂ _ (κ₂.map_target hu.1)).mpr
        (by rw [κ₂.right_inv hu.1];exact hu0)
    exact (ambientChart_interior_iff S κ₁ hs₁ _ hu.2).mp hint
  obtain ⟨a,ha,hga⟩:=positive_normal_covector_of_axis_side g U hU x hx hx0 hg haxis hpos hreg
  have hnormal : fderiv ℝ (fun q : Plane=>κ₂ q 0) p=
      boundaryNormalCoordinate.comp (fderiv ℝ κ₂ p) := by
    simpa only [Function.comp_def,boundaryNormalCoordinate_apply] using
      (boundaryNormalCoordinate.hasFDerivAt.comp p
        (hd₂.differentiableAt (by simp)).hasFDerivAt).fderiv
  refine ⟨a,ha,?_⟩
  calc
    fderiv ℝ (fun q : Plane=>κ₁ q 0) p=
        ((fderiv ℝ (fun q : Plane=>κ₁ q 0) p).comp (fderiv ℝ κ₂.symm x)).comp
          (fderiv ℝ κ₂ p) := by
      rw [ContinuousLinearMap.comp_assoc,hleft,ContinuousLinearMap.comp_id]
    _=(fderiv ℝ g x).comp (fderiv ℝ κ₂ p) := by rw [hfg]
    _=a • fderiv ℝ (fun q : Plane=>κ₂ q 0) p := by
      rw [hga,hnormal]
      ext v
      simp only [ContinuousLinearMap.comp_apply,smul_apply]

/-- Actual family overlap output; no normal-orientation field is assumed. -/
theorem boundaryLocalNormal_positive_covectors (m : ℕ) (hm : 0<m) (z₁ z₂ : Circle)
    (p : Plane) (hp : p∈frontier (outerPlanarCarrier m hm))
    (hp₁ : p∈(inwardBoundaryAmbientChart m hm z₁).source)
    (hp₂ : p∈(inwardBoundaryAmbientChart m hm z₂).source) :
    ∃ a : ℝ, 0<a ∧ fderiv ℝ (boundaryLocalNormal m hm z₁) p=
      a • fderiv ℝ (boundaryLocalNormal m hm z₂) p :=
  ambientCharts_positive_covectors _ _ _
    (inwardBoundaryAmbientChart_spec m hm z₁).2.2.1
    (inwardBoundaryAmbientChart_spec m hm z₁).2.2.2.1
    (inwardBoundaryAmbientChart_spec m hm z₂).2.2.1
    (inwardBoundaryAmbientChart_spec m hm z₂).2.2.2.1
    (inwardBoundaryAmbientChart_spec m hm z₁).2.2.2.2
    (inwardBoundaryAmbientChart_spec m hm z₂).2.2.2.2 p hp hp₁ hp₂

/-- A finite smooth boundary partition is generated from the actual compact whole frontier. -/
theorem exists_finite_boundary_partition (m : ℕ) (hm : 0<m) :
    ∃ s : Finset Circle, ∃ ρ : SmoothPartitionOfUnity s 𝓘(ℝ,Plane) Plane
      (frontier (outerPlanarCarrier m hm)),
      ρ.IsSubordinate (fun i=> (inwardBoundaryAmbientChart m hm i.val).source) := by
  classical
  have hK : IsCompact (frontier (outerPlanarCarrier m hm)):=
    (outerPlanarCarrier_isCompact m hm).of_isClosed_subset isClosed_frontier
      (outerPlanarCarrier_isCompact m hm).isClosed.frontier_subset
  let U : Circle→Set Plane:=fun z=>(inwardBoundaryAmbientChart m hm z).source
  have hU : ∀z,IsOpen (U z):=fun z=>(inwardBoundaryAmbientChart m hm z).open_source
  have hcover : frontier (outerPlanarCarrier m hm)⊆⋃ z : Circle,U z := by
    intro p hp
    rw [outerPlanarCarrier_frontier] at hp
    rcases hp with ⟨z,rfl⟩
    exact mem_iUnion.mpr ⟨z,(inwardBoundaryAmbientChart_spec m hm z).1⟩
  obtain ⟨s,hs⟩:=hK.elim_finite_subcover U hU hcover
  have hcoverS : frontier (outerPlanarCarrier m hm)⊆⋃ i : s,U i.val := by
    intro p hp
    obtain ⟨z,hz,hpU⟩:=mem_iUnion₂.mp (hs hp)
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,hpU⟩
  obtain ⟨ρ,hρ⟩:=SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,Plane)
    isClosed_frontier (fun i : s=>U i.val) (fun i=>hU i.val) hcoverS
  exact ⟨s,ρ,hρ⟩

def boundaryCoverFinset (m : ℕ) (hm : 0<m) : Finset Circle :=
  (exists_finite_boundary_partition m hm).choose
abbrev BoundaryCoverIndex (m : ℕ) (hm : 0<m) := ↥(boundaryCoverFinset m hm)

def boundaryPartition (m : ℕ) (hm : 0<m) :
    SmoothPartitionOfUnity (BoundaryCoverIndex m hm) 𝓘(ℝ,Plane) Plane
      (frontier (outerPlanarCarrier m hm)) :=
  (exists_finite_boundary_partition m hm).choose_spec.choose

theorem boundaryPartition_subordinate (m : ℕ) (hm : 0<m) :
    (boundaryPartition m hm).IsSubordinate
      (fun i : BoundaryCoverIndex m hm=>(inwardBoundaryAmbientChart m hm i.val).source) :=
  (exists_finite_boundary_partition m hm).choose_spec.choose_spec

/-- True subordinate weighted zero extensions; chart junk need not be smooth. -/
def boundaryWeightedNormal (m : ℕ) (hm : 0<m) (p : Plane) : ℝ :=
  ∑ᶠ i : BoundaryCoverIndex m hm, boundaryPartition m hm i p • boundaryLocalNormal m hm i.val p

theorem boundaryWeightedNormal_smooth (m : ℕ) (hm : 0<m) :
    ContDiff ℝ ∞ (boundaryWeightedNormal m hm) := by
  have hm' : ContMDiff 𝓘(ℝ,Plane) 𝓘(ℝ,ℝ) ∞ (boundaryWeightedNormal m hm) :=
    (boundaryPartition_subordinate m hm).contMDiff_finsum_smul
      (fun i=>(inwardBoundaryAmbientChart m hm i.val).open_source)
      (fun i=>(boundaryLocalNormal_contDiffOn m hm i.val).contMDiffOn)
  exact hm'.contDiff

def boundaryWeightTotal (m : ℕ) (hm : 0<m) (p : Plane) : ℝ :=
  ∑ᶠ i : BoundaryCoverIndex m hm, boundaryPartition m hm i p

theorem boundaryWeightTotal_smooth (m : ℕ) (hm : 0<m) :
    ContDiff ℝ ∞ (boundaryWeightTotal m hm) :=
  (boundaryPartition m hm).contMDiff_sum.contDiff

theorem boundaryWeightTotal_eq_one (m : ℕ) (hm : 0<m) (p : Plane)
    (hp : p∈frontier (outerPlanarCarrier m hm)) : boundaryWeightTotal m hm p=1 :=
  (boundaryPartition m hm).sum_eq_one hp

theorem boundaryWeightedNormal_zero (m : ℕ) (hm : 0<m) (p : Plane)
    (hp : p∈frontier (outerPlanarCarrier m hm)) : boundaryWeightedNormal m hm p=0 := by
  have ht : ∀i : BoundaryCoverIndex m hm,
      boundaryPartition m hm i p • boundaryLocalNormal m hm i.val p=0 := by
    intro i
    by_cases hzero : boundaryPartition m hm i p=0
    · simp only [hzero,zero_smul]
    · have hsrc:=(boundaryPartition_subordinate m hm) i (subset_closure (mem_support.mpr hzero))
      rw [(boundaryLocalNormal_zero_iff m hm i.val p hsrc).mpr hp,smul_zero]
  unfold boundaryWeightedNormal
  rw [finsum_congr ht,finsum_zero]


/-- Literal inverse-derived outward-coordinate direction, with normal derivative exactly one. -/
theorem boundaryLocalNormal_inverse_normal_direction (m : ℕ) (hm : 0<m)
    (z : Circle) (p : Plane) (hp : p∈(inwardBoundaryAmbientChart m hm z).source) :
    fderiv ℝ (boundaryLocalNormal m hm z) p
      ((fderiv ℝ (inwardBoundaryAmbientChart m hm z).symm
        (inwardBoundaryAmbientChart m hm z p)) normalUnit)=1 := by
  let κ:=inwardBoundaryAmbientChart m hm z
  have hd:=((inwardBoundaryAmbientChart_spec m hm z).2.2.1 p hp).contDiffAt
    (κ.open_source.mem_nhds hp)
  have hDF : fderiv ℝ (boundaryLocalNormal m hm z) p=
      boundaryNormalCoordinate.comp (fderiv ℝ κ p) := by
    change fderiv ℝ (fun q : Plane=>κ q 0) p=boundaryNormalCoordinate.comp (fderiv ℝ κ p)
    simpa only [Function.comp_def,boundaryNormalCoordinate_apply] using
      (boundaryNormalCoordinate.hasFDerivAt.comp p
        (hd.differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [hDF]
  have he:=congrArg (fun L=>boundaryNormalCoordinate (L normalUnit))
    (ambientChart_fderiv_right_inverse κ (inwardBoundaryAmbientChart_spec m hm z).2.2.1
      (inwardBoundaryAmbientChart_spec m hm z).2.2.2.1 p hp)
  simpa [ContinuousLinearMap.comp_apply,normalUnit] using he

/-- Every weighted chart term has its true product derivative, including zero germs off source. -/
theorem boundaryWeightedTerm_hasFDerivAt (m : ℕ) (hm : 0<m)
    (i : BoundaryCoverIndex m hm) (p : Plane) (hp : p∈frontier (outerPlanarCarrier m hm)) :
    HasFDerivAt (fun q : Plane=>boundaryPartition m hm i q • boundaryLocalNormal m hm i.val q)
      (boundaryPartition m hm i p • fderiv ℝ (boundaryLocalNormal m hm i.val) p) p := by
  by_cases hsrc : p∈(inwardBoundaryAmbientChart m hm i.val).source
  · have hρ:=((boundaryPartition m hm i).contMDiff.contDiff.differentiable (by simp) p).hasFDerivAt
    have hg:=((boundaryLocalNormal_contDiffOn m hm i.val p hsrc).contDiffAt
      ((inwardBoundaryAmbientChart m hm i.val).open_source.mem_nhds hsrc)).differentiableAt (by simp)
    have hgi0:=(boundaryLocalNormal_zero_iff m hm i.val p hsrc).mpr hp
    convert hρ.mul hg.hasFDerivAt using 1
    simp only [hgi0,zero_smul,add_zero]
  · have hnot : p∉tsupport (boundaryPartition m hm i) :=
      fun hmem=>hsrc ((boundaryPartition_subordinate m hm) i hmem)
    have hρgerm:=notMem_tsupport_iff_eventuallyEq.mp hnot
    have hρ0 : boundaryPartition m hm i p=0:=hρgerm.eq_of_nhds
    have hterm : (fun q : Plane=>boundaryPartition m hm i q • boundaryLocalNormal m hm i.val q)
        =ᶠ[𝓝 p] (fun _=>0) := hρgerm.mono (fun q hq=>by
      change boundaryPartition m hm i q • boundaryLocalNormal m hm i.val q=0
      simp only [hq,Pi.zero_apply,zero_smul])
    simpa only [hρ0,zero_smul] using (hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq hterm

theorem boundaryWeightedNormal_hasFDerivAt (m : ℕ) (hm : 0<m) (p : Plane)
    (hp : p∈frontier (outerPlanarCarrier m hm)) :
    HasFDerivAt (boundaryWeightedNormal m hm)
      (∑ i : BoundaryCoverIndex m hm, boundaryPartition m hm i p •
        fderiv ℝ (boundaryLocalNormal m hm i.val) p) p := by
  classical
  have h : HasFDerivAt (fun q : Plane=>∑ i : BoundaryCoverIndex m hm,
      boundaryPartition m hm i q • boundaryLocalNormal m hm i.val q)
      (∑ i : BoundaryCoverIndex m hm,boundaryPartition m hm i p •
        fderiv ℝ (boundaryLocalNormal m hm i.val) p) p :=
    HasFDerivAt.fun_sum (u:=Finset.univ)
      (fun i _=>boundaryWeightedTerm_hasFDerivAt m hm i p hp)
  have heq : boundaryWeightedNormal m hm=(fun q : Plane=>∑ i : BoundaryCoverIndex m hm,
      boundaryPartition m hm i q • boundaryLocalNormal m hm i.val q) := by
    funext q
    exact finsum_eq_sum_of_fintype _
  rw [heq]
  exact h

/-- Positive inward covectors prove the actual weighted derivative is nonzero. -/
theorem boundaryWeightedNormal_regular (m : ℕ) (hm : 0<m) (p : Plane)
    (hp : p∈frontier (outerPlanarCarrier m hm)) :
    fderiv ℝ (boundaryWeightedNormal m hm) p≠0 := by
  classical
  obtain ⟨j,hj⟩:=(boundaryPartition m hm).exists_pos_of_mem hp
  have hjsrc:=(boundaryPartition_subordinate m hm) j (subset_closure (mem_support.mpr hj.ne'))
  let κ:=inwardBoundaryAmbientChart m hm j.val
  let v:=(fderiv ℝ κ.symm (κ p)) normalUnit
  have hjv : fderiv ℝ (boundaryLocalNormal m hm j.val) p v=1:=
    boundaryLocalNormal_inverse_normal_direction m hm j.val p hjsrc
  have hnonneg : ∀i : BoundaryCoverIndex m hm, 0≤boundaryPartition m hm i p *
      (fderiv ℝ (boundaryLocalNormal m hm i.val) p v) := by
    intro i
    by_cases hz : boundaryPartition m hm i p=0
    · simp only [hz,zero_mul,le_refl]
    · have hisrc:=(boundaryPartition_subordinate m hm) i (subset_closure (mem_support.mpr hz))
      obtain ⟨a,ha,he⟩:=boundaryLocalNormal_positive_covectors m hm i.val j.val p hp hisrc hjsrc
      rw [he]
      simp only [smul_apply,hjv,smul_eq_mul,mul_one]
      exact mul_nonneg ((boundaryPartition m hm).nonneg i p) ha.le
  have hsum : 0<∑ i : BoundaryCoverIndex m hm, boundaryPartition m hm i p *
      (fderiv ℝ (boundaryLocalNormal m hm i.val) p v) := by
    apply Finset.sum_pos'
    · intro i _
      exact hnonneg i
    · exact ⟨j,Finset.mem_univ j,by rw [hjv,mul_one];exact hj⟩
  have hDF:=(boundaryWeightedNormal_hasFDerivAt m hm p hp).fderiv
  have hv : 0<fderiv ℝ (boundaryWeightedNormal m hm) p v := by
    rw [hDF]
    simpa only [sum_apply,smul_apply,smul_eq_mul] using hsum
  intro hz
  rw [hz,zero_apply] at hv
  exact lt_irrefl _ hv

/-- Compact closed rectangle bounding the entire open priority support. -/
def portSupportCompactContainer (m : ℕ) (hm : 0<m) (a : Fin 4) : Set Plane :=
  endPlaneForward m hm a ''
    (Icc (-7*endRadius m hm a/4) (7*endRadius m hm a/4) ×ˢ Icc (-1/32 : ℝ) (1/32))

theorem portSupportCompactContainer_isCompact (m : ℕ) (hm : 0<m) (a : Fin 4) :
    IsCompact (portSupportCompactContainer m hm a) :=
  (isCompact_Icc.prod isCompact_Icc).image (endPlaneForward_smooth m hm a).continuous

theorem portSupportOpen_subset_compactContainer (m : ℕ) (hm : 0<m) (a : Fin 4) :
    portSupportOpen m hm a⊆portSupportCompactContainer m hm a :=
  image_mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

/-- Actual smooth cutoff and compact support are GENERATED from the two literal patches. -/
theorem exists_portPriorityCutoff (m : ℕ) (hm : 0<m) (a : Fin 4) :
    ∃ ψ : Plane→ℝ, ContDiff ℝ ∞ ψ ∧ (∀p,ψ p∈Icc (0 : ℝ) 1) ∧
      tsupport ψ⊆portSupportOpen m hm a ∧ HasCompactSupport ψ ∧
      ∃ V : Set Plane,IsOpen V ∧ portPriorityCompact m hm a⊆V ∧
        V⊆portSupportOpen m hm a ∧ EqOn ψ (fun _=>1) V := by
  have hd : Disjoint (portSupportOpen m hm a)ᶜ (portPriorityCompact m hm a) :=
    Set.disjoint_left.mpr (fun p hp hc=>hp (portPriorityCompact_subset_support m hm a hc))
  obtain ⟨ψ,h0,h1,hr⟩:=exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ,Plane)
    (portSupportOpen_isOpen m hm a).isClosed_compl (portPriorityCompact_isCompact m hm a).isClosed
    hd (n:=(⊤ : ℕ∞))
  have hsupp : tsupport ψ⊆portSupportOpen m hm a := by
    intro p hp
    by_contra hn
    have heq : ψ =ᶠ[𝓝 p] (0 : Plane→ℝ) :=h0.filter_mono (nhds_le_nhdsSet hn)
    exact (notMem_tsupport_iff_eventuallyEq.mpr heq) hp
  have hcomp : HasCompactSupport ψ :=
    (portSupportCompactContainer_isCompact m hm a).of_isClosed_subset (isClosed_tsupport ψ)
      (hsupp.trans (portSupportOpen_subset_compactContainer m hm a))
  let V:=interior {p : Plane | ψ p=1} ∩ portSupportOpen m hm a
  have hP : portPriorityCompact m hm a⊆V := by
    intro p hp
    exact ⟨mem_interior_iff_mem_nhds.mpr (h1.filter_mono (nhds_le_nhdsSet hp)),
      portPriorityCompact_subset_support m hm a hp⟩
  exact ⟨ψ,ψ.contMDiff.contDiff,hr,hsupp,hcomp,V,
    isOpen_interior.inter (portSupportOpen_isOpen m hm a),hP,inter_subset_right,
    fun p hp=>(show interior {q : Plane | ψ q=1}⊆{q : Plane | ψ q=1} from interior_subset) hp.1⟩

def portPriorityCutoff (m : ℕ) (hm : 0<m) (a : Fin 4) : Plane→ℝ :=
  (exists_portPriorityCutoff m hm a).choose

theorem portPriorityCutoff_spec (m : ℕ) (hm : 0<m) (a : Fin 4) :
    ContDiff ℝ ∞ (portPriorityCutoff m hm a) ∧
      (∀p,portPriorityCutoff m hm a p∈Icc (0 : ℝ) 1) ∧
      tsupport (portPriorityCutoff m hm a)⊆portSupportOpen m hm a ∧
      HasCompactSupport (portPriorityCutoff m hm a) ∧
      ∃ V : Set Plane,IsOpen V ∧ portPriorityCompact m hm a⊆V ∧
        V⊆portSupportOpen m hm a ∧ EqOn (portPriorityCutoff m hm a) (fun _=>1) V :=
  (exists_portPriorityCutoff m hm a).choose_spec


/-- Compact-support completion cutoff is generated on the actual active boundary-cover set. -/
theorem exists_boundaryCompletionCutoff (m : ℕ) (hm : 0<m) :
    ∃ β : Plane→ℝ, ContDiff ℝ ∞ β ∧ (∀p,β p∈Icc (0 : ℝ) 1) ∧ HasCompactSupport β ∧
      tsupport β⊆{p : Plane | 0<boundaryWeightTotal m hm p} ∧
      (∀ᶠ p in 𝓝ˢ (frontier (outerPlanarCarrier m hm)),β p=1) := by
  have hK : IsCompact (frontier (outerPlanarCarrier m hm)):=
    (outerPlanarCarrier_isCompact m hm).of_isClosed_subset isClosed_frontier
      (outerPlanarCarrier_isCompact m hm).isClosed.frontier_subset
  obtain ⟨B,hB,hBound⟩:=hK.isBounded.exists_pos_norm_le
  let V : Set Plane:={p | 0<boundaryWeightTotal m hm p}
  have hV : IsOpen V:=isOpen_lt continuous_const (boundaryWeightTotal_smooth m hm).continuous
  let O:=V ∩ Metric.ball (0 : Plane) (B+1)
  have hO : IsOpen O:=hV.inter Metric.isOpen_ball
  have hKO : frontier (outerPlanarCarrier m hm)⊆O := by
    intro p hp
    constructor
    · change 0<boundaryWeightTotal m hm p
      rw [boundaryWeightTotal_eq_one m hm p hp]
      norm_num
    · rw [Metric.mem_ball,dist_zero_right]
      linarith [hBound p hp,hB]
  have hd : Disjoint Oᶜ (frontier (outerPlanarCarrier m hm)) :=
    Set.disjoint_left.mpr (fun p hp hf=>hp (hKO hf))
  obtain ⟨β,h0,h1,hr⟩:=exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ,Plane)
    hO.isClosed_compl isClosed_frontier hd (n:=(⊤ : ℕ∞))
  have hsupp : tsupport β⊆O := by
    intro p hp
    by_contra hn
    have heq : β =ᶠ[𝓝 p] (0 : Plane→ℝ):=h0.filter_mono (nhds_le_nhdsSet hn)
    exact (notMem_tsupport_iff_eventuallyEq.mpr heq) hp
  have hcomp : HasCompactSupport β :=
    (isCompact_closedBall (0 : Plane) (B+1)).of_isClosed_subset (isClosed_tsupport β)
      ((hsupp.trans inter_subset_right).trans Metric.ball_subset_closedBall)
  exact ⟨β,β.contMDiff.contDiff,hr,hcomp,hsupp.trans inter_subset_left,h1⟩

def boundaryCompletionCutoff (m : ℕ) (hm : 0<m) : Plane→ℝ :=
  (exists_boundaryCompletionCutoff m hm).choose

theorem boundaryCompletionCutoff_spec (m : ℕ) (hm : 0<m) :
    ContDiff ℝ ∞ (boundaryCompletionCutoff m hm) ∧
      (∀p,boundaryCompletionCutoff m hm p∈Icc (0 : ℝ) 1) ∧
      HasCompactSupport (boundaryCompletionCutoff m hm) ∧
      tsupport (boundaryCompletionCutoff m hm)⊆{p : Plane | 0<boundaryWeightTotal m hm p} ∧
      (∀ᶠ p in 𝓝ˢ (frontier (outerPlanarCarrier m hm)),boundaryCompletionCutoff m hm p=1) :=
  (exists_boundaryCompletionCutoff m hm).choose_spec


/-- The actual weighted global normal has the correct weak signs everywhere. -/
theorem boundaryWeightedNormal_nonneg (m : ℕ) (hm : 0<m) (p : Plane)
    (hp : p∈outerPlanarCarrier m hm) : 0≤boundaryWeightedNormal m hm p := by
  classical
  rw [boundaryWeightedNormal,finsum_eq_sum_of_fintype]
  apply Finset.sum_nonneg
  intro i _
  by_cases hz : boundaryPartition m hm i p=0
  · simp only [hz,zero_smul,le_refl]
  · have hsrc:=(boundaryPartition_subordinate m hm) i (subset_closure (mem_support.mpr hz))
    change 0≤boundaryPartition m hm i p*boundaryLocalNormal m hm i.val p
    exact mul_nonneg ((boundaryPartition m hm).nonneg i p)
      ((boundaryLocalNormal_nonneg_iff m hm i.val p hsrc).mpr hp)

theorem boundaryWeightedNormal_nonpos (m : ℕ) (hm : 0<m) (p : Plane)
    (hp : p∉outerPlanarCarrier m hm) : boundaryWeightedNormal m hm p≤0 := by
  classical
  rw [boundaryWeightedNormal,finsum_eq_sum_of_fintype]
  apply Finset.sum_nonpos
  intro i _
  by_cases hz : boundaryPartition m hm i p=0
  · simp only [hz,zero_smul,le_refl]
  · have hsrc:=(boundaryPartition_subordinate m hm) i (subset_closure (mem_support.mpr hz))
    have hg : boundaryLocalNormal m hm i.val p<0:=
      lt_of_not_ge (fun hn=>hp ((boundaryLocalNormal_nonneg_iff m hm i.val p hsrc).mp hn))
    change boundaryPartition m hm i p*boundaryLocalNormal m hm i.val p≤0
    exact mul_nonpos_of_nonneg_of_nonpos ((boundaryPartition m hm).nonneg i p) hg.le

theorem boundaryPartition_exists_pos_of_active (m : ℕ) (hm : 0<m) (p : Plane)
    (hp : 0<boundaryWeightTotal m hm p) :
    ∃ i : BoundaryCoverIndex m hm, 0<boundaryPartition m hm i p := by
  by_contra! hn
  have hz : ∀i : BoundaryCoverIndex m hm,boundaryPartition m hm i p=0 :=
    fun i=>le_antisymm (hn i) ((boundaryPartition m hm).nonneg i p)
  simp only [boundaryWeightTotal,hz,finsum_zero] at hp
  exact lt_irrefl _ hp

theorem boundaryWeightedNormal_pos (m : ℕ) (hm : 0<m) (p : Plane)
    (hp : p∈interior (outerPlanarCarrier m hm)) (hactive : 0<boundaryWeightTotal m hm p) :
    0<boundaryWeightedNormal m hm p := by
  classical
  obtain ⟨j,hj⟩:=boundaryPartition_exists_pos_of_active m hm p hactive
  have hjsrc:=(boundaryPartition_subordinate m hm) j (subset_closure (mem_support.mpr hj.ne'))
  have hjg:=(boundaryLocalNormal_pos_iff m hm j.val p hjsrc).mpr hp
  rw [boundaryWeightedNormal,finsum_eq_sum_of_fintype]
  apply Finset.sum_pos'
  · intro i _
    by_cases hz : boundaryPartition m hm i p=0
    · simp only [hz,zero_smul,le_refl]
    · have hsrc:=(boundaryPartition_subordinate m hm) i (subset_closure (mem_support.mpr hz))
      change 0≤boundaryPartition m hm i p*boundaryLocalNormal m hm i.val p
      exact mul_nonneg ((boundaryPartition m hm).nonneg i p)
        (((boundaryLocalNormal_pos_iff m hm i.val p hsrc).mpr hp).le)
  · exact ⟨j,Finset.mem_univ j,mul_pos hj hjg⟩

theorem boundaryWeightedNormal_neg (m : ℕ) (hm : 0<m) (p : Plane)
    (hp : p∉outerPlanarCarrier m hm) (hactive : 0<boundaryWeightTotal m hm p) :
    boundaryWeightedNormal m hm p<0 := by
  classical
  obtain ⟨j,hj⟩:=boundaryPartition_exists_pos_of_active m hm p hactive
  have hjsrc:=(boundaryPartition_subordinate m hm) j (subset_closure (mem_support.mpr hj.ne'))
  have hjg : boundaryLocalNormal m hm j.val p<0:=
    lt_of_not_ge (fun hn=>hp ((boundaryLocalNormal_nonneg_iff m hm j.val p hjsrc).mp hn))
  have hsum : 0<∑ i : BoundaryCoverIndex m hm,
      -(boundaryPartition m hm i p*boundaryLocalNormal m hm i.val p) := by
    apply Finset.sum_pos'
    · intro i _
      by_cases hz : boundaryPartition m hm i p=0
      · simp only [hz,zero_mul,neg_zero,le_refl]
      · have hsrc:=(boundaryPartition_subordinate m hm) i (subset_closure (mem_support.mpr hz))
        have hg : boundaryLocalNormal m hm i.val p<0:=
          lt_of_not_ge (fun hn=>hp ((boundaryLocalNormal_nonneg_iff m hm i.val p hsrc).mp hn))
        exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
          ((boundaryPartition m hm).nonneg i p) hg.le)
    · exact ⟨j,Finset.mem_univ j,neg_pos.mpr (mul_neg_of_pos_of_neg hj hjg)⟩
  have he : -boundaryWeightedNormal m hm p=
      ∑ i : BoundaryCoverIndex m hm,-(boundaryPartition m hm i p*boundaryLocalNormal m hm i.val p) := by
    simp only [boundaryWeightedNormal,finsum_eq_sum_of_fintype,smul_eq_mul,Finset.sum_neg_distrib]
  exact neg_pos.mp (he.symm ▸ hsum)


/-- The produced cutoff is literally one on an actual germ at every whole-frontier point. -/
theorem boundaryCompletionCutoff_one_germ (m : ℕ) (hm : 0<m) (p : Plane)
    (hp : p∈frontier (outerPlanarCarrier m hm)) :
    boundaryCompletionCutoff m hm =ᶠ[𝓝 p] (fun _=>1) :=
  (boundaryCompletionCutoff_spec m hm).2.2.2.2.filter_mono (nhds_le_nhdsSet hp)

/-- Actual complementary indicator products; the boundary germ vanishes before differentiating. -/
def completionPair (m : ℕ) (hm : 0<m) (p : Plane) : ℝ×ℝ := by
  classical
  exact if p∈outerPlanarCarrier m hm then (1-boundaryCompletionCutoff m hm p,0)
    else (0,1-boundaryCompletionCutoff m hm p)

theorem completionPair_smooth (m : ℕ) (hm : 0<m) : ContDiff ℝ ∞ (completionPair m hm) := by
  classical
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hF : p∈frontier (outerPlanarCarrier m hm)
  · have he : completionPair m hm =ᶠ[𝓝 p] (fun _=>(0,0)) := by
      filter_upwards [boundaryCompletionCutoff_one_germ m hm p hF] with q hq
      simp [completionPair,hq]
    exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : Plane=>(0 : ℝ×ℝ)) p).congr_of_eventuallyEq he
  · by_cases hin : p∈outerPlanarCarrier m hm
    · have hpint : p∈interior (outerPlanarCarrier m hm) := by
        by_contra hn
        exact hF ((mem_frontier_iff_notMem_interior hin).mpr hn)
      have he : completionPair m hm =ᶠ[𝓝 p]
          (fun q : Plane=>(1-boundaryCompletionCutoff m hm q,0)) := by
        filter_upwards [isOpen_interior.eventually_mem hpint] with q hq
        exact ite_eq_left (interior_subset hq)
      exact (((contDiff_const.sub (boundaryCompletionCutoff_spec m hm).1).prodMk
        contDiff_const).contDiffAt).congr_of_eventuallyEq he
    · have he : completionPair m hm =ᶠ[𝓝 p]
          (fun q : Plane=>(0,1-boundaryCompletionCutoff m hm q)) := by
        filter_upwards [(outerPlanarCarrier_isCompact m hm).isClosed.isOpen_compl.eventually_mem hin] with q hq
        exact ite_eq_right hq
      exact ((contDiff_const.prodMk
        (contDiff_const.sub (boundaryCompletionCutoff_spec m hm).1)).contDiffAt).congr_of_eventuallyEq he

def interiorCompletion (m : ℕ) (hm : 0<m) (p : Plane) : ℝ:= (completionPair m hm p).1
def exteriorCompletion (m : ℕ) (hm : 0<m) (p : Plane) : ℝ:= (completionPair m hm p).2

theorem interiorCompletion_smooth (m : ℕ) (hm : 0<m) : ContDiff ℝ ∞ (interiorCompletion m hm) :=
  (completionPair_smooth m hm).fst

theorem exteriorCompletion_smooth (m : ℕ) (hm : 0<m) : ContDiff ℝ ∞ (exteriorCompletion m hm) :=
  (completionPair_smooth m hm).snd

/-- The actual global signed normal with smooth inside/outside completion. -/
def completedBoundaryNormal (m : ℕ) (hm : 0<m) (p : Plane) : ℝ :=
  boundaryCompletionCutoff m hm p*boundaryWeightedNormal m hm p+
    interiorCompletion m hm p-exteriorCompletion m hm p

theorem completedBoundaryNormal_smooth (m : ℕ) (hm : 0<m) :
    ContDiff ℝ ∞ (completedBoundaryNormal m hm) :=
  (((boundaryCompletionCutoff_spec m hm).1.mul (boundaryWeightedNormal_smooth m hm)).add
    (interiorCompletion_smooth m hm)).sub (exteriorCompletion_smooth m hm)

theorem completedBoundaryNormal_frontier_germ (m : ℕ) (hm : 0<m) (p : Plane)
    (hp : p∈frontier (outerPlanarCarrier m hm)) :
    completedBoundaryNormal m hm =ᶠ[𝓝 p] boundaryWeightedNormal m hm := by
  filter_upwards [boundaryCompletionCutoff_one_germ m hm p hp] with q hq
  simp [completedBoundaryNormal,interiorCompletion,exteriorCompletion,completionPair,hq]

theorem completedBoundaryNormal_regular (m : ℕ) (hm : 0<m) (p : Plane)
    (hp : p∈frontier (outerPlanarCarrier m hm)) :
    fderiv ℝ (completedBoundaryNormal m hm) p≠0 := by
  rw [(completedBoundaryNormal_frontier_germ m hm p hp).fderiv_eq]
  exact boundaryWeightedNormal_regular m hm p hp

theorem completedBoundaryNormal_frontier_zero (m : ℕ) (hm : 0<m) (p : Plane)
    (hp : p∈frontier (outerPlanarCarrier m hm)) : completedBoundaryNormal m hm p=0 := by
  rw [(completedBoundaryNormal_frontier_germ m hm p hp).eq_of_nhds]
  exact boundaryWeightedNormal_zero m hm p hp

/-- Literal far completion for this SAME function, not an arbitrary existential witness. -/
theorem completedBoundaryNormal_far_eq (m : ℕ) (hm : 0<m) (p : Plane)
    (hp : p∉outerPlanarCarrier m hm ∪ tsupport (boundaryCompletionCutoff m hm)) :
    completedBoundaryNormal m hm p=(-1 : ℝ) := by
  have hS : p∉outerPlanarCarrier m hm := fun hs=>hp (Or.inl hs)
  have hβ : boundaryCompletionCutoff m hm p=0 :=
    image_eq_zero_of_notMem_tsupport (fun hs=>hp (Or.inr hs))
  simp [completedBoundaryNormal,interiorCompletion,exteriorCompletion,completionPair,hS,hβ]

theorem completedBoundaryNormal_add_one_hasCompactSupport (m : ℕ) (hm : 0<m) :
    HasCompactSupport (fun p : Plane=>completedBoundaryNormal m hm p+1) := by
  have hC : IsCompact (outerPlanarCarrier m hm ∪ tsupport (boundaryCompletionCutoff m hm)) :=
    (outerPlanarCarrier_isCompact m hm).union (boundaryCompletionCutoff_spec m hm).2.2.1
  have hs : support (fun p : Plane=>completedBoundaryNormal m hm p+1)⊆
      outerPlanarCarrier m hm ∪ tsupport (boundaryCompletionCutoff m hm) := by
    intro p hp
    by_contra hn
    have he:=completedBoundaryNormal_far_eq m hm p hn
    have hz : completedBoundaryNormal m hm p+1=0:=by rw [he];norm_num
    exact hp hz
  exact hC.of_isClosed_subset (isClosed_tsupport _ ) (closure_minimal hs hC.isClosed)


/-- Exact actual completion formulas, with no smooth-indicator assertion. -/
theorem completedBoundaryNormal_of_mem (m : ℕ) (hm : 0<m) (p : Plane)
    (hp : p∈outerPlanarCarrier m hm) :
    completedBoundaryNormal m hm p=boundaryCompletionCutoff m hm p*boundaryWeightedNormal m hm p+
      1-boundaryCompletionCutoff m hm p := by
  simp only [completedBoundaryNormal,interiorCompletion,exteriorCompletion,completionPair,
    ite_eq_left hp,sub_zero]
  ring

theorem completedBoundaryNormal_of_not_mem (m : ℕ) (hm : 0<m) (p : Plane)
    (hp : p∉outerPlanarCarrier m hm) :
    completedBoundaryNormal m hm p=boundaryCompletionCutoff m hm p*boundaryWeightedNormal m hm p-
      (1-boundaryCompletionCutoff m hm p) := by
  simp only [completedBoundaryNormal,interiorCompletion,exteriorCompletion,completionPair,
    ite_eq_right hp,add_zero]

theorem boundaryCompletionCutoff_one_implies_active (m : ℕ) (hm : 0<m) (p : Plane)
    (hp : boundaryCompletionCutoff m hm p=1) : 0<boundaryWeightTotal m hm p := by
  have hn : boundaryCompletionCutoff m hm p≠0:=by rw [hp];norm_num
  exact (boundaryCompletionCutoff_spec m hm).2.2.2.1 (subset_closure (mem_support.mpr hn))

theorem completedBoundaryNormal_pos (m : ℕ) (hm : 0<m) (p : Plane)
    (hp : p∈interior (outerPlanarCarrier m hm)) : 0<completedBoundaryNormal m hm p := by
  have hb:=(boundaryCompletionCutoff_spec m hm).2.1 p
  have hG:=boundaryWeightedNormal_nonneg m hm p (interior_subset hp)
  rw [completedBoundaryNormal_of_mem m hm p (interior_subset hp)]
  by_cases hlt : boundaryCompletionCutoff m hm p<1
  · have hprod:=mul_nonneg hb.1 hG
    linarith
  · have he : boundaryCompletionCutoff m hm p=1:=le_antisymm hb.2 (le_of_not_gt hlt)
    have hpos:=boundaryWeightedNormal_pos m hm p hp (boundaryCompletionCutoff_one_implies_active m hm p he)
    rw [he]
    simpa only [one_mul,add_sub_cancel_right] using hpos

theorem completedBoundaryNormal_neg (m : ℕ) (hm : 0<m) (p : Plane)
    (hp : p∉outerPlanarCarrier m hm) : completedBoundaryNormal m hm p<0 := by
  have hb:=(boundaryCompletionCutoff_spec m hm).2.1 p
  have hG:=boundaryWeightedNormal_nonpos m hm p hp
  rw [completedBoundaryNormal_of_not_mem m hm p hp]
  by_cases hlt : boundaryCompletionCutoff m hm p<1
  · have hprod:=mul_nonpos_of_nonneg_of_nonpos hb.1 hG
    linarith
  · have he : boundaryCompletionCutoff m hm p=1:=le_antisymm hb.2 (le_of_not_gt hlt)
    have hneg:=boundaryWeightedNormal_neg m hm p hp (boundaryCompletionCutoff_one_implies_active m hm p he)
    rw [he]
    simpa only [one_mul,sub_self,sub_zero] using hneg

theorem completedBoundaryNormal_zero_iff (m : ℕ) (hm : 0<m) (p : Plane) :
    completedBoundaryNormal m hm p=0 ↔p∈frontier (outerPlanarCarrier m hm) := by
  constructor
  · intro he
    by_contra hF
    by_cases hmem : p∈outerPlanarCarrier m hm
    · have hi : p∈interior (outerPlanarCarrier m hm) := by
        by_contra hn
        exact hF ((mem_frontier_iff_notMem_interior hmem).mpr hn)
      have hpos:=completedBoundaryNormal_pos m hm p hi
      rw [he] at hpos
      exact lt_irrefl _ hpos
    · have hneg:=completedBoundaryNormal_neg m hm p hmem
      rw [he] at hneg
      exact lt_irrefl _ hneg
  · exact completedBoundaryNormal_frontier_zero m hm p

theorem completedBoundaryNormal_pos_iff (m : ℕ) (hm : 0<m) (p : Plane) :
    0<completedBoundaryNormal m hm p ↔p∈interior (outerPlanarCarrier m hm) := by
  constructor
  · intro hp
    by_contra hn
    by_cases hmem : p∈outerPlanarCarrier m hm
    · have hF:=(mem_frontier_iff_notMem_interior hmem).mpr hn
      rw [completedBoundaryNormal_frontier_zero m hm p hF] at hp
      exact lt_irrefl _ hp
    · exact (not_lt_of_ge hp.le) (completedBoundaryNormal_neg m hm p hmem)
  · exact completedBoundaryNormal_pos m hm p

theorem completedBoundaryNormal_nonneg_iff (m : ℕ) (hm : 0<m) (p : Plane) :
    0≤completedBoundaryNormal m hm p ↔p∈outerPlanarCarrier m hm := by
  constructor
  · intro hp
    by_contra hn
    exact (not_lt_of_ge hp) (completedBoundaryNormal_neg m hm p hn)
  · intro hp
    by_cases hi : p∈interior (outerPlanarCarrier m hm)
    · exact (completedBoundaryNormal_pos m hm p hi).le
    · rw [completedBoundaryNormal_frontier_zero m hm p
        ((mem_frontier_iff_notMem_interior hp).mpr hi)]

/-- Literal signs are units; no port coorientation is selected by a conclusion field. -/
theorem insideSign_sq_one (a : Fin 4) : insideSign a*insideSign a=(1 : ℝ) := by
  fin_cases a <;> norm_num [insideSign]

/-- Actual normal-first/tangent-second product adapter, with its literal inverse. -/
def portNormalPairLinearEquiv (a : Fin 4) : (ℝ×ℝ)≃ₗ[ℝ](ℝ×ℝ) where
  toFun q:=(insideSign a*q.2,q.1)
  invFun q:=(q.2,insideSign a*q.1)
  left_inv q:=by
    apply Prod.ext
    · rfl
    · change insideSign a*(insideSign a*q.2)=q.2
      rw [←mul_assoc,insideSign_sq_one,one_mul]
  right_inv q:=by
    apply Prod.ext
    · change insideSign a*(insideSign a*q.1)=q.1
      rw [←mul_assoc,insideSign_sq_one,one_mul]
    · rfl
  map_add' q v:=by
    apply Prod.ext <;> simp [mul_add]
  map_smul' c q:=by
    apply Prod.ext <;> simp [smul_eq_mul,mul_left_comm]

/-- Genuine CL equivalence between product max norm and Euclidean L2 coordinates. -/
def portNormalLinear (a : Fin 4) : (ℝ×ℝ)≃L[ℝ]EuclideanSpace ℝ (Fin 2) :=
  (portNormalPairLinearEquiv a).toContinuousLinearEquiv.trans
    ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans rawToEuclidean)

def portNormalChartGlobal (m : ℕ) (hm : 0<m) (a : Fin 4) :
    OpenPartialHomeomorph Plane (EuclideanSpace ℝ (Fin 2)) :=
  (endPlaneDiffeomorph m hm a).symm.toHomeomorph.toOpenPartialHomeomorph.trans
    (portNormalLinear a).toHomeomorph.toOpenPartialHomeomorph

@[simp] theorem portNormalChartGlobal_apply (m : ℕ) (hm : 0<m) (a : Fin 4) (p : Plane) :
    portNormalChartGlobal m hm a p=portNormalLinear a (endPlaneInverse m hm a p) := rfl

@[simp] theorem portNormalChartGlobal_normal (m : ℕ) (hm : 0<m) (a : Fin 4) (p : Plane) :
    portNormalChartGlobal m hm a p 0=portSignedNormal m hm a p := rfl

@[simp] theorem portNormalChartGlobal_symm_apply (m : ℕ) (hm : 0<m) (a : Fin 4)
    (u : EuclideanSpace ℝ (Fin 2)) :
    (portNormalChartGlobal m hm a).symm u=endPlaneForward m hm a ((portNormalLinear a).symm u) := rfl


theorem portNormalChartGlobal_smooth (m : ℕ) (hm : 0<m) (a : Fin 4) :
    ContDiff ℝ ∞ (portNormalChartGlobal m hm a) :=
  (portNormalLinear a).contDiff.comp (endPlaneInverse_smooth m hm a)

theorem portNormalChartGlobal_symm_smooth (m : ℕ) (hm : 0<m) (a : Fin 4) :
    ContDiff ℝ ∞ (portNormalChartGlobal m hm a).symm :=
  (endPlaneForward_smooth m hm a).comp (portNormalLinear a).symm.contDiff

@[simp] theorem portNormalChartGlobal_source (m : ℕ) (hm : 0<m) (a : Fin 4) :
    (portNormalChartGlobal m hm a).source=univ := by
  simp [portNormalChartGlobal]

/-- Restriction to the real padded support is essential for the inside/outside statement. -/
def portNormalChart (m : ℕ) (hm : 0<m) (a : Fin 4) :
    OpenPartialHomeomorph Plane (EuclideanSpace ℝ (Fin 2)) :=
  (portNormalChartGlobal m hm a).restr (portSupportOpen m hm a)

@[simp] theorem portNormalChart_source (m : ℕ) (hm : 0<m) (a : Fin 4) :
    (portNormalChart m hm a).source=portSupportOpen m hm a := by
  simp only [portNormalChart,OpenPartialHomeomorph.restr_source,
    portNormalChartGlobal_source,(portSupportOpen_isOpen m hm a).interior_eq,univ_inter]

@[simp] theorem portNormalChart_normal (m : ℕ) (hm : 0<m) (a : Fin 4) (p : Plane) :
    portNormalChart m hm a p 0=portSignedNormal m hm a p := rfl

theorem portNormalChart_contDiffOn (m : ℕ) (hm : 0<m) (a : Fin 4) :
    ContDiffOn ℝ ∞ (portNormalChart m hm a) (portNormalChart m hm a).source :=
  (portNormalChartGlobal_smooth m hm a).contDiffOn

theorem portNormalChart_symm_contDiffOn (m : ℕ) (hm : 0<m) (a : Fin 4) :
    ContDiffOn ℝ ∞ (portNormalChart m hm a).symm (portNormalChart m hm a).target :=
  (portNormalChartGlobal_symm_smooth m hm a).contDiffOn

theorem portNormalChart_side (m : ℕ) (hm : 0<m) (a : Fin 4) :
    ∀p∈(portNormalChart m hm a).source,p∈outerPlanarCarrier m hm ↔0≤portNormalChart m hm a p 0 := by
  intro p hp
  rw [portNormalChart_source] at hp
  simpa only [portNormalChart_normal] using portSupportOpen_carrier_iff m hm a p hp

theorem portSignedNormal_pos_iff (m : ℕ) (hm : 0<m) (a : Fin 4) (p : Plane)
    (hp : p∈portSupportOpen m hm a) :
    0<portSignedNormal m hm a p ↔p∈interior (outerPlanarCarrier m hm) := by
  have hs : p∈(portNormalChart m hm a).source:=by rwa [portNormalChart_source]
  simpa only [portNormalChart_normal] using
    (ambientChart_interior_iff _ _ (portNormalChart_side m hm a) p hs).symm

theorem portSignedNormal_zero_iff (m : ℕ) (hm : 0<m) (a : Fin 4) (p : Plane)
    (hp : p∈portSupportOpen m hm a) :
    portSignedNormal m hm a p=0 ↔p∈frontier (outerPlanarCarrier m hm) := by
  have hs : p∈(portNormalChart m hm a).source:=by rwa [portNormalChart_source]
  simpa only [portNormalChart_normal] using
    (ambientChart_frontier_iff _ _ (portNormalChart_side m hm a) p hs).symm

theorem portSignedNormal_regular (m : ℕ) (hm : 0<m) (a : Fin 4) (p : Plane) :
    fderiv ℝ (portSignedNormal m hm a) p≠0 := by
  have heq : portSignedNormal m hm a=(fun q : Plane=>portNormalChartGlobal m hm a q 0) := rfl
  rw [heq]
  exact ambientChart_normal_fderiv_nonzero _
    (portNormalChartGlobal_smooth m hm a).contDiffOn
    (portNormalChartGlobal_symm_smooth m hm a).contDiffOn p (by simp)

/-- Actual function sign/axis data plus its proved regularity yield the same positive ray.
These generic premises are discharged by completedBoundaryNormal, not imported as a family record. -/
theorem ambientChart_positive_covector_of_function (S : Set Plane)
    (κ : OpenPartialHomeomorph Plane (EuclideanSpace ℝ (Fin 2)))
    (hκ : ContDiffOn ℝ ∞ κ κ.source) (hκi : ContDiffOn ℝ ∞ κ.symm κ.target)
    (hside : ∀q∈κ.source,q∈S ↔0≤κ q 0)
    (g : Plane→ℝ) (hg : ContDiff ℝ ∞ g)
    (hgz : ∀q∈frontier S,g q=0) (hgp : ∀q∈interior S,0<g q)
    (p : Plane) (hp : p∈frontier S) (hsrc : p∈κ.source) (hreg : fderiv ℝ g p≠0) :
    ∃ a : ℝ,0<a ∧ fderiv ℝ g p=a • fderiv ℝ (fun q : Plane=>κ q 0) p := by
  let x:=κ p
  let G : EuclideanSpace ℝ (Fin 2)→ℝ:=g ∘ κ.symm
  have hx : x∈κ.target:=κ.map_source hsrc
  have hx0 : x 0=0:=(ambientChart_frontier_iff S κ hside p hsrc).mp hp
  have hdi:=(hκi x hx).contDiffAt (κ.open_target.mem_nhds hx)
  have hdk:=(hκ p hsrc).contDiffAt (κ.open_source.mem_nhds hsrc)
  have hb : κ.symm x=p:=κ.left_inv hsrc
  have hgd : DifferentiableAt ℝ g (κ.symm x) :=by
    rw [hb]
    exact hg.differentiable (by simp) p
  have hcomp:=hgd.hasFDerivAt.comp x (hdi.differentiableAt (by simp)).hasFDerivAt
  have hGF : fderiv ℝ G x=(fderiv ℝ g p).comp (fderiv ℝ κ.symm x) := by
    simpa only [hb] using hcomp.fderiv
  have hleft:=(ambientChart_fderiv_left_inverse κ hκ hκi p hsrc)
  have hGreg : fderiv ℝ G x≠0 := by
    intro hz
    have he:=congrArg (fun L=>L.comp (fderiv ℝ κ p)) hGF
    rw [hz,ContinuousLinearMap.zero_comp,ContinuousLinearMap.comp_assoc,hleft,
      ContinuousLinearMap.comp_id] at he
    exact hreg he.symm
  have haxis : ∀u∈κ.target,u 0=0 →G u=0 := by
    intro u hu h0
    exact hgz _ ((ambientChart_frontier_iff S κ hside _ (κ.map_target hu)).mpr
      (by rw [κ.right_inv hu];exact h0))
  have hpos : ∀u∈κ.target,0<u 0 →0<G u := by
    intro u hu h0
    exact hgp _ ((ambientChart_interior_iff S κ hside _ (κ.map_target hu)).mpr
      (by rw [κ.right_inv hu];exact h0))
  obtain ⟨a,ha,he⟩:=positive_normal_covector_of_axis_side G κ.target κ.open_target x hx hx0
    hcomp.differentiableAt haxis hpos hGreg
  have hn : fderiv ℝ (fun q : Plane=>κ q 0) p=boundaryNormalCoordinate.comp (fderiv ℝ κ p) := by
    simpa only [Function.comp_def,boundaryNormalCoordinate_apply] using
      (boundaryNormalCoordinate.hasFDerivAt.comp p (hdk.differentiableAt (by simp)).hasFDerivAt).fderiv
  refine ⟨a,ha,?_⟩
  calc
    fderiv ℝ g p=((fderiv ℝ g p).comp (fderiv ℝ κ.symm x)).comp (fderiv ℝ κ p) := by
      rw [ContinuousLinearMap.comp_assoc,hleft,ContinuousLinearMap.comp_id]
    _=(fderiv ℝ G x).comp (fderiv ℝ κ p) := by rw [hGF]
    _=a • fderiv ℝ (fun q : Plane=>κ q 0) p := by
      rw [he,hn]
      ext v
      simp only [ContinuousLinearMap.comp_apply,smul_apply]

theorem completedBoundaryNormal_port_positive_covector (m : ℕ) (hm : 0<m) (a : Fin 4)
    (p : Plane) (hp : p∈frontier (outerPlanarCarrier m hm)) (hU : p∈portSupportOpen m hm a) :
    ∃ c : ℝ,0<c ∧ fderiv ℝ (completedBoundaryNormal m hm) p=
      c • fderiv ℝ (portSignedNormal m hm a) p := by
  have hs : p∈(portNormalChart m hm a).source:=by rwa [portNormalChart_source]
  exact ambientChart_positive_covector_of_function _ _
    (portNormalChart_contDiffOn m hm a) (portNormalChart_symm_contDiffOn m hm a)
    (portNormalChart_side m hm a) _ (completedBoundaryNormal_smooth m hm)
    (fun q hq=>completedBoundaryNormal_frontier_zero m hm q hq)
    (fun q hq=>completedBoundaryNormal_pos m hm q hq) p hp hs
    (completedBoundaryNormal_regular m hm p hp)


/-- Other cutoffs vanish on the WHOLE padded port; this is a literal all-pair consequence. -/
theorem portPriorityCutoff_other_zero (m : ℕ) (hm : 0<m) (a b : Fin 4)
    (hab : a≠b) (p : Plane) (hp : p∈portSupportOpen m hm a) :
    portPriorityCutoff m hm b p=0 := by
  by_contra hn
  have hb:=(portPriorityCutoff_spec m hm b).2.2.1 (subset_closure (mem_support.mpr hn))
  exact Set.disjoint_left.mp (portSupport_pairwise_disjoint m hm a b hab) hp hb

def priorityWeightTotal (m : ℕ) (hm : 0<m) (p : Plane) : ℝ :=
  ∑ a : Fin 4,portPriorityCutoff m hm a p

def priorityWeightedNormal (m : ℕ) (hm : 0<m) (p : Plane) : ℝ :=
  ∑ a : Fin 4,portPriorityCutoff m hm a p*portSignedNormal m hm a p

theorem priorityWeightTotal_smooth (m : ℕ) (hm : 0<m) : ContDiff ℝ ∞ (priorityWeightTotal m hm) := by
  unfold priorityWeightTotal
  apply ContDiff.sum
  intro a _
  exact (portPriorityCutoff_spec m hm a).1

theorem priorityWeightedNormal_smooth (m : ℕ) (hm : 0<m) :
    ContDiff ℝ ∞ (priorityWeightedNormal m hm) := by
  unfold priorityWeightedNormal
  apply ContDiff.sum
  intro a _
  exact (portPriorityCutoff_spec m hm a).1.mul (portSignedNormal_smooth m hm a)

theorem priorityWeightTotal_on_port (m : ℕ) (hm : 0<m) (a : Fin 4) (p : Plane)
    (hp : p∈portSupportOpen m hm a) : priorityWeightTotal m hm p=portPriorityCutoff m hm a p := by
  classical
  unfold priorityWeightTotal
  refine Finset.sum_eq_single a ?_ ?_
  · intro b _ hba
    exact portPriorityCutoff_other_zero m hm a b hba.symm p hp
  · intro ha
    exact False.elim (ha (Finset.mem_univ a))

theorem priorityWeightedNormal_on_port (m : ℕ) (hm : 0<m) (a : Fin 4) (p : Plane)
    (hp : p∈portSupportOpen m hm a) :
    priorityWeightedNormal m hm p=portPriorityCutoff m hm a p*portSignedNormal m hm a p := by
  classical
  unfold priorityWeightedNormal
  refine Finset.sum_eq_single a ?_ ?_
  · intro b _ hba
    rw [portPriorityCutoff_other_zero m hm a b hba.symm p hp,zero_mul]
  · intro ha
    exact False.elim (ha (Finset.mem_univ a))

theorem portPriorityCutoff_zero_of_not_mem (m : ℕ) (hm : 0<m) (a : Fin 4) (p : Plane)
    (hp : p∉portSupportOpen m hm a) : portPriorityCutoff m hm a p=0 :=
  image_eq_zero_of_notMem_tsupport (fun hs=>hp ((portPriorityCutoff_spec m hm a).2.2.1 hs))

theorem priorityWeightTotal_zero_outside (m : ℕ) (hm : 0<m) (p : Plane)
    (hp : ∀a : Fin 4,p∉portSupportOpen m hm a) : priorityWeightTotal m hm p=0 := by
  classical
  unfold priorityWeightTotal
  apply Finset.sum_eq_zero
  intro a _
  exact portPriorityCutoff_zero_of_not_mem m hm a p (hp a)

theorem priorityWeightedNormal_zero_outside (m : ℕ) (hm : 0<m) (p : Plane)
    (hp : ∀a : Fin 4,p∉portSupportOpen m hm a) : priorityWeightedNormal m hm p=0 := by
  classical
  unfold priorityWeightedNormal
  apply Finset.sum_eq_zero
  intro a _
  rw [portPriorityCutoff_zero_of_not_mem m hm a p (hp a),zero_mul]

theorem priorityWeightTotal_bounds (m : ℕ) (hm : 0<m) (p : Plane) :
    priorityWeightTotal m hm p∈Icc (0 : ℝ) 1 := by
  classical
  constructor
  · apply Finset.sum_nonneg
    intro a _
    exact ((portPriorityCutoff_spec m hm a).2.1 p).1
  · by_cases hp : ∃a : Fin 4,p∈portSupportOpen m hm a
    · obtain ⟨a,ha⟩:=hp
      rw [priorityWeightTotal_on_port m hm a p ha]
      exact ((portPriorityCutoff_spec m hm a).2.1 p).2
    · have hnone : ∀a : Fin 4,p∉portSupportOpen m hm a:=fun a ha=>hp ⟨a,ha⟩
      rw [priorityWeightTotal_zero_outside m hm p hnone]
      norm_num

/-- The literal priority modification of the SAME constructed global signed normal. -/
def rawDefiningFunction (m : ℕ) (hm : 0<m) (p : Plane) : ℝ :=
  priorityWeightedNormal m hm p+(1-priorityWeightTotal m hm p)*completedBoundaryNormal m hm p

theorem rawDefiningFunction_smooth (m : ℕ) (hm : 0<m) : ContDiff ℝ ∞ (rawDefiningFunction m hm) :=
  (priorityWeightedNormal_smooth m hm).add
    ((contDiff_const.sub (priorityWeightTotal_smooth m hm)).mul (completedBoundaryNormal_smooth m hm))

theorem rawDefiningFunction_on_port (m : ℕ) (hm : 0<m) (a : Fin 4) (p : Plane)
    (hp : p∈portSupportOpen m hm a) :
    rawDefiningFunction m hm p=portPriorityCutoff m hm a p*portSignedNormal m hm a p+
      (1-portPriorityCutoff m hm a p)*completedBoundaryNormal m hm p := by
  rw [rawDefiningFunction,priorityWeightedNormal_on_port m hm a p hp,
    priorityWeightTotal_on_port m hm a p hp]

theorem rawDefiningFunction_outside (m : ℕ) (hm : 0<m) (p : Plane)
    (hp : ∀a : Fin 4,p∉portSupportOpen m hm a) :
    rawDefiningFunction m hm p=completedBoundaryNormal m hm p := by
  rw [rawDefiningFunction,priorityWeightedNormal_zero_outside m hm p hp,
    priorityWeightTotal_zero_outside m hm p hp]
  ring


theorem rawDefiningFunction_frontier_zero (m : ℕ) (hm : 0<m) (p : Plane)
    (hp : p∈frontier (outerPlanarCarrier m hm)) : rawDefiningFunction m hm p=0 := by
  classical
  by_cases hU : ∃a : Fin 4,p∈portSupportOpen m hm a
  · obtain ⟨a,ha⟩:=hU
    rw [rawDefiningFunction_on_port m hm a p ha,
      (portSignedNormal_zero_iff m hm a p ha).mpr hp,
      completedBoundaryNormal_frontier_zero m hm p hp]
    ring
  · rw [rawDefiningFunction_outside m hm p (fun a ha=>hU ⟨a,ha⟩)]
    exact completedBoundaryNormal_frontier_zero m hm p hp

theorem rawDefiningFunction_pos (m : ℕ) (hm : 0<m) (p : Plane)
    (hp : p∈interior (outerPlanarCarrier m hm)) : 0<rawDefiningFunction m hm p := by
  classical
  by_cases hU : ∃a : Fin 4,p∈portSupportOpen m hm a
  · obtain ⟨a,ha⟩:=hU
    have hb:=(portPriorityCutoff_spec m hm a).2.1 p
    have hν:=(portSignedNormal_pos_iff m hm a p ha).mpr hp
    have hf:=completedBoundaryNormal_pos m hm p hp
    rw [rawDefiningFunction_on_port m hm a p ha]
    by_cases hlt : portPriorityCutoff m hm a p<1
    · have h₁:=mul_nonneg hb.1 hν.le
      have h₂:=mul_pos (sub_pos.mpr hlt) hf
      linarith
    · have he : portPriorityCutoff m hm a p=1:=le_antisymm hb.2 (le_of_not_gt hlt)
      rw [he]
      simpa only [one_mul,sub_self,zero_mul,add_zero] using hν
  · rw [rawDefiningFunction_outside m hm p (fun a ha=>hU ⟨a,ha⟩)]
    exact completedBoundaryNormal_pos m hm p hp

theorem rawDefiningFunction_neg (m : ℕ) (hm : 0<m) (p : Plane)
    (hp : p∉outerPlanarCarrier m hm) : rawDefiningFunction m hm p<0 := by
  classical
  by_cases hU : ∃a : Fin 4,p∈portSupportOpen m hm a
  · obtain ⟨a,ha⟩:=hU
    have hb:=(portPriorityCutoff_spec m hm a).2.1 p
    have hν : portSignedNormal m hm a p<0:=
      lt_of_not_ge (fun hn=>hp ((portSupportOpen_carrier_iff m hm a p ha).mpr hn))
    have hf:=completedBoundaryNormal_neg m hm p hp
    rw [rawDefiningFunction_on_port m hm a p ha]
    by_cases hlt : portPriorityCutoff m hm a p<1
    · have h₁:=mul_nonpos_of_nonneg_of_nonpos hb.1 hν.le
      have h₂:=mul_neg_of_pos_of_neg (sub_pos.mpr hlt) hf
      linarith
    · have he : portPriorityCutoff m hm a p=1:=le_antisymm hb.2 (le_of_not_gt hlt)
      rw [he]
      simpa only [one_mul,sub_self,zero_mul,add_zero] using hν
  · rw [rawDefiningFunction_outside m hm p (fun a ha=>hU ⟨a,ha⟩)]
    exact completedBoundaryNormal_neg m hm p hp

theorem rawDefiningFunction_zero_iff (m : ℕ) (hm : 0<m) (p : Plane) :
    rawDefiningFunction m hm p=0 ↔p∈frontier (outerPlanarCarrier m hm) := by
  constructor
  · intro he
    by_contra hF
    by_cases hmem : p∈outerPlanarCarrier m hm
    · have hi : p∈interior (outerPlanarCarrier m hm) := by
        by_contra hn
        exact hF ((mem_frontier_iff_notMem_interior hmem).mpr hn)
      have hpos:=rawDefiningFunction_pos m hm p hi
      rw [he] at hpos
      exact lt_irrefl _ hpos
    · have hneg:=rawDefiningFunction_neg m hm p hmem
      rw [he] at hneg
      exact lt_irrefl _ hneg
  · exact rawDefiningFunction_frontier_zero m hm p

theorem rawDefiningFunction_pos_iff (m : ℕ) (hm : 0<m) (p : Plane) :
    0<rawDefiningFunction m hm p ↔p∈interior (outerPlanarCarrier m hm) := by
  constructor
  · intro hp
    by_contra hn
    by_cases hmem : p∈outerPlanarCarrier m hm
    · rw [rawDefiningFunction_frontier_zero m hm p
        ((mem_frontier_iff_notMem_interior hmem).mpr hn)] at hp
      exact lt_irrefl _ hp
    · exact (not_lt_of_ge hp.le) (rawDefiningFunction_neg m hm p hmem)
  · exact rawDefiningFunction_pos m hm p

theorem rawDefiningFunction_nonneg_iff (m : ℕ) (hm : 0<m) (p : Plane) :
    0≤rawDefiningFunction m hm p ↔p∈outerPlanarCarrier m hm := by
  constructor
  · intro hp
    by_contra hn
    exact (not_lt_of_ge hp) (rawDefiningFunction_neg m hm p hn)
  · intro hp
    by_cases hi : p∈interior (outerPlanarCarrier m hm)
    · exact (rawDefiningFunction_pos m hm p hi).le
    · rw [rawDefiningFunction_frontier_zero m hm p
        ((mem_frontier_iff_notMem_interior hp).mpr hi)]

/-- ALL full priority patches inherit actual open equality germs, not merely pointwise equality. -/
theorem rawDefiningFunction_priority_germ (m : ℕ) (hm : 0<m) (a : Fin 4) :
    ∃ V : Set Plane,IsOpen V ∧ portPriorityCompact m hm a⊆V ∧ V⊆portSupportOpen m hm a ∧
      EqOn (rawDefiningFunction m hm) (portSignedNormal m hm a) V := by
  obtain ⟨V,hV,hP,hU,hEq⟩:=(portPriorityCutoff_spec m hm a).2.2.2.2
  refine ⟨V,hV,hP,hU,?_⟩
  intro p hp
  rw [rawDefiningFunction_on_port m hm a p (hU hp),hEq hp]
  ring

/-- Fixed explicit compact union for the actual generated raw function. -/
def rawFarCompact (m : ℕ) (hm : 0<m) : Set Plane :=
  outerPlanarCarrier m hm ∪ tsupport (boundaryCompletionCutoff m hm) ∪
    ⋃ a : Fin 4,tsupport (portPriorityCutoff m hm a)

theorem rawFarCompact_isCompact (m : ℕ) (hm : 0<m) : IsCompact (rawFarCompact m hm) := by
  apply IsCompact.union
  · exact (outerPlanarCarrier_isCompact m hm).union (boundaryCompletionCutoff_spec m hm).2.2.1
  · exact isCompact_iUnion (fun a=>(portPriorityCutoff_spec m hm a).2.2.2.1)

theorem rawDefiningFunction_far_eq (m : ℕ) (hm : 0<m) (p : Plane) (hp : p∉rawFarCompact m hm) :
    rawDefiningFunction m hm p=(-1 : ℝ) := by
  have hbase : p∉outerPlanarCarrier m hm ∪ tsupport (boundaryCompletionCutoff m hm) :=
    fun h=>hp (Or.inl h)
  have hψ : ∀a : Fin 4,portPriorityCutoff m hm a p=0 := by
    intro a
    exact image_eq_zero_of_notMem_tsupport (fun h=>hp (Or.inr (mem_iUnion.mpr ⟨a,h⟩)))
  have ht : priorityWeightTotal m hm p=0:=by simp only [priorityWeightTotal,hψ,Finset.sum_const_zero]
  have hN : priorityWeightedNormal m hm p=0:=by
    simp only [priorityWeightedNormal,hψ,zero_mul,Finset.sum_const_zero]
  rw [rawDefiningFunction,ht,hN,completedBoundaryNormal_far_eq m hm p hbase]
  ring

theorem rawDefiningFunction_add_one_hasCompactSupport (m : ℕ) (hm : 0<m) :
    HasCompactSupport (fun p : Plane=>rawDefiningFunction m hm p+1) := by
  have hs : support (fun p : Plane=>rawDefiningFunction m hm p+1)⊆rawFarCompact m hm := by
    intro p hp
    by_contra hn
    have hz : rawDefiningFunction m hm p+1=0:=by rw [rawDefiningFunction_far_eq m hm p hn];norm_num
    exact hp hz
  exact (rawFarCompact_isCompact m hm).of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal hs (rawFarCompact_isCompact m hm).isClosed)


/-- Regularity survives the actual positive-ray convex combination, never merely smallness. -/
theorem rawDefiningFunction_regular (m : ℕ) (hm : 0<m) (p : Plane)
    (hp : p∈frontier (outerPlanarCarrier m hm)) : fderiv ℝ (rawDefiningFunction m hm) p≠0 := by
  classical
  by_cases hU : ∃a : Fin 4,p∈portSupportOpen m hm a
  · obtain ⟨a,ha⟩:=hU
    obtain ⟨c,hc,hcDF⟩:=completedBoundaryNormal_port_positive_covector m hm a p hp ha
    have hψ:=(portPriorityCutoff_spec m hm a).1.differentiable (by simp) p
    have hν:=(portSignedNormal_smooth m hm a).differentiable (by simp) p
    have hf:=(completedBoundaryNormal_smooth m hm).differentiable (by simp) p
    have hν0:=(portSignedNormal_zero_iff m hm a p ha).mpr hp
    have hf0:=completedBoundaryNormal_frontier_zero m hm p hp
    let w:=portPriorityCutoff m hm a p+(1-portPriorityCutoff m hm a p)*c
    have hD : HasFDerivAt
        (fun q : Plane=>portPriorityCutoff m hm a q*portSignedNormal m hm a q+
          (1-portPriorityCutoff m hm a q)*completedBoundaryNormal m hm q)
        (w • fderiv ℝ (portSignedNormal m hm a) p) p := by
      have h:= (hψ.hasFDerivAt.mul hν.hasFDerivAt).add
        (((hasFDerivAt_const (1 : ℝ) p).sub hψ.hasFDerivAt).mul hf.hasFDerivAt)
      convert h using 1
      simp only [Pi.sub_apply,hν0,hf0,hcDF,zero_smul,add_zero,smul_smul,w,add_smul]
    have he : rawDefiningFunction m hm =ᶠ[𝓝 p]
        (fun q : Plane=>portPriorityCutoff m hm a q*portSignedNormal m hm a q+
          (1-portPriorityCutoff m hm a q)*completedBoundaryNormal m hm q) :=
      (portSupportOpen_isOpen m hm a).eventually_mem ha |>.mono
        (fun q hq=>rawDefiningFunction_on_port m hm a q hq)
    have hDF : fderiv ℝ (rawDefiningFunction m hm) p=w • fderiv ℝ (portSignedNormal m hm a) p :=
      (hD.congr_of_eventuallyEq he).fderiv
    have hb:=(portPriorityCutoff_spec m hm a).2.1 p
    have hw : 0<w := by
      dsimp [w]
      by_cases hlt : portPriorityCutoff m hm a p<1
      · have hpos:=mul_pos (sub_pos.mpr hlt) hc
        linarith [hb.1]
      · have hOne : portPriorityCutoff m hm a p=1:=le_antisymm hb.2 (le_of_not_gt hlt)
        rw [hOne]
        norm_num
    rw [hDF]
    exact smul_ne_zero hw.ne' (portSignedNormal_regular m hm a p)
  · have hnone : ∀a : Fin 4,p∉portSupportOpen m hm a:=fun a ha=>hU ⟨a,ha⟩
    have hAll : ∀ᶠ q in 𝓝 p,∀a : Fin 4,portPriorityCutoff m hm a q=0 := by
      apply eventually_all.mpr
      intro a
      have hnot : p∉tsupport (portPriorityCutoff m hm a) :=
        fun h=>hnone a ((portPriorityCutoff_spec m hm a).2.2.1 h)
      exact notMem_tsupport_iff_eventuallyEq.mp hnot
    have he : rawDefiningFunction m hm =ᶠ[𝓝 p] completedBoundaryNormal m hm := by
      filter_upwards [hAll] with q hq
      simp only [rawDefiningFunction,priorityWeightedNormal,priorityWeightTotal,hq,
        zero_mul,Finset.sum_const_zero,sub_zero,one_mul,zero_add]
    rw [he.fderiv_eq]
    exact completedBoundaryNormal_regular m hm p hp

/-- All desired defining properties are proved for ONE actually constructed witness. -/
theorem exists_definingFunction (m : ℕ) (hm : 0<m) :
    ∃ f : Plane→ℝ, ContDiff ℝ ∞ f ∧
      (∀p,0≤f p ↔p∈outerPlanarCarrier m hm) ∧
      (∀p,0<f p ↔p∈interior (outerPlanarCarrier m hm)) ∧
      (∀p,f p=0 ↔p∈frontier (outerPlanarCarrier m hm)) ∧
      (∀p∈frontier (outerPlanarCarrier m hm),fderiv ℝ f p≠0) ∧
      (∀a : Fin 4,∃ V : Set Plane,IsOpen V ∧ portPriorityCompact m hm a⊆V ∧
        V⊆portSupportOpen m hm a ∧ EqOn f (portSignedNormal m hm a) V) ∧
      HasCompactSupport (fun p : Plane=>f p+1) :=
  ⟨rawDefiningFunction m hm,rawDefiningFunction_smooth m hm,
    rawDefiningFunction_nonneg_iff m hm,rawDefiningFunction_pos_iff m hm,
    rawDefiningFunction_zero_iff m hm,rawDefiningFunction_regular m hm,
    rawDefiningFunction_priority_germ m hm,rawDefiningFunction_add_one_hasCompactSupport m hm⟩

def definingFunction (m : ℕ) (hm : 0<m) : Plane→ℝ := (exists_definingFunction m hm).choose

theorem definingFunction_smooth (m : ℕ) (hm : 0<m) : ContDiff ℝ ∞ (definingFunction m hm) :=
  (exists_definingFunction m hm).choose_spec.1

theorem definingFunction_nonneg_iff (m : ℕ) (hm : 0<m) (p : Plane) :
    0≤definingFunction m hm p ↔p∈outerPlanarCarrier m hm :=
  (exists_definingFunction m hm).choose_spec.2.1 p

theorem definingFunction_pos_iff (m : ℕ) (hm : 0<m) (p : Plane) :
    0<definingFunction m hm p ↔p∈interior (outerPlanarCarrier m hm) :=
  (exists_definingFunction m hm).choose_spec.2.2.1 p

theorem definingFunction_zero_iff (m : ℕ) (hm : 0<m) (p : Plane) :
    definingFunction m hm p=0 ↔p∈frontier (outerPlanarCarrier m hm) :=
  (exists_definingFunction m hm).choose_spec.2.2.2.1 p

theorem definingFunction_regular (m : ℕ) (hm : 0<m) (p : Plane)
    (hp : p∈frontier (outerPlanarCarrier m hm)) : fderiv ℝ (definingFunction m hm) p≠0 :=
  (exists_definingFunction m hm).choose_spec.2.2.2.2.1 p hp

theorem definingFunction_priority_germ (m : ℕ) (hm : 0<m) (a : Fin 4) :
    ∃ V : Set Plane,IsOpen V ∧ portPriorityCompact m hm a⊆V ∧ V⊆portSupportOpen m hm a ∧
      EqOn (definingFunction m hm) (portSignedNormal m hm a) V :=
  (exists_definingFunction m hm).choose_spec.2.2.2.2.2.1 a

theorem definingFunction_add_one_hasCompactSupport (m : ℕ) (hm : 0<m) :
    HasCompactSupport (fun p : Plane=>definingFunction m hm p+1) :=
  (exists_definingFunction m hm).choose_spec.2.2.2.2.2.2

def definingFunctionFarSupport (m : ℕ) (hm : 0<m) : Set Plane :=
  tsupport (fun p : Plane=>definingFunction m hm p+1)

theorem definingFunctionFarSupport_isCompact (m : ℕ) (hm : 0<m) :
    IsCompact (definingFunctionFarSupport m hm) := definingFunction_add_one_hasCompactSupport m hm

theorem definingFunction_eq_neg_one_of_not_mem_farSupport (m : ℕ) (hm : 0<m) (p : Plane)
    (hp : p∉definingFunctionFarSupport m hm) : definingFunction m hm p=(-1 : ℝ) := by
  have hz:=image_eq_zero_of_notMem_tsupport hp
  change definingFunction m hm p+1=0 at hz
  linarith

theorem exists_definingFunction_far_radius (m : ℕ) (hm : 0<m) :
    ∃ B : ℝ,0<B ∧ ∀p : Plane,B<‖p‖ →definingFunction m hm p=-1 := by
  obtain ⟨B,hB,hBound⟩:=(definingFunctionFarSupport_isCompact m hm).isBounded.exists_pos_norm_le
  refine ⟨B,hB,?_⟩
  intro p hp
  apply definingFunction_eq_neg_one_of_not_mem_farSupport m hm p
  intro hmem
  exact not_lt_of_ge (hBound p hmem) hp


/-- An explicit norm-based far witness for the SAME selected defining function. -/
def definingFunctionFarRadius (m : ℕ) (hm : 0<m) : ℝ :=
  (exists_definingFunction_far_radius m hm).choose

theorem definingFunctionFarRadius_pos (m : ℕ) (hm : 0<m) : 0<definingFunctionFarRadius m hm :=
  (exists_definingFunction_far_radius m hm).choose_spec.1

theorem definingFunction_far_radius_eq (m : ℕ) (hm : 0<m) (p : Plane)
    (hp : definingFunctionFarRadius m hm<‖p‖) : definingFunction m hm p=-1 :=
  (exists_definingFunction_far_radius m hm).choose_spec.2 p hp

/-- This literal caller witness lies outside Ω, rather than assuming a far property of a weak choice. -/
theorem definingFunction_actual_far_witness (m : ℕ) (hm : 0<m) :
    definingFunction m hm ![definingFunctionFarRadius m hm+1,0]=-1 := by
  apply definingFunction_far_radius_eq m hm
  have hn:=norm_le_pi_norm (![definingFunctionFarRadius m hm+1,0] : Plane) (0 : Fin 2)
  have hB:=definingFunctionFarRadius_pos m hm
  simp only [Matrix.cons_val_zero,Real.norm_eq_abs,abs_of_pos (by linarith : 0<definingFunctionFarRadius m hm+1)] at hn
  linarith

/-- Literal ambient carrier of the negative bowl; projection is the frozen common projection. -/
def negativeBowlSet (m : ℕ) (hm : 0<m) : Set Space :=
  {w | w 2≤0 ∧(w 2)^2=definingFunction m hm (PlanarLift.projection w)}

abbrev Bowl (m : ℕ) (hm : 0<m) := ↥(negativeBowlSet m hm)

/-- The global negative square-root graph is used only for topology at its boundary. -/
def negativeBowlLift (m : ℕ) (hm : 0<m) (p : Plane) : Space :=
  ![p 0,p 1,-Real.sqrt (definingFunction m hm p)]

@[simp] theorem projection_negativeBowlLift (m : ℕ) (hm : 0<m) (p : Plane) :
    PlanarLift.projection (negativeBowlLift m hm p)=p := by
  ext i
  fin_cases i <;> rfl

@[simp] theorem negativeBowlLift_height (m : ℕ) (hm : 0<m) (p : Plane) :
    negativeBowlLift m hm p 2=-Real.sqrt (definingFunction m hm p) := rfl

theorem negativeBowlLift_mem (m : ℕ) (hm : 0<m) (p : Plane)
    (hp : p∈outerPlanarCarrier m hm) : negativeBowlLift m hm p∈negativeBowlSet m hm := by
  refine ⟨neg_nonpos.mpr (Real.sqrt_nonneg _),?_⟩
  rw [projection_negativeBowlLift,negativeBowlLift_height,neg_sq]
  exact Real.sq_sqrt ((definingFunction_nonneg_iff m hm p).mpr hp)

/-- Every actual bowl point projects into the SAME actual planar carrier. -/
theorem negativeBowl_projection_mem (m : ℕ) (hm : 0<m) (w : Space)
    (hw : w∈negativeBowlSet m hm) : PlanarLift.projection w∈outerPlanarCarrier m hm :=
  (definingFunction_nonneg_iff m hm _).mp (hw.2 ▸ sq_nonneg (w 2))

/-- An actual bowl point is exactly the negative graph over its projected point. -/
theorem negativeBowlLift_projection (m : ℕ) (hm : 0<m) (w : Space)
    (hw : w∈negativeBowlSet m hm) : negativeBowlLift m hm (PlanarLift.projection w)=w := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · change -Real.sqrt (definingFunction m hm (PlanarLift.projection w))=w 2
    rw [←hw.2,Real.sqrt_sq_eq_abs,abs_of_nonpos hw.1,neg_neg]

theorem negativeBowlLift_continuous (m : ℕ) (hm : 0<m) : Continuous (negativeBowlLift m hm) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_apply 0
  · exact continuous_apply 1
  · exact (Real.continuous_sqrt.comp (definingFunction_smooth m hm).continuous).neg

theorem negativeBowlSet_isClosed (m : ℕ) (hm : 0<m) : IsClosed (negativeBowlSet m hm) :=
  (isClosed_le (continuous_apply (2 : Fin 3)) continuous_const).inter
    (isClosed_eq ((continuous_apply (2 : Fin 3)).pow 2)
      ((definingFunction_smooth m hm).continuous.comp PlanarLift.projection.continuous))

def bowlProjection (m : ℕ) (hm : 0<m) (w : Bowl m hm) : Carrier m hm :=
  ⟨PlanarLift.projection (w : Space),negativeBowl_projection_mem m hm _ w.property⟩

def bowlLift (m : ℕ) (hm : 0<m) (p : Carrier m hm) : Bowl m hm :=
  ⟨negativeBowlLift m hm (p : Plane),negativeBowlLift_mem m hm _ p.property⟩

@[simp] theorem bowlProjection_ambient (m : ℕ) (hm : 0<m) (w : Bowl m hm) :
    (bowlProjection m hm w : Plane)=PlanarLift.projection (w : Space) := rfl

@[simp] theorem bowlLift_ambient (m : ℕ) (hm : 0<m) (p : Carrier m hm) :
    (bowlLift m hm p : Space)=negativeBowlLift m hm (p : Plane) := rfl

theorem bowlProjection_continuous (m : ℕ) (hm : 0<m) : Continuous (bowlProjection m hm) :=
  (PlanarLift.projection.continuous.comp continuous_subtype_val).subtype_mk _

theorem bowlLift_continuous (m : ℕ) (hm : 0<m) : Continuous (bowlLift m hm) :=
  ((negativeBowlLift_continuous m hm).comp continuous_subtype_val).subtype_mk _

@[simp] theorem bowlLift_bowlProjection (m : ℕ) (hm : 0<m) (w : Bowl m hm) :
    bowlLift m hm (bowlProjection m hm w)=w :=
  Subtype.ext (negativeBowlLift_projection m hm _ w.property)

@[simp] theorem bowlProjection_bowlLift (m : ℕ) (hm : 0<m) (p : Carrier m hm) :
    bowlProjection m hm (bowlLift m hm p)=p :=
  Subtype.ext (projection_negativeBowlLift m hm _)

/-- Actual projection homeomorphism. No smoothness of its square-root inverse is asserted. -/
def bowlProjectionHomeomorph (m : ℕ) (hm : 0<m) : Bowl m hm≃ₜCarrier m hm where
  toFun:=bowlProjection m hm
  invFun:=bowlLift m hm
  left_inv:=bowlLift_bowlProjection m hm
  right_inv:=bowlProjection_bowlLift m hm
  continuous_toFun:=bowlProjection_continuous m hm
  continuous_invFun:=bowlLift_continuous m hm

theorem negativeBowlSet_eq_graph_image (m : ℕ) (hm : 0<m) :
    negativeBowlSet m hm=negativeBowlLift m hm ''outerPlanarCarrier m hm := by
  ext w
  constructor
  · intro hw
    exact ⟨PlanarLift.projection w,negativeBowl_projection_mem m hm w hw,
      negativeBowlLift_projection m hm w hw⟩
  · rintro ⟨p,hp,rfl⟩
    exact negativeBowlLift_mem m hm p hp

theorem negativeBowlSet_isCompact (m : ℕ) (hm : 0<m) : IsCompact (negativeBowlSet m hm) := by
  rw [negativeBowlSet_eq_graph_image]
  exact (outerPlanarCarrier_isCompact m hm).image (negativeBowlLift_continuous m hm)

theorem bowl_compactSpace (m : ℕ) (hm : 0<m) : CompactSpace (Bowl m hm) :=
  isCompact_iff_compactSpace.mp (negativeBowlSet_isCompact m hm)

theorem bowl_contractibleSpace (m : ℕ) (hm : 0<m) : ContractibleSpace (Bowl m hm) := by
  let :=outerPlanarCarrier_contractible m hm
  exact (bowlProjectionHomeomorph m hm).contractibleSpace

theorem bowlInclusion_isClosedEmbedding (m : ℕ) (hm : 0<m) :
    Topology.IsClosedEmbedding (Subtype.val : Bowl m hm→Space) :=
  (negativeBowlSet_isClosed m hm).isClosedEmbedding_subtypeVal

/-- Height zero detects the entire actual planar frontier, not only selected cap points. -/
theorem bowl_height_zero_iff_frontier (m : ℕ) (hm : 0<m) (w : Bowl m hm) :
    (w : Space) 2=0 ↔(bowlProjection m hm w : Plane)∈frontier (outerPlanarCarrier m hm) := by
  rw [←definingFunction_zero_iff]
  change (w : Space) 2=0 ↔definingFunction m hm (PlanarLift.projection (w : Space))=0
  rw [←w.property.2]
  exact ⟨by intro h;rw [h];norm_num,by intro h;nlinarith⟩

/-- Literal SAME original oriented Circle parameter at the whole bowl edge. -/
def bowlBoundaryCircle (m : ℕ) (hm : 0<m) (z : Circle) : Bowl m hm :=
  bowlLift m hm (carrierBoundaryCircle m hm z)

theorem bowlBoundaryCircle_ambient (m : ℕ) (hm : 0<m) (z : Circle) :
    (bowlBoundaryCircle m hm z : Space)=
      PlanarLift.lift (actualSeifertCircle m hm none) (fun _=>0) z := by
  have hf : definingFunction m hm (actualSeifertCircle m hm none z)=0 :=
    (definingFunction_zero_iff m hm _).mpr (by rw [outerPlanarCarrier_frontier];exact ⟨z,rfl⟩)
  ext i
  fin_cases i
  · rfl
  · rfl
  · change -Real.sqrt (definingFunction m hm (actualSeifertCircle m hm none z))=0
    rw [hf,Real.sqrt_zero,neg_zero]

theorem bowl_height_zero_eq_circle (m : ℕ) (hm : 0<m) :
    {w : Bowl m hm | (w : Space) 2=0}=range (bowlBoundaryCircle m hm) := by
  ext w
  rw [mem_ofPred_eq,bowl_height_zero_iff_frontier,outerPlanarCarrier_frontier]
  constructor
  · rintro ⟨z,hz⟩
    have he : bowlProjection m hm w=carrierBoundaryCircle m hm z:=Subtype.ext hz.symm
    refine ⟨z,?_⟩
    rw [bowlBoundaryCircle,←he,bowlLift_bowlProjection]
  · rintro ⟨z,rfl⟩
    exact ⟨z,congrArg Subtype.val (bowlProjection_bowlLift m hm (carrierBoundaryCircle m hm z)) |>.symm⟩

theorem bowlBoundaryCircle_ambient_smooth (m : ℕ) (hm : 0<m) :
    ContMDiff (𝓡 1) 𝓘(ℝ,Space) ∞ (fun z : Circle=>(bowlBoundaryCircle m hm z : Space)) := by
  have he : (fun z : Circle=>(bowlBoundaryCircle m hm z : Space))=
      PlanarLift.lift (actualSeifertCircle m hm none) (fun _=>0) := by
    funext z
    exact bowlBoundaryCircle_ambient m hm z
  rw [he]
  exact PlanarLift.lift_contMDiff (actualSeifertCircle_isSmoothEmbedding m hm none).contMDiff contMDiff_const


/-- Genuine product-to-Euclidean adapter; raw Pi max norm is not identified with Euclidean norm. -/
def bowlPairCoordinates : (ℝ×ℝ)≃L[ℝ]EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans rawToEuclidean

@[simp] theorem bowlPairCoordinates_zero (q : ℝ×ℝ) : bowlPairCoordinates q 0=q.1 := rfl
@[simp] theorem bowlPairCoordinates_one (q : ℝ×ℝ) : bowlPairCoordinates q 1=q.2 := rfl

/-- Actual nonzero first-coordinate rescaling, used only to construct an invertible derivative. -/
def firstScalePair (c : ℝ) (hc : c≠0) : (ℝ×ℝ)≃ₗ[ℝ](ℝ×ℝ) where
  toFun q:=(c*q.1,q.2)
  invFun q:=(q.1/c,q.2)
  left_inv q:=by
    apply Prod.ext
    · exact mul_div_cancel_left₀ q.1 hc
    · rfl
  right_inv q:=by
    apply Prod.ext
    · exact mul_div_cancel₀ q.1 hc
    · rfl
  map_add' q v:=by
    apply Prod.ext <;> simp [mul_add]
  map_smul' a q:=by
    apply Prod.ext <;> simp [smul_eq_mul,mul_left_comm]

def firstScaleEuclidean (c : ℝ) (hc : c≠0) :
    EuclideanSpace ℝ (Fin 2)≃L[ℝ]EuclideanSpace ℝ (Fin 2) :=
  bowlPairCoordinates.symm.trans ((firstScalePair c hc).toContinuousLinearEquiv.trans bowlPairCoordinates)

@[simp] theorem firstScaleEuclidean_zero (c : ℝ) (hc : c≠0) (u : EuclideanSpace ℝ (Fin 2)) :
    firstScaleEuclidean c hc u 0=c*u 0 := rfl
@[simp] theorem firstScaleEuclidean_one (c : ℝ) (hc : c≠0) (u : EuclideanSpace ℝ (Fin 2)) :
    firstScaleEuclidean c hc u 1=u 1 := rfl

/-- The TRUE ambient-chart inverse identities give actual derivative bijectivity. -/
theorem ambientChart_fderiv_bijective
    (κ : OpenPartialHomeomorph Plane (EuclideanSpace ℝ (Fin 2)))
    (hκ : ContDiffOn ℝ ∞ κ κ.source) (hκi : ContDiffOn ℝ ∞ κ.symm κ.target)
    (p : Plane) (hp : p∈κ.source) : Bijective (fderiv ℝ κ p) := by
  have hL:=ambientChart_fderiv_left_inverse κ hκ hκi p hp
  have hR:=ambientChart_fderiv_right_inverse κ hκ hκi p hp
  constructor
  · intro v w hvw
    have hv:=congrArg (fun L : Plane→L[ℝ]Plane=>L v) hL
    have hw:=congrArg (fun L : Plane→L[ℝ]Plane=>L w) hL
    change fderiv ℝ κ.symm (κ p) (fderiv ℝ κ p v)=v at hv
    change fderiv ℝ κ.symm (κ p) (fderiv ℝ κ p w)=w at hw
    rw [hvw] at hv
    exact hv.symm.trans hw
  · intro u
    refine ⟨fderiv ℝ κ.symm (κ p) u,?_⟩
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 2)→L[ℝ]EuclideanSpace ℝ (Fin 2)=>L u) hR

def ambientChartDerivativeEquiv
    (κ : OpenPartialHomeomorph Plane (EuclideanSpace ℝ (Fin 2)))
    (hκ : ContDiffOn ℝ ∞ κ κ.source) (hκi : ContDiffOn ℝ ∞ κ.symm κ.target)
    (p : Plane) (hp : p∈κ.source) : Plane≃L[ℝ]EuclideanSpace ℝ (Fin 2) :=
  (LinearEquiv.ofBijective (fderiv ℝ κ p).toLinearMap
    (ambientChart_fderiv_bijective κ hκ hκi p hp)).toContinuousLinearEquiv

@[simp] theorem ambientChartDerivativeEquiv_toContinuousLinearMap
    (κ : OpenPartialHomeomorph Plane (EuclideanSpace ℝ (Fin 2)))
    (hκ : ContDiffOn ℝ ∞ κ κ.source) (hκi : ContDiffOn ℝ ∞ κ.symm κ.target)
    (p : Plane) (hp : p∈κ.source) :
    (ambientChartDerivativeEquiv κ hκ hκi p hp : Plane→L[ℝ]EuclideanSpace ℝ (Fin 2))=fderiv ℝ κ p := by
  ext v
  rfl

/-- Scalar second Euclidean coordinate, with the actual raw/Euclidean CL adapter. -/
def bowlTangentCoordinate : EuclideanSpace ℝ (Fin 2)→L[ℝ]ℝ :=
  (ContinuousLinearMap.proj (1 : Fin 2)).comp rawToEuclidean.symm.toContinuousLinearMap

@[simp] theorem bowlTangentCoordinate_apply (u : EuclideanSpace ℝ (Fin 2)) :
    bowlTangentCoordinate u=u 1 := rfl

/-- A fixed linear covector at the actual boundary point. It is NOT asserted to equal the original clock. -/
def bowlBoundaryTangent (m : ℕ) (hm : 0<m) (z : Circle) : Plane→L[ℝ]ℝ :=
  bowlTangentCoordinate.comp (fderiv ℝ (inwardBoundaryAmbientChart m hm z)
    (actualSeifertCircle m hm none z))

/-- A globally smooth map whose first coordinate is literally the selected f. -/
def bowlDefiningCoordinates (m : ℕ) (hm : 0<m) (z : Circle) (q : Plane) :
    EuclideanSpace ℝ (Fin 2) :=
  bowlPairCoordinates (definingFunction m hm q,bowlBoundaryTangent m hm z q)

@[simp] theorem bowlDefiningCoordinates_normal (m : ℕ) (hm : 0<m) (z : Circle) (q : Plane) :
    bowlDefiningCoordinates m hm z q 0=definingFunction m hm q := rfl
@[simp] theorem bowlDefiningCoordinates_tangent (m : ℕ) (hm : 0<m) (z : Circle) (q : Plane) :
    bowlDefiningCoordinates m hm z q 1=bowlBoundaryTangent m hm z q := rfl

theorem bowlDefiningCoordinates_smooth (m : ℕ) (hm : 0<m) (z : Circle) :
    ContDiff ℝ ∞ (bowlDefiningCoordinates m hm z) :=
  bowlPairCoordinates.contDiff.comp ((definingFunction_smooth m hm).prodMk
    (bowlBoundaryTangent m hm z).contDiff)

/-- Actual two-sided C∞ IFT chart, built from the actual positive normal ray and fixed tangent.
There is no assumed inverse, no desired chart field, and no finite-order/common-neighborhood inference. -/
theorem exists_bowlDefiningChart (m : ℕ) (hm : 0<m) (z : Circle) :
    ∃ e : OpenPartialHomeomorph Plane (EuclideanSpace ℝ (Fin 2)),
      (∀q,e q=bowlDefiningCoordinates m hm z q) ∧
      actualSeifertCircle m hm none z∈e.source ∧
      ContDiffOn ℝ ∞ e e.source ∧ContDiffOn ℝ ∞ e.symm e.target := by
  let κ:=inwardBoundaryAmbientChart m hm z
  let p:=actualSeifertCircle m hm none z
  have hs : p∈κ.source:=(inwardBoundaryAmbientChart_spec m hm z).1
  have hκ : ContDiffOn ℝ ∞ κ κ.source:=(inwardBoundaryAmbientChart_spec m hm z).2.2.1
  have hκi : ContDiffOn ℝ ∞ κ.symm κ.target:=(inwardBoundaryAmbientChart_spec m hm z).2.2.2.1
  have hp : p∈frontier (outerPlanarCarrier m hm) := by
    rw [outerPlanarCarrier_frontier]
    exact ⟨z,rfl⟩
  obtain ⟨c,hc,hcDF⟩:=ambientChart_positive_covector_of_function _ κ hκ hκi
    (inwardBoundaryAmbientChart_spec m hm z).2.2.2.2 (definingFunction m hm)
    (definingFunction_smooth m hm) (fun q hq=>(definingFunction_zero_iff m hm q).mpr hq)
    (fun q hq=>(definingFunction_pos_iff m hm q).mpr hq) p hp hs (definingFunction_regular m hm p hp)
  let D:=ambientChartDerivativeEquiv κ hκ hκi p hs
  let L:=D.trans (firstScaleEuclidean c hc.ne')
  have hnormal : fderiv ℝ (fun q : Plane=>κ q 0) p=
      boundaryNormalCoordinate.comp (fderiv ℝ κ p) := by
    have hd:=((hκ p hs).contDiffAt (κ.open_source.mem_nhds hs)).differentiableAt (by simp)
    simpa only [Function.comp_def,boundaryNormalCoordinate_apply] using
      (boundaryNormalCoordinate.hasFDerivAt.comp p hd.hasFDerivAt).fderiv
  have hEq : bowlPairCoordinates.toContinuousLinearMap.comp
      ((fderiv ℝ (definingFunction m hm) p).prod (bowlBoundaryTangent m hm z))=
      (L : Plane→L[ℝ]EuclideanSpace ℝ (Fin 2)) := by
    ext v i
    fin_cases i
    · change fderiv ℝ (definingFunction m hm) p v=c*(fderiv ℝ κ p v) 0
      rw [hcDF,hnormal]
      rfl
    · rfl
  have hD : HasFDerivAt (bowlDefiningCoordinates m hm z) (L : Plane→L[ℝ]EuclideanSpace ℝ (Fin 2)) p := by
    have hcomp:=bowlPairCoordinates.hasFDerivAt.comp p
      (((definingFunction_smooth m hm).differentiable (by simp) p).hasFDerivAt.prodMk
        (bowlBoundaryTangent m hm z).hasFDerivAt)
    convert hcomp using 1
    · rfl
    · exact hEq.symm
  exact exists_smooth_inverse_chart (bowlDefiningCoordinates_smooth m hm z) L hD

def bowlDefiningChart (m : ℕ) (hm : 0<m) (z : Circle) :
    OpenPartialHomeomorph Plane (EuclideanSpace ℝ (Fin 2)) := (exists_bowlDefiningChart m hm z).choose

theorem bowlDefiningChart_spec (m : ℕ) (hm : 0<m) (z : Circle) :
    (∀q,bowlDefiningChart m hm z q=bowlDefiningCoordinates m hm z q) ∧
      actualSeifertCircle m hm none z∈(bowlDefiningChart m hm z).source ∧
      ContDiffOn ℝ ∞ (bowlDefiningChart m hm z) (bowlDefiningChart m hm z).source ∧
      ContDiffOn ℝ ∞ (bowlDefiningChart m hm z).symm (bowlDefiningChart m hm z).target :=
  (exists_bowlDefiningChart m hm z).choose_spec

@[simp] theorem bowlDefiningChart_normal (m : ℕ) (hm : 0<m) (z : Circle) (q : Plane) :
    bowlDefiningChart m hm z q 0=definingFunction m hm q := by
  rw [(bowlDefiningChart_spec m hm z).1]
  rfl
@[simp] theorem bowlDefiningChart_tangent (m : ℕ) (hm : 0<m) (z : Circle) (q : Plane) :
    bowlDefiningChart m hm z q 1=bowlBoundaryTangent m hm z q := by
  rw [(bowlDefiningChart_spec m hm z).1]
  rfl


/-- Polynomial normal squaring; this is smooth on the WHOLE Euclidean coordinate space. -/
def bowlNormalSquare (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  bowlPairCoordinates ((u 0)^2,u 1)

@[simp] theorem bowlNormalSquare_zero (u : EuclideanSpace ℝ (Fin 2)) : bowlNormalSquare u 0=(u 0)^2 := rfl
@[simp] theorem bowlNormalSquare_one (u : EuclideanSpace ℝ (Fin 2)) : bowlNormalSquare u 1=u 1 := rfl

theorem bowlNormalSquare_smooth : ContDiff ℝ ∞ bowlNormalSquare :=
  bowlPairCoordinates.contDiff.comp ((boundaryNormalCoordinate.contDiff.pow 2).prodMk bowlTangentCoordinate.contDiff)

/-- Actual ambient normal-first boundary coordinate map, a genuine CL map. -/
def bowlBoundaryRawForward (m : ℕ) (hm : 0<m) (z : Circle) : Space→L[ℝ]EuclideanSpace ℝ (Fin 2) :=
  bowlPairCoordinates.toContinuousLinearMap.comp
    ((-ContinuousLinearMap.proj (2 : Fin 3)).prod
      ((bowlBoundaryTangent m hm z).comp PlanarLift.projection))

@[simp] theorem bowlBoundaryRawForward_zero (m : ℕ) (hm : 0<m) (z : Circle) (w : Space) :
    bowlBoundaryRawForward m hm z w 0=-w 2 := rfl
@[simp] theorem bowlBoundaryRawForward_one (m : ℕ) (hm : 0<m) (z : Circle) (w : Space) :
    bowlBoundaryRawForward m hm z w 1=bowlBoundaryTangent m hm z (PlanarLift.projection w) := rfl

/-- Literal inverse extension on its TRUE open coordinate domain; no square root occurs here. -/
def bowlBoundaryRawInverse (m : ℕ) (hm : 0<m) (z : Circle)
    (u : EuclideanSpace ℝ (Fin 2)) : Space :=
  let p:=(bowlDefiningChart m hm z).symm (bowlNormalSquare u)
  ![p 0,p 1,-u 0]

@[simp] theorem projection_bowlBoundaryRawInverse (m : ℕ) (hm : 0<m) (z : Circle)
    (u : EuclideanSpace ℝ (Fin 2)) :
    PlanarLift.projection (bowlBoundaryRawInverse m hm z u)=
      (bowlDefiningChart m hm z).symm (bowlNormalSquare u) := by
  ext i
  fin_cases i <;> rfl

@[simp] theorem bowlBoundaryRawInverse_height (m : ℕ) (hm : 0<m) (z : Circle)
    (u : EuclideanSpace ℝ (Fin 2)) : bowlBoundaryRawInverse m hm z u 2=-u 0 := rfl

def bowlBoundaryCoordinateOpen (m : ℕ) (hm : 0<m) (z : Circle) : Set (EuclideanSpace ℝ (Fin 2)) :=
  bowlNormalSquare ⁻¹'(bowlDefiningChart m hm z).target

theorem bowlBoundaryCoordinateOpen_isOpen (m : ℕ) (hm : 0<m) (z : Circle) :
    IsOpen (bowlBoundaryCoordinateOpen m hm z) :=
  (bowlDefiningChart m hm z).open_target.preimage bowlNormalSquare_smooth.continuous

theorem bowlBoundaryRawInverse_contDiffOn (m : ℕ) (hm : 0<m) (z : Circle) :
    ContDiffOn ℝ ∞ (bowlBoundaryRawInverse m hm z) (bowlBoundaryCoordinateOpen m hm z) := by
  have hP : ContDiffOn ℝ ∞
      (fun u : EuclideanSpace ℝ (Fin 2)=>(bowlDefiningChart m hm z).symm (bowlNormalSquare u))
      (bowlBoundaryCoordinateOpen m hm z) :=
    (bowlDefiningChart_spec m hm z).2.2.2.comp bowlNormalSquare_smooth.contDiffOn (fun _ hu=>hu)
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i
  · exact (ContinuousLinearMap.proj (0 : Fin 2)).contDiff.comp_contDiffOn hP
  · exact (ContinuousLinearMap.proj (1 : Fin 2)).contDiff.comp_contDiffOn hP
  · exact boundaryNormalCoordinate.contDiff.neg.contDiffOn

theorem bowlBoundaryRawInverse_mem (m : ℕ) (hm : 0<m) (z : Circle)
    (u : EuclideanSpace ℝ (Fin 2)) (hu : u∈bowlBoundaryCoordinateOpen m hm z) (h0 : 0≤u 0) :
    bowlBoundaryRawInverse m hm z u∈negativeBowlSet m hm := by
  have he:=congrArg (fun v : EuclideanSpace ℝ (Fin 2)=>v 0) ((bowlDefiningChart m hm z).right_inv hu)
  simp only [bowlDefiningChart_normal,bowlNormalSquare_zero] at he
  refine ⟨neg_nonpos.mpr h0,?_⟩
  rw [bowlBoundaryRawInverse_height,projection_bowlBoundaryRawInverse,neg_sq]
  exact he.symm

theorem bowlBoundaryRawForward_inverse (m : ℕ) (hm : 0<m) (z : Circle)
    (u : EuclideanSpace ℝ (Fin 2)) (hu : u∈bowlBoundaryCoordinateOpen m hm z) :
    bowlBoundaryRawForward m hm z (bowlBoundaryRawInverse m hm z u)=u := by
  have he:=congrArg (fun v : EuclideanSpace ℝ (Fin 2)=>v 1) ((bowlDefiningChart m hm z).right_inv hu)
  simp only [bowlDefiningChart_tangent,bowlNormalSquare_one] at he
  ext i
  fin_cases i
  · change -(-u 0)=u 0
    exact neg_neg _
  · change bowlBoundaryTangent m hm z (PlanarLift.projection (bowlBoundaryRawInverse m hm z u))=u 1
    rw [projection_bowlBoundaryRawInverse]
    exact he

theorem bowlNormalSquare_forward (m : ℕ) (hm : 0<m) (z : Circle) (w : Bowl m hm) :
    bowlNormalSquare (bowlBoundaryRawForward m hm z (w : Space))=
      bowlDefiningChart m hm z (PlanarLift.projection (w : Space)) := by
  ext i
  fin_cases i
  · change (-((w : Space) 2))^2=bowlDefiningChart m hm z (PlanarLift.projection (w : Space)) 0
    rw [neg_sq,bowlDefiningChart_normal]
    exact w.property.2
  · change bowlBoundaryTangent m hm z (PlanarLift.projection (w : Space))=
      bowlDefiningChart m hm z (PlanarLift.projection (w : Space)) 1
    rw [bowlDefiningChart_tangent]

theorem bowlBoundaryRawInverse_forward (m : ℕ) (hm : 0<m) (z : Circle) (w : Bowl m hm)
    (hw : PlanarLift.projection (w : Space)∈(bowlDefiningChart m hm z).source) :
    bowlBoundaryRawInverse m hm z (bowlBoundaryRawForward m hm z (w : Space))=(w : Space) := by
  have hP : (bowlDefiningChart m hm z).symm
      (bowlNormalSquare (bowlBoundaryRawForward m hm z (w : Space)))=PlanarLift.projection (w : Space) := by
    rw [bowlNormalSquare_forward]
    exact (bowlDefiningChart m hm z).left_inv hw
  ext i
  fin_cases i
  · change (bowlDefiningChart m hm z).symm
        (bowlNormalSquare (bowlBoundaryRawForward m hm z (w : Space))) 0=(w : Space) 0
    rw [hP]
    rfl
  · change (bowlDefiningChart m hm z).symm
        (bowlNormalSquare (bowlBoundaryRawForward m hm z (w : Space))) 1=(w : Space) 1
    rw [hP]
    rfl
  · change -(-((w : Space) 2))=(w : Space) 2
    exact neg_neg _

/-- The native inverse is the literal raw inverse on the TRUE target and uses one harmless junk base elsewhere. -/
def bowlBoundaryInverse (m : ℕ) (hm : 0<m) (z : Circle) (u : NativeHalfSpace) : Bowl m hm := by
  classical
  exact if hu : (𝓡∂ 2) u∈bowlBoundaryCoordinateOpen m hm z then
    ⟨bowlBoundaryRawInverse m hm z ((𝓡∂ 2) u),bowlBoundaryRawInverse_mem m hm z _ hu u.property⟩
  else bowlLift m hm (carrierBase m hm)

theorem bowlBoundaryInverse_ambient (m : ℕ) (hm : 0<m) (z : Circle) (u : NativeHalfSpace)
    (hu : (𝓡∂ 2) u∈bowlBoundaryCoordinateOpen m hm z) :
    (bowlBoundaryInverse m hm z u : Space)=bowlBoundaryRawInverse m hm z ((𝓡∂ 2) u) := by
  simp only [bowlBoundaryInverse,dite_eq_left hu]

/-- The forward model inverse is used ONLY in its actual halfspace range. -/
theorem bowlBoundaryForward_model (m : ℕ) (hm : 0<m) (z : Circle) (w : Bowl m hm) :
    (𝓡∂ 2) ((𝓡∂ 2).symm (bowlBoundaryRawForward m hm z (w : Space)))=
      bowlBoundaryRawForward m hm z (w : Space) := by
  apply (𝓡∂ 2).right_inv
  rw [range_modelWithCornersEuclideanHalfSpace]
  change 0≤-((w : Space) 2)
  exact neg_nonneg.mpr w.property.1

/-- Genuine native halfspace boundary chart with literal normal ρ=-z, tangent fixed above. -/
def bowlBoundaryChart (m : ℕ) (hm : 0<m) (z : Circle) :
    OpenPartialHomeomorph (Bowl m hm) NativeHalfSpace where
  toFun w:=(𝓡∂ 2).symm (bowlBoundaryRawForward m hm z (w : Space))
  invFun:=bowlBoundaryInverse m hm z
  source:={w : Bowl m hm | PlanarLift.projection (w : Space)∈(bowlDefiningChart m hm z).source}
  target:={u : NativeHalfSpace | (𝓡∂ 2) u∈bowlBoundaryCoordinateOpen m hm z}
  map_source' := by
    intro w hw
    change (𝓡∂ 2) ((𝓡∂ 2).symm (bowlBoundaryRawForward m hm z (w : Space)))∈bowlBoundaryCoordinateOpen m hm z
    rw [bowlBoundaryForward_model]
    change bowlNormalSquare (bowlBoundaryRawForward m hm z (w : Space))∈(bowlDefiningChart m hm z).target
    rw [bowlNormalSquare_forward]
    exact (bowlDefiningChart m hm z).map_source hw
  map_target' := by
    intro u hu
    change PlanarLift.projection (bowlBoundaryInverse m hm z u : Space)∈(bowlDefiningChart m hm z).source
    rw [bowlBoundaryInverse_ambient m hm z u hu,projection_bowlBoundaryRawInverse]
    exact (bowlDefiningChart m hm z).map_target hu
  left_inv' := by
    intro w hw
    apply Subtype.ext
    have hU : (𝓡∂ 2) ((𝓡∂ 2).symm (bowlBoundaryRawForward m hm z (w : Space)))∈
        bowlBoundaryCoordinateOpen m hm z := by
      rw [bowlBoundaryForward_model]
      change bowlNormalSquare (bowlBoundaryRawForward m hm z (w : Space))∈(bowlDefiningChart m hm z).target
      rw [bowlNormalSquare_forward]
      exact (bowlDefiningChart m hm z).map_source hw
    rw [bowlBoundaryInverse_ambient m hm z _ hU,bowlBoundaryForward_model]
    exact bowlBoundaryRawInverse_forward m hm z w hw
  right_inv' := by
    intro u hu
    rw [bowlBoundaryInverse_ambient m hm z u hu,bowlBoundaryRawForward_inverse m hm z _ hu]
    exact (𝓡∂ 2).left_inv u
  open_source:=(bowlDefiningChart m hm z).open_source.preimage
    (PlanarLift.projection.continuous.comp continuous_subtype_val)
  open_target:=(bowlBoundaryCoordinateOpen_isOpen m hm z).preimage (𝓡∂ 2).continuous_toFun
  continuousOn_toFun := by
    have hI : Continuous (𝓡∂ 2).symm:=by fun_prop
    exact (hI.comp ((bowlBoundaryRawForward m hm z).continuous.comp continuous_subtype_val)).continuousOn
  continuousOn_invFun := by
    have hraw : ContinuousOn (fun u : NativeHalfSpace=>bowlBoundaryRawInverse m hm z ((𝓡∂ 2) u))
        {u : NativeHalfSpace | (𝓡∂ 2) u∈bowlBoundaryCoordinateOpen m hm z} :=
      (bowlBoundaryRawInverse_contDiffOn m hm z).continuousOn.comp
        (𝓡∂ 2).continuous_toFun.continuousOn (fun _ hu=>hu)
    have hv : ContinuousOn (fun u : NativeHalfSpace=>(bowlBoundaryInverse m hm z u : Space))
        {u : NativeHalfSpace | (𝓡∂ 2) u∈bowlBoundaryCoordinateOpen m hm z} :=
      hraw.congr (fun u hu=>bowlBoundaryInverse_ambient m hm z u hu)
    exact Topology.IsInducing.subtypeVal.continuousOn_iff.mpr hv

@[simp] theorem bowlBoundaryChart_source (m : ℕ) (hm : 0<m) (z : Circle) :
    (bowlBoundaryChart m hm z).source=
      {w : Bowl m hm | PlanarLift.projection (w : Space)∈(bowlDefiningChart m hm z).source} := rfl
@[simp] theorem bowlBoundaryChart_target (m : ℕ) (hm : 0<m) (z : Circle) :
    (bowlBoundaryChart m hm z).target={u : NativeHalfSpace | (𝓡∂ 2) u∈bowlBoundaryCoordinateOpen m hm z} := rfl

@[simp] theorem bowlBoundaryChart_apply (m : ℕ) (hm : 0<m) (z : Circle) (w : Bowl m hm) :
    bowlBoundaryChart m hm z w=(𝓡∂ 2).symm (bowlBoundaryRawForward m hm z (w : Space)) := rfl

theorem bowlBoundaryChart_symm_ambient (m : ℕ) (hm : 0<m) (z : Circle) (u : NativeHalfSpace)
    (hu : u∈(bowlBoundaryChart m hm z).target) :
    ((bowlBoundaryChart m hm z).symm u : Space)=bowlBoundaryRawInverse m hm z ((𝓡∂ 2) u) :=
  bowlBoundaryInverse_ambient m hm z u hu

theorem bowlBoundaryChart_mem_source (m : ℕ) (hm : 0<m) (z : Circle) :
    bowlBoundaryCircle m hm z∈(bowlBoundaryChart m hm z).source := by
  change (bowlProjection m hm (bowlLift m hm (carrierBoundaryCircle m hm z)) : Plane)∈(bowlDefiningChart m hm z).source
  rw [bowlProjection_bowlLift]
  exact (bowlDefiningChart_spec m hm z).2.1


/-- Actual written inverse is smooth up to the true native boundary by normal squaring. -/
theorem bowlBoundaryChart_symm_ambient_contMDiffOn (m : ℕ) (hm : 0<m) (z : Circle) :
    ContMDiffOn (𝓡∂ 2) 𝓘(ℝ,Space) ∞
      (fun u : NativeHalfSpace=>((bowlBoundaryChart m hm z).symm u : Space))
      (bowlBoundaryChart m hm z).target := by
  have hc : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ,Space) ∞
      (fun u : NativeHalfSpace=>bowlBoundaryRawInverse m hm z ((𝓡∂ 2) u))
      (bowlBoundaryChart m hm z).target :=
    (bowlBoundaryRawInverse_contDiffOn m hm z).contMDiffOn.comp
      (𝓡∂ 2).contMDiff.contMDiffOn (fun _ hu=>hu)
  exact hc.congr (fun u hu=>bowlBoundaryChart_symm_ambient m hm z u hu)

/-- Square-root smoothness is used ONLY where the actual selected f is strictly positive. -/
theorem negativeBowlLift_contDiffOn_interior (m : ℕ) (hm : 0<m) :
    ContDiffOn ℝ ∞ (negativeBowlLift m hm) (interior (outerPlanarCarrier m hm)) := by
  have hsq : ContDiffOn ℝ ∞ (fun p : Plane=>Real.sqrt (definingFunction m hm p))
      (interior (outerPlanarCarrier m hm)) :=
    (definingFunction_smooth m hm).contDiffOn.sqrt
      (fun p hp=>((definingFunction_pos_iff m hm p).mpr hp).ne')
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i
  · exact (ContinuousLinearMap.proj (0 : Fin 2) : Plane→L[ℝ]ℝ).contDiff.contDiffOn
  · exact (ContinuousLinearMap.proj (1 : Fin 2) : Plane→L[ℝ]ℝ).contDiff.contDiffOn
  · exact hsq.neg

/-- Literal transfer of an actual planar INTERIOR chart; its inverse never uses sqrt at f=0. -/
def bowlInteriorChart (m : ℕ) (hm : 0<m) (p : CarrierInterior m hm) :
    OpenPartialHomeomorph (Bowl m hm) NativeHalfSpace :=
  (bowlProjectionHomeomorph m hm).toOpenPartialHomeomorph.trans (carrierNativeChart m hm (Sum.inr p))

@[simp] theorem bowlInteriorChart_source (m : ℕ) (hm : 0<m) (p : CarrierInterior m hm) :
    (bowlInteriorChart m hm p).source=
      {w : Bowl m hm | PlanarLift.projection (w : Space)∈(carrierInteriorAmbientChart m hm p).source} := by
  ext w
  change (w∈univ ∧(bowlProjection m hm w : Plane)∈(carrierInteriorAmbientChart m hm p).source) ↔_
  simp only [mem_univ,true_and,bowlProjection_ambient,mem_ofPred_eq]

@[simp] theorem bowlInteriorChart_target (m : ℕ) (hm : 0<m) (p : CarrierInterior m hm) :
    (bowlInteriorChart m hm p).target=(carrierNativeChart m hm (Sum.inr p)).target := by
  ext u
  change (u∈(carrierNativeChart m hm (Sum.inr p)).target ∧
    (carrierNativeChart m hm (Sum.inr p)).symm u∈univ) ↔_
  simp only [mem_univ,and_true]

@[simp] theorem bowlInteriorChart_apply (m : ℕ) (hm : 0<m) (p : CarrierInterior m hm) (w : Bowl m hm) :
    bowlInteriorChart m hm p w=(𝓡∂ 2).symm
      (carrierInteriorAmbientChart m hm p (PlanarLift.projection (w : Space))) := rfl

/-- Exact actual planar interior-chart inverse, reusing the frozen halfspace restriction theorem. -/
theorem carrierInteriorNativeChart_symm_ambient (m : ℕ) (hm : 0<m) (p : CarrierInterior m hm)
    (u : NativeHalfSpace) (hu : u∈(carrierNativeChart m hm (Sum.inr p)).target) :
    ((carrierNativeChart m hm (Sum.inr p)).symm u : Plane)=
      (carrierInteriorAmbientChart m hm p).symm ((𝓡∂ 2) u) :=
  halfSpaceRestrictedChart_symm_ambient m hm (carrierInteriorAmbientChart m hm p)
    (carrierInteriorAmbientChart_side m hm p) u hu

theorem bowlInteriorChart_symm_ambient (m : ℕ) (hm : 0<m) (p : CarrierInterior m hm)
    (u : NativeHalfSpace) (hu : u∈(bowlInteriorChart m hm p).target) :
    ((bowlInteriorChart m hm p).symm u : Space)=
      negativeBowlLift m hm ((carrierInteriorAmbientChart m hm p).symm ((𝓡∂ 2) u)) := by
  have ht : u∈(carrierNativeChart m hm (Sum.inr p)).target := by rwa [bowlInteriorChart_target] at hu
  change negativeBowlLift m hm ((carrierNativeChart m hm (Sum.inr p)).symm u : Plane)=_
  rw [carrierInteriorNativeChart_symm_ambient m hm p u ht]

theorem bowlInteriorChart_inverse_projection_mem_interior (m : ℕ) (hm : 0<m) (p : CarrierInterior m hm)
    (u : NativeHalfSpace) (hu : u∈(bowlInteriorChart m hm p).target) :
    ((carrierNativeChart m hm (Sum.inr p)).symm u : Plane)∈interior (outerPlanarCarrier m hm) := by
  have ht : u∈(carrierNativeChart m hm (Sum.inr p)).target := by rwa [bowlInteriorChart_target] at hu
  have hs:=(carrierNativeChart m hm (Sum.inr p)).map_target ht
  change ((carrierNativeChart m hm (Sum.inr p)).symm u : Plane)∈
    (carrierInteriorAmbientChart m hm p).source at hs
  exact hs.2.1

theorem bowlInteriorChart_symm_ambient_contMDiffOn (m : ℕ) (hm : 0<m) (p : CarrierInterior m hm) :
    ContMDiffOn (𝓡∂ 2) 𝓘(ℝ,Space) ∞
      (fun u : NativeHalfSpace=>((bowlInteriorChart m hm p).symm u : Space))
      (bowlInteriorChart m hm p).target := by
  have hP : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ,Plane) ∞
      (fun u : NativeHalfSpace=>((carrierNativeChart m hm (Sum.inr p)).symm u : Plane))
      (bowlInteriorChart m hm p).target := by
    rw [bowlInteriorChart_target]
    exact carrierNativeChart_symm_contMDiffOn m hm (Sum.inr p)
  have hraw:=(negativeBowlLift_contDiffOn_interior m hm).contMDiffOn.comp hP
    (fun u hu=>bowlInteriorChart_inverse_projection_mem_interior m hm p u hu)
  apply hraw.congr
  intro u hu
  have ht : u∈(carrierNativeChart m hm (Sum.inr p)).target := by rwa [bowlInteriorChart_target] at hu
  change ((bowlInteriorChart m hm p).symm u : Space)=
    negativeBowlLift m hm ((carrierNativeChart m hm (Sum.inr p)).symm u : Plane)
  rw [bowlInteriorChart_symm_ambient m hm p u hu,carrierInteriorNativeChart_symm_ambient m hm p u ht]

abbrev BowlAtlasIndex (m : ℕ) (hm : 0<m) := Circle⊕CarrierInterior m hm

def bowlNativeChart (m : ℕ) (hm : 0<m) : BowlAtlasIndex m hm→
    OpenPartialHomeomorph (Bowl m hm) NativeHalfSpace :=
  Sum.elim (bowlBoundaryChart m hm) (bowlInteriorChart m hm)

def bowlNativeAmbientForward (m : ℕ) (hm : 0<m) : BowlAtlasIndex m hm→Space→NativeHalfSpace :=
  Sum.elim (fun z w=>(𝓡∂ 2).symm (bowlBoundaryRawForward m hm z w))
    (fun p w=>carrierNativeAmbientForward m hm (Sum.inr p) (PlanarLift.projection w))

def bowlNativeAmbientDomain (m : ℕ) (hm : 0<m) : BowlAtlasIndex m hm→Set Space :=
  Sum.elim (fun z=>{w : Space | 0≤bowlBoundaryRawForward m hm z w 0 ∧
      PlanarLift.projection w∈(bowlDefiningChart m hm z).source})
    (fun p=>PlanarLift.projection ⁻¹'carrierNativeAmbientDomain m hm (Sum.inr p))

theorem bowlNativeChart_source_ambient (m : ℕ) (hm : 0<m) (a : BowlAtlasIndex m hm)
    (w : Bowl m hm) (hw : w∈(bowlNativeChart m hm a).source) :
    (w : Space)∈bowlNativeAmbientDomain m hm a := by
  cases a with
  | inl z=>exact ⟨neg_nonneg.mpr w.property.1,hw⟩
  | inr p=>
      have hs : PlanarLift.projection (w : Space)∈(carrierInteriorAmbientChart m hm p).source := by
        change w∈(bowlInteriorChart m hm p).source at hw
        rwa [bowlInteriorChart_source] at hw
      exact ⟨negativeBowl_projection_mem m hm _ w.property,hs⟩

theorem bowlNativeChart_ambient_formula (m : ℕ) (hm : 0<m) (a : BowlAtlasIndex m hm) (w : Bowl m hm) :
    bowlNativeChart m hm a w=bowlNativeAmbientForward m hm a (w : Space) := by
  cases a <;> rfl

theorem bowlNativeAmbientForward_contMDiffOn (m : ℕ) (hm : 0<m) (a : BowlAtlasIndex m hm) :
    ContMDiffOn 𝓘(ℝ,Space) (𝓡∂ 2) ∞ (bowlNativeAmbientForward m hm a) (bowlNativeAmbientDomain m hm a) := by
  cases a with
  | inl z=>
      apply (𝓡∂ 2).contMDiffOn_symm.comp (bowlBoundaryRawForward m hm z).contMDiff.contMDiffOn
      intro w hw
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact hw.1
  | inr p=>
      exact (carrierNativeAmbientForward_contMDiffOn m hm (Sum.inr p)).comp
        PlanarLift.projection.contMDiff.contMDiffOn (fun _ hw=>hw)

theorem bowlNativeChart_symm_ambient_contMDiffOn (m : ℕ) (hm : 0<m) (a : BowlAtlasIndex m hm) :
    ContMDiffOn (𝓡∂ 2) 𝓘(ℝ,Space) ∞ (fun u : NativeHalfSpace=>((bowlNativeChart m hm a).symm u : Space))
      (bowlNativeChart m hm a).target := by
  cases a with
  | inl z=>exact bowlBoundaryChart_symm_ambient_contMDiffOn m hm z
  | inr p=>exact bowlInteriorChart_symm_ambient_contMDiffOn m hm p

/-- Actual ALL boundary/interior/mixed transitions follow the literal ambient written formulas. -/
theorem bowlNativeChart_transition_contMDiffOn (m : ℕ) (hm : 0<m) (a b : BowlAtlasIndex m hm) :
    ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ((bowlNativeChart m hm a).symm.trans (bowlNativeChart m hm b))
      ((bowlNativeChart m hm a).symm.trans (bowlNativeChart m hm b)).source := by
  apply ((bowlNativeAmbientForward_contMDiffOn m hm b).comp
    ((bowlNativeChart_symm_ambient_contMDiffOn m hm a).mono (fun _ hu=>hu.1))
    (fun u hu=>bowlNativeChart_source_ambient m hm b _ hu.2)).congr
  intro u hu
  exact bowlNativeChart_ambient_formula m hm b _

theorem bowlNativeChart_compatible (m : ℕ) (hm : 0<m) (a b : BowlAtlasIndex m hm) :
    (bowlNativeChart m hm a).symm.trans (bowlNativeChart m hm b)∈contDiffGroupoid ∞ (𝓡∂ 2) := by
  have hf:=bowlNativeChart_transition_contMDiffOn m hm a b
  have hg : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ((bowlNativeChart m hm a).symm.trans (bowlNativeChart m hm b)).symm
      ((bowlNativeChart m hm a).symm.trans (bowlNativeChart m hm b)).target := by
    rw [←OpenPartialHomeomorph.symm_source,OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm]
    exact bowlNativeChart_transition_contMDiffOn m hm b a
  have hmem : (bowlNativeChart m hm a).symm.trans (bowlNativeChart m hm b)∈
      IsManifold.maximalAtlas (𝓡∂ 2) ∞ NativeHalfSpace :=
    (IsManifold.mem_maximalAtlas_iff_contMDiffOn _).mpr ⟨hf,hg⟩
  have he:=(hmem (OpenPartialHomeomorph.refl NativeHalfSpace) (by simp)).2
  simpa only [OpenPartialHomeomorph.refl_symm,OpenPartialHomeomorph.refl_trans] using he

/-- Select from actual interior or the actual SAME boundary parameter, using whole frontier coverage. -/
def bowlSelectedIndex (m : ℕ) (hm : 0<m) (w : Bowl m hm) : BowlAtlasIndex m hm := by
  classical
  exact if hp : (bowlProjection m hm w : Plane)∈interior (outerPlanarCarrier m hm) then
    Sum.inr ⟨bowlProjection m hm w,hp⟩ else
    Sum.inl (carrierBoundaryParameter m hm (bowlProjection m hm w) hp)

theorem bowlSelectedIndex_mem_source (m : ℕ) (hm : 0<m) (w : Bowl m hm) :
    w∈(bowlNativeChart m hm (bowlSelectedIndex m hm w)).source := by
  unfold bowlSelectedIndex
  split
  · change w∈(bowlInteriorChart m hm ⟨bowlProjection m hm w,‹_›⟩).source
    rw [bowlInteriorChart_source]
    exact carrierInteriorAmbientChart_mem_source m hm ⟨bowlProjection m hm w,‹_›⟩
  · let z:=carrierBoundaryParameter m hm (bowlProjection m hm w) ‹_›
    have he : actualSeifertCircle m hm none z=(bowlProjection m hm w : Plane):=
      carrierBoundaryParameter_value m hm _ ‹_›
    change PlanarLift.projection (w : Space)∈(bowlDefiningChart m hm z).source
    change actualSeifertCircle m hm none z=PlanarLift.projection (w : Space) at he
    rw [←he]
    exact (bowlDefiningChart_spec m hm z).2.1

/-- Named actual atlas; no shared or frozen global instance is altered. -/
@[instance_reducible] def bowlChartedSpace (m : ℕ) (hm : 0<m) : ChartedSpace NativeHalfSpace (Bowl m hm) where
  atlas:=range (bowlNativeChart m hm)
  chartAt w:=bowlNativeChart m hm (bowlSelectedIndex m hm w)
  mem_chart_source:=bowlSelectedIndex_mem_source m hm
  chart_mem_atlas w:=⟨bowlSelectedIndex m hm w,rfl⟩
attribute [local instance] bowlChartedSpace

/-- The native smooth manifold WITH boundary is built from actual all-order transitions and full source coverage. -/
theorem bowl_isManifold (m : ℕ) (hm : 0<m) : IsManifold (𝓡∂ 2) ∞ (Bowl m hm) where
  compatible:=by
    intro e e' he he'
    obtain ⟨a,rfl⟩:=he
    obtain ⟨b,rfl⟩:=he'
    exact bowlNativeChart_compatible m hm a b
attribute [local instance] bowl_isManifold

theorem bowlNativeChart_mem_atlas (m : ℕ) (hm : 0<m) (a : BowlAtlasIndex m hm) :
    bowlNativeChart m hm a∈atlas NativeHalfSpace (Bowl m hm) := ⟨a,rfl⟩

/-- Genuine intrinsic inclusion smoothness uses each actual inverse chart, including the boundary. -/
theorem bowlInclusion_contMDiff (m : ℕ) (hm : 0<m) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ,Space) ∞ (Subtype.val : Bowl m hm→Space) := by
  intro w
  let a:=bowlSelectedIndex m hm w
  have hw : w∈(bowlNativeChart m hm a).source:=bowlSelectedIndex_mem_source m hm w
  have hc : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ (bowlNativeChart m hm a) (bowlNativeChart m hm a).source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (bowlNativeChart_mem_atlas m hm a))
  have hcomp : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ,Space) ∞
      ((fun u : NativeHalfSpace=>((bowlNativeChart m hm a).symm u : Space)) ∘bowlNativeChart m hm a)
      (bowlNativeChart m hm a).source :=
    (bowlNativeChart_symm_ambient_contMDiffOn m hm a).comp hc (bowlNativeChart m hm a).mapsTo
  have hloc : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ,Space) ∞ (Subtype.val : Bowl m hm→Space)
      (bowlNativeChart m hm a).source := by
    apply hcomp.congr
    intro v hv
    exact congrArg Subtype.val ((bowlNativeChart m hm a).left_inv hv).symm
  exact hloc.contMDiffAt ((bowlNativeChart m hm a).open_source.mem_nhds hw)


/-- The interior ambient inverse extension is used only on the genuine affine-chart target. -/
def bowlInteriorRawInverse (m : ℕ) (hm : 0<m) (p : CarrierInterior m hm)
    (u : EuclideanSpace ℝ (Fin 2)) : Space :=
  negativeBowlLift m hm ((carrierInteriorAmbientChart m hm p).symm u)

theorem bowlInteriorInverse_mem_interior (m : ℕ) (hm : 0<m) (p : CarrierInterior m hm)
    (u : EuclideanSpace ℝ (Fin 2)) (hu : u∈(carrierInteriorAmbientChart m hm p).target) :
    (carrierInteriorAmbientChart m hm p).symm u∈interior (outerPlanarCarrier m hm) :=
  ((carrierInteriorAmbientChart m hm p).map_target hu).2.1

theorem bowlInteriorRawInverse_contDiffOn (m : ℕ) (hm : 0<m) (p : CarrierInterior m hm) :
    ContDiffOn ℝ ∞ (bowlInteriorRawInverse m hm p) (carrierInteriorAmbientChart m hm p).target :=
  (negativeBowlLift_contDiffOn_interior m hm).comp
    (carrierInteriorAmbientChart_symm_contDiffOn m hm p)
    (fun u hu=>bowlInteriorInverse_mem_interior m hm p u hu)

def bowlInteriorRawForward (m : ℕ) (hm : 0<m) (p : CarrierInterior m hm) (w : Space) :
    EuclideanSpace ℝ (Fin 2) := carrierInteriorHomeomorph (p : Plane) (PlanarLift.projection w)

theorem bowlInteriorRawForward_smooth (m : ℕ) (hm : 0<m) (p : CarrierInterior m hm) :
    ContDiff ℝ ∞ (bowlInteriorRawForward m hm p) := by
  change ContDiff ℝ ∞ (fun w : Space=>rawToEuclidean (PlanarLift.projection w)+
    (carrierPositiveUnit-rawToEuclidean (p : Plane)))
  exact (rawToEuclidean.contDiff.comp PlanarLift.projection.contDiff).add contDiff_const

theorem bowlInteriorRawForward_inverse (m : ℕ) (hm : 0<m) (p : CarrierInterior m hm)
    (u : EuclideanSpace ℝ (Fin 2)) (hu : u∈(carrierInteriorAmbientChart m hm p).target) :
    bowlInteriorRawForward m hm p (bowlInteriorRawInverse m hm p u)=u := by
  change carrierInteriorAmbientChart m hm p
    (PlanarLift.projection (negativeBowlLift m hm ((carrierInteriorAmbientChart m hm p).symm u)))=u
  rw [projection_negativeBowlLift]
  exact (carrierInteriorAmbientChart m hm p).right_inv hu

/-- True raw chart inverse on both interior and boundary charts. -/
def bowlRawInverse (m : ℕ) (hm : 0<m) : BowlAtlasIndex m hm→EuclideanSpace ℝ (Fin 2)→Space :=
  Sum.elim (bowlBoundaryRawInverse m hm) (bowlInteriorRawInverse m hm)

def bowlRawForward (m : ℕ) (hm : 0<m) : BowlAtlasIndex m hm→Space→EuclideanSpace ℝ (Fin 2) :=
  Sum.elim (fun z=>bowlBoundaryRawForward m hm z) (bowlInteriorRawForward m hm)

def bowlCoordinateOpen (m : ℕ) (hm : 0<m) : BowlAtlasIndex m hm→Set (EuclideanSpace ℝ (Fin 2)) :=
  Sum.elim (bowlBoundaryCoordinateOpen m hm) (fun p=>(carrierInteriorAmbientChart m hm p).target)

theorem bowlCoordinateOpen_isOpen (m : ℕ) (hm : 0<m) (a : BowlAtlasIndex m hm) :
    IsOpen (bowlCoordinateOpen m hm a) := by
  cases a with
  | inl z=>exact bowlBoundaryCoordinateOpen_isOpen m hm z
  | inr p=>exact (carrierInteriorAmbientChart m hm p).open_target

theorem bowlRawInverse_contDiffOn (m : ℕ) (hm : 0<m) (a : BowlAtlasIndex m hm) :
    ContDiffOn ℝ ∞ (bowlRawInverse m hm a) (bowlCoordinateOpen m hm a) := by
  cases a with
  | inl z=>exact bowlBoundaryRawInverse_contDiffOn m hm z
  | inr p=>exact bowlInteriorRawInverse_contDiffOn m hm p

theorem bowlRawForward_smooth (m : ℕ) (hm : 0<m) (a : BowlAtlasIndex m hm) :
    ContDiff ℝ ∞ (bowlRawForward m hm a) := by
  cases a with
  | inl z=>exact (bowlBoundaryRawForward m hm z).contDiff
  | inr p=>exact bowlInteriorRawForward_smooth m hm p

theorem bowlRawForward_inverse (m : ℕ) (hm : 0<m) (a : BowlAtlasIndex m hm)
    (u : EuclideanSpace ℝ (Fin 2)) (hu : u∈bowlCoordinateOpen m hm a) :
    bowlRawForward m hm a (bowlRawInverse m hm a u)=u := by
  cases a with
  | inl z=>exact bowlBoundaryRawForward_inverse m hm z u hu
  | inr p=>exact bowlInteriorRawForward_inverse m hm p u hu

/-- The true open chart inverse has rank two, proved from a smooth actual left inverse. -/
theorem bowlRawInverse_fderiv_injective (m : ℕ) (hm : 0<m) (a : BowlAtlasIndex m hm)
    (u : EuclideanSpace ℝ (Fin 2)) (hu : u∈bowlCoordinateOpen m hm a) :
    Injective (fderiv ℝ (bowlRawInverse m hm a) u) := by
  have hg:=((bowlRawInverse_contDiffOn m hm a) u hu).contDiffAt
    ((bowlCoordinateOpen_isOpen m hm a).mem_nhds hu)
  have hf:=(bowlRawForward_smooth m hm a).differentiable (by simp) (bowlRawInverse m hm a u)
  have hcomp:=hf.hasFDerivAt.comp u (hg.differentiableAt (by simp)).hasFDerivAt
  have he : (fun v : EuclideanSpace ℝ (Fin 2)=>v) =ᶠ[𝓝 u]
      bowlRawForward m hm a ∘bowlRawInverse m hm a :=
    ((bowlCoordinateOpen_isOpen m hm a).eventually_mem hu).mono
      (fun v hv=>(bowlRawForward_inverse m hm a v hv).symm)
  have hL:= (hcomp.congr_of_eventuallyEq he).unique (hasFDerivAt_id u)
  intro v w h
  have hv:=congrArg (fun L : EuclideanSpace ℝ (Fin 2)→L[ℝ]EuclideanSpace ℝ (Fin 2)=>L v) hL
  have hw:=congrArg (fun L : EuclideanSpace ℝ (Fin 2)→L[ℝ]EuclideanSpace ℝ (Fin 2)=>L w) hL
  change fderiv ℝ (bowlRawForward m hm a) (bowlRawInverse m hm a u)
    (fderiv ℝ (bowlRawInverse m hm a) u v)=v at hv
  change fderiv ℝ (bowlRawForward m hm a) (bowlRawInverse m hm a u)
    (fderiv ℝ (bowlRawInverse m hm a) u w)=w at hw
  rw [h] at hv
  exact hv.symm.trans hw

/-- The ambient polynomial/positive-interior inverse matches each true native inverse. -/
theorem bowlNativeChart_symm_eq_rawInverse (m : ℕ) (hm : 0<m) (a : BowlAtlasIndex m hm)
    (u : NativeHalfSpace) (hu : u∈(bowlNativeChart m hm a).target) :
    ((bowlNativeChart m hm a).symm u : Space)=bowlRawInverse m hm a ((𝓡∂ 2) u) := by
  cases a with
  | inl z=>exact bowlBoundaryChart_symm_ambient m hm z u hu
  | inr p=>exact bowlInteriorChart_symm_ambient m hm p u hu

theorem bowlNativeChart_target_in_coordinateOpen (m : ℕ) (hm : 0<m) (a : BowlAtlasIndex m hm)
    (u : NativeHalfSpace) (hu : u∈(bowlNativeChart m hm a).target) :
    (𝓡∂ 2) u∈bowlCoordinateOpen m hm a := by
  cases a with
  | inl z=>exact hu
  | inr p=>
      have ht : u∈(carrierNativeChart m hm (Sum.inr p)).target := by
        change u∈(bowlInteriorChart m hm p).target at hu
        rwa [bowlInteriorChart_target] at hu
      exact ht

theorem bowlNativeChart_model (m : ℕ) (hm : 0<m) (a : BowlAtlasIndex m hm)
    (w : Bowl m hm) (hw : w∈(bowlNativeChart m hm a).source) :
    (𝓡∂ 2) (bowlNativeChart m hm a w)=bowlRawForward m hm a (w : Space) := by
  cases a with
  | inl z=>exact bowlBoundaryForward_model m hm z w
  | inr p=>
      change (𝓡∂ 2) ((𝓡∂ 2).symm (carrierInteriorAmbientChart m hm p (PlanarLift.projection (w : Space))))=_
      apply (𝓡∂ 2).right_inv
      rw [range_modelWithCornersEuclideanHalfSpace]
      have hs : PlanarLift.projection (w : Space)∈(carrierInteriorAmbientChart m hm p).source := by
        change w∈(bowlInteriorChart m hm p).source at hw
        rwa [bowlInteriorChart_source] at hw
      exact (carrierInteriorAmbientChart_side m hm p _ hs).mp (negativeBowl_projection_mem m hm _ w.property)

theorem bowlRawInverse_center (m : ℕ) (hm : 0<m) (a : BowlAtlasIndex m hm)
    (w : Bowl m hm) (hw : w∈(bowlNativeChart m hm a).source) :
    bowlRawInverse m hm a ((𝓡∂ 2) (bowlNativeChart m hm a w))=(w : Space) := by
  rw [←bowlNativeChart_symm_eq_rawInverse m hm a _ ((bowlNativeChart m hm a).map_source hw),
    (bowlNativeChart m hm a).left_inv hw]

/-- Actual intrinsic boundary is the entire zero-height edge of this native atlas. -/
theorem bowl_intrinsic_boundary_iff (m : ℕ) (hm : 0<m) (w : Bowl m hm) :
    (𝓡∂ 2).IsBoundaryPoint w ↔(w : Space) 2=0 := by
  classical
  change (𝓡∂ 2) (bowlNativeChart m hm (bowlSelectedIndex m hm w) w)∈frontier (range (𝓡∂ 2)) ↔_
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  change 0=(𝓡∂ 2) (bowlNativeChart m hm (bowlSelectedIndex m hm w) w) 0 ↔_
  rw [bowlNativeChart_model m hm _ w (bowlSelectedIndex_mem_source m hm w)]
  unfold bowlSelectedIndex
  split
  · rename_i hp
    let p : CarrierInterior m hm:=⟨bowlProjection m hm w,hp⟩
    have hs:=carrierInteriorAmbientChart_mem_source m hm p
    have hpos : 0<carrierInteriorAmbientChart m hm p (PlanarLift.projection (w : Space)) 0:=hs.2.2
    have hf : 0<definingFunction m hm (PlanarLift.projection (w : Space)) :=
      (definingFunction_pos_iff m hm _).mpr hp
    change 0=carrierInteriorAmbientChart m hm p (PlanarLift.projection (w : Space)) 0 ↔(w : Space) 2=0
    constructor
    · intro h
      exact False.elim ((ne_of_gt hpos) h.symm)
    · intro hz
      have hsq:=w.property.2
      rw [hz] at hsq
      norm_num at hsq
      exact False.elim ((ne_of_gt hf) hsq.symm)
  · change 0=-((w : Space) 2) ↔(w : Space) 2=0
    constructor
    · intro h
      exact neg_eq_zero.mp h.symm
    · intro h
      rw [h,neg_zero]

theorem bowl_intrinsic_boundary_eq_circle (m : ℕ) (hm : 0<m) :
    (𝓡∂ 2).boundary (Bowl m hm)=range (bowlBoundaryCircle m hm) := by
  rw [←bowl_height_zero_eq_circle]
  ext w
  exact bowl_intrinsic_boundary_iff m hm w

/-- A true open C∞ chart germ is extended using an actually generated cutoff, only for the IFT construction. -/
theorem exists_global_smooth_chart_germ (g : EuclideanSpace ℝ (Fin 2)→Space)
    (U : Set (EuclideanSpace ℝ (Fin 2))) (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (x : EuclideanSpace ℝ (Fin 2)) (hx : x∈U) :
    ∃ G : EuclideanSpace ℝ (Fin 2)→Space,ContDiff ℝ ∞ G ∧ G =ᶠ[𝓝 x] g := by
  obtain ⟨φ,h0,h1,_⟩:=exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ,EuclideanSpace ℝ (Fin 2))
    hU.isClosed_compl (isClosed_singleton : IsClosed ({x} : Set (EuclideanSpace ℝ (Fin 2))))
    (disjoint_left.mpr (fun q hq hqx=>hq (by simpa only [mem_singleton_iff.mp hqx] using hx)))
    (n:=(⊤ : ℕ∞))
  let G : EuclideanSpace ℝ (Fin 2)→Space:=fun q=>φ q •g q
  have hG : ContDiff ℝ ∞ G := by
    apply contDiff_iff_contDiffAt.mpr
    intro q
    by_cases hq : q∈U
    · exact φ.contMDiff.contDiff.contDiffAt.smul ((hg q hq).contDiffAt (hU.mem_nhds hq))
    · have hφ : (φ : EuclideanSpace ℝ (Fin 2)→ℝ) =ᶠ[𝓝 q] (0 : EuclideanSpace ℝ (Fin 2)→ℝ):=
        h0.filter_mono (nhds_le_nhdsSet hq)
      apply contDiffAt_const.congr_of_eventuallyEq
      filter_upwards [hφ] with v hv
      change φ v •g v=(0 : Space)
      change φ v=(0 : ℝ) at hv
      rw [hv,zero_smul]
  refine ⟨G,hG,?_⟩
  have hone : ∀ᶠ q in 𝓝 x,φ q=1:=h1.filter_mono (nhds_le_nhdsSet (mem_singleton x))
  filter_upwards [hone] with q hq
  change φ q •g q=g q
  rw [hq,one_smul]

/-- Actual rank-two ambient normal form, with a true one-dimensional complement and a genuine IFT. -/
theorem exists_bowl_euclidean_normal_form (g : EuclideanSpace ℝ (Fin 2)→Space)
    (hg : ContDiff ℝ ∞ g) (x : EuclideanSpace ℝ (Fin 2)) (hinj : Injective (fderiv ℝ g x)) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin 2))) (T : (EuclideanSpace ℝ (Fin 2)×ℝ)≃L[ℝ]Space)
      (c : OpenPartialHomeomorph Space Space),IsOpen U ∧x∈U ∧g x∈c.source ∧
      c∈IsManifold.maximalAtlas 𝓘(ℝ,Space) ∞ Space ∧MapsTo g U c.source ∧
      EqOn (c ∘g) (fun u=>T (u,0)) U := by
  let L:=fderiv ℝ g x
  obtain ⟨Q,hQ⟩:=L.range.exists_isCompl
  have hL : Module.finrank ℝ L.range=2 := by
    simpa using LinearMap.finrank_range_of_inj hinj
  have hdim : Module.finrank ℝ ℝ=Module.finrank ℝ Q := by
    have hs:=Submodule.finrank_add_eq_of_isCompl hQ
    have hSpace : Module.finrank ℝ Space=3:=by simp [Space]
    have hR : Module.finrank ℝ ℝ=1:=by simp
    omega
  let C : ℝ≃L[ℝ]Q :=(LinearEquiv.ofFinrankEq ℝ Q hdim).toContinuousLinearEquiv
  let T : (EuclideanSpace ℝ (Fin 2)×ℝ)≃L[ℝ]Space :=
    (((LinearEquiv.ofInjective L.toLinearMap hinj).prodCongr C.toLinearEquiv).trans
      (L.range.prodEquivOfIsCompl Q hQ)).toContinuousLinearEquiv
  have hT (v : EuclideanSpace ℝ (Fin 2)×ℝ) : T v=L v.1+(C v.2 : Space):=rfl
  let A : EuclideanSpace ℝ (Fin 2)×ℝ→Space:=fun v=>g v.1+(C v.2 : Space)
  have hA : ContDiff ℝ ∞ A :=(hg.comp contDiff_fst).add
    ((Q.subtypeL.contDiff.comp C.contDiff).comp contDiff_snd)
  have hAD : HasFDerivAt A (T : (EuclideanSpace ℝ (Fin 2)×ℝ)→L[ℝ]Space) (x,0) := by
    convert ((hg.differentiable (by simp) x).hasFDerivAt.comp (x,(0 : ℝ)) hasFDerivAt_fst).add
      ((Q.subtypeL.comp C.toContinuousLinearMap).hasFDerivAt.comp (x,(0 : ℝ)) hasFDerivAt_snd) using 1
    · rfl
    · apply ContinuousLinearMap.ext
      intro v
      exact hT v
  obtain ⟨e,he,hxe,hse,hte⟩:=exists_smooth_inverse_chart hA T hAD
  let U : Set (EuclideanSpace ℝ (Fin 2)):={u | (u,(0 : ℝ))∈e.source}
  have hU : IsOpen U:=e.open_source.preimage (continuous_id.prodMk continuous_const)
  let c : OpenPartialHomeomorph Space Space:=e.symm.trans T.toHomeomorph.toOpenPartialHomeomorph
  have hcSource : c.source=e.target := by simp [c]
  have hcs : ContDiffOn ℝ ∞ c c.source := by simpa [c] using T.contDiff.comp_contDiffOn hte
  have hct : ContDiffOn ℝ ∞ c.symm c.target := by
    apply hse.comp T.symm.contDiff.contDiffOn
    intro y hy
    exact hy.2
  have hc : c∈IsManifold.maximalAtlas 𝓘(ℝ,Space) ∞ Space :=
    (IsManifold.mem_maximalAtlas_iff_contMDiffOn c).mpr ⟨hcs.contMDiffOn,hct.contMDiffOn⟩
  have hmap : MapsTo g U c.source := by
    intro u hu
    rw [hcSource]
    have ht:=e.map_source hu
    simpa only [he,A,map_zero,Submodule.coe_zero,add_zero] using ht
  refine ⟨U,T,c,hU,hxe,hmap hxe,hc,hmap,?_⟩
  intro u hu
  change T (e.symm (g u))=T (u,0)
  apply congrArg T
  have hi:=e.left_inv hu
  simpa only [he,A,map_zero,Submodule.coe_zero,add_zero] using hi


/-- Strong native inclusion normal form, built from actual open inverse rank, generated cutoff and augmented IFT. -/
theorem bowlInclusion_isImmersionAtOfComplement (m : ℕ) (hm : 0<m) (w : Bowl m hm) :
    IsImmersionAtOfComplement ℝ (𝓡∂ 2) 𝓘(ℝ,Space) ∞ (Subtype.val : Bowl m hm→Space) w := by
  let a:=bowlSelectedIndex m hm w
  have hw : w∈(bowlNativeChart m hm a).source:=bowlSelectedIndex_mem_source m hm w
  let x:=(𝓡∂ 2) (bowlNativeChart m hm a w)
  have hx : x∈bowlCoordinateOpen m hm a:=
    bowlNativeChart_target_in_coordinateOpen m hm a _ ((bowlNativeChart m hm a).map_source hw)
  obtain ⟨G,hG,hEq⟩:=exists_global_smooth_chart_germ (bowlRawInverse m hm a)
    (bowlCoordinateOpen m hm a) (bowlCoordinateOpen_isOpen m hm a) (bowlRawInverse_contDiffOn m hm a) x hx
  have hinj : Injective (fderiv ℝ G x) := by
    rw [hEq.fderiv_eq]
    exact bowlRawInverse_fderiv_injective m hm a x hx
  obtain ⟨U,T,c,hU,hxU,_,hc,hmapG,hnormalG⟩:=exists_bowl_euclidean_normal_form G hG x hinj
  let W : Set (EuclideanSpace ℝ (Fin 2)):=U∩(bowlCoordinateOpen m hm a∩
    interior {u : EuclideanSpace ℝ (Fin 2) | G u=bowlRawInverse m hm a u})
  have hW : IsOpen W:=hU.inter ((bowlCoordinateOpen_isOpen m hm a).inter isOpen_interior)
  have hxW : x∈W:=⟨hxU,hx,mem_interior_iff_mem_nhds.mpr hEq⟩
  have hEqW : EqOn G (bowlRawInverse m hm a) W:=fun u hu=>
    (show interior {v : EuclideanSpace ℝ (Fin 2) | G v=bowlRawInverse m hm a v}⊆
      {v : EuclideanSpace ℝ (Fin 2) | G v=bowlRawInverse m hm a v} from interior_subset) hu.2.2
  let V : Set NativeHalfSpace:=(𝓡∂ 2) ⁻¹'W
  have hV : IsOpen V:=hW.preimage (𝓡∂ 2).continuous_toFun
  let r : OpenPartialHomeomorph NativeHalfSpace NativeHalfSpace:=OpenPartialHomeomorph.ofSet V hV
  let d : OpenPartialHomeomorph (Bowl m hm) NativeHalfSpace:=(bowlNativeChart m hm a).trans r
  have hwD : w∈d.source:=⟨hw,hxW⟩
  have hdA : bowlNativeChart m hm a∈IsManifold.maximalAtlas (𝓡∂ 2) ∞ (Bowl m hm):=
    IsManifold.subset_maximalAtlas (bowlNativeChart_mem_atlas m hm a)
  have hd : d∈IsManifold.maximalAtlas (𝓡∂ 2) ∞ (Bowl m hm) := by
    apply (IsManifold.mem_maximalAtlas_iff_contMDiffOn d).mpr
    constructor
    · change ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ (bowlNativeChart m hm a) d.source
      exact (contMDiffOn_of_mem_maximalAtlas hdA).mono (fun _ hv=>hv.1)
    · change ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ (bowlNativeChart m hm a).symm d.target
      exact (contMDiffOn_symm_of_mem_maximalAtlas hdA).mono (fun _ hv=>hv.2)
  have hmap : MapsTo (Subtype.val : Bowl m hm→Space) d.source c.source := by
    intro v hv
    have h:=hmapG hv.2.1
    rw [hEqW hv.2] at h
    change bowlRawInverse m hm a ((𝓡∂ 2) (bowlNativeChart m hm a v))∈c.source at h
    rw [bowlRawInverse_center m hm a v hv.1] at h
    exact h
  apply IsImmersionAtOfComplement.mk_of_charts T d c hwD (hmap hwD) hd hc hmap
  intro u hu
  have hu' : (𝓡∂ 2).symm u∈d.target ∧u∈range (𝓡∂ 2) := by
    simpa only [OpenPartialHomeomorph.extend_target,mem_inter_iff,mem_preimage] using hu
  have huA : (𝓡∂ 2).symm u∈(bowlNativeChart m hm a).target:=hu'.1.2
  have huW : u∈W := by
    have h : (𝓡∂ 2) ((𝓡∂ 2).symm u)∈W:=hu'.1.1
    rwa [(𝓡∂ 2).right_inv hu'.2] at h
  have hphi:=bowlNativeChart_symm_eq_rawInverse m hm a ((𝓡∂ 2).symm u) huA
  rw [(𝓡∂ 2).right_inv hu'.2] at hphi
  change c ((bowlNativeChart m hm a).symm ((𝓡∂ 2).symm u) : Space)=T (u,0)
  rw [hphi,←hEqW huW]
  exact hnormalG huW.1

theorem bowlInclusion_isImmersionOfComplement (m : ℕ) (hm : 0<m) :
    IsImmersionOfComplement ℝ (𝓡∂ 2) 𝓘(ℝ,Space) ∞ (Subtype.val : Bowl m hm→Space) :=
  bowlInclusion_isImmersionAtOfComplement m hm

theorem bowlInclusion_isImmersion (m : ℕ) (hm : 0<m) :
    IsImmersion (𝓡∂ 2) 𝓘(ℝ,Space) ∞ (Subtype.val : Bowl m hm→Space) :=
  (bowlInclusion_isImmersionOfComplement m hm).isImmersion

/-- Strong immersion is actually proved before the topological embedding is combined with it. -/
theorem bowlInclusion_isSmoothEmbedding (m : ℕ) (hm : 0<m) :
    IsSmoothEmbedding (𝓡∂ 2) 𝓘(ℝ,Space) ∞ (Subtype.val : Bowl m hm→Space) :=
  ⟨bowlInclusion_isImmersion m hm,(bowlInclusion_isClosedEmbedding m hm).isEmbedding⟩

theorem bowlBoundaryCircle_continuous (m : ℕ) (hm : 0<m) : Continuous (bowlBoundaryCircle m hm) :=
  Topology.IsInducing.subtypeVal.continuous_iff.mpr (bowlBoundaryCircle_ambient_smooth m hm).continuous

/-- Literal SAME boundary is intrinsically C∞, via the proved actual inclusion normal form. -/
theorem bowlBoundaryCircle_contMDiff (m : ℕ) (hm : 0<m) :
    ContMDiff (𝓡 1) (𝓡∂ 2) ∞ (bowlBoundaryCircle m hm) :=
  (ContMDiff.iff_comp_isImmersion (bowlInclusion_isImmersion m hm)).mpr
    ⟨bowlBoundaryCircle_continuous m hm,bowlBoundaryCircle_ambient_smooth m hm⟩

theorem bowlBoundaryCircle_injective (m : ℕ) (hm : 0<m) : Injective (bowlBoundaryCircle m hm) := by
  intro z v h
  apply (actualSeifertCircle_isSmoothEmbedding m hm none).2.injective
  have hp:=congrArg (fun w : Bowl m hm=>PlanarLift.projection (w : Space)) h
  simpa only [bowlBoundaryCircle_ambient,PlanarLift.projection_lift] using hp

theorem bowlBoundaryCircle_isClosedEmbedding (m : ℕ) (hm : 0<m) :
    Topology.IsClosedEmbedding (bowlBoundaryCircle m hm) :=
  (bowlBoundaryCircle_continuous m hm).isClosedEmbedding (bowlBoundaryCircle_injective m hm)


/-- Literal boundary differential regularity is inherited through the actual smooth planar projection. -/
theorem bowlBoundaryCircle_isDiffImmersionAt (m : ℕ) (hm : 0<m) (z : Circle) :
    IsDiffImmersionAt (𝓡 1) (𝓡∂ 2) (bowlBoundaryCircle m hm) z := by
  let P : Bowl m hm→Plane:=fun w=>PlanarLift.projection (w : Space)
  have hP : ContMDiff (𝓡∂ 2) 𝓘(ℝ,Plane) ∞ P:=
    PlanarLift.projection.contMDiff.comp (bowlInclusion_contMDiff m hm)
  have hγ : IsDiffImmersionAt (𝓡 1) 𝓘(ℝ,Plane) (P ∘bowlBoundaryCircle m hm) z := by
    simpa only [P,Function.comp_def,bowlBoundaryCircle_ambient,PlanarLift.projection_lift] using
      (actualSeifertCircle_isSmoothEmbedding m hm none).1.isDiffImmersionAt (by simp) z
  exact IsDiffImmersionAt.of_comp ((bowlBoundaryCircle_contMDiff m hm).mdifferentiable (by simp) z)
    (hP.mdifferentiable (by simp) (bowlBoundaryCircle m hm z)) hγ

def bowlBoundaryTangentGraph (m : ℕ) (hm : 0<m) (z v : Circle) : EuclideanSpace ℝ (Fin 2) :=
  bowlBoundaryRawForward m hm z (bowlBoundaryCircle m hm v : Space)

theorem bowlBoundaryTangentGraph_contMDiff (m : ℕ) (hm : 0<m) (z : Circle) :
    ContMDiff (𝓡 1) 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) ∞ (bowlBoundaryTangentGraph m hm z) :=
  (bowlBoundaryRawForward m hm z).contMDiff.comp (bowlBoundaryCircle_ambient_smooth m hm)

theorem bowlBoundaryTangentGraph_zero (m : ℕ) (hm : 0<m) (z v : Circle) :
    bowlBoundaryTangentGraph m hm z v 0=0 := by
  change -((bowlBoundaryCircle m hm v : Space) 2)=0
  rw [bowlBoundaryCircle_ambient,PlanarLift.lift_height,neg_zero]

/-- Native boundary chart differential plus the actual model inclusion gives rank-one tangent graph. -/
theorem bowlBoundaryTangentGraph_isDiffImmersionAt (m : ℕ) (hm : 0<m) (z : Circle) :
    IsDiffImmersionAt (𝓡 1) 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) (bowlBoundaryTangentGraph m hm z) z := by
  have hcA : bowlBoundaryChart m hm z∈atlas NativeHalfSpace (Bowl m hm):=⟨Sum.inl z,rfl⟩
  have hc:=mdifferentiable_of_mem_atlas (I:=𝓡∂ 2) hcA
  have hChart : IsDiffImmersionAt (𝓡∂ 2) (𝓡∂ 2) (bowlBoundaryChart m hm z) (bowlBoundaryCircle m hm z):=
    IsDiffImmersionAt.of_injective_of_finiteDimensional (hc.mfderiv_injective (bowlBoundaryChart_mem_source m hm z))
  have hModel : IsDiffImmersionAt (𝓡∂ 2) 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2)
      (bowlBoundaryChart m hm z (bowlBoundaryCircle m hm z)) := by
    apply IsDiffImmersionAt.of_injective_of_finiteDimensional
    have hM : mfderiv (𝓡∂ 2) 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2)
        (bowlBoundaryChart m hm z (bowlBoundaryCircle m hm z))=
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := (𝓡∂ 2).hasMFDerivAt.mfderiv
    rw [hM]
    exact Function.injective_id
  have hImm : IsDiffImmersionAt (𝓡 1) 𝓘(ℝ,EuclideanSpace ℝ (Fin 2))
      ((𝓡∂ 2) ∘bowlBoundaryChart m hm z ∘bowlBoundaryCircle m hm) z :=
    (hModel.comp hChart).comp (bowlBoundaryCircle_isDiffImmersionAt m hm z)
  apply hImm.congr
  exact Filter.Eventually.of_forall (fun v=>(bowlBoundaryForward_model m hm z (bowlBoundaryCircle m hm v)).symm)

local instance : Fact (Module.finrank ℝ ℂ=1+1):=Complex.finrank_real_complex_fact

/-- Actual Circle chart; no continuous global argument is introduced. -/
def bowlCircleChart (z : Circle) : OpenPartialHomeomorph Circle (EuclideanSpace ℝ (Fin 1)) :=
  chartAt (EuclideanSpace ℝ (Fin 1)) z

theorem bowlCircleChart_target (z : Circle) : (bowlCircleChart z).target=univ := by
  change (stereographic' (E:=ℂ) 1 (-z)).target=univ
  exact stereographic'_target _

theorem bowlCircleChart_symm_contMDiff (z : Circle) :
    ContMDiff (𝓡 1) (𝓡 1) ∞ (bowlCircleChart z).symm := by
  rw [←contMDiffOn_univ,←bowlCircleChart_target]
  exact contMDiffOn_chart_symm

/-- Conversion of an ACTUAL native Circle differential to the actual Euclidean source-chart derivative. -/
theorem circle_chartInverse_fderiv_injective (g : Circle→EuclideanSpace ℝ (Fin 2))
    (_hg : ContMDiff (𝓡 1) 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) ∞ g) (z : Circle)
    (hreg : IsDiffImmersionAt (𝓡 1) 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) g z) :
    Injective (fderiv ℝ (g ∘(bowlCircleChart z).symm) (bowlCircleChart z z)) := by
  let c:=bowlCircleChart z
  have hz : z∈c.source:=mem_chart_source (EuclideanSpace ℝ (Fin 1)) z
  have hci : IsDiffImmersionAt (𝓡 1) (𝓡 1) c.symm (c z) :=
    IsDiffImmersionAt.of_injective_of_finiteDimensional
      ((mdifferentiable_chart (I:=𝓡 1) z).symm.mfderiv_injective (c.map_source hz))
  have hgz : IsDiffImmersionAt (𝓡 1) 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) g (c.symm (c z)) := by
    rw [c.left_inv hz]
    exact hreg
  have hd:=hgz.comp hci
  intro u v huv
  apply (NormedSpace.fromTangentSpace (𝕜:=ℝ) (c z)).symm.injective
  apply hd.mfderiv_injective
  rw [mfderiv_eq_fderiv]
  change (NormedSpace.fromTangentSpace (𝕜:=ℝ) ((g ∘c.symm) (c z))).symm
      (fderiv ℝ (g ∘c.symm) (c z)
        ((NormedSpace.fromTangentSpace (𝕜:=ℝ) (c z))
          ((NormedSpace.fromTangentSpace (𝕜:=ℝ) (c z)).symm u)))=
    (NormedSpace.fromTangentSpace (𝕜:=ℝ) ((g ∘c.symm) (c z))).symm
      (fderiv ℝ (g ∘c.symm) (c z)
        ((NormedSpace.fromTangentSpace (𝕜:=ℝ) (c z))
          ((NormedSpace.fromTangentSpace (𝕜:=ℝ) (c z)).symm v)))
  rw [(NormedSpace.fromTangentSpace (𝕜:=ℝ) (c z)).apply_symm_apply,
    (NormedSpace.fromTangentSpace (𝕜:=ℝ) (c z)).apply_symm_apply]
  exact congrArg (NormedSpace.fromTangentSpace (𝕜:=ℝ) ((g ∘c.symm) (c z))).symm huv

/-- Fixed scalar/Euc1 coordinate, unrelated to any chosen planar-chart orientation. -/
def bowlOneCoordinate : EuclideanSpace ℝ (Fin 1)≃L[ℝ]ℝ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1=>ℝ)).trans
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)

@[simp] theorem bowlOneCoordinate_apply (u : EuclideanSpace ℝ (Fin 1)) : bowlOneCoordinate u=u 0 := rfl

/-- Genuine tangent-axis linear inclusion in normal-first native Euc2 coordinates. -/
def bowlBoundaryAxisLinear : EuclideanSpace ℝ (Fin 1)→L[ℝ]EuclideanSpace ℝ (Fin 2) :=
  bowlPairCoordinates.toContinuousLinearMap.comp
    ((0 : EuclideanSpace ℝ (Fin 1)→L[ℝ]ℝ).prod bowlOneCoordinate.toContinuousLinearMap)

/-- Source reparametrization is ACTUALLY constructed, rather than asserting chosen tangent equals source clock. -/
def bowlBoundarySourceFunction (m : ℕ) (hm : 0<m) (z : Circle)
    (u : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  bowlOneCoordinate.symm (bowlTangentCoordinate
    (bowlBoundaryTangentGraph m hm z ((bowlCircleChart z).symm u)))

theorem bowlBoundarySourceFunction_smooth (m : ℕ) (hm : 0<m) (z : Circle) :
    ContDiff ℝ ∞ (bowlBoundarySourceFunction m hm z) :=
  bowlOneCoordinate.symm.contDiff.comp (bowlTangentCoordinate.contDiff.comp
    (((bowlBoundaryTangentGraph_contMDiff m hm z).comp (bowlCircleChart_symm_contMDiff z)).contDiff))

theorem bowlBoundaryAxis_sourceFunction (m : ℕ) (hm : 0<m) (z : Circle)
    (u : EuclideanSpace ℝ (Fin 1)) :
    bowlBoundaryTangentGraph m hm z ((bowlCircleChart z).symm u)=
      bowlBoundaryAxisLinear (bowlBoundarySourceFunction m hm z u) := by
  ext i
  fin_cases i
  · change bowlBoundaryTangentGraph m hm z ((bowlCircleChart z).symm u) 0=0
    exact bowlBoundaryTangentGraph_zero m hm z _
  · change bowlBoundaryTangentGraph m hm z ((bowlCircleChart z).symm u) 1=
      bowlOneCoordinate (bowlOneCoordinate.symm
        (bowlBoundaryTangentGraph m hm z ((bowlCircleChart z).symm u) 1))
    exact (bowlOneCoordinate.apply_symm_apply _).symm

/-- Rank one of the actual tangent graph forces an actual invertible scalar source derivative. -/
theorem bowlBoundarySourceFunction_fderiv_injective (m : ℕ) (hm : 0<m) (z : Circle) :
    Injective (fderiv ℝ (bowlBoundarySourceFunction m hm z) (bowlCircleChart z z)) := by
  let x:=bowlCircleChart z z
  have hq:=((bowlBoundaryTangentGraph_contMDiff m hm z).comp (bowlCircleChart_symm_contMDiff z)).contDiff
  have hi:=circle_chartInverse_fderiv_injective (bowlBoundaryTangentGraph m hm z)
    (bowlBoundaryTangentGraph_contMDiff m hm z) z (bowlBoundaryTangentGraph_isDiffImmersionAt m hm z)
  have hk:=(bowlBoundarySourceFunction_smooth m hm z).differentiable (by simp) x
  have hD:=bowlBoundaryAxisLinear.hasFDerivAt.comp x hk.hasFDerivAt
  have he : bowlBoundaryTangentGraph m hm z ∘(bowlCircleChart z).symm =ᶠ[𝓝 x]
      bowlBoundaryAxisLinear ∘bowlBoundarySourceFunction m hm z :=
    Filter.Eventually.of_forall (fun u=>bowlBoundaryAxis_sourceFunction m hm z u)
  have hDF := (hD.congr_of_eventuallyEq he).fderiv
  rw [hDF] at hi
  intro u v huv
  apply hi
  exact congrArg bowlBoundaryAxisLinear huv

theorem exists_bowlBoundarySourceReparam (m : ℕ) (hm : 0<m) (z : Circle) :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)),
      (∀u,e u=bowlBoundarySourceFunction m hm z u) ∧bowlCircleChart z z∈e.source ∧
      ContDiffOn ℝ ∞ e e.source ∧ContDiffOn ℝ ∞ e.symm e.target := by
  let x:=bowlCircleChart z z
  let L : EuclideanSpace ℝ (Fin 1)≃L[ℝ]EuclideanSpace ℝ (Fin 1):=
    (LinearEquiv.ofBijective (fderiv ℝ (bowlBoundarySourceFunction m hm z) x).toLinearMap
      ⟨bowlBoundarySourceFunction_fderiv_injective m hm z,
        LinearMap.injective_iff_surjective.mp (bowlBoundarySourceFunction_fderiv_injective m hm z)⟩).toContinuousLinearEquiv
  have hL : HasFDerivAt (bowlBoundarySourceFunction m hm z)
      (L : EuclideanSpace ℝ (Fin 1)→L[ℝ]EuclideanSpace ℝ (Fin 1)) x := by
    change HasFDerivAt (bowlBoundarySourceFunction m hm z) (fderiv ℝ (bowlBoundarySourceFunction m hm z) x) x
    exact ((bowlBoundarySourceFunction_smooth m hm z).differentiable (by simp) x).hasFDerivAt
  exact exists_smooth_inverse_chart (bowlBoundarySourceFunction_smooth m hm z) L hL

def bowlBoundarySourceReparam (m : ℕ) (hm : 0<m) (z : Circle) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) :=
  (exists_bowlBoundarySourceReparam m hm z).choose

theorem bowlBoundarySourceReparam_spec (m : ℕ) (hm : 0<m) (z : Circle) :
    (∀u,bowlBoundarySourceReparam m hm z u=bowlBoundarySourceFunction m hm z u) ∧
      bowlCircleChart z z∈(bowlBoundarySourceReparam m hm z).source ∧
      ContDiffOn ℝ ∞ (bowlBoundarySourceReparam m hm z) (bowlBoundarySourceReparam m hm z).source ∧
      ContDiffOn ℝ ∞ (bowlBoundarySourceReparam m hm z).symm (bowlBoundarySourceReparam m hm z).target :=
  (exists_bowlBoundarySourceReparam m hm z).choose_spec


/-- Fixed true CL normal form: source tangent first, complementary inward normal second. -/
def bowlBoundaryCircleNormalEquiv : (EuclideanSpace ℝ (Fin 1)×ℝ)≃L[ℝ]EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearEquiv.prodComm ℝ (EuclideanSpace ℝ (Fin 1)) ℝ).trans
    (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr bowlOneCoordinate).trans bowlPairCoordinates)

@[simp] theorem bowlBoundaryCircleNormalEquiv_axis (u : EuclideanSpace ℝ (Fin 1)) :
    bowlBoundaryCircleNormalEquiv (u,0)=bowlBoundaryAxisLinear u := rfl

/-- Native SAME-Circle strong normal form uses the ACTUAL scalar source reparam and true source/codomain guard. -/
theorem bowlBoundaryCircle_isImmersionAtOfComplement (m : ℕ) (hm : 0<m) (z : Circle) :
    IsImmersionAtOfComplement ℝ (𝓡 1) (𝓡∂ 2) ∞ (bowlBoundaryCircle m hm) z := by
  let c:=bowlCircleChart z
  let e:=bowlBoundarySourceReparam m hm z
  let b:=bowlBoundaryChart m hm z
  let U : Set Circle:=bowlBoundaryCircle m hm ⁻¹'b.source
  have hU : IsOpen U:=b.open_source.preimage (bowlBoundaryCircle_continuous m hm)
  let d : OpenPartialHomeomorph Circle (EuclideanSpace ℝ (Fin 1)):=(c.trans e).restrOpen U hU
  have hzC : z∈c.source:=mem_chart_source (EuclideanSpace ℝ (Fin 1)) z
  have hzD : z∈d.source:=⟨⟨hzC,(bowlBoundarySourceReparam_spec m hm z).2.1⟩,bowlBoundaryChart_mem_source m hm z⟩
  have hc : c∈IsManifold.maximalAtlas (𝓡 1) ∞ Circle:=IsManifold.chart_mem_maximalAtlas z
  have he : ContDiffOn ℝ ∞ e e.source:=(bowlBoundarySourceReparam_spec m hm z).2.2.1
  have hei : ContDiffOn ℝ ∞ e.symm e.target:=(bowlBoundarySourceReparam_spec m hm z).2.2.2
  have hd : d∈IsManifold.maximalAtlas (𝓡 1) ∞ Circle := by
    apply (IsManifold.mem_maximalAtlas_iff_contMDiffOn d).mpr
    constructor
    · change ContMDiffOn (𝓡 1) (𝓡 1) ∞ (e ∘c) d.source
      exact he.contMDiffOn.comp ((contMDiffOn_of_mem_maximalAtlas hc).mono (fun _ hv=>hv.1.1))
        (fun _ hv=>hv.1.2)
    · change ContMDiffOn (𝓡 1) (𝓡 1) ∞ (c.symm ∘e.symm) d.target
      exact (bowlCircleChart_symm_contMDiff z).comp_contMDiffOn (hei.contMDiffOn.mono (fun _ hu=>hu.1.1))
  have hb : b∈IsManifold.maximalAtlas (𝓡∂ 2) ∞ (Bowl m hm):=
    IsManifold.subset_maximalAtlas (show b∈atlas NativeHalfSpace (Bowl m hm) from ⟨Sum.inl z,rfl⟩)
  have hmap : MapsTo (bowlBoundaryCircle m hm) d.source b.source:=fun _ hv=>hv.2
  apply IsImmersionAtOfComplement.mk_of_charts bowlBoundaryCircleNormalEquiv d b hzD (hmap hzD) hd hb hmap
  intro u hu
  have hu' : (𝓡 1).symm u∈d.target ∧u∈range (𝓡 1) := by
    simpa only [OpenPartialHomeomorph.extend_target,mem_inter_iff,mem_preimage] using hu
  have huD : u∈d.target:=hu'.1
  let v:=d.symm u
  have hvD : v∈d.source:=d.map_target huD
  have hvs : v∈c.source:=hvD.1.1
  have hright : e (c v)=u:=d.right_inv huD
  have hclock : bowlBoundarySourceFunction m hm z (c v)=u := by
    rw [←(bowlBoundarySourceReparam_spec m hm z).1]
    exact hright
  have haxis:=bowlBoundaryAxis_sourceFunction m hm z (c v)
  rw [c.left_inv hvs,hclock] at haxis
  change (𝓡∂ 2) (bowlBoundaryChart m hm z (bowlBoundaryCircle m hm v))=bowlBoundaryCircleNormalEquiv (u,0)
  rw [bowlBoundaryChart_apply,bowlBoundaryForward_model,bowlBoundaryCircleNormalEquiv_axis]
  exact haxis

theorem bowlBoundaryCircle_isImmersionOfComplement (m : ℕ) (hm : 0<m) :
    IsImmersionOfComplement ℝ (𝓡 1) (𝓡∂ 2) ∞ (bowlBoundaryCircle m hm) :=
  bowlBoundaryCircle_isImmersionAtOfComplement m hm

theorem bowlBoundaryCircle_isImmersion (m : ℕ) (hm : 0<m) :
    IsImmersion (𝓡 1) (𝓡∂ 2) ∞ (bowlBoundaryCircle m hm) :=
  (bowlBoundaryCircle_isImmersionOfComplement m hm).isImmersion

/-- Actual whole SAME oriented parametrized boundary is a native smooth embedding. -/
theorem bowlBoundaryCircle_isSmoothEmbedding (m : ℕ) (hm : 0<m) :
    IsSmoothEmbedding (𝓡 1) (𝓡∂ 2) ∞ (bowlBoundaryCircle m hm) :=
  ⟨bowlBoundaryCircle_isImmersion m hm,(bowlBoundaryCircle_isClosedEmbedding m hm).isEmbedding⟩


/-- SAME selected f's actual priority neighborhood, generated earlier, not a desired geometric input. -/
def bowlPortPriorityOpen (m : ℕ) (hm : 0<m) (a : Fin 4) : Set Plane :=
  (definingFunction_priority_germ m hm a).choose

theorem bowlPortPriorityOpen_spec (m : ℕ) (hm : 0<m) (a : Fin 4) :
    IsOpen (bowlPortPriorityOpen m hm a) ∧portPriorityCompact m hm a⊆bowlPortPriorityOpen m hm a ∧
      bowlPortPriorityOpen m hm a⊆portSupportOpen m hm a ∧
      EqOn (definingFunction m hm) (portSignedNormal m hm a) (bowlPortPriorityOpen m hm a) :=
  (definingFunction_priority_germ m hm a).choose_spec

theorem portPriorityCompact_mem_iff (m : ℕ) (hm : 0<m) (a : Fin 4) (p : Plane) :
    p∈portPriorityCompact m hm a ↔endPlaneInverse m hm a p∈
      Icc (-3*endRadius m hm a/2) (3*endRadius m hm a/2) ×ˢ Icc (-1/64 : ℝ) (1/64) := by
  constructor
  · rintro ⟨q,hq,rfl⟩
    simpa only [endPlaneInverse_forward] using hq
  · intro hp
    exact ⟨endPlaneInverse m hm a p,hp,endPlaneForward_inverse m hm a p⟩

theorem insideSign_abs_one (a : Fin 4) : |insideSign a|=(1 : ℝ) := by
  fin_cases a <;> norm_num [insideSign]

/-- Literal global physical fold, raw source order (y,ρ); native source order later is (ρ,y). -/
def portFoldAmbient (m : ℕ) (hm : 0<m) (a : Fin 4) (q : ℝ×ℝ) : Space :=
  DoubleTwistSeifertGlobalPortSources.frame m hm a (attachingSides a) ![q.1,insideSign a*q.2^2,-q.2]

@[simp] theorem portFoldAmbient_projection (m : ℕ) (hm : 0<m) (a : Fin 4) (q : ℝ×ℝ) :
    PlanarLift.projection (portFoldAmbient m hm a q)=endPlaneForward m hm a (q.1,insideSign a*q.2^2) :=
  (endPlaneForward_projection_frame m hm a (q.1,insideSign a*q.2^2) (-q.2)).symm

@[simp] theorem portFoldAmbient_height (m : ℕ) (hm : 0<m) (a : Fin 4) (q : ℝ×ℝ) :
    portFoldAmbient m hm a q 2=-q.2 := rfl

theorem portFoldAmbient_smooth (m : ℕ) (hm : 0<m) (a : Fin 4) : ContDiff ℝ ∞ (portFoldAmbient m hm a) := by
  have hraw : ContDiff ℝ ∞ (fun q : ℝ×ℝ=>(![q.1,insideSign a*q.2^2,-q.2] : Space)) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact contDiff_fst
    · exact contDiff_const.mul (contDiff_snd.pow 2)
    · exact contDiff_snd.neg
  exact (DoubleTwistSeifertGlobalPortSources.frame_smooth m hm a (attachingSides a)).comp hraw

/-- Actual ambient inverse reads physical y from the TRUE inverse plane chart and ρ from height. -/
def portFoldInverse (m : ℕ) (hm : 0<m) (a : Fin 4) (w : Space) : ℝ×ℝ :=
  ((endPlaneInverse m hm a (PlanarLift.projection w)).1,-w 2)

theorem portFoldInverse_smooth (m : ℕ) (hm : 0<m) (a : Fin 4) : ContDiff ℝ ∞ (portFoldInverse m hm a) :=
  (((endPlaneInverse_smooth m hm a).comp PlanarLift.projection.contDiff).fst).prodMk
    (ContinuousLinearMap.proj (2 : Fin 3) : Space→L[ℝ]ℝ).contDiff.neg

@[simp] theorem portFoldInverse_fold (m : ℕ) (hm : 0<m) (a : Fin 4) (q : ℝ×ℝ) :
    portFoldInverse m hm a (portFoldAmbient m hm a q)=q := by
  apply Prod.ext
  · change (endPlaneInverse m hm a (PlanarLift.projection (portFoldAmbient m hm a q))).1=q.1
    rw [portFoldAmbient_projection,endPlaneInverse_forward]
  · change -(-q.2)=q.2
    exact neg_neg _

theorem portFoldAmbient_injective (m : ℕ) (hm : 0<m) (a : Fin 4) : Injective (portFoldAmbient m hm a) :=
  Function.LeftInverse.injective (portFoldInverse_fold m hm a)

/-- Actual global rank two, including ρ=0, follows from the genuine smooth ambient left inverse. -/
theorem portFoldAmbient_fderiv_injective (m : ℕ) (hm : 0<m) (a : Fin 4) (q : ℝ×ℝ) :
    Injective (fderiv ℝ (portFoldAmbient m hm a) q) := by
  have hf:=(portFoldAmbient_smooth m hm a).differentiable (by simp) q
  have hi:=(portFoldInverse_smooth m hm a).differentiable (by simp) (portFoldAmbient m hm a q)
  have hD:=hi.hasFDerivAt.comp q hf.hasFDerivAt
  have he : (fun v : ℝ×ℝ=>v) =ᶠ[𝓝 q] portFoldInverse m hm a ∘portFoldAmbient m hm a :=
    Filter.Eventually.of_forall (fun v=>(portFoldInverse_fold m hm a v).symm)
  have hL:=(hD.congr_of_eventuallyEq he).unique (hasFDerivAt_id q)
  intro v w hvw
  have hv:=congrArg (fun L : (ℝ×ℝ)→L[ℝ](ℝ×ℝ)=>L v) hL
  have hw:=congrArg (fun L : (ℝ×ℝ)→L[ℝ](ℝ×ℝ)=>L w) hL
  change fderiv ℝ (portFoldInverse m hm a) (portFoldAmbient m hm a q)
    (fderiv ℝ (portFoldAmbient m hm a) q v)=v at hv
  change fderiv ℝ (portFoldInverse m hm a) (portFoldAmbient m hm a q)
    (fderiv ℝ (portFoldAmbient m hm a) q w)=w at hw
  rw [hvw] at hv
  exact hv.symm.trans hw

def portFoldClosedWindow (m : ℕ) (hm : 0<m) (a : Fin 4) : Set (ℝ×ℝ) :=
  Icc (-3*endRadius m hm a/2) (3*endRadius m hm a/2) ×ˢ Icc (0 : ℝ) (1/16)

theorem portFoldClosedWindow_isCompact (m : ℕ) (hm : 0<m) (a : Fin 4) :
    IsCompact (portFoldClosedWindow m hm a) := isCompact_Icc.prod isCompact_Icc

/-- Whole full-cap projection, including BOTH physical y endpoints and the full closed ρ window. -/
theorem portFold_projection_mem_priorityCompact (m : ℕ) (hm : 0<m) (a : Fin 4) (q : ℝ×ℝ)
    (hq : q∈portFoldClosedWindow m hm a) :
    PlanarLift.projection (portFoldAmbient m hm a q)∈portPriorityCompact m hm a := by
  rw [portFoldAmbient_projection]
  refine ⟨(q.1,insideSign a*q.2^2),⟨hq.1,?_⟩,rfl⟩
  have hs : q.2^2≤(1/256 : ℝ):=by nlinarith [hq.2.1,hq.2.2]
  have ha : |insideSign a*q.2^2|≤(1/64 : ℝ) := by
    rw [abs_mul,insideSign_abs_one,one_mul,abs_of_nonneg (sq_nonneg q.2)]
    linarith
  simpa only [mem_Icc,neg_div] using abs_le.mp ha

/-- Membership for any nonnegative ρ with the TRUE priority-neighborhood guard; no arbitrary vertical fiber is assumed. -/
theorem portFold_mem_bowl_of_priority (m : ℕ) (hm : 0<m) (a : Fin 4) (q : ℝ×ℝ)
    (hρ : 0≤q.2) (hp : PlanarLift.projection (portFoldAmbient m hm a q)∈bowlPortPriorityOpen m hm a) :
    portFoldAmbient m hm a q∈negativeBowlSet m hm := by
  have hEq : definingFunction m hm (PlanarLift.projection (portFoldAmbient m hm a q))=q.2^2 := by
    rw [(bowlPortPriorityOpen_spec m hm a).2.2.2 hp,portFoldAmbient_projection,portSignedNormal_forward]
    change insideSign a*(insideSign a*q.2^2)=q.2^2
    rw [←mul_assoc,insideSign_sq_one,one_mul]
  refine ⟨neg_nonpos.mpr hρ,?_⟩
  rw [portFoldAmbient_height,neg_sq,hEq]

theorem portFold_mem_bowl (m : ℕ) (hm : 0<m) (a : Fin 4) (q : ℝ×ℝ)
    (hq : q∈portFoldClosedWindow m hm a) : portFoldAmbient m hm a q∈negativeBowlSet m hm :=
  portFold_mem_bowl_of_priority m hm a q hq.2.1
    ((bowlPortPriorityOpen_spec m hm a).2.1 (portFold_projection_mem_priorityCompact m hm a q hq))

/-- WHOLE signed inverse identity in the actual priority neighborhood, including the axis. -/
theorem portFold_foldInverse_of_bowl_priority (m : ℕ) (hm : 0<m) (a : Fin 4) (w : Space)
    (hw : w∈negativeBowlSet m hm) (hp : PlanarLift.projection w∈bowlPortPriorityOpen m hm a) :
    portFoldAmbient m hm a (portFoldInverse m hm a w)=w := by
  have hEq : (w 2)^2=insideSign a*(endPlaneInverse m hm a (PlanarLift.projection w)).2 := by
    rw [hw.2,(bowlPortPriorityOpen_spec m hm a).2.2.2 hp]
    rfl
  have hr : (endPlaneInverse m hm a (PlanarLift.projection w)).2=insideSign a*(w 2)^2 := by
    calc
      _=(insideSign a*insideSign a)*(endPlaneInverse m hm a (PlanarLift.projection w)).2 := by
        rw [insideSign_sq_one,one_mul]
      _=insideSign a*(insideSign a*(endPlaneInverse m hm a (PlanarLift.projection w)).2) := by ring
      _=insideSign a*(w 2)^2 := by rw [←hEq]
  have hP : PlanarLift.projection (portFoldAmbient m hm a (portFoldInverse m hm a w))=PlanarLift.projection w := by
    rw [portFoldAmbient_projection]
    change endPlaneForward m hm a ((endPlaneInverse m hm a (PlanarLift.projection w)).1,
      insideSign a*(-w 2)^2)=PlanarLift.projection w
    rw [neg_sq,←hr]
    exact endPlaneForward_inverse m hm a (PlanarLift.projection w)
  ext i
  fin_cases i
  · exact congrArg (fun p : Plane=>p 0) hP
  · exact congrArg (fun p : Plane=>p 1) hP
  · change -(-w 2)=w 2
    exact neg_neg _

/-- Exact image iff with TRUE physical-normal box and height guards. The guards are conclusions, not certificate fields. -/
theorem portFold_closed_image_iff (m : ℕ) (hm : 0<m) (a : Fin 4) (w : Space) :
    w∈portFoldAmbient m hm a ''portFoldClosedWindow m hm a ↔
      w∈negativeBowlSet m hm ∧PlanarLift.projection w∈portPriorityCompact m hm a ∧w 2∈Icc (-1/16 : ℝ) 0 := by
  constructor
  · rintro ⟨q,hq,rfl⟩
    refine ⟨portFold_mem_bowl m hm a q hq,portFold_projection_mem_priorityCompact m hm a q hq,?_⟩
    rw [portFoldAmbient_height]
    exact ⟨by linarith [hq.2.2],by linarith [hq.2.1]⟩
  · rintro ⟨hw,hp,hz⟩
    have hP:=(portPriorityCompact_mem_iff m hm a (PlanarLift.projection w)).mp hp
    have hρ : (portFoldInverse m hm a w).2∈Icc (0 : ℝ) (1/16) := by
      change 0≤-w 2 ∧-w 2≤1/16
      constructor <;> linarith [hz.1,hz.2]
    refine ⟨portFoldInverse m hm a w,⟨hP.1,hρ⟩,?_⟩
    exact portFold_foldInverse_of_bowl_priority m hm a w hw ((bowlPortPriorityOpen_spec m hm a).2.1 hp)

theorem portFold_axis_formula (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ) :
    portFoldAmbient m hm a (y,0)=
      DoubleTwistSeifertGlobalPortSources.frame m hm a (attachingSides a) ![y,0,0] := by
  simp only [portFoldAmbient,sq,mul_zero,neg_zero]

/-- Every closed axis cap is on the WHOLE actual original Circle frontier. -/
theorem portFold_axis_projection_mem_actualCircle (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
    (hy : y∈Icc (-3*endRadius m hm a/2) (3*endRadius m hm a/2)) :
    endPlaneForward m hm a (y,0)∈range (actualSeifertCircle m hm none) := by
  have hq : (y,(0 : ℝ))∈portFoldClosedWindow m hm a:=⟨hy,by constructor <;> norm_num⟩
  have hB:=portFold_mem_bowl m hm a (y,0) hq
  have hf : definingFunction m hm (endPlaneForward m hm a (y,0))=0 := by
    have h:=hB.2
    rw [portFoldAmbient_height,portFoldAmbient_projection] at h
    simpa only [neg_zero,sq,zero_mul,mul_zero] using h.symm
  rw [←outerPlanarCarrier_frontier]
  exact (definingFunction_zero_iff m hm _).mp hf

/-- ALL six independent-port pairs of the full 2D closed-cap images are disjoint. -/
theorem portFold_pairwise_disjoint (m : ℕ) (hm : 0<m) (a b : Fin 4) (hab : a≠b) :
    Disjoint (portFoldAmbient m hm a ''portFoldClosedWindow m hm a)
      (portFoldAmbient m hm b ''portFoldClosedWindow m hm b) := by
  apply Set.disjoint_left.mpr
  rintro w ⟨q,hq,rfl⟩ ⟨v,hv,he⟩
  have ha:=portPriorityCompact_subset_support m hm a (portFold_projection_mem_priorityCompact m hm a q hq)
  have hb:=portPriorityCompact_subset_support m hm b (portFold_projection_mem_priorityCompact m hm b v hv)
  rw [congrArg PlanarLift.projection he] at hb
  exact Set.disjoint_left.mp (portSupport_pairwise_disjoint m hm a b hab) ha hb


/-- Genuine normal-first ambient physical coordinates (ρ,y), with actual smooth physical inverse. -/
def bowlPortRawForward (m : ℕ) (hm : 0<m) (a : Fin 4) (w : Space) : EuclideanSpace ℝ (Fin 2) :=
  bowlPairCoordinates ((portFoldInverse m hm a w).2,(portFoldInverse m hm a w).1)

@[simp] theorem bowlPortRawForward_zero (m : ℕ) (hm : 0<m) (a : Fin 4) (w : Space) :
    bowlPortRawForward m hm a w 0=-w 2 := rfl
@[simp] theorem bowlPortRawForward_one (m : ℕ) (hm : 0<m) (a : Fin 4) (w : Space) :
    bowlPortRawForward m hm a w 1=(endPlaneInverse m hm a (PlanarLift.projection w)).1 := rfl

theorem bowlPortRawForward_smooth (m : ℕ) (hm : 0<m) (a : Fin 4) : ContDiff ℝ ∞ (bowlPortRawForward m hm a) :=
  bowlPairCoordinates.contDiff.comp ((portFoldInverse_smooth m hm a).snd.prodMk (portFoldInverse_smooth m hm a).fst)

def bowlPortRawInverse (m : ℕ) (hm : 0<m) (a : Fin 4) (u : EuclideanSpace ℝ (Fin 2)) : Space :=
  portFoldAmbient m hm a (u 1,u 0)

theorem bowlPortRawInverse_smooth (m : ℕ) (hm : 0<m) (a : Fin 4) : ContDiff ℝ ∞ (bowlPortRawInverse m hm a) :=
  (portFoldAmbient_smooth m hm a).comp (bowlTangentCoordinate.contDiff.prodMk boundaryNormalCoordinate.contDiff)

@[simp] theorem bowlPortRawForward_fold (m : ℕ) (hm : 0<m) (a : Fin 4) (q : ℝ×ℝ) :
    bowlPortRawForward m hm a (portFoldAmbient m hm a q)=bowlPairCoordinates (q.2,q.1) := by
  rw [bowlPortRawForward,portFoldInverse_fold]

@[simp] theorem bowlPortRawForward_inverse (m : ℕ) (hm : 0<m) (a : Fin 4)
    (u : EuclideanSpace ℝ (Fin 2)) : bowlPortRawForward m hm a (bowlPortRawInverse m hm a u)=u := by
  rw [bowlPortRawInverse,bowlPortRawForward_fold]
  ext i
  fin_cases i <;> rfl

theorem bowlPortRawInverse_forward (m : ℕ) (hm : 0<m) (a : Fin 4) (w : Bowl m hm)
    (hp : PlanarLift.projection (w : Space)∈bowlPortPriorityOpen m hm a) :
    bowlPortRawInverse m hm a (bowlPortRawForward m hm a (w : Space))=(w : Space) :=
  portFold_foldInverse_of_bowl_priority m hm a _ w.property hp

/-- Actual OPEN physical world patch. The compact full cap lies strictly inside its y/ρ windows. -/
def bowlPortWorldOpen (m : ℕ) (hm : 0<m) (a : Fin 4) : Set Space :=
  {w | PlanarLift.projection w∈bowlPortPriorityOpen m hm a ∧
    (portFoldInverse m hm a w).2<1/8 ∧|(portFoldInverse m hm a w).1|<7*endRadius m hm a/4}

theorem bowlPortWorldOpen_isOpen (m : ℕ) (hm : 0<m) (a : Fin 4) : IsOpen (bowlPortWorldOpen m hm a) :=
  ((bowlPortPriorityOpen_spec m hm a).1.preimage PlanarLift.projection.continuous).inter
    ((isOpen_lt (portFoldInverse_smooth m hm a).snd.continuous continuous_const).inter
      (isOpen_lt (continuous_abs.comp (portFoldInverse_smooth m hm a).fst.continuous) continuous_const))

def bowlPortNativeTarget (m : ℕ) (hm : 0<m) (a : Fin 4) : Set NativeHalfSpace :=
  {u | bowlPortRawInverse m hm a ((𝓡∂ 2) u)∈bowlPortWorldOpen m hm a}

theorem bowlPortNativeTarget_isOpen (m : ℕ) (hm : 0<m) (a : Fin 4) : IsOpen (bowlPortNativeTarget m hm a) :=
  (bowlPortWorldOpen_isOpen m hm a).preimage
    ((bowlPortRawInverse_smooth m hm a).continuous.comp (𝓡∂ 2).continuous_toFun)

theorem bowlPortNativeTarget_iff (m : ℕ) (hm : 0<m) (a : Fin 4) (u : NativeHalfSpace) :
    u∈bowlPortNativeTarget m hm a ↔
      PlanarLift.projection (bowlPortRawInverse m hm a ((𝓡∂ 2) u))∈bowlPortPriorityOpen m hm a ∧
      ((𝓡∂ 2) u) 0<1/8 ∧|((𝓡∂ 2) u) 1|<7*endRadius m hm a/4 := by
  change (_ ∧(portFoldInverse m hm a (portFoldAmbient m hm a (((𝓡∂ 2) u) 1,((𝓡∂ 2) u) 0))).2<1/8 ∧
    |(portFoldInverse m hm a (portFoldAmbient m hm a (((𝓡∂ 2) u) 1,((𝓡∂ 2) u) 0))).1|<7*endRadius m hm a/4) ↔_
  rw [portFoldInverse_fold]

theorem bowlPortRawInverse_mem (m : ℕ) (hm : 0<m) (a : Fin 4) (u : NativeHalfSpace)
    (hu : u∈bowlPortNativeTarget m hm a) : bowlPortRawInverse m hm a ((𝓡∂ 2) u)∈negativeBowlSet m hm :=
  portFold_mem_bowl_of_priority m hm a _ u.property hu.1

/-- Actual native inverse, literal on the TRUE target, with no smooth claim about the off-target junk. -/
def bowlPortNativeInverse (m : ℕ) (hm : 0<m) (a : Fin 4) (u : NativeHalfSpace) : Bowl m hm := by
  classical
  exact if hu : u∈bowlPortNativeTarget m hm a then
    ⟨bowlPortRawInverse m hm a ((𝓡∂ 2) u),bowlPortRawInverse_mem m hm a u hu⟩
  else bowlLift m hm (carrierBase m hm)

theorem bowlPortNativeInverse_ambient (m : ℕ) (hm : 0<m) (a : Fin 4) (u : NativeHalfSpace)
    (hu : u∈bowlPortNativeTarget m hm a) :
    (bowlPortNativeInverse m hm a u : Space)=bowlPortRawInverse m hm a ((𝓡∂ 2) u) := by
  simp only [bowlPortNativeInverse,dite_eq_left hu]

theorem bowlPortNativeForward_model (m : ℕ) (hm : 0<m) (a : Fin 4) (w : Bowl m hm) :
    (𝓡∂ 2) ((𝓡∂ 2).symm (bowlPortRawForward m hm a (w : Space)))=bowlPortRawForward m hm a (w : Space) := by
  apply (𝓡∂ 2).right_inv
  rw [range_modelWithCornersEuclideanHalfSpace]
  change 0≤-((w : Space) 2)
  exact neg_nonneg.mpr w.property.1

/-- Physical normal-first native chart on a true OPEN half-strip; closed windows are only compact restrictions. -/
def bowlPortChart (m : ℕ) (hm : 0<m) (a : Fin 4) : OpenPartialHomeomorph (Bowl m hm) NativeHalfSpace where
  toFun w:=(𝓡∂ 2).symm (bowlPortRawForward m hm a (w : Space))
  invFun:=bowlPortNativeInverse m hm a
  source:={w : Bowl m hm | (w : Space)∈bowlPortWorldOpen m hm a}
  target:=bowlPortNativeTarget m hm a
  map_source' := by
    intro w hw
    change bowlPortRawInverse m hm a ((𝓡∂ 2) ((𝓡∂ 2).symm (bowlPortRawForward m hm a (w : Space))))∈bowlPortWorldOpen m hm a
    rw [bowlPortNativeForward_model,bowlPortRawInverse_forward m hm a w hw.1]
    exact hw
  map_target' := by
    intro u hu
    change (bowlPortNativeInverse m hm a u : Space)∈bowlPortWorldOpen m hm a
    rw [bowlPortNativeInverse_ambient m hm a u hu]
    exact hu
  left_inv' := by
    intro w hw
    apply Subtype.ext
    have ht : (𝓡∂ 2).symm (bowlPortRawForward m hm a (w : Space))∈bowlPortNativeTarget m hm a := by
      change bowlPortRawInverse m hm a ((𝓡∂ 2) ((𝓡∂ 2).symm (bowlPortRawForward m hm a (w : Space))))∈bowlPortWorldOpen m hm a
      rw [bowlPortNativeForward_model,bowlPortRawInverse_forward m hm a w hw.1]
      exact hw
    rw [bowlPortNativeInverse_ambient m hm a _ ht,bowlPortNativeForward_model]
    exact bowlPortRawInverse_forward m hm a w hw.1
  right_inv' := by
    intro u hu
    rw [bowlPortNativeInverse_ambient m hm a u hu,bowlPortRawForward_inverse]
    exact (𝓡∂ 2).left_inv u
  open_source:=(bowlPortWorldOpen_isOpen m hm a).preimage continuous_subtype_val
  open_target:=bowlPortNativeTarget_isOpen m hm a
  continuousOn_toFun := by
    have hI : Continuous (𝓡∂ 2).symm:=by fun_prop
    exact (hI.comp ((bowlPortRawForward_smooth m hm a).continuous.comp continuous_subtype_val)).continuousOn
  continuousOn_invFun := by
    have hraw : Continuous (fun u : NativeHalfSpace=>bowlPortRawInverse m hm a ((𝓡∂ 2) u)):=
      (bowlPortRawInverse_smooth m hm a).continuous.comp (𝓡∂ 2).continuous_toFun
    have hv : ContinuousOn (fun u : NativeHalfSpace=>(bowlPortNativeInverse m hm a u : Space))
        (bowlPortNativeTarget m hm a) :=
      hraw.continuousOn.congr (fun u hu=>bowlPortNativeInverse_ambient m hm a u hu)
    exact Topology.IsInducing.subtypeVal.continuousOn_iff.mpr hv

@[simp] theorem bowlPortChart_source (m : ℕ) (hm : 0<m) (a : Fin 4) :
    (bowlPortChart m hm a).source={w : Bowl m hm | (w : Space)∈bowlPortWorldOpen m hm a} := rfl
@[simp] theorem bowlPortChart_target (m : ℕ) (hm : 0<m) (a : Fin 4) :
    (bowlPortChart m hm a).target=bowlPortNativeTarget m hm a := rfl
@[simp] theorem bowlPortChart_apply (m : ℕ) (hm : 0<m) (a : Fin 4) (w : Bowl m hm) :
    bowlPortChart m hm a w=(𝓡∂ 2).symm (bowlPortRawForward m hm a (w : Space)) := rfl

theorem bowlPortChart_symm_ambient (m : ℕ) (hm : 0<m) (a : Fin 4) (u : NativeHalfSpace)
    (hu : u∈(bowlPortChart m hm a).target) :
    ((bowlPortChart m hm a).symm u : Space)=bowlPortRawInverse m hm a ((𝓡∂ 2) u) :=
  bowlPortNativeInverse_ambient m hm a u hu

/-- The physical model inverse is used within its actual range on ALL actual bowl points. -/
theorem bowlPortChart_contMDiff (m : ℕ) (hm : 0<m) (a : Fin 4) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (bowlPortChart m hm a) := by
  rw [←contMDiffOn_univ]
  apply (𝓡∂ 2).contMDiffOn_symm.comp
    (((bowlPortRawForward_smooth m hm a).contMDiff.comp (bowlInclusion_contMDiff m hm)).contMDiffOn)
  intro w _
  rw [range_modelWithCornersEuclideanHalfSpace]
  change 0≤-((w : Space) 2)
  exact neg_nonneg.mpr w.property.1

theorem bowlPortChart_symm_contMDiffOn (m : ℕ) (hm : 0<m) (a : Fin 4) :
    ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ (bowlPortChart m hm a).symm (bowlPortChart m hm a).target := by
  intro u hu
  have hImm : IsImmersionAt (𝓡∂ 2) 𝓘(ℝ,Space) ∞ (Subtype.val : Bowl m hm→Space)
      ((bowlPortChart m hm a).symm u) :=
    ⟨ℝ,inferInstance,inferInstance,bowlInclusion_isImmersionAtOfComplement m hm _⟩
  have hreg : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (bowlPortChart m hm a).symm u := by
    apply (ContMDiffAt.iff_comp_isImmersionAt hImm).mpr
    constructor
    · exact (bowlPortChart m hm a).symm.continuousOn.continuousAt
        ((bowlPortChart m hm a).open_target.mem_nhds hu)
    · have hraw : ContMDiff (𝓡∂ 2) 𝓘(ℝ,Space) ∞
          (fun v : NativeHalfSpace=>bowlPortRawInverse m hm a ((𝓡∂ 2) v)):=
        (bowlPortRawInverse_smooth m hm a).contMDiff.comp (𝓡∂ 2).contMDiff
      apply hraw.contMDiffAt.congr_of_eventuallyEq
      exact ((bowlPortChart m hm a).open_target.eventually_mem hu).mono
        (fun v hv=>bowlPortChart_symm_ambient m hm a v hv)
  exact hreg.contMDiffWithinAt

theorem bowlPortChart_mem_maximalAtlas (m : ℕ) (hm : 0<m) (a : Fin 4) :
    bowlPortChart m hm a∈IsManifold.maximalAtlas (𝓡∂ 2) ∞ (Bowl m hm) :=
  (IsManifold.mem_maximalAtlas_iff_contMDiffOn _).mpr
    ⟨(bowlPortChart_contMDiff m hm a).contMDiffOn,bowlPortChart_symm_contMDiffOn m hm a⟩

def bowlPortPartialDiffeomorph (m : ℕ) (hm : 0<m) (a : Fin 4) :
    PartialDiffeomorph (𝓡∂ 2) (𝓡∂ 2) (Bowl m hm) NativeHalfSpace ∞ where
  toPartialEquiv:=(bowlPortChart m hm a).toPartialEquiv
  open_source:=(bowlPortChart m hm a).open_source
  open_target:=(bowlPortChart m hm a).open_target
  contMDiffOn_toFun:=(bowlPortChart_contMDiff m hm a).contMDiffOn
  contMDiffOn_invFun:=bowlPortChart_symm_contMDiffOn m hm a

theorem portFold_mem_open_native_port_source (m : ℕ) (hm : 0<m) (a : Fin 4) (q : ℝ×ℝ)
    (hq : q∈portFoldClosedWindow m hm a) : portFoldAmbient m hm a q∈bowlPortWorldOpen m hm a := by
  refine ⟨(bowlPortPriorityOpen_spec m hm a).2.1 (portFold_projection_mem_priorityCompact m hm a q hq),?_,?_⟩
  · change (portFoldInverse m hm a (portFoldAmbient m hm a q)).2<1/8
    rw [portFoldInverse_fold]
    linarith [hq.2.2]
  · rw [portFoldInverse_fold]
    have hy : |q.1|≤3*endRadius m hm a/2:=abs_le.mpr ⟨by linarith [hq.1.1],hq.1.2⟩
    linarith [endRadius_pos m hm a]

/-- Literal chart equality for ALL full closed caps, endpoints and ρ=0 included. -/
theorem portFold_native_chart_formula (m : ℕ) (hm : 0<m) (a : Fin 4) (q : ℝ×ℝ)
    (hq : q∈portFoldClosedWindow m hm a) :
    bowlPortChart m hm a ⟨portFoldAmbient m hm a q,portFold_mem_bowl m hm a q hq⟩=
      (𝓡∂ 2).symm (bowlPairCoordinates (q.2,q.1)) := by
  rw [bowlPortChart_apply,bowlPortRawForward_fold]


/-- Literal coordinate basis in raw Plane; its norm is NOT declared Euclidean. -/
def planeXUnit : Plane:=![(1 : ℝ),0]
def planeYUnit : Plane:=![(0 : ℝ),1]

theorem plane_basis_decomposition (v : Plane) : v=v 0 •planeXUnit+v 1 •planeYUnit := by
  ext i
  fin_cases i
  · change v 0=v 0*1+v 1*0
    ring
  · change v 1=v 0*0+v 1*1
    ring

/-- Actual partial derivatives, as coefficients of the genuine ambient derivative. -/
def definingGradientX (m : ℕ) (hm : 0<m) (p : Plane) : ℝ:=fderiv ℝ (definingFunction m hm) p planeXUnit
def definingGradientY (m : ℕ) (hm : 0<m) (p : Plane) : ℝ:=fderiv ℝ (definingFunction m hm) p planeYUnit

theorem definingGradientX_smooth (m : ℕ) (hm : 0<m) : ContDiff ℝ ∞ (definingGradientX m hm) :=
  ((definingFunction_smooth m hm).fderiv_right (by simp)).clm_apply contDiff_const

theorem definingGradientY_smooth (m : ℕ) (hm : 0<m) : ContDiff ℝ ∞ (definingGradientY m hm) :=
  ((definingFunction_smooth m hm).fderiv_right (by simp)).clm_apply contDiff_const

theorem definingFunction_fderiv_apply (m : ℕ) (hm : 0<m) (p v : Plane) :
    fderiv ℝ (definingFunction m hm) p v=definingGradientX m hm p*v 0+definingGradientY m hm p*v 1 := by
  calc
    fderiv ℝ (definingFunction m hm) p v=
        fderiv ℝ (definingFunction m hm) p (v 0 •planeXUnit+v 1 •planeYUnit) :=
      congrArg (fderiv ℝ (definingFunction m hm) p) (plane_basis_decomposition v)
    _=definingGradientX m hm p*v 0+definingGradientY m hm p*v 1 := by
      rw [map_add,map_smul,map_smul]
      change v 0*definingGradientX m hm p+v 1*definingGradientY m hm p=_
      ring

theorem definingGradient_pair_ne_zero (m : ℕ) (hm : 0<m) (p : Plane)
    (hp : p∈frontier (outerPlanarCarrier m hm)) :
    ¬(definingGradientX m hm p=0 ∧definingGradientY m hm p=0) := by
  rintro ⟨hx,hy⟩
  apply definingFunction_regular m hm p hp
  ext v
  rw [definingFunction_fderiv_apply,hx,hy]
  simp only [zero_mul,zero_add,zero_apply]

/-- Coordinate-gradient Euclidean normal to the actual level f(x,y)-z²=0.
No max-norm squared is used as a gradient denominator. -/
def bowlNormalAmbient (m : ℕ) (hm : 0<m) (w : Space) : Space :=
  ![definingGradientX m hm (PlanarLift.projection w),definingGradientY m hm (PlanarLift.projection w),-2*w 2]

theorem bowlNormalAmbient_smooth (m : ℕ) (hm : 0<m) : ContDiff ℝ ∞ (bowlNormalAmbient m hm) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact (definingGradientX_smooth m hm).comp PlanarLift.projection.contDiff
  · exact (definingGradientY_smooth m hm).comp PlanarLift.projection.contDiff
  · exact contDiff_const.mul (contDiff_apply ℝ ℝ 2)

/-- Actual normal is nonzero at EVERY bowl point, including every boundary point. -/
theorem bowlNormalAmbient_ne_zero (m : ℕ) (hm : 0<m) (w : Bowl m hm) :
    bowlNormalAmbient m hm (w : Space)≠0 := by
  intro hN
  by_cases hz : (w : Space) 2=0
  · have hf : definingFunction m hm (PlanarLift.projection (w : Space))=0 := by
      have h:=w.property.2
      rw [hz] at h
      simpa only [sq,zero_mul] using h.symm
    have hp:=(definingFunction_zero_iff m hm _).mp hf
    apply definingGradient_pair_ne_zero m hm _ hp
    have hx:=congrFun hN (0 : Fin 3)
    have hy:=congrFun hN (1 : Fin 3)
    exact ⟨hx,hy⟩
  · have h:=congrFun hN (2 : Fin 3)
    change -2*((w : Space) 2)=0 at h
    exact hz (by linarith)

/-- Actual global smooth level function; its gradient is the coordinate normal above. -/
def bowlLevel (m : ℕ) (hm : 0<m) (w : Space) : ℝ:=definingFunction m hm (PlanarLift.projection w)-(w 2)^2

theorem bowlLevel_smooth (m : ℕ) (hm : 0<m) : ContDiff ℝ ∞ (bowlLevel m hm) :=
  ((definingFunction_smooth m hm).comp PlanarLift.projection.contDiff).sub
    ((contDiff_apply ℝ ℝ (2 : Fin 3)).pow 2)

theorem bowlLevel_zero_on_bowl (m : ℕ) (hm : 0<m) (w : Bowl m hm) : bowlLevel m hm (w : Space)=0 := by
  change definingFunction m hm (PlanarLift.projection (w : Space))-((w : Space) 2)^2=0
  rw [←w.property.2,sub_self]

/-- Fixed inward vector along the WHOLE bowl boundary. Tangency/transversality are subsequent proved obligations. -/
def bowlInwardVector : Space:=![(0 : ℝ),0,-1]

theorem bowlInwardVector_ne_zero : bowlInwardVector≠0 := by
  intro h
  have h2:=congrFun h (2 : Fin 3)
  norm_num [bowlInwardVector] at h2


/-- Literal coordinate dot pairing; this is NOT the raw Pi max-norm squared. -/
def bowlNormalDot (m : ℕ) (hm : 0<m) (w v : Space) : ℝ :=
  bowlNormalAmbient m hm w 0*v 0+bowlNormalAmbient m hm w 1*v 1+bowlNormalAmbient m hm w 2*v 2

/-- The actual level derivative is exactly its Euclidean coordinate-gradient covector. -/
theorem bowlLevel_fderiv_apply (m : ℕ) (hm : 0<m) (w v : Space) :
    fderiv ℝ (bowlLevel m hm) w v=bowlNormalDot m hm w v := by
  have h:=(((definingFunction_smooth m hm).differentiable (by simp) (PlanarLift.projection w)).hasFDerivAt.comp w
      PlanarLift.projection.hasFDerivAt).sub
    ((ContinuousLinearMap.proj (2 : Fin 3) : Space→L[ℝ]ℝ).hasFDerivAt.pow 2)
  have hDF : fderiv ℝ (bowlLevel m hm) w=
      (fderiv ℝ (definingFunction m hm) (PlanarLift.projection w)).comp PlanarLift.projection-
        ((2 : ℝ)*w 2) •(ContinuousLinearMap.proj (2 : Fin 3) : Space→L[ℝ]ℝ) := by
    have hD : HasFDerivAt (bowlLevel m hm)
        ((fderiv ℝ (definingFunction m hm) (PlanarLift.projection w)).comp PlanarLift.projection-
          ((2 : ℝ)*w 2) •(ContinuousLinearMap.proj (2 : Fin 3) : Space→L[ℝ]ℝ)) w := by
      convert h using 1
      · rfl
      · apply ContinuousLinearMap.ext
        intro x
        simp only [sub_apply,smul_apply,nsmul_eq_mul]
        norm_num
    exact hD.fderiv
  rw [hDF]
  simp only [sub_apply,ContinuousLinearMap.comp_apply,smul_apply,
    ContinuousLinearMap.proj_apply,smul_eq_mul,definingFunction_fderiv_apply]
  change definingGradientX m hm (PlanarLift.projection w)*v 0+
    definingGradientY m hm (PlanarLift.projection w)*v 1-(2*w 2)*v 2=
    definingGradientX m hm (PlanarLift.projection w)*v 0+
      definingGradientY m hm (PlanarLift.projection w)*v 1+(-2*w 2)*v 2
  ring

/-- The actual level is zero on the WHOLE true open ambient inverse-chart domain, including signed boundary extensions. -/
theorem bowlLevel_zero_rawInverse (m : ℕ) (hm : 0<m) (a : BowlAtlasIndex m hm)
    (u : EuclideanSpace ℝ (Fin 2)) (hu : u∈bowlCoordinateOpen m hm a) :
    bowlLevel m hm (bowlRawInverse m hm a u)=0 := by
  cases a with
  | inl z=>
      have he:=congrArg (fun v : EuclideanSpace ℝ (Fin 2)=>v 0) ((bowlDefiningChart m hm z).right_inv hu)
      simp only [bowlDefiningChart_normal,bowlNormalSquare_zero] at he
      change definingFunction m hm (PlanarLift.projection (bowlBoundaryRawInverse m hm z u))-
        (bowlBoundaryRawInverse m hm z u 2)^2=0
      rw [projection_bowlBoundaryRawInverse,bowlBoundaryRawInverse_height,neg_sq,he,sub_self]
  | inr p=>
      have hi:=bowlInteriorInverse_mem_interior m hm p u hu
      have hB:=negativeBowlLift_mem m hm _ (interior_subset hi)
      change definingFunction m hm (PlanarLift.projection (negativeBowlLift m hm ((carrierInteriorAmbientChart m hm p).symm u)))-
        (negativeBowlLift m hm ((carrierInteriorAmbientChart m hm p).symm u) 2)^2=0
      rw [←hB.2,sub_self]

/-- Normal annihilates every ACTUAL chart tangent column, obtained by differentiating the true open level identity. -/
theorem bowlNormalDot_rawInverse_fderiv (m : ℕ) (hm : 0<m) (a : BowlAtlasIndex m hm)
    (u : EuclideanSpace ℝ (Fin 2)) (hu : u∈bowlCoordinateOpen m hm a) (v : EuclideanSpace ℝ (Fin 2)) :
    bowlNormalDot m hm (bowlRawInverse m hm a u) (fderiv ℝ (bowlRawInverse m hm a) u v)=0 := by
  have hg:=((bowlRawInverse_contDiffOn m hm a) u hu).contDiffAt ((bowlCoordinateOpen_isOpen m hm a).mem_nhds hu)
  have hcomp:=((bowlLevel_smooth m hm).differentiable (by simp) _).hasFDerivAt.comp u
    (hg.differentiableAt (by simp)).hasFDerivAt
  have he : (fun _ : EuclideanSpace ℝ (Fin 2)=>(0 : ℝ)) =ᶠ[𝓝 u]
      bowlLevel m hm ∘bowlRawInverse m hm a :=
    ((bowlCoordinateOpen_isOpen m hm a).eventually_mem hu).mono
      (fun x hx=>(bowlLevel_zero_rawInverse m hm a x hx).symm)
  have hZ:=(hcomp.congr_of_eventuallyEq he).unique (hasFDerivAt_const (0 : ℝ) u)
  have hV:=congrArg (fun L : EuclideanSpace ℝ (Fin 2)→L[ℝ]ℝ=>L v) hZ
  change fderiv ℝ (bowlLevel m hm) (bowlRawInverse m hm a u) (fderiv ℝ (bowlRawInverse m hm a) u v)=0 at hV
  rw [bowlLevel_fderiv_apply] at hV
  exact hV


/-- Actual polynomial derivative, valid on the whole ambient coordinate plane. -/
theorem bowlNormalSquare_hasFDerivAt (u : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt bowlNormalSquare
      (bowlPairCoordinates.toContinuousLinearMap.comp
        (((2*u 0) •boundaryNormalCoordinate).prod bowlTangentCoordinate)) u := by
  convert bowlPairCoordinates.hasFDerivAt.comp u
    ((boundaryNormalCoordinate.hasFDerivAt.pow 2).prodMk bowlTangentCoordinate.hasFDerivAt) using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro v
    ext i
    fin_cases i <;> simp [nsmul_eq_mul]

theorem bowlNormalSquare_normal_derivative_zero (u : EuclideanSpace ℝ (Fin 2)) (h0 : u 0=0) :
    fderiv ℝ bowlNormalSquare u normalUnit=0 := by
  rw [(bowlNormalSquare_hasFDerivAt u).fderiv]
  ext i
  fin_cases i <;> simp [normalUnit,h0]

/-- At every actual boundary chart coordinate, the normal column is the SAME constant inward vector.
The squaring construction forces its planar derivative to vanish at rho=0. -/
theorem bowlBoundaryRawInverse_normal_derivative (m : ℕ) (hm : 0<m) (z : Circle)
    (u : EuclideanSpace ℝ (Fin 2)) (hu : u∈bowlBoundaryCoordinateOpen m hm z) (h0 : u 0=0) :
    fderiv ℝ (bowlBoundaryRawInverse m hm z) u normalUnit=bowlInwardVector := by
  have hi:=((bowlDefiningChart_spec m hm z).2.2.2 (bowlNormalSquare u) hu).contDiffAt
    ((bowlDefiningChart m hm z).open_target.mem_nhds hu)
  have hP:=hi.differentiableAt (by simp)
  have hdP:=hP.hasFDerivAt.comp u (bowlNormalSquare_hasFDerivAt u)
  have hpair : bowlPairCoordinates ((0 : ℝ),0)=0:=by
    change bowlPairCoordinates (0 : ℝ×ℝ)=0
    exact map_zero bowlPairCoordinates
  have hInv:=((bowlBoundaryRawInverse_contDiffOn m hm z) u hu).contDiffAt
    ((bowlBoundaryCoordinateOpen_isOpen m hm z).mem_nhds hu)
  apply funext
  intro i
  fin_cases i
  · have h:=((ContinuousLinearMap.proj (0 : Fin 3) : Space→L[ℝ]ℝ).hasFDerivAt.comp u
      (hInv.differentiableAt (by simp)).hasFDerivAt).fderiv
    have hp:=((ContinuousLinearMap.proj (0 : Fin 2) : Plane→L[ℝ]ℝ).hasFDerivAt.comp u hdP).fderiv
    have he:=congrArg (fun L : EuclideanSpace ℝ (Fin 2)→L[ℝ]ℝ=>L normalUnit) (h.symm.trans hp)
    simpa [ContinuousLinearMap.comp_apply,normalUnit,h0,bowlInwardVector,hpair] using he
  · have h:=((ContinuousLinearMap.proj (1 : Fin 3) : Space→L[ℝ]ℝ).hasFDerivAt.comp u
      (hInv.differentiableAt (by simp)).hasFDerivAt).fderiv
    have hp:=((ContinuousLinearMap.proj (1 : Fin 2) : Plane→L[ℝ]ℝ).hasFDerivAt.comp u hdP).fderiv
    have he:=congrArg (fun L : EuclideanSpace ℝ (Fin 2)→L[ℝ]ℝ=>L normalUnit) (h.symm.trans hp)
    simpa [ContinuousLinearMap.comp_apply,normalUnit,h0,bowlInwardVector,hpair] using he
  · have h:=((ContinuousLinearMap.proj (2 : Fin 3) : Space→L[ℝ]ℝ).hasFDerivAt.comp u
      (hInv.differentiableAt (by simp)).hasFDerivAt).fderiv
    have hp : fderiv ℝ (fun v : EuclideanSpace ℝ (Fin 2)=>-boundaryNormalCoordinate v) u=
        -boundaryNormalCoordinate :=(boundaryNormalCoordinate.hasFDerivAt (x:=u)).neg.fderiv
    have he:=congrArg (fun L : EuclideanSpace ℝ (Fin 2)→L[ℝ]ℝ=>L normalUnit) (h.symm.trans hp)
    simpa [normalUnit,bowlInwardVector] using he


/-- Genuine local angular inverse. Its actual inverse is the positive angular source clock. -/
def bowlAngularChart (z₀ : Circle) : PartialDiffeomorph (𝓡 1) 𝓘(ℝ,ℝ) Circle ℝ ∞ where
  toPartialEquiv := {
    toFun z:=Complex.arg ((z₀⁻¹*z : Circle) : ℂ)
    invFun t:=z₀*Circle.exp t
    source:={z | ((z₀⁻¹*z : Circle) : ℂ)∈Complex.slitPlane}
    target:=Ioo (-Real.pi) Real.pi
    map_source':=by
      intro z hz
      exact ⟨Complex.neg_pi_lt_arg _,lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi hz)⟩
    map_target':=by
      intro t ht
      change ((z₀⁻¹*(z₀*Circle.exp t) : Circle) : ℂ)∈Complex.slitPlane
      rw [inv_mul_cancel_left]
      apply Complex.mem_slitPlane_iff_arg.mpr
      exact ⟨by rw [Circle.arg_exp ht.1 ht.2.le];exact ht.2.ne,Circle.coe_ne_zero _⟩
    left_inv':=by intro z _;rw [Circle.exp_arg,mul_inv_cancel_left]
    right_inv':=by intro t ht;rw [inv_mul_cancel_left,Circle.arg_exp ht.1 ht.2.le] }
  open_source:=Complex.isOpen_slitPlane.preimage
    (continuous_subtype_val.comp (continuous_const.mul continuous_id))
  open_target:=isOpen_Ioo
  contMDiffOn_toFun:=by
    intro z hz
    have hr : ContMDiff (𝓡 1) (𝓡 1) ∞ (fun z : Circle=>z₀⁻¹*z):=contMDiff_const.mul contMDiff_id
    have hc : ContMDiff (𝓡 1) 𝓘(ℝ,ℂ) ∞ (fun z : Circle=>((z₀⁻¹*z : Circle) : ℂ)):=
      (contMDiff_coe_sphere (E:=ℂ) (n:=1)).comp hr
    have ha : ContDiffAt ℝ ∞ Complex.arg ((z₀⁻¹*z : Circle) : ℂ) := by
      simpa only [Function.comp_def,Complex.imCLM_apply,Complex.log_im] using
        Complex.imCLM.contDiff.contDiffAt.comp _ ((Complex.contDiffAt_log (n:=∞) hz).restrict_scalars ℝ)
    exact (ha.contMDiffAt.comp z hc.contMDiffAt).contMDiffWithinAt
  contMDiffOn_invFun:=by
    exact (show ContMDiff 𝓘(ℝ,ℝ) (𝓡 1) ∞ (fun t : ℝ=>z₀*Circle.exp t) from
      contMDiff_const.mul contMDiff_circleExp).contMDiffOn

theorem bowlAngularChart_zero_target (z : Circle) : (0 : ℝ)∈(bowlAngularChart z).target :=
  ⟨neg_neg_of_pos Real.pi_pos,Real.pi_pos⟩

def bowlAngularCurve (m : ℕ) (hm : 0<m) (z : Circle) (t : ℝ) : Space :=
  (bowlBoundaryCircle m hm (z*Circle.exp t) : Space)

theorem bowlAngularCurve_smooth (m : ℕ) (hm : 0<m) (z : Circle) : ContDiff ℝ ∞ (bowlAngularCurve m hm z) :=
  ((bowlBoundaryCircle_ambient_smooth m hm).comp
    (show ContMDiff 𝓘(ℝ,ℝ) (𝓡 1) ∞ (fun t : ℝ=>z*Circle.exp t) from
      contMDiff_const.mul contMDiff_circleExp)).contDiff

@[simp] theorem bowlAngularCurve_zero (m : ℕ) (hm : 0<m) (z : Circle) :
    bowlAngularCurve m hm z 0=(bowlBoundaryCircle m hm z : Space) := by
  simp [bowlAngularCurve]

/-- Actual angular derivative is injective, by genuine local angular inverse and actual native immersions. -/
theorem bowlAngularCurve_fderiv_injective (m : ℕ) (hm : 0<m) (z : Circle) :
    Injective (fderiv ℝ (bowlAngularCurve m hm z) 0) := by
  have hAngular : IsLocalDiffeomorphAt 𝓘(ℝ,ℝ) (𝓡 1) ∞ (fun t : ℝ=>z*Circle.exp t) 0:=
    ⟨(bowlAngularChart z).symm,bowlAngularChart_zero_target z,fun _ _=>rfl⟩
  have hAngularReg : IsDiffImmersionAt 𝓘(ℝ,ℝ) (𝓡 1) (fun t : ℝ=>z*Circle.exp t) 0:=
    IsDiffImmersionAt.of_injective_of_finiteDimensional
      (hAngular.mfderivToContinuousLinearEquiv (by simp)).injective
  have hBoundary : IsDiffImmersionAt (𝓡 1) (𝓡∂ 2) (bowlBoundaryCircle m hm) (z*Circle.exp 0):=by
    simpa using bowlBoundaryCircle_isDiffImmersionAt m hm z
  have hIncl : IsDiffImmersionAt (𝓡∂ 2) 𝓘(ℝ,Space) (Subtype.val : Bowl m hm→Space)
      (bowlBoundaryCircle m hm (z*Circle.exp 0)):=
    (bowlInclusion_isImmersion m hm).isDiffImmersionAt (by simp) _
  have hreg : IsDiffImmersionAt 𝓘(ℝ,ℝ) 𝓘(ℝ,Space) (bowlAngularCurve m hm z) 0:=
    (hIncl.comp hBoundary).comp (f:=fun t : ℝ=>z*Circle.exp t) hAngularReg
  intro u v huv
  apply (NormedSpace.fromTangentSpace (𝕜:=ℝ) (0 : ℝ)).symm.injective
  apply hreg.mfderiv_injective
  rw [mfderiv_eq_fderiv]
  change (NormedSpace.fromTangentSpace (𝕜:=ℝ) (bowlAngularCurve m hm z 0)).symm
      (fderiv ℝ (bowlAngularCurve m hm z) 0
        ((NormedSpace.fromTangentSpace (𝕜:=ℝ) (0 : ℝ)) ((NormedSpace.fromTangentSpace (𝕜:=ℝ) (0 : ℝ)).symm u)))=
    (NormedSpace.fromTangentSpace (𝕜:=ℝ) (bowlAngularCurve m hm z 0)).symm
      (fderiv ℝ (bowlAngularCurve m hm z) 0
        ((NormedSpace.fromTangentSpace (𝕜:=ℝ) (0 : ℝ)) ((NormedSpace.fromTangentSpace (𝕜:=ℝ) (0 : ℝ)).symm v)))
  rw [(NormedSpace.fromTangentSpace (𝕜:=ℝ) (0 : ℝ)).apply_symm_apply,
    (NormedSpace.fromTangentSpace (𝕜:=ℝ) (0 : ℝ)).apply_symm_apply]
  exact congrArg (NormedSpace.fromTangentSpace (𝕜:=ℝ) (bowlAngularCurve m hm z 0)).symm huv

/-- Tangent of the SAME original positively oriented Circle clock, not a chosen chart tangent. -/
def bowlBoundaryAngularTangent (m : ℕ) (hm : 0<m) (z : Circle) : Space:=deriv (bowlAngularCurve m hm z) 0

theorem bowlBoundaryAngularTangent_ne_zero (m : ℕ) (hm : 0<m) (z : Circle) :
    bowlBoundaryAngularTangent m hm z≠0 := by
  intro hz
  change fderiv ℝ (bowlAngularCurve m hm z) 0 1=0 at hz
  have h : fderiv ℝ (bowlAngularCurve m hm z) 0 1=fderiv ℝ (bowlAngularCurve m hm z) 0 0:=by
    rw [map_zero]
    exact hz
  have h10:=(bowlAngularCurve_fderiv_injective m hm z) h
  norm_num at h10

theorem bowlAngularCurve_hasDerivAt (m : ℕ) (hm : 0<m) (z : Circle) :
    HasDerivAt (bowlAngularCurve m hm z) (bowlBoundaryAngularTangent m hm z) 0 :=
  ((bowlAngularCurve_smooth m hm z).differentiable (by simp) 0).hasDerivAt

theorem bowlBoundaryAngularTangent_height (m : ℕ) (hm : 0<m) (z : Circle) :
    bowlBoundaryAngularTangent m hm z 2=0 := by
  have h:=((ContinuousLinearMap.proj (2 : Fin 3) : Space→L[ℝ]ℝ).hasFDerivAt.comp_hasDerivAt 0
    (bowlAngularCurve_hasDerivAt m hm z))
  have he : (fun _ : ℝ=>(0 : ℝ))=ᶠ[𝓝 (0 : ℝ)]
      (fun t=>bowlAngularCurve m hm z t 2) :=by
    apply Filter.Eventually.of_forall
    intro t
    simp [bowlAngularCurve,bowlBoundaryCircle_ambient,PlanarLift.lift_height]
  exact (h.congr_of_eventuallyEq he).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))

theorem bowlNormalDot_boundaryAngularTangent (m : ℕ) (hm : 0<m) (z : Circle) :
    bowlNormalDot m hm (bowlBoundaryCircle m hm z : Space) (bowlBoundaryAngularTangent m hm z)=0 := by
  have h:=((bowlLevel_smooth m hm).differentiable (by simp) (bowlAngularCurve m hm z 0)).hasFDerivAt.comp_hasDerivAt 0
    (bowlAngularCurve_hasDerivAt m hm z)
  have he : (fun _ : ℝ=>(0 : ℝ))=ᶠ[𝓝 (0 : ℝ)] (bowlLevel m hm ∘bowlAngularCurve m hm z) :=by
    apply Filter.Eventually.of_forall
    intro t
    exact (bowlLevel_zero_on_bowl m hm (bowlBoundaryCircle m hm (z*Circle.exp t))).symm
  have hz:=(h.congr_of_eventuallyEq he).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  simpa only [bowlAngularCurve_zero,bowlLevel_fderiv_apply] using hz


/-- An actual global Euclidean-coordinate family for computing the angular jet locally on Circle.
The Circle chart inverse is smooth on its actual univ target. -/
def bowlAngularChartFamily (m : ℕ) (hm : 0<m) (z : Circle)
    (q : EuclideanSpace ℝ (Fin 1)×ℝ) : Space:=
  (bowlBoundaryCircle m hm ((bowlCircleChart z).symm q.1*Circle.exp q.2) : Space)

theorem bowlAngularChartFamily_smooth (m : ℕ) (hm : 0<m) (z : Circle) :
    ContDiff ℝ ∞ (bowlAngularChartFamily m hm z) :=by
  have harg : ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin 1)×ℝ) (𝓡 1) ∞
      (fun q : EuclideanSpace ℝ (Fin 1)×ℝ=>(bowlCircleChart z).symm q.1*Circle.exp q.2):=
    by
      rw [modelWithCornersSelf_prod,←chartedSpaceSelf_prod]
      exact ((bowlCircleChart_symm_contMDiff z).comp contMDiff_fst).mul
        (contMDiff_circleExp.comp contMDiff_snd)
  exact ((bowlBoundaryCircle_ambient_smooth m hm).comp harg).contDiff

def bowlAngularChartJet (m : ℕ) (hm : 0<m) (z : Circle)
    (u : EuclideanSpace ℝ (Fin 1)) : Space:=
  fderiv ℝ (bowlAngularChartFamily m hm z) (u,0) ((0 : EuclideanSpace ℝ (Fin 1)),1)

theorem bowlAngularChartJet_smooth (m : ℕ) (hm : 0<m) (z : Circle) :
    ContDiff ℝ ∞ (bowlAngularChartJet m hm z) :=
  ((bowlAngularChartFamily_smooth m hm z).contDiff_fderiv_apply (by simp)).comp
    ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const)

theorem bowlAngularChartJet_eq (m : ℕ) (hm : 0<m) (z : Circle) (u : EuclideanSpace ℝ (Fin 1)) :
    bowlAngularChartJet m hm z u=bowlBoundaryAngularTangent m hm ((bowlCircleChart z).symm u) :=by
  have hline : HasDerivAt (fun t : ℝ=>(u,t)) ((0 : EuclideanSpace ℝ (Fin 1)),1) 0:=
    (hasDerivAt_const (0 : ℝ) u).prodMk (hasDerivAt_id (0 : ℝ))
  have h:=((bowlAngularChartFamily_smooth m hm z).differentiable (by simp) (u,0)).hasFDerivAt.comp_hasDerivAt 0 hline
  exact h.unique (bowlAngularCurve_hasDerivAt m hm ((bowlCircleChart z).symm u))

/-- WHOLE actual positive angular tangent is native C∞ on Circle, proved via genuine local Euclidean jets. -/
theorem bowlBoundaryAngularTangent_contMDiff (m : ℕ) (hm : 0<m) :
    ContMDiff (𝓡 1) 𝓘(ℝ,Space) ∞ (bowlBoundaryAngularTangent m hm) :=by
  intro z
  have hz : z∈(bowlCircleChart z).source:=mem_chart_source (EuclideanSpace ℝ (Fin 1)) z
  have hc : ContMDiffOn (𝓡 1) 𝓘(ℝ,EuclideanSpace ℝ (Fin 1)) ∞
      (bowlCircleChart z) (bowlCircleChart z).source:=contMDiffOn_chart
  have hG:=((bowlAngularChartJet_smooth m hm z).contMDiff.contMDiffAt.comp z
    ((hc z hz).contMDiffAt ((bowlCircleChart z).open_source.mem_nhds hz)))
  apply hG.congr_of_eventuallyEq
  filter_upwards [(bowlCircleChart z).open_source.eventually_mem hz] with v hv
  change bowlBoundaryAngularTangent m hm v=bowlAngularChartJet m hm z (bowlCircleChart z v)
  rw [bowlAngularChartJet_eq,(bowlCircleChart z).left_inv hv]

/-- Actual derivative of the literal signed physical normal, on the full plane. -/
theorem portSignedNormal_fderiv_apply (m : ℕ) (hm : 0<m) (a : Fin 4) (p v : Plane) :
    fderiv ℝ (portSignedNormal m hm a) p v=
      insideSign a*strandSign (attachingSides a)*(v 0-
        deriv (endClock m hm a) (p 1-physicalTranslation m (endBox m hm a) 1)*v 1) :=by
  have hc:=((endClock_smooth m hm a).differentiable (by simp)
    (p 1-physicalTranslation m (endBox m hm a) 1)).hasDerivAt.hasFDerivAt
  have hY:=((ContinuousLinearMap.proj (1 : Fin 2) : Plane→L[ℝ]ℝ).hasFDerivAt (x:=p)).sub_const
    (physicalTranslation m (endBox m hm a) 1)
  have hX:=((ContinuousLinearMap.proj (0 : Fin 2) : Plane→L[ℝ]ℝ).hasFDerivAt (x:=p)).sub_const
    (physicalTranslation m (endBox m hm a) 0)
  have hd : HasFDerivAt (portSignedNormal m hm a)
      ((insideSign a*strandSign (attachingSides a)) •
        ((ContinuousLinearMap.proj (0 : Fin 2) : Plane→L[ℝ]ℝ)-
          deriv (endClock m hm a) (p 1-physicalTranslation m (endBox m hm a) 1) •
            (ContinuousLinearMap.proj (1 : Fin 2) : Plane→L[ℝ]ℝ))) p :=by
    convert ((hX.sub (hc.comp p hY)).const_mul (strandSign (attachingSides a))).const_mul (insideSign a) using 1
    · rfl
    · apply ContinuousLinearMap.ext
      intro x
      change (insideSign a*strandSign (attachingSides a))*(x 0-
        deriv (endClock m hm a) (p 1-physicalTranslation m (endBox m hm a) 1)*x 1)=
        insideSign a*(strandSign (attachingSides a)*(x 0-x 1*
          deriv (endClock m hm a) (p 1-physicalTranslation m (endBox m hm a) 1)))
      ring
  rw [hd.fderiv]
  rfl

@[simp] theorem portFoldAmbient_x (m : ℕ) (hm : 0<m) (a : Fin 4) (q : ℝ×ℝ) :
    portFoldAmbient m hm a q 0=physicalTranslation m (endBox m hm a) 0+endClock m hm a q.1+
      strandSign (attachingSides a)*(insideSign a*q.2^2) :=
  congrArg (fun p : Plane=>p 0) (portFoldAmbient_projection m hm a q)

@[simp] theorem portFoldAmbient_y (m : ℕ) (hm : 0<m) (a : Fin 4) (q : ℝ×ℝ) :
    portFoldAmbient m hm a q 1=physicalTranslation m (endBox m hm a) 1+q.1 :=
  congrArg (fun p : Plane=>p 1) (portFoldAmbient_projection m hm a q)

theorem portFold_y_hasDerivAt (m : ℕ) (hm : 0<m) (a : Fin 4) (y ρ : ℝ) :
    HasDerivAt (fun t : ℝ=>portFoldAmbient m hm a (t,ρ))
      ![deriv (endClock m hm a) y,1,0] y :=by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · change HasDerivAt (fun t : ℝ=>portFoldAmbient m hm a (t,ρ) (0 : Fin 3))
      (deriv (endClock m hm a) y) y
    simpa only [portFoldAmbient_x] using
      (((endClock_smooth m hm a).differentiable (by simp) y).hasDerivAt.const_add
        (physicalTranslation m (endBox m hm a) 0)).add_const
          (strandSign (attachingSides a)*(insideSign a*ρ^2))
  · change HasDerivAt (fun t : ℝ=>portFoldAmbient m hm a (t,ρ) (1 : Fin 3)) (1 : ℝ) y
    simpa only [portFoldAmbient_y,id_eq] using
      (hasDerivAt_id y).const_add (physicalTranslation m (endBox m hm a) 1)
  · change HasDerivAt (fun t : ℝ=>portFoldAmbient m hm a (t,ρ) (2 : Fin 3)) (0 : ℝ) y
    simpa only [portFoldAmbient_height] using
      hasDerivAt_const y (-ρ)

theorem portFold_rho_hasDerivAt_axis (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ) :
    HasDerivAt (fun t : ℝ=>portFoldAmbient m hm a (y,t)) bowlInwardVector 0 :=by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [bowlInwardVector] using
      ((((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (insideSign a)).const_mul
        (strandSign (attachingSides a))).const_add
          (physicalTranslation m (endBox m hm a) 0+endClock m hm a y)
  · simpa [bowlInwardVector] using hasDerivAt_const (0 : ℝ)
      (physicalTranslation m (endBox m hm a) 1+y)
  · change HasDerivAt (fun t : ℝ=>portFoldAmbient m hm a (y,t) (2 : Fin 3)) (-1 : ℝ) 0
    rw [show (fun t : ℝ=>portFoldAmbient m hm a (y,t) (2 : Fin 3))=(fun t : ℝ=>-t) from funext (fun _=>rfl)]
    convert! (hasDerivAt_id (0 : ℝ)).neg using 1

theorem portFold_fderiv_y (m : ℕ) (hm : 0<m) (a : Fin 4) (y ρ : ℝ) :
    fderiv ℝ (portFoldAmbient m hm a) (y,ρ) (1,0)=![deriv (endClock m hm a) y,1,0] :=by
  have h:=((portFoldAmbient_smooth m hm a).differentiable (by simp) (y,ρ)).hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_id y).prodMk (hasDerivAt_const y ρ))
  exact h.unique (portFold_y_hasDerivAt m hm a y ρ)

theorem portFold_fderiv_rho_axis (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ) :
    fderiv ℝ (portFoldAmbient m hm a) (y,0) (0,1)=bowlInwardVector :=by
  have h:=((portFoldAmbient_smooth m hm a).differentiable (by simp) (y,0)).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_const (0 : ℝ) y).prodMk (hasDerivAt_id (0 : ℝ)))
  exact h.unique (portFold_rho_hasDerivAt_axis m hm a y)

/-- Actual selected f jets on every full closed port axis, from its genuine open priority germ. -/
theorem definingGradient_axis (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
    (hy : y∈Icc (-3*endRadius m hm a/2) (3*endRadius m hm a/2)) :
    definingGradientX m hm (endPlaneForward m hm a (y,0))=insideSign a*strandSign (attachingSides a) ∧
      definingGradientY m hm (endPlaneForward m hm a (y,0))=
        -(insideSign a*strandSign (attachingSides a))*deriv (endClock m hm a) y :=by
  have hp : endPlaneForward m hm a (y,0)∈portPriorityCompact m hm a:=
    ⟨(y,0),⟨hy,by constructor <;> norm_num⟩,rfl⟩
  have hV:=(bowlPortPriorityOpen_spec m hm a).2.1 hp
  have he : definingFunction m hm=ᶠ[𝓝 (endPlaneForward m hm a (y,0))] portSignedNormal m hm a:=
    ((bowlPortPriorityOpen_spec m hm a).1.eventually_mem hV).mono
      (fun p hp=>(bowlPortPriorityOpen_spec m hm a).2.2.2 hp)
  constructor
  · rw [definingGradientX,he.fderiv_eq,portSignedNormal_fderiv_apply]
    simp [planeXUnit,endPlaneForward]
  · rw [definingGradientY,he.fderiv_eq,portSignedNormal_fderiv_apply]
    simp [planeYUnit,endPlaneForward]

theorem bowlNormalAmbient_port_axis (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
    (hy : y∈Icc (-3*endRadius m hm a/2) (3*endRadius m hm a/2)) :
    bowlNormalAmbient m hm (portFoldAmbient m hm a (y,0))=
      ![insideSign a*strandSign (attachingSides a),
        -(insideSign a*strandSign (attachingSides a))*deriv (endClock m hm a) y,0] :=by
  have hp : PlanarLift.projection (portFoldAmbient m hm a (y,0))=endPlaneForward m hm a (y,0):=by
    simp only [portFoldAmbient_projection,sq,mul_zero]
  ext i
  fin_cases i
  · change definingGradientX m hm (PlanarLift.projection (portFoldAmbient m hm a (y,0)))=
      insideSign a*strandSign (attachingSides a)
    rw [hp,(definingGradient_axis m hm a y hy).1]
  · change definingGradientY m hm (PlanarLift.projection (portFoldAmbient m hm a (y,0)))=
      -(insideSign a*strandSign (attachingSides a))*deriv (endClock m hm a) y
    rw [hp,(definingGradient_axis m hm a y hy).2]
  · simp [bowlNormalAmbient]

/-- Three ordered physical rows with an explicit Matrix carrier, avoiding semireducible Fin succ aliases. -/
def bowlThreeRows (a b c : Space) : Matrix (Fin 3) (Fin 3) ℝ:=
  fun i j=>if i=0 then a j else if i=1 then b j else c j

theorem bowlThreeRows_det (a b c : Space) :
    Matrix.det (bowlThreeRows a b c)=
      a 0*b 1*c 2-a 0*b 2*c 1-a 1*b 0*c 2+a 1*b 2*c 0+a 2*b 0*c 1-a 2*b 1*c 0 :=by
  rw [Matrix.det_fin_three]
  simp only [bowlThreeRows]
  norm_num

/-- Actual row order: N, d/dy physical fold, d/drho physical fold. -/
def portFoldBoundaryFrame (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ) : Matrix (Fin 3) (Fin 3) ℝ:=
  bowlThreeRows (bowlNormalAmbient m hm (portFoldAmbient m hm a (y,0)))
    (fderiv ℝ (portFoldAmbient m hm a) (y,0) (1,0))
    (fderiv ℝ (portFoldAmbient m hm a) (y,0) (0,1))

theorem portFoldBoundaryFrame_det (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
    (hy : y∈Icc (-3*endRadius m hm a/2) (3*endRadius m hm a/2)) :
    (portFoldBoundaryFrame m hm a y).det=
      -insideSign a*strandSign (attachingSides a)*(1+(deriv (endClock m hm a) y)^2) :=by
  unfold portFoldBoundaryFrame
  rw [bowlNormalAmbient_port_axis m hm a y hy,portFold_fderiv_y,portFold_fderiv_rho_axis]
  rw [bowlThreeRows_det]
  change (insideSign a*strandSign (attachingSides a))*1*(-1)-
      (insideSign a*strandSign (attachingSides a))*0*0-
      (-(insideSign a*strandSign (attachingSides a))*deriv (endClock m hm a) y)*deriv (endClock m hm a) y*(-1)+
      (-(insideSign a*strandSign (attachingSides a))*deriv (endClock m hm a) y)*0*0+
      0*deriv (endClock m hm a) y*0-0*1*0=_
  ring

/-- Four exact signed calibration coefficients; independent of arbitrary inward-chart tangent choices. -/
theorem port_orientation_coefficients (a : Fin 4) :
    -insideSign a*strandSign (attachingSides a)=(![-1,-1,1,1] : Fin 4→ℝ) a :=by
  fin_cases a <;> norm_num [insideSign,attachingSides,strandSign]

/-- Native order (rho,y) reverses the raw (y,rho) determinant. -/
theorem portFoldBoundaryFrame_native_swap_det (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
    (hy : y∈Icc (-3*endRadius m hm a/2) (3*endRadius m hm a/2)) :
    Matrix.det (bowlThreeRows (bowlNormalAmbient m hm (portFoldAmbient m hm a (y,0)))
        (fderiv ℝ (portFoldAmbient m hm a) (y,0) (0,1))
        (fderiv ℝ (portFoldAmbient m hm a) (y,0) (1,0)))=
      insideSign a*strandSign (attachingSides a)*(1+(deriv (endClock m hm a) y)^2) :=by
  rw [bowlNormalAmbient_port_axis m hm a y hy,portFold_fderiv_y,portFold_fderiv_rho_axis]
  rw [bowlThreeRows_det]
  change (insideSign a*strandSign (attachingSides a))*0*0-
      (insideSign a*strandSign (attachingSides a))*(-1)*1-
      (-(insideSign a*strandSign (attachingSides a))*deriv (endClock m hm a) y)*0*0+
      (-(insideSign a*strandSign (attachingSides a))*deriv (endClock m hm a) y)*(-1)*deriv (endClock m hm a) y+
      0*0*1-0*0*deriv (endClock m hm a) y=_
  ring
/-- Actual normal column of the WHOLE boundary atlas, at every SAME Circle point. -/
theorem bowlBoundaryInward_column (m : ℕ) (hm : 0<m) (z : Circle) :
    fderiv ℝ (bowlBoundaryRawInverse m hm z)
      ((𝓡∂ 2) (bowlBoundaryChart m hm z (bowlBoundaryCircle m hm z))) normalUnit=bowlInwardVector :=by
  have hu:=bowlNativeChart_target_in_coordinateOpen m hm (Sum.inl z) _
    ((bowlBoundaryChart m hm z).map_source (bowlBoundaryChart_mem_source m hm z))
  apply bowlBoundaryRawInverse_normal_derivative m hm z _ hu
  have he:=bowlNativeChart_model m hm (Sum.inl z) (bowlBoundaryCircle m hm z)
    (bowlBoundaryChart_mem_source m hm z)
  have hzero:=congrArg (fun v : EuclideanSpace ℝ (Fin 2)=>v 0) he
  calc
    _=bowlBoundaryRawForward m hm z (bowlBoundaryCircle m hm z : Space) 0:=hzero
    _=0:=by rw [bowlBoundaryRawForward_zero,bowlBoundaryCircle_ambient,PlanarLift.lift_height,neg_zero]

/-- WHOLE generated inward vector and SAME positive angular tangent have actual rank two. -/
theorem bowlBoundaryFrame_pair_injective (m : ℕ) (hm : 0<m) (z : Circle) :
    Injective (fun q : ℝ×ℝ=>q.1 •bowlInwardVector+q.2 •bowlBoundaryAngularTangent m hm z) :=by
  intro q v hqv
  change q.1 •bowlInwardVector+q.2 •bowlBoundaryAngularTangent m hm z=
    v.1 •bowlInwardVector+v.2 •bowlBoundaryAngularTangent m hm z at hqv
  have hz:=congrFun hqv (2 : Fin 3)
  change q.1*(-1)+q.2*bowlBoundaryAngularTangent m hm z 2=
    v.1*(-1)+v.2*bowlBoundaryAngularTangent m hm z 2 at hz
  rw [bowlBoundaryAngularTangent_height] at hz
  have h1 : q.1=v.1:=by linarith
  have h2 : q.2=v.2:=by
    have he : q.2 •bowlBoundaryAngularTangent m hm z=v.2 •bowlBoundaryAngularTangent m hm z:=by
      rw [h1] at hqv
      exact add_left_cancel hqv
    have hzero : (q.2-v.2) •bowlBoundaryAngularTangent m hm z=0:=by rw [sub_smul,he,sub_self]
    rcases smul_eq_zero.mp hzero with hs|ht
    · exact sub_eq_zero.mp hs
    · exact False.elim ((bowlBoundaryAngularTangent_ne_zero m hm z) ht)
  exact Prod.ext h1 h2

/-- Row order for the boundary convention: ambient N, OUTWARD tangent -V, positive angular tangent T. -/
def bowlBoundaryOrientationFrame (m : ℕ) (hm : 0<m) (z : Circle) : Matrix (Fin 3) (Fin 3) ℝ:=
  bowlThreeRows (bowlNormalAmbient m hm (bowlBoundaryCircle m hm z : Space)) (-bowlInwardVector)
    (bowlBoundaryAngularTangent m hm z)

def bowlBoundaryOrientationDet (m : ℕ) (hm : 0<m) (z : Circle) : ℝ:=
  (bowlBoundaryOrientationFrame m hm z).det

theorem bowlBoundaryOrientationDet_formula (m : ℕ) (hm : 0<m) (z : Circle) :
    bowlBoundaryOrientationDet m hm z=
      bowlNormalAmbient m hm (bowlBoundaryCircle m hm z : Space) 1*bowlBoundaryAngularTangent m hm z 0-
        bowlNormalAmbient m hm (bowlBoundaryCircle m hm z : Space) 0*bowlBoundaryAngularTangent m hm z 1 :=by
  unfold bowlBoundaryOrientationDet bowlBoundaryOrientationFrame
  rw [bowlThreeRows_det]
  have h0 : (-bowlInwardVector) (0 : Fin 3)=(0 : ℝ):=by change -(0 : ℝ)=0;exact neg_zero
  have h1 : (-bowlInwardVector) (1 : Fin 3)=(0 : ℝ):=by change -(0 : ℝ)=0;exact neg_zero
  have h2 : (-bowlInwardVector) (2 : Fin 3)=(1 : ℝ):=by change -(-1 : ℝ)=1;norm_num
  rw [h0,h1,h2]
  ring

/-- Nonzero WHOLE boundary determinant follows from genuine regular normal and tangent annihilation. -/
theorem bowlBoundaryOrientationDet_ne_zero (m : ℕ) (hm : 0<m) (z : Circle) :
    bowlBoundaryOrientationDet m hm z≠0 :=by
  let N:=bowlNormalAmbient m hm (bowlBoundaryCircle m hm z : Space)
  let T:=bowlBoundaryAngularTangent m hm z
  have hN : ¬(N 0=0 ∧N 1=0):=by
    have hp : PlanarLift.projection (bowlBoundaryCircle m hm z : Space)∈frontier (outerPlanarCarrier m hm):=by
      rw [bowlBoundaryCircle_ambient,PlanarLift.projection_lift,outerPlanarCarrier_frontier]
      exact ⟨z,rfl⟩
    exact definingGradient_pair_ne_zero m hm _ hp
  have hT : ¬(T 0=0 ∧T 1=0):=by
    rintro ⟨h0,h1⟩
    apply bowlBoundaryAngularTangent_ne_zero m hm z
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact bowlBoundaryAngularTangent_height m hm z
  have hNsq : 0<(N 0)^2+(N 1)^2:=by
    by_cases h0 : N 0=0
    · have h1 : N 1≠0:=fun h1=>hN ⟨h0,h1⟩
      nlinarith [sq_pos_of_ne_zero h1,sq_nonneg (N 0)]
    · nlinarith [sq_pos_of_ne_zero h0,sq_nonneg (N 1)]
  have hTsq : 0<(T 0)^2+(T 1)^2:=by
    by_cases h0 : T 0=0
    · have h1 : T 1≠0:=fun h1=>hT ⟨h0,h1⟩
      nlinarith [sq_pos_of_ne_zero h1,sq_nonneg (T 0)]
    · nlinarith [sq_pos_of_ne_zero h0,sq_nonneg (T 1)]
  have horth : N 0*T 0+N 1*T 1=0:=by
    have h:=bowlNormalDot_boundaryAngularTangent m hm z
    simpa only [bowlNormalDot,bowlBoundaryAngularTangent_height,mul_zero,add_zero] using h
  intro hd
  rw [bowlBoundaryOrientationDet_formula] at hd
  change N 1*T 0-N 0*T 1=0 at hd
  have hid : ((N 0)^2+(N 1)^2)*((T 0)^2+(T 1)^2)=
      (N 0*T 0+N 1*T 1)^2+(N 1*T 0-N 0*T 1)^2:=by ring
  rw [horth,hd] at hid
  have hpos:=mul_pos hNsq hTsq
  have hid0:=hid.trans (show (0 : ℝ)^2+0^2=0 by norm_num)
  exact (ne_of_gt hpos) hid0

/-- WHOLE determinant is actual native C∞, hence continuous, with no chosen orientation assumption. -/
theorem bowlBoundaryOrientationDet_contMDiff (m : ℕ) (hm : 0<m) :
    ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ (bowlBoundaryOrientationDet m hm) :=by
  have hN : ContMDiff (𝓡 1) 𝓘(ℝ,Space) ∞
      (fun z : Circle=>bowlNormalAmbient m hm (bowlBoundaryCircle m hm z : Space)):=
    (bowlNormalAmbient_smooth m hm).contMDiff.comp (bowlBoundaryCircle_ambient_smooth m hm)
  have hT:=bowlBoundaryAngularTangent_contMDiff m hm
  have hN0:=((ContinuousLinearMap.proj (0 : Fin 3) : Space→L[ℝ]ℝ).contMDiff.comp hN)
  have hN1:=((ContinuousLinearMap.proj (1 : Fin 3) : Space→L[ℝ]ℝ).contMDiff.comp hN)
  have hT0:=((ContinuousLinearMap.proj (0 : Fin 3) : Space→L[ℝ]ℝ).contMDiff.comp hT)
  have hT1:=((ContinuousLinearMap.proj (1 : Fin 3) : Space→L[ℝ]ℝ).contMDiff.comp hT)
  have he : bowlBoundaryOrientationDet m hm=(fun z : Circle=>
      bowlNormalAmbient m hm (bowlBoundaryCircle m hm z : Space) 1*bowlBoundaryAngularTangent m hm z 0-
        bowlNormalAmbient m hm (bowlBoundaryCircle m hm z : Space) 0*bowlBoundaryAngularTangent m hm z 1):=
    funext (bowlBoundaryOrientationDet_formula m hm)
  rw [he]
  exact (hN1.mul hT0).sub (hN0.mul hT1)

/-- Orientation is GENERATED from the actual literal basepoint 1; its value is not supplied as a field. -/
def bowlGeneratedOrientationSign (m : ℕ) (hm : 0<m) : ℝ:=
  if 0<bowlBoundaryOrientationDet m hm 1 then 1 else -1

theorem bowlGeneratedOrientationSign_unit (m : ℕ) (hm : 0<m) :
    bowlGeneratedOrientationSign m hm=1 ∨bowlGeneratedOrientationSign m hm=-1 :=by
  unfold bowlGeneratedOrientationSign
  split_ifs <;> simp

/-- Actual connected Circle excludes a sign change: the SAME generated orientation has positive boundary convention everywhere. -/
theorem bowlGeneratedOrientation_positive_boundary (m : ℕ) (hm : 0<m) (z : Circle) :
    0<bowlGeneratedOrientationSign m hm*bowlBoundaryOrientationDet m hm z :=by
  have hc : Continuous (bowlBoundaryOrientationDet m hm):=(bowlBoundaryOrientationDet_contMDiff m hm).continuous
  have hne:=bowlBoundaryOrientationDet_ne_zero m hm z
  unfold bowlGeneratedOrientationSign
  split_ifs with h1
  · have hz : 0<bowlBoundaryOrientationDet m hm z:=by
      by_contra hnot
      have hzle : bowlBoundaryOrientationDet m hm z≤0:=le_of_not_gt hnot
      obtain ⟨w,_,hw⟩:=(isPreconnected_univ.intermediate_value (mem_univ z) (mem_univ (1 : Circle)) hc.continuousOn)
        (show (0 : ℝ)∈Icc (bowlBoundaryOrientationDet m hm z) (bowlBoundaryOrientationDet m hm 1) from ⟨hzle,h1.le⟩)
      exact (bowlBoundaryOrientationDet_ne_zero m hm w) hw
    simpa only [one_mul] using hz
  · have h1lt : bowlBoundaryOrientationDet m hm 1<0:=
      lt_of_le_of_ne (le_of_not_gt h1) (bowlBoundaryOrientationDet_ne_zero m hm 1)
    have hz : bowlBoundaryOrientationDet m hm z<0:=by
      by_contra hnot
      have hzge : 0≤bowlBoundaryOrientationDet m hm z:=le_of_not_gt hnot
      obtain ⟨w,_,hw⟩:=(isPreconnected_univ.intermediate_value (mem_univ (1 : Circle)) (mem_univ z) hc.continuousOn)
        (show (0 : ℝ)∈Icc (bowlBoundaryOrientationDet m hm 1) (bowlBoundaryOrientationDet m hm z) from ⟨h1lt.le,hzge⟩)
      exact (bowlBoundaryOrientationDet_ne_zero m hm w) hw
    simpa only [neg_one_mul] using neg_pos.mpr hz

/-- Actual center of the native normal-first boundary chart, with zero normal coordinate. -/
def bowlBoundaryCoordinateCenter (m : ℕ) (hm : 0<m) (z : Circle) : EuclideanSpace ℝ (Fin 2):=
  (𝓡∂ 2) (bowlBoundaryChart m hm z (bowlBoundaryCircle m hm z))

theorem bowlBoundaryCoordinateCenter_zero (m : ℕ) (hm : 0<m) (z : Circle) :
    bowlBoundaryCoordinateCenter m hm z 0=0 :=by
  have he:=bowlNativeChart_model m hm (Sum.inl z) (bowlBoundaryCircle m hm z)
    (bowlBoundaryChart_mem_source m hm z)
  have hzero:=congrArg (fun v : EuclideanSpace ℝ (Fin 2)=>v 0) he
  calc
    _=bowlBoundaryRawForward m hm z (bowlBoundaryCircle m hm z : Space) 0:=hzero
    _=0:=by rw [bowlBoundaryRawForward_zero,bowlBoundaryCircle_ambient,PlanarLift.lift_height,neg_zero]

/-- Every whole boundary point has a TRUE inward germ in the actual bowl, not just a chosen vector label. -/
theorem exists_bowlBoundaryInward_germ (m : ℕ) (hm : 0<m) (z : Circle) :
    ∃ ε : ℝ, 0<ε ∧∀ρ∈Ico (0 : ℝ) ε,
      bowlBoundaryRawInverse m hm z (bowlBoundaryCoordinateCenter m hm z+ρ •normalUnit)∈negativeBowlSet m hm ∧
        bowlBoundaryRawInverse m hm z (bowlBoundaryCoordinateCenter m hm z+ρ •normalUnit) 2=-ρ :=by
  have hu : bowlBoundaryCoordinateCenter m hm z∈bowlBoundaryCoordinateOpen m hm z:=
    bowlNativeChart_target_in_coordinateOpen m hm (Sum.inl z) _
      ((bowlBoundaryChart m hm z).map_source (bowlBoundaryChart_mem_source m hm z))
  have hc : ContinuousAt (fun ρ : ℝ=>bowlBoundaryCoordinateCenter m hm z+ρ •normalUnit) 0:=by fun_prop
  have he : ∀ᶠρ in 𝓝 (0 : ℝ),bowlBoundaryCoordinateCenter m hm z+ρ •normalUnit∈bowlBoundaryCoordinateOpen m hm z:=
    by
      have hT : Tendsto (fun ρ : ℝ=>bowlBoundaryCoordinateCenter m hm z+ρ •normalUnit)
          (𝓝 (0 : ℝ)) (𝓝 (bowlBoundaryCoordinateCenter m hm z)):=
        by simpa only [zero_smul,add_zero] using hc.tendsto
      exact hT.eventually ((bowlBoundaryCoordinateOpen_isOpen m hm z).eventually_mem hu)
  obtain ⟨ε,hε,hεs⟩:=Metric.eventually_nhds_iff.mp he
  refine ⟨ε,hε,?_⟩
  intro ρ hρ
  have hU:=hεs (show dist ρ (0 : ℝ)<ε by simpa only [Real.dist_eq,sub_zero,abs_of_nonneg hρ.1] using hρ.2)
  have h0 : (bowlBoundaryCoordinateCenter m hm z+ρ •normalUnit) 0=ρ:=by
    change bowlBoundaryCoordinateCenter m hm z 0+ρ*1=ρ
    rw [bowlBoundaryCoordinateCenter_zero]
    ring
  refine ⟨bowlBoundaryRawInverse_mem m hm z _ hU (by rw [h0];exact hρ.1),?_⟩
  rw [bowlBoundaryRawInverse_height,h0]

/-- Generated coorientation on the WHOLE bowl, using the proved actual boundary-convention sign. -/
def bowlOrientedNormalAmbient (m : ℕ) (hm : 0<m) (w : Space) : Space:=
  bowlGeneratedOrientationSign m hm •bowlNormalAmbient m hm w

theorem bowlOrientedNormalAmbient_smooth (m : ℕ) (hm : 0<m) : ContDiff ℝ ∞ (bowlOrientedNormalAmbient m hm) :=by
  unfold bowlOrientedNormalAmbient
  exact (contDiff_const (c:=bowlGeneratedOrientationSign m hm)).smul (bowlNormalAmbient_smooth m hm)

theorem bowlOrientedNormalAmbient_ne_zero (m : ℕ) (hm : 0<m) (w : Bowl m hm) :
    bowlOrientedNormalAmbient m hm (w : Space)≠0 :=by
  intro hz
  rcases smul_eq_zero.mp hz with hs|hN
  · rcases bowlGeneratedOrientationSign_unit m hm with h1|h1 <;> rw [h1] at hs <;> norm_num at hs
  · exact (bowlNormalAmbient_ne_zero m hm w) hN

/-- Actual oriented row order N_oriented, outward -V, original positive angular T has positive determinant everywhere. -/
theorem bowlOrientedNormal_boundary_convention (m : ℕ) (hm : 0<m) (z : Circle) :
    0<Matrix.det (bowlThreeRows (bowlOrientedNormalAmbient m hm (bowlBoundaryCircle m hm z : Space))
      (-bowlInwardVector) (bowlBoundaryAngularTangent m hm z)) :=by
  have he : Matrix.det (bowlThreeRows (bowlOrientedNormalAmbient m hm (bowlBoundaryCircle m hm z : Space))
      (-bowlInwardVector) (bowlBoundaryAngularTangent m hm z))=
      bowlGeneratedOrientationSign m hm*bowlBoundaryOrientationDet m hm z:=by
    unfold bowlBoundaryOrientationDet bowlBoundaryOrientationFrame bowlOrientedNormalAmbient
    rw [bowlThreeRows_det,bowlThreeRows_det]
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  rw [he]
  exact bowlGeneratedOrientation_positive_boundary m hm z

end KnotHolonomy.Family.DoubleTwistSeifertNegativeBowl
