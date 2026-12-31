import KnotHolonomy.Family.DoubleTwistSeifertCarrierEndTrimming
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.CompactOpen

/-! Actual outer planar carrier. WIP: true inverses, finite cells, actual corner
homeomorphisms and whole-source frontier are developed in this one module.
No smooth Disk parametrization, bowl, surface, framing or genus is asserted. -/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option maxHeartbeats 200000
namespace KnotHolonomy.Family.DoubleTwistSeifertOuterPlanarCarrier
open SmoothTwistBox DoubleTwistLayout DoubleTwistCrossingIndex TwistCrossings
open DoubleTwistSeifertCircles DoubleTwistSeifertPermutation
open KnotHolonomy.Geometry.OrientedCrossingSmoothing
open KnotHolonomy.Unknotting.DiagramEquivalence

abbrev Plane := Fin 2 → ℝ
abbrev Space := Fin 3 → ℝ

def transitionSlope (x : ℝ) : ℝ :=
  expNegInvGlue x * expNegInvGlue (1-x) * (x⁻¹^2+(1-x)⁻¹^2) /
    (expNegInvGlue x+expNegInvGlue (1-x))^2

theorem transition_hasDerivAt (x : ℝ) :
    HasDerivAt Real.smoothTransition (transitionSlope x) x := by
  have hg (u : ℝ) : HasDerivAt expNegInvGlue (u⁻¹^2*expNegInvGlue u) u := by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) u
  have hv : HasDerivAt (fun u : ℝ => expNegInvGlue (1-u))
      (-(1-x)⁻¹^2*expNegInvGlue (1-x)) x := by
    convert (hg (1-x)).comp x ((hasDerivAt_const x 1).sub (hasDerivAt_id x)) using 1 <;>
      simp [Function.comp_def]
  have hd := (hg x).div ((hg x).add hv) (Real.smoothTransition.pos_denom x).ne'
  simp only [Pi.add_apply] at hd
  convert hd using 1
  · rfl
  · unfold transitionSlope
    ring

theorem transitionSlope_pos (x : ℝ) (hx : x∈Ioo (0:ℝ) 1) : 0<transitionSlope x := by
  have hA := expNegInvGlue.pos_of_pos hx.1
  have hB := expNegInvGlue.pos_of_pos (sub_pos.mpr hx.2)
  have hi : 0<x⁻¹^2 := pow_pos (inv_pos.mpr hx.1) 2
  unfold transitionSlope
  exact div_pos (mul_pos (mul_pos hA hB) (add_pos_of_pos_of_nonneg hi (sq_nonneg _)))
    (sq_pos_of_pos (Real.smoothTransition.pos_denom x))

theorem transition_strictMonoOn : StrictMonoOn Real.smoothTransition (Icc (0:ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) Real.smoothTransition.continuous.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(transition_hasDerivAt x).deriv]
  exact transitionSlope_pos x hx

theorem transition_complement (x : ℝ) :
    Real.smoothTransition (1-x)=1-Real.smoothTransition x := by
  have hn := (Real.smoothTransition.pos_denom x).ne'
  unfold Real.smoothTransition
  rw [show (1:ℝ)-(1-x)=x by ring,
    add_comm (expNegInvGlue (1-x)) (expNegInvGlue x)]
  field_simp [hn]
  ring

def halfCos (x : ℝ) : ℝ := Real.cos (Real.pi*Real.smoothTransition x)

theorem halfCos_smooth : ContDiff ℝ ∞ halfCos := by unfold halfCos; fun_prop

@[simp] theorem halfCos_zero : halfCos 0=1 := by simp [halfCos]
@[simp] theorem halfCos_half : halfCos (1/2)=0 := by
  have hS := (smoothTransition_midpoint_iff (1/2)).mpr rfl
  simp only [halfCos,hS]
  simpa only [mul_one_div] using Real.cos_pi_div_two

theorem halfCos_strictAntiOn : StrictAntiOn halfCos (Icc (0:ℝ) 1) := by
  intro x hx y hy hxy
  apply Real.strictAntiOn_cos
  · exact ⟨mul_nonneg Real.pi_pos.le (Real.smoothTransition.nonneg x),
      by nlinarith [Real.smoothTransition.le_one x,Real.pi_pos]⟩
  · exact ⟨mul_nonneg Real.pi_pos.le (Real.smoothTransition.nonneg y),
      by nlinarith [Real.smoothTransition.le_one y,Real.pi_pos]⟩
  · exact mul_lt_mul_of_pos_left (transition_strictMonoOn hx hy hxy) Real.pi_pos

theorem halfCos_image : halfCos ''Icc (0:ℝ) (1/2)=Icc (0:ℝ) 1 := by
  have hanti : AntitoneOn halfCos (Icc (0:ℝ) (1/2)) :=
    halfCos_strictAntiOn.antitoneOn.mono (by intro x hx; exact ⟨hx.1,by linarith [hx.2]⟩)
  simpa only [halfCos_half,halfCos_zero] using
    halfCos_smooth.continuous.continuousOn.image_Icc_of_antitoneOn (by norm_num : (0:ℝ)≤1/2) hanti

def halfCosMap (x : Icc (0:ℝ) (1/2)) : Icc (0:ℝ) 1 :=
  ⟨halfCos x,by rw [←halfCos_image]; exact ⟨x,x.property,rfl⟩⟩

theorem halfCosMap_bijective : Bijective halfCosMap := by
  constructor
  · intro x y he
    apply Subtype.ext
    apply halfCos_strictAntiOn.injOn
    · exact ⟨x.property.1,by linarith [x.property.2]⟩
    · exact ⟨y.property.1,by linarith [y.property.2]⟩
    · exact congrArg Subtype.val he
  · intro y
    have hy : (y:ℝ)∈halfCos ''Icc (0:ℝ) (1/2) := by rw [halfCos_image]; exact y.property
    obtain ⟨x,hx,he⟩ := hy
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩

def halfCosHomeomorph : Icc (0:ℝ) (1/2) ≃ₜ Icc (0:ℝ) 1 :=
  Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective halfCosMap halfCosMap_bijective)
    ((halfCos_smooth.continuous.comp continuous_subtype_val).subtype_mk _)

/-- TRUE half-cell inverse, extended continuously by clamping its input, not its source chart. -/
def firstInverse (v : ℝ) : ℝ :=
  halfCosHomeomorph.symm (projIcc 0 1 zero_le_one v)

theorem firstInverse_continuous : Continuous firstInverse :=
  continuous_subtype_val.comp (halfCosHomeomorph.symm.continuous.comp continuous_projIcc)

theorem firstInverse_bounds (v : ℝ) : firstInverse v∈Icc (0:ℝ) (1/2) :=
  (halfCosHomeomorph.symm (projIcc 0 1 zero_le_one v)).property

theorem halfCos_firstInverse (v : ℝ) (hv : v∈Icc (0:ℝ) 1) : halfCos (firstInverse v)=v := by
  unfold firstInverse
  rw [projIcc_of_mem zero_le_one hv]
  have he := congrArg Subtype.val (halfCosHomeomorph.apply_symm_apply ⟨v,hv⟩)
  exact he

theorem firstInverse_halfCos (s : ℝ) (hs : s∈Icc (0:ℝ) (1/2)) : firstInverse (halfCos s)=s := by
  have hv : halfCos s∈Icc (0:ℝ) 1 := by rw [←halfCos_image]; exact ⟨s,hs,rfl⟩
  apply halfCos_strictAntiOn.injOn
  · exact ⟨(firstInverse_bounds _).1,by linarith [(firstInverse_bounds (halfCos s)).2]⟩
  · exact ⟨hs.1,by linarith [hs.2]⟩
  · exact halfCos_firstInverse _ hv

@[simp] theorem firstInverse_zero : firstInverse 0=1/2 := by
  simpa only [halfCos_half] using firstInverse_halfCos (1/2) (by constructor <;> norm_num)
@[simp] theorem firstInverse_one : firstInverse 1=0 := by
  simpa only [halfCos_zero] using firstInverse_halfCos 0 (by constructor <;> norm_num)

/-- The true increasing inverse in the last actual half-cell. -/
def lastInverse (m : ℕ) (v : ℝ) : ℝ := 2*(m:ℝ)-firstInverse v

theorem lastInverse_continuous (m : ℕ) : Continuous (lastInverse m) :=
  continuous_const.sub firstInverse_continuous

@[simp] theorem lastInverse_zero (m : ℕ) : lastInverse m 0=2*(m:ℝ)-1/2 := by simp [lastInverse]
@[simp] theorem lastInverse_one (m : ℕ) : lastInverse m 1=2*(m:ℝ) := by simp [lastInverse]


theorem halfCos_hasDerivAt (x : ℝ) :
    HasDerivAt halfCos (-Real.sin (Real.pi*Real.smoothTransition x)*
      (Real.pi*transitionSlope x)) x :=
  (Real.hasDerivAt_cos _).comp x ((transition_hasDerivAt x).const_mul Real.pi)

theorem halfCos_deriv_neg (x : ℝ) (hx : x∈Ioo (0:ℝ) (1/2)) : deriv halfCos x<0 := by
  have hS0 := Real.smoothTransition.pos_of_pos hx.1
  have hS1 := Real.smoothTransition.lt_one_of_lt_one (show x<1 by linarith [hx.2])
  have hsin : 0<Real.sin (Real.pi*Real.smoothTransition x) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hS0)
      ((mul_lt_mul_of_pos_left hS1 Real.pi_pos).trans_eq (mul_one _))
  rw [(halfCos_hasDerivAt x).deriv]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hsin)
    (mul_pos Real.pi_pos (transitionSlope_pos x ⟨hx.1,by linarith [hx.2]⟩))

private def scalarEquiv (k : ℝ) (hk : k≠0) : ℝ≃L[ℝ]ℝ where
  toFun x := k*x
  invFun x := k⁻¹*x
  map_add' x y := by ring
  map_smul' a x := by simp [smul_eq_mul];ring
  left_inv x := by simp [hk]
  right_inv x := by simp [hk]
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

theorem firstInverse_interior (v : ℝ) (hv : v∈Ioo (0:ℝ) 1) :
    firstInverse v∈Ioo (0:ℝ) (1/2) := by
  have hb := firstInverse_bounds v
  have he := halfCos_firstInverse v ⟨hv.1.le,hv.2.le⟩
  constructor
  · apply lt_of_le_of_ne hb.1
    intro hz
    rw [←hz,halfCos_zero] at he
    linarith [hv.2]
  · apply lt_of_le_of_ne hb.2
    intro hz
    rw [hz,halfCos_half] at he
    linarith [hv.1]

theorem firstInverse_smoothOn : ContDiffOn ℝ ∞ firstInverse (Ioo (0:ℝ) 1) := by
  intro v hv
  have hx := firstInverse_interior v hv
  have hk : deriv halfCos (firstInverse v)≠0 := (halfCos_deriv_neg _ hx).ne
  have hL : HasFDerivAt halfCos
      (scalarEquiv (deriv halfCos (firstInverse v)) hk).toContinuousLinearMap (firstInverse v) := by
    convert (halfCos_hasDerivAt (firstInverse v)).hasFDerivAt using 1
    apply ContinuousLinearMap.ext
    intro q
    simp [scalarEquiv,ContinuousLinearMap.toSpanSingleton_apply,(halfCos_hasDerivAt _).deriv,
      smul_eq_mul]
    ring
  obtain ⟨e,he,hr,_,hs⟩ := exists_smooth_inverse_chart halfCos_smooth
    (scalarEquiv (deriv halfCos (firstInverse v)) hk) hL
  have htarget : v∈e.target := by
    have h := e.map_source hr
    rw [he,halfCos_firstInverse v ⟨hv.1.le,hv.2.le⟩] at h
    exact h
  have hbase : e.symm v=firstInverse v := by
    have h := e.left_inv hr
    rw [he,halfCos_firstInverse v ⟨hv.1.le,hv.2.le⟩] at h
    exact h
  have hsi : ContDiffAt ℝ ∞ e.symm v := hs.contDiffAt (e.open_target.mem_nhds htarget)
  have hxevent : ∀ᶠ w in 𝓝 v,e.symm w∈Ioo (0:ℝ) (1/2) := by
    apply hsi.continuousAt.preimage_mem_nhds
    rw [hbase]
    exact isOpen_Ioo.mem_nhds hx
  have heq : firstInverse =ᶠ[𝓝 v] e.symm := by
    filter_upwards [e.open_target.mem_nhds htarget,hxevent] with w hw hxw
    have hright : halfCos (e.symm w)=w := by
      rw [←he];exact e.right_inv hw
    calc firstInverse w = firstInverse (halfCos (e.symm w)) := congrArg firstInverse hright.symm
         _ = e.symm w := firstInverse_halfCos _ ⟨hxw.1.le,hxw.2.le⟩
  exact (hsi.congr_of_eventuallyEq heq).contDiffWithinAt

theorem lastInverse_smoothOn (m : ℕ) : ContDiffOn ℝ ∞ (lastInverse m) (Ioo (0:ℝ) 1) :=
  contDiffOn_const.sub firstInverse_smoothOn

/-- Exact first-cell cosine, including both ORIGINAL clock endpoints. -/
theorem cosine_firstCell (m : ℕ) (hm : 0<m) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
    cosineCoordinate m s=halfCos s := by
  have hp := fullPhase_on_half m ⟨0,hm⟩ 0 s hs
  have he : fullPhase m s = -Real.pi*Real.smoothTransition s := by
    simpa only [Fin.val_zero,Nat.cast_zero,mul_zero,zero_add,zero_sub,sub_zero,neg_zero,zero_mul,neg_mul] using hp
  rw [cosineCoordinate,he,halfCos]
  simpa only [neg_mul] using Real.cos_neg (Real.pi*Real.smoothTransition s)

/-- Exact final half-cell cosine; there is no affine-phase approximation. -/
theorem cosine_lastCell (m : ℕ) (hm : 0<m) (s : ℝ)
    (hs : s∈Icc (2*(m:ℝ)-1) (2*(m:ℝ))) : cosineCoordinate m s=halfCos (2*(m:ℝ)-s) := by
  have hj : m-1<m := Nat.sub_lt hm (by omega)
  have hu : s-(2*(m:ℝ)-1)∈Icc (0:ℝ) 1 := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hp := fullPhase_on_half m ⟨m-1,hj⟩ 1 (s-(2*(m:ℝ)-1)) hu
  have hmcast : ((m-1:ℕ):ℝ)=(m:ℝ)-1 := by rw [Nat.cast_sub (by omega)];simp
  simp only [Fin.val_one,Nat.cast_one,hmcast] at hp
  rw [show 2*((m:ℝ)-1)+1+(s-(2*(m:ℝ)-1))=s by ring] at hp
  have hS : Real.smoothTransition (s-(2*(m:ℝ)-1))=1-Real.smoothTransition (2*(m:ℝ)-s) := by
    simpa only [show (1:ℝ)-(2*(m:ℝ)-s)=s-(2*(m:ℝ)-1) by ring] using
      transition_complement (2*(m:ℝ)-s)
  rw [hS] at hp
  have he : fullPhase m s=Real.pi*Real.smoothTransition (2*(m:ℝ)-s)-(m:ℝ)*(2*Real.pi) := by
    calc fullPhase m s = _ := hp
         _ = _ := by ring
  rw [cosineCoordinate,he,Real.cos_sub_nat_mul_two_pi]
  rfl

theorem cosine_firstInverse (m : ℕ) (hm : 0<m) (v : ℝ) (hv : v∈Icc (0:ℝ) 1) :
    cosineCoordinate m (firstInverse v)=v := by
  rw [cosine_firstCell m hm _ ⟨(firstInverse_bounds v).1,by linarith [(firstInverse_bounds v).2]⟩]
  exact halfCos_firstInverse v hv

theorem lastInverse_bounds (m : ℕ) (v : ℝ) :
    lastInverse m v∈Icc (2*(m:ℝ)-1/2) (2*(m:ℝ)) := by
  have h := firstInverse_bounds v
  unfold lastInverse
  constructor <;> linarith [h.1,h.2]

theorem cosine_lastInverse (m : ℕ) (hm : 0<m) (v : ℝ) (hv : v∈Icc (0:ℝ) 1) :
    cosineCoordinate m (lastInverse m v)=v := by
  rw [cosine_lastCell m hm _ ⟨by have h:=lastInverse_bounds m v;linarith [h.1],
    (lastInverse_bounds m v).2⟩]
  rw [lastInverse,show 2*(m:ℝ)-(2*(m:ℝ)-firstInverse v)=firstInverse v by ring]
  exact halfCos_firstInverse v hv


theorem halfCos_nonneg_iff (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : 0≤ halfCos s ↔ s≤1/2 := by
  constructor
  · intro hc
    by_contra hn
    have h := halfCos_strictAntiOn (by constructor <;> norm_num : (1/2:ℝ)∈Icc 0 1) hs (lt_of_not_ge hn)
    rw [halfCos_half] at h
    linarith
  · intro h
    have he := halfCos_strictAntiOn.antitoneOn hs
      (by constructor <;> norm_num : (1/2:ℝ)∈Icc 0 1) h
    simpa only [halfCos_half] using he

theorem firstInverse_strictAntiOn : StrictAntiOn firstInverse (Icc (0:ℝ) 1) := by
  intro v hv w hw hvw
  apply (halfCos_strictAntiOn.lt_iff_gt
    ⟨(firstInverse_bounds v).1,by linarith [(firstInverse_bounds v).2]⟩
    ⟨(firstInverse_bounds w).1,by linarith [(firstInverse_bounds w).2]⟩).mp
  rwa [halfCos_firstInverse v hv,halfCos_firstInverse w hw]

theorem lastInverse_strictMonoOn (m : ℕ) : StrictMonoOn (lastInverse m) (Icc (0:ℝ) 1) := by
  intro v hv w hw hvw
  have h := firstInverse_strictAntiOn hv hw hvw
  unfold lastInverse
  linarith

/-- Agreement is restricted to the POSITIVE near-root input, never the globally clamped chart. -/
theorem firstInverse_eq_actualInverse (m : ℕ) (hm : 0<m) (v : ℝ)
    (hv : v∈Icc (0:ℝ) (4*targetRadius m (zeroHalf m hm))) :
    firstInverse v=actualInverse m (zeroHalf m hm) v := by
  let s := actualInverse m (zeroHalf m hm) v
  have hb := cosineChart_source_range m (zeroHalf m hm) (actualInverse_mem_source m (zeroHalf m hm) v)
  have hr : rootParameter m (zeroHalf m hm)=(1/2:ℝ) := by simp [rootParameter,zeroHalf]
  rw [hr] at hb
  have hs : s∈Icc (0:ℝ) 1 := ⟨by dsimp [s];linarith [hb.1],by dsimp [s];linarith [hb.2]⟩
  have hab : |v|≤4*targetRadius m (zeroHalf m hm) := by rw [abs_of_nonneg hv.1];exact hv.2
  have hc : cosineCoordinate m s=v := by
    rw [cosineCoordinate_actualInverse,safeClamp_identity _ (targetRadius_pos _ _) _ hab]
  have hc' : halfCos s=v := (cosine_firstCell m hm s hs).symm.trans hc
  have hsh := (halfCos_nonneg_iff s hs).mp (hc'.symm ▸ hv.1)
  calc firstInverse v = firstInverse (halfCos s) := congrArg firstInverse hc'.symm
       _ = s := firstInverse_halfCos s ⟨hs.1,hsh⟩
       _ = actualInverse m (zeroHalf m hm) v := rfl

theorem lastInverse_eq_actualInverse (m : ℕ) (hm : 0<m) (v : ℝ)
    (hv : v∈Icc (0:ℝ) (4*targetRadius m (lastHalf m hm))) :
    lastInverse m v=actualInverse m (lastHalf m hm) v := by
  let s := actualInverse m (lastHalf m hm) v
  have hb := cosineChart_source_range m (lastHalf m hm) (actualInverse_mem_source m (lastHalf m hm) v)
  have hr : rootParameter m (lastHalf m hm)=2*(m:ℝ)-1/2 :=
    DoubleTwistSeifertCarrierEndTrimming.lastClock_eq m hm
  rw [hr] at hb
  have hs : s∈Icc (2*(m:ℝ)-1) (2*(m:ℝ)) := ⟨by dsimp [s];linarith [hb.1],by dsimp [s];linarith [hb.2]⟩
  have hab : |v|≤4*targetRadius m (lastHalf m hm) := by rw [abs_of_nonneg hv.1];exact hv.2
  have hc : cosineCoordinate m s=v := by
    rw [cosineCoordinate_actualInverse,safeClamp_identity _ (targetRadius_pos _ _) _ hab]
  have hc' : halfCos (2*(m:ℝ)-s)=v := (cosine_lastCell m hm s hs).symm.trans hc
  have ht : 2*(m:ℝ)-s∈Icc (0:ℝ) 1 := ⟨by linarith [hs.2],by linarith [hs.1]⟩
  have hth := (halfCos_nonneg_iff _ ht).mp (hc'.symm ▸ hv.1)
  calc lastInverse m v = 2*(m:ℝ)-firstInverse (halfCos (2*(m:ℝ)-s)) :=
         congrArg (fun w=>2*(m:ℝ)-firstInverse w) hc'.symm
       _ = 2*(m:ℝ)-(2*(m:ℝ)-s) := by rw [firstInverse_halfCos _ ⟨ht.1,hth⟩]
       _ = s := by ring
       _ = actualInverse m (lastHalf m hm) v := rfl


def firstR (m : ℕ) (hm : 0<m) : ℝ := targetRadius m (zeroHalf m hm)
def lastR (m : ℕ) (hm : 0<m) : ℝ := targetRadius m (lastHalf m hm)
def gap (R y : ℝ) : ℝ := capGap R (R/2) y

theorem gap_continuous (R : ℝ) (hR : 0<R) : Continuous (gap R) :=
  (capGap_smooth R (R/2) (by linarith)).continuous

theorem gap_closed_bounds (R : ℝ) (hR : 0<R) (hsmall : R≤1/64) (y : ℝ) (hy : |y|≤1) :
    gap R y∈Ioc (0:ℝ) 1 := by
  have hp := capGap_pos R (R/2) (by linarith) y
  refine ⟨hp,?_⟩
  by_cases hout : R≤|y|
  · rw [gap,capGap_outside R (R/2) hR y hout];exact hy
  · have hg := capGap_inner_bound R (R/2) hR (by linarith) (by linarith) y (le_of_not_ge hout)
    change capGap R (R/2) y≤1
    linarith

@[simp] theorem gap_end (R : ℝ) (hR : 0<R) (hsmall : R≤1) : gap R 1=1 := by
  rw [gap,capGap_outside R (R/2) hR 1 (by simpa using hsmall),abs_one]
@[simp] theorem gap_neg_end (R : ℝ) (hR : 0<R) (hsmall : R≤1) : gap R (-1)=1 := by
  rw [gap,capGap_outside R (R/2) hR (-1) (by simpa using hsmall)]
  norm_num

def kLeft (m : ℕ) (hm : 0<m) (y : ℝ) : ℝ := 1+firstInverse (gap (firstR m hm) y)
def kRight (m : ℕ) (hm : 0<m) (y : ℝ) : ℝ := 1+lastInverse m (gap (lastR m hm) y)
def lLeft (m : ℕ) (hm : 0<m) (y : ℝ) : ℝ := width m+5+firstInverse (gap (firstR m hm) (y+2))
def lRight (m : ℕ) (hm : 0<m) (y : ℝ) : ℝ := width m+5+lastInverse m (gap (lastR m hm) (y+2))

theorem kLeft_continuous (m : ℕ) (hm : 0<m) : Continuous (kLeft m hm) :=
  continuous_const.add (firstInverse_continuous.comp (gap_continuous _ (targetRadius_pos _ _)))
theorem kRight_continuous (m : ℕ) (hm : 0<m) : Continuous (kRight m hm) :=
  continuous_const.add ((lastInverse_continuous m).comp (gap_continuous _ (targetRadius_pos _ _)))
theorem lLeft_continuous (m : ℕ) (hm : 0<m) : Continuous (lLeft m hm) :=
  continuous_const.add (firstInverse_continuous.comp ((gap_continuous _ (targetRadius_pos _ _)).comp
    (continuous_id.add continuous_const)))
theorem lRight_continuous (m : ℕ) (hm : 0<m) : Continuous (lRight m hm) :=
  continuous_const.add ((lastInverse_continuous m).comp ((gap_continuous _ (targetRadius_pos _ _)).comp
    (continuous_id.add continuous_const)))

theorem k_width_pos (m : ℕ) (hm : 0<m) (y : ℝ) : 0<kRight m hm y-kLeft m hm y := by
  have hA := firstInverse_bounds (gap (firstR m hm) y)
  have hB := lastInverse_bounds m (gap (lastR m hm) y)
  have hmR : (1:ℝ)≤ m := by exact_mod_cast hm
  unfold kRight kLeft
  linarith [hA.2,hB.1]
theorem l_width_pos (m : ℕ) (hm : 0<m) (y : ℝ) : 0<lRight m hm y-lLeft m hm y := by
  have hA := firstInverse_bounds (gap (firstR m hm) (y+2))
  have hB := lastInverse_bounds m (gap (lastR m hm) (y+2))
  have hmR : (1:ℝ)≤ m := by exact_mod_cast hm
  unfold lRight lLeft
  linarith [hA.2,hB.1]


/-- Literal raw-Pi/Euclidean adapter, including its actual normed-space structure. -/
def rawToEuclidean : Plane≃L[ℝ](EuclideanSpace ℝ (Fin 2)) :=
  (EuclideanSpace.equiv (𝕜:=ℝ) (ι:=Fin 2)).symm
@[simp] theorem rawToEuclidean_apply (q : Plane) : rawToEuclidean q=WithLp.toLp 2 q := rfl
@[simp] theorem rawToEuclidean_symm_apply (q : EuclideanSpace ℝ (Fin 2)) :
    rawToEuclidean.symm q=WithLp.ofLp q := rfl

/-- Closed graph strip; no topological/smooth conclusions are stored as fields. -/
def graphCell (a b : ℝ) (lo hi : ℝ→ℝ) : Set Plane :=
  {q | q 1∈Icc a b ∧ lo (q 1)≤ q 0 ∧ q 0≤ hi (q 1)}

def graphCellHomeomorph (a b : ℝ) (lo hi : ℝ→ℝ) (hlo : Continuous lo) (hhi : Continuous hi)
    (hw : ∀y,0<hi y-lo y) : (Icc (0:ℝ) 1 × Icc a b) ≃ₜ ↥(graphCell a b lo hi) where
  toFun q := ⟨![lo q.2+(hi q.2-lo q.2)*(q.1:ℝ),(q.2:ℝ)],by
    refine ⟨q.2.property,?_,?_⟩
    · change lo q.2≤ lo q.2+(hi q.2-lo q.2)*(q.1:ℝ)
      nlinarith [hw q.2,q.1.property.1]
    · change lo q.2+(hi q.2-lo q.2)*(q.1:ℝ)≤ hi q.2
      nlinarith [hw q.2,q.1.property.2]⟩
  invFun q := (⟨(q.val 0-lo (q.val 1))/(hi (q.val 1)-lo (q.val 1)),by
    refine ⟨div_nonneg (sub_nonneg.mpr q.property.2.1) (hw _).le,?_⟩
    apply (div_le_one (hw _)).mpr
    linarith [q.property.2.2]⟩,⟨q.val 1,q.property.1⟩)
  left_inv q := by
    apply Prod.ext
    · apply Subtype.ext
      change ((lo q.2+(hi q.2-lo q.2)*(q.1:ℝ))-lo q.2)/(hi q.2-lo q.2)=(q.1:ℝ)
      field_simp [(hw q.2).ne']
      ring
    · rfl
  right_inv q := by
    apply Subtype.ext
    ext i
    fin_cases i
    · change lo (q.val 1)+(hi (q.val 1)-lo (q.val 1))*
        ((q.val 0-lo (q.val 1))/(hi (q.val 1)-lo (q.val 1)))=q.val 0
      field_simp [(hw (q.val 1)).ne']
      ring
    · rfl
  continuous_toFun := by
    have hu : Continuous (fun q : Icc (0:ℝ) 1 × Icc a b => (q.1:ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hy : Continuous (fun q : Icc (0:ℝ) 1 × Icc a b => (q.2:ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i
    · exact (hlo.comp hy).add (((hhi.comp hy).sub (hlo.comp hy)).mul hu)
    · exact hy
  continuous_invFun := by
    have h0 : Continuous (fun q : ↥(graphCell a b lo hi)=>q.val 0) :=
      (continuous_apply 0).comp continuous_subtype_val
    have h1 : Continuous (fun q : ↥(graphCell a b lo hi)=>q.val 1) :=
      (continuous_apply 1).comp continuous_subtype_val
    exact ((h0.sub (hlo.comp h1)).div ((hhi.comp h1).sub (hlo.comp h1))
      (fun q=>(hw (q.val 1)).ne')).subtype_mk _ |>.prodMk (h1.subtype_mk _)

theorem graphCell_isCompact (a b : ℝ) (lo hi : ℝ→ℝ) (hlo : Continuous lo) (hhi : Continuous hi)
    (hw : ∀y,0<hi y-lo y) : IsCompact (graphCell a b lo hi) := by
  let e := graphCellHomeomorph a b lo hi hlo hhi hw
  have hC := isCompact_univ.image (continuous_subtype_val.comp e.continuous)
  have he : (fun q : Icc (0:ℝ) 1 × Icc a b => (e q:Plane)) ''univ=graphCell a b lo hi := by
    apply Set.Subset.antisymm
    · rintro q ⟨u,_,rfl⟩
      exact (e u).property
    · intro q hq
      refine ⟨e.symm ⟨q,hq⟩,mem_univ _,?_⟩
      exact congrArg Subtype.val (e.apply_symm_apply ⟨q,hq⟩)
  change IsCompact ((fun q : Icc (0:ℝ) 1 × Icc a b => (e q:Plane)) ''univ) at hC
  rwa [he] at hC

def topCell (m : ℕ) : Set Plane := graphCell 1 4 (fun _=>-3) (fun _=>2*width m+7)
def kCell (m : ℕ) (hm : 0<m) : Set Plane := graphCell (-1) 1 (kLeft m hm) (kRight m hm)
def rightCell (m : ℕ) : Set Plane := graphCell (-1) 1 (fun _=>2*width m+6) (fun _=>2*width m+7)
def lowerLeftCell (m : ℕ) (hm : 0<m) : Set Plane := graphCell (-3) (-1) (fun _=>-2) (lLeft m hm)
def lowerRightCell (m : ℕ) (hm : 0<m) : Set Plane := graphCell (-3) (-1) (lRight m hm) (fun _=>2*width m+7)

def unroundedCarrier (m : ℕ) (hm : 0<m) : Set Plane :=
  topCell m ∪ kCell m hm ∪ rightCell m ∪ lowerLeftCell m hm ∪ lowerRightCell m hm

theorem topCell_isCompact (m : ℕ) : IsCompact (topCell m) :=
  graphCell_isCompact _ _ _ _ continuous_const continuous_const (fun y=>by
    have h:=width_ge_two m;linarith)
theorem kCell_isCompact (m : ℕ) (hm : 0<m) : IsCompact (kCell m hm) :=
  graphCell_isCompact _ _ _ _ (kLeft_continuous m hm) (kRight_continuous m hm) (k_width_pos m hm)
theorem rightCell_isCompact (m : ℕ) : IsCompact (rightCell m) :=
  graphCell_isCompact _ _ _ _ continuous_const continuous_const (fun y=>by linarith)
theorem lowerLeftCell_isCompact (m : ℕ) (hm : 0<m) : IsCompact (lowerLeftCell m hm) := by
  apply graphCell_isCompact _ _ _ _ continuous_const (lLeft_continuous m hm)
  intro y
  have h:=firstInverse_bounds (gap (firstR m hm) (y+2))
  have hW:=width_ge_two m
  change 0<(width m+5+firstInverse (gap (firstR m hm) (y+2)))-(-2)
  linarith [h.1]
theorem lowerRightCell_isCompact (m : ℕ) (hm : 0<m) : IsCompact (lowerRightCell m hm) := by
  apply graphCell_isCompact _ _ _ _ (lRight_continuous m hm) continuous_const
  intro y
  have h:=lastInverse_bounds m (gap (lastR m hm) (y+2))
  change 0<(2*width m+7)-(width m+5+lastInverse m (gap (lastR m hm) (y+2)))
  dsimp [width]
  linarith [h.2]

theorem unroundedCarrier_isCompact (m : ℕ) (hm : 0<m) : IsCompact (unroundedCarrier m hm) :=
  ((((topCell_isCompact m).union (kCell_isCompact m hm)).union (rightCell_isCompact m)).union
    (lowerLeftCell_isCompact m hm)).union (lowerRightCell_isCompact m hm)


/-- A compactly supported piecewise-affine monotone change in the second diagonal coordinate. -/
def tent (A p d : ℝ) : ℝ := max 0 (min ((d+A)/(p+A)) ((A-d)/(A-p)))
def tentShift (A p q d : ℝ) : ℝ := d+(q-p)*tent A p d

theorem tentShift_below (A p q d : ℝ) (hp : |p|<A) (hd : d≤-A) : tentShift A p q d=d := by
  have hpa : 0<p+A := by have := (abs_lt.mp hp).1;linarith
  have hr : (d+A)/(p+A)≤0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hpa.le
  have hmin : min ((d+A)/(p+A)) ((A-d)/(A-p))≤0 := (min_le_left _ _).trans hr
  simp [tentShift,tent,max_eq_left hmin]

theorem tentShift_above (A p q d : ℝ) (hp : |p|<A) (hd : A≤ d) : tentShift A p q d=d := by
  have hpa : 0<A-p := by have := (abs_lt.mp hp).2;linarith
  have hr : (A-d)/(A-p)≤0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hpa.le
  have hmin : min ((d+A)/(p+A)) ((A-d)/(A-p))≤0 := (min_le_right _ _).trans hr
  simp [tentShift,tent,max_eq_left hmin]

theorem tentShift_lower (A p q d : ℝ) (hp : |p|<A) (hd : -A≤ d ∧ d≤ p) :
    tentShift A p q d=-A+(d+A)*(q+A)/(p+A) := by
  have hpa : 0<p+A := by have := (abs_lt.mp hp).1;linarith
  have hap : 0<A-p := by have := (abs_lt.mp hp).2;linarith
  have hr : (d+A)/(p+A)≤(A-d)/(A-p) := by
    apply (div_le_div_iff₀ hpa hap).mpr
    have hA : 0<A := lt_of_le_of_lt (abs_nonneg p) hp
    nlinarith [hd.2]
  have hnn : 0≤(d+A)/(p+A) := div_nonneg (by linarith [hd.1]) hpa.le
  rw [tentShift,tent,min_eq_left hr,max_eq_right hnn]
  field_simp [hpa.ne']
  ring

theorem tentShift_upper (A p q d : ℝ) (hp : |p|<A) (hd : p≤ d ∧ d≤ A) :
    tentShift A p q d=q+(d-p)*(A-q)/(A-p) := by
  have hpa : 0<p+A := by have := (abs_lt.mp hp).1;linarith
  have hap : 0<A-p := by have := (abs_lt.mp hp).2;linarith
  have hr : (A-d)/(A-p)≤(d+A)/(p+A) := by
    apply (div_le_div_iff₀ hap hpa).mpr
    have hA : 0<A := lt_of_le_of_lt (abs_nonneg p) hp
    nlinarith [hd.1]
  have hnn : 0≤(A-d)/(A-p) := div_nonneg (by linarith [hd.2]) hap.le
  rw [tentShift,tent,min_eq_right hr,max_eq_right hnn]
  field_simp [hap.ne']
  ring

theorem tentShift_at (A p q : ℝ) (hp : |p|<A) : tentShift A p q p=q := by
  rw [tentShift_lower A p q p hp ⟨(abs_lt.mp hp).1.le,le_rfl⟩]
  have hpA : p+A≠0 := by have := (abs_lt.mp hp).1;linarith
  field_simp
  ring

theorem tentShift_lower_bounds (A p q d : ℝ) (hp : |p|<A) (hq : |q|<A)
    (hd : -A≤ d ∧d≤ p) : -A≤ tentShift A p q d ∧tentShift A p q d≤ q := by
  have hpa : 0<p+A := by have := (abs_lt.mp hp).1;linarith
  have hqa : 0<q+A := by have := (abs_lt.mp hq).1;linarith
  rw [tentShift_lower A p q d hp hd]
  have hnn : 0≤(d+A)*(q+A)/(p+A) :=
    div_nonneg (mul_nonneg (by linarith [hd.1]) hqa.le) hpa.le
  have hub : (d+A)*(q+A)/(p+A)≤ q+A := by
    apply (div_le_iff₀ hpa).mpr
    nlinarith [hd.2]
  constructor <;> linarith

theorem tentShift_upper_bounds (A p q d : ℝ) (hp : |p|<A) (hq : |q|<A)
    (hd : p≤ d ∧d≤ A) : q≤ tentShift A p q d ∧tentShift A p q d≤ A := by
  have hap : 0<A-p := by have := (abs_lt.mp hp).2;linarith
  have haq : 0<A-q := by have := (abs_lt.mp hq).2;linarith
  rw [tentShift_upper A p q d hp hd]
  have hnn : 0≤(d-p)*(A-q)/(A-p) :=
    div_nonneg (mul_nonneg (by linarith [hd.1]) haq.le) hap.le
  have hub : (d-p)*(A-q)/(A-p)≤ A-q := by
    apply (div_le_iff₀ hap).mpr
    nlinarith [hd.2]
  constructor <;> linarith

theorem tentShift_inverse (A p q d : ℝ) (hp : |p|<A) (hq : |q|<A) :
    tentShift A q p (tentShift A p q d)=d := by
  by_cases hlow : d≤-A
  · rw [tentShift_below A p q d hp hlow,tentShift_below A q p d hq hlow]
  by_cases hhigh : A≤ d
  · rw [tentShift_above A p q d hp hhigh,tentShift_above A q p d hq hhigh]
  have hdA : -A≤ d∧d≤ A := ⟨(lt_of_not_ge hlow).le,(lt_of_not_ge hhigh).le⟩
  by_cases hmid : d≤ p
  · have hb := tentShift_lower_bounds A p q d hp hq ⟨hdA.1,hmid⟩
    rw [tentShift_lower A q p _ hq hb,tentShift_lower A p q d hp ⟨hdA.1,hmid⟩]
    have hpa : p+A≠0 := by have := (abs_lt.mp hp).1;linarith
    have hqa : q+A≠0 := by have := (abs_lt.mp hq).1;linarith
    field_simp
    ring
  · have hb := tentShift_upper_bounds A p q d hp hq ⟨(lt_of_not_ge hmid).le,hdA.2⟩
    rw [tentShift_upper A q p _ hq hb,tentShift_upper A p q d hp ⟨(lt_of_not_ge hmid).le,hdA.2⟩]
    have hap : A-p≠0 := by have := (abs_lt.mp hp).2;linarith
    have haq : A-q≠0 := by have := (abs_lt.mp hq).2;linarith
    field_simp
    ring

def diagonalHomeomorph (A : ℝ) (p q : ℝ→ℝ) (hp : Continuous p) (hq : Continuous q)
    (hpb : ∀t,|p t|<A) (hqb : ∀t,|q t|<A) : Plane≃ₜPlane where
  toFun z := ![z 0,tentShift A (p (z 0)) (q (z 0)) (z 1)]
  invFun z := ![z 0,tentShift A (q (z 0)) (p (z 0)) (z 1)]
  left_inv z := by
    ext i
    fin_cases i
    · rfl
    · exact tentShift_inverse A (p (z 0)) (q (z 0)) (z 1) (hpb _) (hqb _)
  right_inv z := by
    ext i
    fin_cases i
    · rfl
    · exact tentShift_inverse A (q (z 0)) (p (z 0)) (z 1) (hqb _) (hpb _)
  continuous_toFun := by
    have h0 : Continuous (fun z : Plane=>z 0) := continuous_apply 0
    have h1 : Continuous (fun z : Plane=>z 1) := continuous_apply 1
    have hpa : ∀z : Plane,p (z 0)+A≠0 := fun z=>by have := (abs_lt.mp (hpb (z 0))).1;linarith
    have hap : ∀z : Plane,A-p (z 0)≠0 := fun z=>by have := (abs_lt.mp (hpb (z 0))).2;linarith
    apply continuous_pi
    intro i
    fin_cases i
    · exact h0
    · exact h1.add (((hq.comp h0).sub (hp.comp h0)).mul (continuous_const.max
        (((h1.add continuous_const).div ((hp.comp h0).add continuous_const) hpa).min
          ((continuous_const.sub h1).div (continuous_const.sub (hp.comp h0)) hap))))
  continuous_invFun := by
    have h0 : Continuous (fun z : Plane=>z 0) := continuous_apply 0
    have h1 : Continuous (fun z : Plane=>z 1) := continuous_apply 1
    have hqa : ∀z : Plane,q (z 0)+A≠0 := fun z=>by have := (abs_lt.mp (hqb (z 0))).1;linarith
    have haq : ∀z : Plane,A-q (z 0)≠0 := fun z=>by have := (abs_lt.mp (hqb (z 0))).2;linarith
    apply continuous_pi
    intro i
    fin_cases i
    · exact h0
    · exact h1.add (((hp.comp h0).sub (hq.comp h0)).mul (continuous_const.max
        (((h1.add continuous_const).div ((hq.comp h0).add continuous_const) hqa).min
          ((continuous_const.sub h1).div (continuous_const.sub (hq.comp h0)) haq))))


open SmoothRoundedCorner

def clipRadius (x : ℝ) : ℝ := (Set.projIcc (-radius) radius (by norm_num [radius]) x:ℝ)
theorem clipRadius_continuous : Continuous clipRadius := continuous_subtype_val.comp continuous_projIcc
theorem clipRadius_bound (x : ℝ) : |clipRadius x|≤ radius :=
  abs_le.mpr (Set.projIcc (-radius) radius (by norm_num [radius]) x).property
theorem clipRadius_eq (x : ℝ) (hx : |x|≤ radius) : clipRadius x=x := by
  exact congrArg Subtype.val (Set.projIcc_of_mem (by norm_num [radius]) (abs_le.mp hx))

def cornerP (t : ℝ) : ℝ := clipRadius |t|
def cornerQ (t : ℝ) : ℝ := clipRadius (roundingScalar radius t)
theorem cornerP_continuous : Continuous cornerP := clipRadius_continuous.comp continuous_abs
theorem cornerQ_continuous : Continuous cornerQ :=
  clipRadius_continuous.comp (roundingScalar_smooth radius).continuous

def roundedDiagonalHomeomorph : Plane≃ₜPlane :=
  diagonalHomeomorph (2*radius) cornerP cornerQ cornerP_continuous cornerQ_continuous
    (fun t=>(clipRadius_bound _).trans_lt (by norm_num [radius]))
    (fun t=>(clipRadius_bound _).trans_lt (by norm_num [radius]))

theorem roundingScalar_eq_abs (t : ℝ) (ht : radius≤|t|) : roundingScalar radius t=|t| := by
  rcases le_or_gt t 0 with hn|hp
  · rw [abs_of_nonpos hn] at ht ⊢
    exact roundingScalar_left radius_pos (by linarith)
  · rw [abs_of_pos hp] at ht ⊢
    exact roundingScalar_right radius_pos ht

theorem roundedDiagonal_graph (t : ℝ) :
    roundedDiagonalHomeomorph ![t,|t|]=![t,roundingScalar radius t] := by
  by_cases ht : |t|≤ radius
  · have hB := (roundingScalar_abs_le radius t).trans ht
    have hp : cornerP t=|t| := clipRadius_eq _ (by simpa using ht)
    have hq : cornerQ t=roundingScalar radius t := clipRadius_eq _ hB
    ext i
    fin_cases i
    · rfl
    · change tentShift (2*radius) (cornerP t) (cornerQ t) |t|=roundingScalar radius t
      rw [hp,hq]
      exact tentShift_at _ _ _ (by rw [abs_abs];norm_num [radius] at ht ⊢;linarith)
  · have hB := roundingScalar_eq_abs t (le_of_not_ge ht)
    have hpq : cornerP t=cornerQ t := by simp [cornerP,cornerQ,hB]
    ext i
    fin_cases i
    · rfl
    · change tentShift (2*radius) (cornerP t) (cornerQ t) |t|=roundingScalar radius t
      rw [←hpq,hB]
      simp [tentShift]

theorem roundedDiagonal_fixed (z : Plane) (hz : radius≤|z 0| ∨ 2*radius≤|z 1|) :
    roundedDiagonalHomeomorph z=z := by
  ext i
  fin_cases i
  · rfl
  · change tentShift (2*radius) (cornerP (z 0)) (cornerQ (z 0)) (z 1)=z 1
    rcases hz with ht|hd
    · have he : cornerQ (z 0)=cornerP (z 0) := by
        rw [cornerQ,cornerP,roundingScalar_eq_abs _ ht]
      rw [he];simp [tentShift]
    · have hp : |cornerP (z 0)|<2*radius :=
        (clipRadius_bound _).trans_lt (by norm_num [radius])
      rcases (le_or_gt (z 1) 0) with hn|hpos
      · rw [abs_of_nonpos hn] at hd
        exact tentShift_below _ _ _ _ hp (by linarith)
      · rw [abs_of_pos hpos] at hd
        exact tentShift_above _ _ _ _ hp hd

/-- Actual signed incoming/outgoing coordinates, followed by diagonal clock coordinates. -/
def cornerCoordinates (m : ℕ) (i : Fin 8) : Plane≃ₜPlane where
  toFun q :=
    let a := (q 0-cornerPoint m i 0)*runVelocity i.castSucc 0+
      (q 1-cornerPoint m i 1)*runVelocity i.castSucc 1
    let b := (q 0-cornerPoint m i 0)*runVelocity i.succ 0+
      (q 1-cornerPoint m i 1)*runVelocity i.succ 1
    ![a+b,b-a]
  invFun q := ![cornerPoint m i 0+(q 0-q 1)/2*runVelocity i.castSucc 0+
      (q 0+q 1)/2*runVelocity i.succ 0,
    cornerPoint m i 1+(q 0-q 1)/2*runVelocity i.castSucc 1+
      (q 0+q 1)/2*runVelocity i.succ 1]
  left_inv q := by
    fin_cases i <;> ext j <;> fin_cases j <;>
      simp [cornerPoint,runVelocity] <;> ring
  right_inv q := by
    fin_cases i <;> ext j <;> fin_cases j <;>
      simp [cornerPoint,runVelocity] <;> ring
  continuous_toFun := by
    apply continuous_pi
    intro j
    fin_cases j <;> dsimp <;> fun_prop
  continuous_invFun := by
    apply continuous_pi
    intro j
    fin_cases j <;> dsimp <;> fun_prop

def cornerHomeomorph (m : ℕ) (i : Fin 8) : Plane≃ₜPlane :=
  (cornerCoordinates m i).trans (roundedDiagonalHomeomorph.trans (cornerCoordinates m i).symm)

def polygonCorner (m : ℕ) (i : Fin 8) (t : ℝ) : Plane :=
  ![cornerPoint m i 0+(t-|t|)/2*runVelocity i.castSucc 0+(t+|t|)/2*runVelocity i.succ 0,
    cornerPoint m i 1+(t-|t|)/2*runVelocity i.castSucc 1+(t+|t|)/2*runVelocity i.succ 1]

theorem cornerCoordinates_polygon (m : ℕ) (i : Fin 8) (t : ℝ) :
    cornerCoordinates m i (polygonCorner m i t)=![t,|t|] := by
  fin_cases i <;> ext j <;> fin_cases j <;>
    simp [cornerCoordinates,polygonCorner,cornerPoint,runVelocity] <;> ring

theorem cornerHomeomorph_polygon (m : ℕ) (i : Fin 8) (t : ℝ) :
    cornerHomeomorph m i (polygonCorner m i t)=
      fun j : Fin 2=>corner radius (cornerPoint m i) (runVelocity i.castSucc) (runVelocity i.succ) t j.castSucc := by
  rw [cornerHomeomorph,Homeomorph.trans_apply,cornerCoordinates_polygon,
    Homeomorph.trans_apply,roundedDiagonal_graph]
  ext j
  fin_cases j <;> simp [cornerCoordinates,corner,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

@[simp] theorem kLeft_end (m : ℕ) (hm : 0<m) : kLeft m hm 1=1 := by
  rw [kLeft,firstR,gap_end _ (targetRadius_pos _ _)
    ((targetRadius_le _ _).trans (by norm_num : (1:ℝ)/64≤1)),firstInverse_one]
  ring
@[simp] theorem kLeft_neg_end (m : ℕ) (hm : 0<m) : kLeft m hm (-1)=1 := by
  rw [kLeft,firstR,gap_neg_end _ (targetRadius_pos _ _)
    ((targetRadius_le _ _).trans (by norm_num : (1:ℝ)/64≤1)),firstInverse_one]
  ring
@[simp] theorem kRight_end (m : ℕ) (hm : 0<m) : kRight m hm 1=width m-1 := by
  rw [kRight,lastR,gap_end _ (targetRadius_pos _ _)
    ((targetRadius_le _ _).trans (by norm_num : (1:ℝ)/64≤1)),lastInverse_one]
  dsimp [width];ring
@[simp] theorem kRight_neg_end (m : ℕ) (hm : 0<m) : kRight m hm (-1)=width m-1 := by
  rw [kRight,lastR,gap_neg_end _ (targetRadius_pos _ _)
    ((targetRadius_le _ _).trans (by norm_num : (1:ℝ)/64≤1)),lastInverse_one]
  dsimp [width];ring
@[simp] theorem lLeft_neg_one (m : ℕ) (hm : 0<m) : lLeft m hm (-1)=width m+5 := by
  rw [lLeft,show (-1:ℝ)+2=1 by norm_num,firstR,gap_end _ (targetRadius_pos _ _)
    ((targetRadius_le _ _).trans (by norm_num : (1:ℝ)/64≤1)),firstInverse_one]
  ring
@[simp] theorem lLeft_neg_three (m : ℕ) (hm : 0<m) : lLeft m hm (-3)=width m+5 := by
  rw [lLeft,show (-3:ℝ)+2= -1 by norm_num,firstR,gap_neg_end _ (targetRadius_pos _ _)
    ((targetRadius_le _ _).trans (by norm_num : (1:ℝ)/64≤1)),firstInverse_one]
  ring
@[simp] theorem lRight_neg_one (m : ℕ) (hm : 0<m) : lRight m hm (-1)=2*width m+3 := by
  rw [lRight,show (-1:ℝ)+2=1 by norm_num,lastR,gap_end _ (targetRadius_pos _ _)
    ((targetRadius_le _ _).trans (by norm_num : (1:ℝ)/64≤1)),lastInverse_one]
  dsimp [width];ring
@[simp] theorem lRight_neg_three (m : ℕ) (hm : 0<m) : lRight m hm (-3)=2*width m+3 := by
  rw [lRight,show (-3:ℝ)+2= -1 by norm_num,lastR,gap_neg_end _ (targetRadius_pos _ _)
    ((targetRadius_le _ _).trans (by norm_num : (1:ℝ)/64≤1)),lastInverse_one]
  dsimp [width];ring

open scoped unitInterval

private def unionQuotient (s t : Set Plane) : ↥s ⊕ ↥t → ↥(s∪t) :=
  Sum.elim (fun p=>⟨p.val,Or.inl p.property⟩) (fun p=>⟨p.val,Or.inr p.property⟩)

private theorem unionQuotient_continuous (s t : Set Plane) : Continuous (unionQuotient s t) :=
  continuous_sum_dom.mpr ⟨continuous_subtype_val.subtype_mk _,continuous_subtype_val.subtype_mk _⟩
private theorem unionQuotient_surjective (s t : Set Plane) : Surjective (unionQuotient s t) := by
  rintro ⟨p,hp⟩
  rcases hp with hs|ht
  · exact ⟨Sum.inl ⟨p,hs⟩,rfl⟩
  · exact ⟨Sum.inr ⟨p,ht⟩,rfl⟩

/-- Actual attaching homotopy descent; used below with the literal normalized strip collapse. -/
private theorem attach_contractible (s t : Set Plane) (hs : IsCompact s) (ht : IsCompact t)
    (hC : ContractibleSpace ↥s) (H : unitInterval×↥t→↥(s∪t)) (hH : Continuous H)
    (h0 : ∀p,H (0,p)=unionQuotient s t (Sum.inr p))
    (h1 : ∀p,(H (1,p)).val∈s)
    (hfix : ∀(τ : unitInterval)(p : ↥t),p.val∈s→(H (τ,p)).val=p.val) :
    ContractibleSpace ↥(s∪t) := by
  let : CompactSpace ↥s := isCompact_iff_compactSpace.mp hs
  let : CompactSpace ↥t := isCompact_iff_compactSpace.mp ht
  let q := unionQuotient s t
  have hq := IsQuotientMap.of_surjective_continuous (unionQuotient_surjective s t)
    (unionQuotient_continuous s t)
  let pickPreimage : ↥(s∪t)→↥s ⊕ ↥t := fun p=>(unionQuotient_surjective s t p).choose
  have hsec : ∀p,q (pickPreimage p)=p := fun p=>(unionQuotient_surjective s t p).choose_spec
  let raw (τ : unitInterval) : ↥s ⊕ ↥t→↥(s∪t) :=
    Sum.elim (fun p=>q (Sum.inl p)) (fun p=>H (τ,p))
  have hfiber : ∀ τ a b, q a = q b → raw τ a = raw τ b := by
    intro τ a b hab
    cases a with
    | inl a =>
      cases b with
      | inl b => exact hab
      | inr b =>
        apply Subtype.ext
        have hv : a.val=b.val := congrArg Subtype.val hab
        have hb : b.val∈s := hv ▸ a.property
        exact hv.trans (hfix τ b hb).symm
    | inr a =>
      cases b with
      | inl b =>
        apply Subtype.ext
        have hv : a.val=b.val := congrArg Subtype.val hab
        have ha : a.val∈s := hv.symm ▸ b.property
        exact (hfix τ a ha).trans hv
      | inr b =>
        have hv : a=b := Subtype.ext (congrArg (fun z : ↥(s∪t)=>z.val) hab)
        subst b
        rfl
  let D (v : unitInterval×↥(s∪t)) := raw v.1 (pickPreimage v.2)
  have hDq : ∀τ a,D (τ,q a)=raw τ a := fun τ a=>hfiber τ _ a (hsec (q a))
  have hD : Continuous D := by
    apply hq.continuous_lift_prod_right
    have hr : (fun v : unitInterval×(↥s ⊕ ↥t)=>D (v.1,q v.2))=
        (fun v=>raw v.1 v.2) := by funext v;exact hDq _ _
    rw [hr]
    let branch : (unitInterval×↥s)⊕(unitInterval×↥t)→↥(s∪t) :=
      Sum.elim (fun p=>q (Sum.inl p.2)) H
    have hb : Continuous branch := continuous_sum_dom.mpr ⟨(unionQuotient_continuous s t).comp
      (continuous_inl.comp continuous_snd),hH⟩
    have he : (fun v : unitInterval×(↥s ⊕ ↥t)=>raw v.1 v.2)=
        branch ∘ (Homeomorph.prodSumDistrib (X:=unitInterval) (Y:=↥s) (Z:=↥t)) := by
      funext v
      rcases v with ⟨τ,a⟩
      cases a <;> rfl
    rw [he]
    exact hb.comp Homeomorph.prodSumDistrib.continuous
  have hD0 : ∀p,D (0,p)=p := by
    intro p
    change raw 0 (pickPreimage p)=p
    have he : raw 0 (pickPreimage p)=q (pickPreimage p) := by
      cases pickPreimage p with
      | inl a => rfl
      | inr a => exact h0 a
    exact he.trans (hsec p)
  have hD1 : ∀p,(D (1,p)).val∈s := by
    intro p
    cases he : pickPreimage p with
    | inl a => change (raw 1 (pickPreimage p)).val∈s;rw [he];exact a.property
    | inr a => change (raw 1 (pickPreimage p)).val∈s;rw [he];exact h1 a
  let R : C(↥(s∪t),↥s) := ⟨fun p=>⟨(D (1,p)).val,hD1 p⟩,
    (continuous_subtype_val.comp (hD.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  let inc : C(↥s,↥(s∪t)) := ⟨fun p=>⟨p.val,Or.inl p.property⟩,continuous_subtype_val.subtype_mk _⟩
  let first : (ContinuousMap.id ↥(s∪t)).Homotopy (inc.comp R) :=
    { toFun:=D,continuous_toFun:=hD,map_zero_left:=hD0,map_one_left:=fun p=>rfl }
  let : ContractibleSpace ↥s := hC
  obtain ⟨p,⟨C⟩⟩ := id_nullhomotopic ↥s
  let second : (inc.comp R).Homotopy (ContinuousMap.const _ (inc p)) :=
    { toFun:=fun v=>inc (C (v.1,R v.2))
      continuous_toFun:=inc.continuous.comp (C.continuous.comp
        (continuous_fst.prodMk (R.continuous.comp continuous_snd)))
      map_zero_left:=fun p=>by change inc (C (0,R p))=inc (R p);rw [C.apply_zero];rfl
      map_one_left:=fun q=>by change inc (C (1,R q))=inc p;rw [C.apply_one];rfl }
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨inc p,⟨first.trans second⟩⟩

private def rectangleCollapse (a b α β : ℝ) (hab : a≤ b) (hαβ : α≤β)
    (hα : 0≤α) (hβ : β≤1) (v : unitInterval×(Icc (0:ℝ) 1×Icc a b)) :
    Icc (0:ℝ) 1×Icc a b :=
  (⟨(1-(v.1:ℝ))*(v.2.1:ℝ)+(v.1:ℝ)*(Set.projIcc α β hαβ (v.2.1:ℝ):ℝ),by
      have hp := (Set.projIcc α β hαβ (v.2.1:ℝ)).property
      have hτ := v.1.property
      have hu := v.2.1.property
      have hp0 : 0≤(Set.projIcc α β hαβ (v.2.1:ℝ):ℝ) := hα.trans hp.1
      have hp1 : (Set.projIcc α β hαβ (v.2.1:ℝ):ℝ)≤1 := hp.2.trans hβ
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.mpr hτ.2) hu.1,mul_nonneg hτ.1 hp0]
      · nlinarith [mul_nonneg (sub_nonneg.mpr hτ.2) (sub_nonneg.mpr hu.2),
          mul_nonneg hτ.1 (sub_nonneg.mpr hp1)]⟩,
    ⟨(1-(v.1:ℝ))*(v.2.2:ℝ)+(v.1:ℝ)*b,by
      have hτ := v.1.property
      have hy := v.2.2.property
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.mpr hτ.2) (sub_nonneg.mpr hy.1),
          mul_nonneg hτ.1 (sub_nonneg.mpr hab)]
      · nlinarith [mul_nonneg (sub_nonneg.mpr hτ.2) (sub_nonneg.mpr hy.2)]⟩)

private theorem rectangleCollapse_continuous (a b α β : ℝ) (hab : a≤ b) (hαβ : α≤β)
    (hα : 0≤α) (hβ : β≤1) : Continuous (rectangleCollapse a b α β hab hαβ hα hβ) := by
  have hτ : Continuous (fun v : unitInterval×(Icc (0:ℝ) 1×Icc a b)=>(v.1:ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hu : Continuous (fun v : unitInterval×(Icc (0:ℝ) 1×Icc a b)=>(v.2.1:ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hy : Continuous (fun v : unitInterval×(Icc (0:ℝ) 1×Icc a b)=>(v.2.2:ℝ)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  exact (((continuous_const.sub hτ).mul hu).add (hτ.mul
    (continuous_subtype_val.comp (continuous_projIcc.comp hu)))).subtype_mk _ |>.prodMk
      ((((continuous_const.sub hτ).mul hy).add (hτ.mul continuous_const)).subtype_mk _)

private theorem rectangleCollapse_zero (a b α β : ℝ) (hab : a≤ b) (hαβ : α≤β)
    (hα : 0≤α) (hβ : β≤1) (p : Icc (0:ℝ) 1×Icc a b) :
    rectangleCollapse a b α β hab hαβ hα hβ (0,p)=p := by
  apply Prod.ext <;> apply Subtype.ext <;> simp [rectangleCollapse]
private theorem rectangleCollapse_one (a b α β : ℝ) (hab : a≤ b) (hαβ : α≤β)
    (hα : 0≤α) (hβ : β≤1) (p : Icc (0:ℝ) 1×Icc a b) :
    ((rectangleCollapse a b α β hab hαβ hα hβ (1,p)).2:ℝ)=b ∧
      ((rectangleCollapse a b α β hab hαβ hα hβ (1,p)).1:ℝ)∈Icc α β := by
  simp [rectangleCollapse]
private theorem rectangleCollapse_fixed (a b α β : ℝ) (hab : a≤ b) (hαβ : α≤β)
    (hα : 0≤α) (hβ : β≤1) (τ : unitInterval) (p : Icc (0:ℝ) 1×Icc a b)
    (hp : (p.2:ℝ)=b ∧(p.1:ℝ)∈Icc α β) :
    rectangleCollapse a b α β hab hαβ hα hβ (τ,p)=p := by
  apply Prod.ext <;> apply Subtype.ext
  · change (1-(τ:ℝ))*(p.1:ℝ)+(τ:ℝ)*(Set.projIcc α β hαβ (p.1:ℝ):ℝ)=(p.1:ℝ)
    rw [Set.projIcc_of_mem hαβ hp.2];dsimp;ring
  · change (1-(τ:ℝ))*(p.2:ℝ)+(τ:ℝ)*b=(p.2:ℝ)
    rw [hp.1];ring
/-- Attach one actual closed graph cell to an existing compact carrier along its top interval. -/
private theorem graphCell_attach_contractible (s : Set Plane) (hs : IsCompact s)
    (hC : ContractibleSpace ↥s) (a b c d : ℝ) (hab : a≤ b) (hcd : c≤ d)
    (lo hi : ℝ→ℝ) (hlo : Continuous lo) (hhi : Continuous hi) (hw : ∀y,0<hi y-lo y)
    (hlc : lo b≤ c) (hdh : d≤ hi b)
    (hTarget : ∀q : Plane,q 1=b→ c≤ q 0→ q 0≤ d→ q∈s)
    (hOverlap : ∀q : Plane,q∈s→ q∈graphCell a b lo hi→ q 1=b ∧c≤ q 0∧q 0≤ d) :
    ContractibleSpace ↥(s∪graphCell a b lo hi) := by
  let w := hi b-lo b
  have hw0 : 0<w := hw b
  let α := (c-lo b)/w
  let β := (d-lo b)/w
  have hαβ : α≤β := div_le_div_of_nonneg_right (by linarith) hw0.le
  have hα : 0≤α := div_nonneg (sub_nonneg.mpr hlc) hw0.le
  have hβ : β≤1 := (div_le_one hw0).mpr (by dsimp [w];linarith)
  let e := graphCellHomeomorph a b lo hi hlo hhi hw
  let P (v : unitInterval×↥(graphCell a b lo hi)) :=
    rectangleCollapse a b α β hab hαβ hα hβ (v.1,e.symm v.2)
  let H (v : unitInterval×↥(graphCell a b lo hi)) : ↥(s∪graphCell a b lo hi) :=
    ⟨(e (P v)).val,Or.inr (e (P v)).property⟩
  have hP : Continuous P := (rectangleCollapse_continuous a b α β hab hαβ hα hβ).comp
    (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))
  have hH : Continuous H := (continuous_subtype_val.comp (e.continuous.comp hP)).subtype_mk _
  apply attach_contractible s (graphCell a b lo hi) hs (graphCell_isCompact a b lo hi hlo hhi hw) hC H hH
  · intro p
    apply Subtype.ext
    change (e (rectangleCollapse a b α β hab hαβ hα hβ (0,e.symm p))).val=p.val
    rw [rectangleCollapse_zero,e.apply_symm_apply]
  · intro p
    have hP1 := rectangleCollapse_one a b α β hab hαβ hα hβ (e.symm p)
    apply hTarget
    · exact hP1.1
    · change c≤ lo (P (1,p)).2+(hi (P (1,p)).2-lo (P (1,p)).2)*(P (1,p)).1
      rw [hP1.1]
      have hu : α≤(P (1,p)).1 := hP1.2.1
      have hc : c=lo b+w*α := by dsimp [α];field_simp [hw0.ne'];ring
      rw [hc]
      change lo b+w*α≤ lo b+w*(P (1,p)).1
      nlinarith
    · change lo (P (1,p)).2+(hi (P (1,p)).2-lo (P (1,p)).2)*(P (1,p)).1≤ d
      rw [hP1.1]
      have hu : (P (1,p)).1≤β := hP1.2.2
      have hd : d=lo b+w*β := by dsimp [β];field_simp [hw0.ne'];ring
      rw [hd]
      change lo b+w*(P (1,p)).1≤ lo b+w*β
      nlinarith
  · intro τ p hp
    have hov := hOverlap p.val hp p.property
    have he : ((e.symm p).2:ℝ)=b ∧((e.symm p).1:ℝ)∈Icc α β := by
      refine ⟨hov.1,?_,?_⟩
      · change α≤(p.val 0-lo (p.val 1))/(hi (p.val 1)-lo (p.val 1))
        rw [hov.1]
        exact div_le_div_of_nonneg_right (by linarith [hov.2.1]) hw0.le
      · change (p.val 0-lo (p.val 1))/(hi (p.val 1)-lo (p.val 1))≤β
        rw [hov.1]
        exact div_le_div_of_nonneg_right (by linarith [hov.2.2]) hw0.le
    change (e (rectangleCollapse a b α β hab hαβ hα hβ (τ,e.symm p))).val=p.val
    rw [rectangleCollapse_fixed _ _ _ _ _ _ _ _ τ _ he,e.apply_symm_apply]

private theorem k_row_bounds (m : ℕ) (hm : 0<m) (y : ℝ) :
    1≤ kLeft m hm y ∧kLeft m hm y≤3/2 ∧width m-3/2≤ kRight m hm y ∧kRight m hm y≤ width m-1 := by
  have hL := firstInverse_bounds (gap (firstR m hm) y)
  have hR := lastInverse_bounds m (gap (lastR m hm) y)
  dsimp [kLeft,kRight,width]
  constructor
  · linarith [hL.1]
  constructor
  · linarith [hL.2]
  constructor <;> linarith [hR.1,hR.2]
private theorem l_row_bounds (m : ℕ) (hm : 0<m) (y : ℝ) :
    width m+5≤ lLeft m hm y ∧lLeft m hm y≤ width m+11/2 ∧
      2*width m+5/2≤ lRight m hm y ∧lRight m hm y≤2*width m+3 := by
  have hL := firstInverse_bounds (gap (firstR m hm) (y+2))
  have hR := lastInverse_bounds m (gap (lastR m hm) (y+2))
  dsimp [lLeft,lRight,width]
  constructor
  · linarith [hL.1]
  constructor
  · linarith [hL.2]
  constructor <;> linarith [hR.1,hR.2]

private theorem topCell_contractible (m : ℕ) : ContractibleSpace ↥(topCell m) := by
  let : ContractibleSpace (Icc (0:ℝ) 1) := (convex_Icc (0:ℝ) 1).contractibleSpace (by exact ⟨0,by norm_num⟩)
  let : ContractibleSpace (Icc (1:ℝ) 4) := (convex_Icc (1:ℝ) 4).contractibleSpace (by exact ⟨1,by norm_num⟩)
  exact (graphCellHomeomorph 1 4 (fun _=>-3) (fun _=>2*width m+7)
    continuous_const continuous_const (fun y=>by have :=width_ge_two m;linarith)).symm.contractibleSpace
private theorem top_k_contractible (m : ℕ) (hm : 0<m) :
    ContractibleSpace ↥(topCell m∪kCell m hm) := by
  apply graphCell_attach_contractible (topCell m) (topCell_isCompact m) (topCell_contractible m)
    (-1) 1 1 (width m-1) (by norm_num) (by have :=width_ge_two m;linarith)
    (kLeft m hm) (kRight m hm) (kLeft_continuous m hm) (kRight_continuous m hm) (k_width_pos m hm)
  · rw [kLeft_end]
  · rw [kRight_end]
  · intro q hy hx0 hx1
    change q 1∈Icc 1 4 ∧ -3≤ q 0∧q 0≤2*width m+7
    rw [hy]
    have :=width_ge_two m
    exact ⟨by norm_num,by linarith,by linarith⟩
  · intro q hT hK
    have hTy : 1≤ q 1 := hT.1.1
    have hKy : q 1≤1 := hK.1.2
    have hy : q 1=1 := le_antisymm hKy hTy
    refine ⟨hy,?_,?_⟩
    · have h:=hK.2.1;rw [hy,kLeft_end] at h;exact h
    · have h:=hK.2.2;rw [hy,kRight_end] at h;exact h

private theorem top_k_right_contractible (m : ℕ) (hm : 0<m) :
    ContractibleSpace ↥(topCell m∪kCell m hm∪rightCell m) := by
  apply graphCell_attach_contractible (topCell m∪kCell m hm)
    ((topCell_isCompact m).union (kCell_isCompact m hm)) (top_k_contractible m hm)
    (-1) 1 (2*width m+6) (2*width m+7) (by norm_num) (by linarith)
    (fun _=>2*width m+6) (fun _=>2*width m+7) continuous_const continuous_const (fun y=>by linarith)
    le_rfl le_rfl
  · intro q hy hx0 hx1
    apply Or.inl
    change q 1∈Icc 1 4∧ -3≤ q 0∧q 0≤2*width m+7
    rw [hy]
    have :=width_ge_two m
    exact ⟨by norm_num,by linarith,hx1⟩
  · intro q hs hR
    rcases hs with hT|hK
    · have hy : q 1=1 := le_antisymm hR.1.2 hT.1.1
      exact ⟨hy,hR.2⟩
    · have hb :=k_row_bounds m hm (q 1)
      have hW:=width_ge_two m
      have hx : q 0≤ kRight m hm (q 1) := hK.2.2
      have hr : 2*width m+6≤ q 0 := hR.2.1
      exfalso
      linarith [hb.2.2.2]

private theorem top_k_right_lowerLeft_contractible (m : ℕ) (hm : 0<m) :
    ContractibleSpace ↥(topCell m∪kCell m hm∪rightCell m∪lowerLeftCell m hm) := by
  apply graphCell_attach_contractible (topCell m∪kCell m hm∪rightCell m)
    (((topCell_isCompact m).union (kCell_isCompact m hm)).union (rightCell_isCompact m))
    (top_k_right_contractible m hm) (-3) (-1) 1 (width m-1) (by norm_num)
    (by have :=width_ge_two m;linarith) (fun _=>-2) (lLeft m hm)
    continuous_const (lLeft_continuous m hm) (fun y=>by have:=l_row_bounds m hm y;have:=width_ge_two m;linarith)
    (by norm_num) (by rw [lLeft_neg_one];linarith)
  · intro q hy hx0 hx1
    apply Or.inl
    apply Or.inr
    change q 1∈Icc (-1) 1 ∧kLeft m hm (q 1)≤ q 0∧q 0≤ kRight m hm (q 1)
    rw [hy,kLeft_neg_end,kRight_neg_end]
    exact ⟨by norm_num,hx0,hx1⟩
  · intro q hs hL
    rcases hs with (hT|hK)|hR
    · exfalso
      linarith [hT.1.1,hL.1.2]
    · have hy : q 1= -1 := le_antisymm hL.1.2 hK.1.1
      refine ⟨hy,?_,?_⟩
      · have h:=hK.2.1;rw [hy,kLeft_neg_end] at h;exact h
      · have h:=hK.2.2;rw [hy,kRight_neg_end] at h;exact h
    · have hb:=l_row_bounds m hm (q 1)
      have hW:=width_ge_two m
      have hx : q 0≤ lLeft m hm (q 1) := hL.2.2
      have hr : 2*width m+6≤ q 0 := hR.2.1
      exfalso
      linarith [hb.2.1]

/-- Explicit normalized-cell contractions of the actual five-cell tree. -/
theorem unroundedCarrier_contractible (m : ℕ) (hm : 0<m) :
    ContractibleSpace ↥(unroundedCarrier m hm) := by
  apply graphCell_attach_contractible (topCell m∪kCell m hm∪rightCell m∪lowerLeftCell m hm)
    ((((topCell_isCompact m).union (kCell_isCompact m hm)).union (rightCell_isCompact m)).union
      (lowerLeftCell_isCompact m hm)) (top_k_right_lowerLeft_contractible m hm)
    (-3) (-1) (2*width m+6) (2*width m+7) (by norm_num) (by linarith)
    (lRight m hm) (fun _=>2*width m+7) (lRight_continuous m hm) continuous_const
    (fun y=>by have:=l_row_bounds m hm y;linarith)
    (by rw [lRight_neg_one];linarith) le_rfl
  · intro q hy hx0 hx1
    apply Or.inl
    apply Or.inr
    change q 1∈Icc (-1) 1∧2*width m+6≤ q 0∧q 0≤2*width m+7
    rw [hy]
    exact ⟨by norm_num,hx0,hx1⟩
  · intro q hs hL
    rcases hs with ((hT|hK)|hR)|hLL
    · exfalso
      linarith [hT.1.1,hL.1.2]
    · have hk:=k_row_bounds m hm (q 1)
      have hl:=l_row_bounds m hm (q 1)
      have hW:=width_ge_two m
      have hx0 : lRight m hm (q 1)≤ q 0 := hL.2.1
      have hx1 : q 0≤ kRight m hm (q 1) := hK.2.2
      exfalso
      linarith [hk.2.2.2,hl.2.2.1]
    · exact ⟨le_antisymm hL.1.2 hR.1.1,hR.2⟩
    · have hl:=l_row_bounds m hm (q 1)
      have hmR : (1:ℝ)≤ m := by exact_mod_cast hm
      have hW : 4≤ width m := by dsimp [width];linarith
      have hx0 : lRight m hm (q 1)≤ q 0 := hL.2.1
      have hx1 : q 0≤ lLeft m hm (q 1) := hLL.2.2
      exfalso
      linarith [hl.2.1,hl.2.2.1]

/-- The enlarged topology-only corner chamber. -/
def cornerChamber (m : ℕ) (i : Fin 8) : Set Plane :=
  {q | ∀j : Fin 2,|q j-cornerPoint m i j.castSucc|<3*radius/2}

private theorem abs_half_sum (a b : ℝ) : |(a+b)/2|≤(|a|+|b|)/2 := by
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_div_of_nonneg_right (abs_add_le a b) (by norm_num)
private theorem abs_half_sub (a b : ℝ) : |(a-b)/2|≤(|a|+|b|)/2 := by
  simpa only [sub_eq_add_neg,abs_neg] using abs_half_sum a (-b)

private theorem cornerCoordinates_inverse_bound (m : ℕ) (i : Fin 8) (q : Plane) (j : Fin 2) :
    |((cornerCoordinates m i).symm q) j-cornerPoint m i j.castSucc|≤(|q 0|+|q 1|)/2 := by
  fin_cases i <;> fin_cases j <;> simp [cornerCoordinates,cornerPoint,runVelocity] <;>
    first | exact abs_half_sum _ _ | exact abs_half_sub _ _

private theorem cornerCoordinates_bound (m : ℕ) (i : Fin 8) (q : Plane) (j : Fin 2) :
    |q j-cornerPoint m i j.castSucc|≤
      (|(cornerCoordinates m i q) 0|+|(cornerCoordinates m i q) 1|)/2 := by
  simpa only [Homeomorph.symm_apply_apply] using
    cornerCoordinates_inverse_bound m i (cornerCoordinates m i q) j

theorem cornerHomeomorph_fixed (m : ℕ) (i : Fin 8) (q : Plane) (hq : q∉cornerChamber m i) :
    cornerHomeomorph m i q=q := by
  have hz : radius≤|(cornerCoordinates m i q) 0| ∨2*radius≤|(cornerCoordinates m i q) 1| := by
    by_contra hn
    push Not at hn
    apply hq
    intro j
    exact (cornerCoordinates_bound m i q j).trans_lt (by linarith [hn.1,hn.2])
  rw [cornerHomeomorph,Homeomorph.trans_apply,Homeomorph.trans_apply,
    roundedDiagonal_fixed _ hz,Homeomorph.symm_apply_apply]

theorem cornerHomeomorph_mapsTo_chamber (m : ℕ) (i : Fin 8) :
    MapsTo (cornerHomeomorph m i) (cornerChamber m i) (cornerChamber m i) := by
  intro q hq
  by_contra he
  have hf:=cornerHomeomorph_fixed m i (cornerHomeomorph m i q) he
  have hid : cornerHomeomorph m i q=q := (cornerHomeomorph m i).injective hf
  exact he (hid.symm ▸ hq)

private def composeEight (E : Fin 8→ Plane≃ₜPlane) : Plane≃ₜPlane :=
  (((((((E 0).trans (E 1)).trans (E 2)).trans (E 3)).trans (E 4)).trans (E 5)).trans (E 6)).trans (E 7)

private theorem composeEight_only (E : Fin 8→ Plane≃ₜPlane) (i : Fin 8) (q : Plane)
    (hf : ∀j : Fin 8,j≠i→ E j q=q) (hg : ∀j : Fin 8,j≠i→ E j (E i q)=E i q) :
    composeEight E q=E i q := by
  fin_cases i
  · change ∀j : Fin 8,j≠(0:Fin 8)→ E j (E (0:Fin 8) q)=E (0:Fin 8) q at hg
    change composeEight E q=E (0:Fin 8) q
    simp only [composeEight,Homeomorph.trans_apply]
    rw [hg 1 (by decide),hg 2 (by decide),hg 3 (by decide),hg 4 (by decide),hg 5 (by decide),hg 6 (by decide),hg 7 (by decide)]
  · change ∀j : Fin 8,j≠(1:Fin 8)→ E j (E (1:Fin 8) q)=E (1:Fin 8) q at hg
    change composeEight E q=E (1:Fin 8) q
    simp only [composeEight,Homeomorph.trans_apply]
    rw [hf 0 (by decide),hg 2 (by decide),hg 3 (by decide),hg 4 (by decide),hg 5 (by decide),hg 6 (by decide),hg 7 (by decide)]
  · change ∀j : Fin 8,j≠(2:Fin 8)→ E j (E (2:Fin 8) q)=E (2:Fin 8) q at hg
    change composeEight E q=E (2:Fin 8) q
    simp only [composeEight,Homeomorph.trans_apply]
    rw [hf 0 (by decide),hf 1 (by decide),hg 3 (by decide),hg 4 (by decide),hg 5 (by decide),hg 6 (by decide),hg 7 (by decide)]
  · change ∀j : Fin 8,j≠(3:Fin 8)→ E j (E (3:Fin 8) q)=E (3:Fin 8) q at hg
    change composeEight E q=E (3:Fin 8) q
    simp only [composeEight,Homeomorph.trans_apply]
    rw [hf 0 (by decide),hf 1 (by decide),hf 2 (by decide),hg 4 (by decide),hg 5 (by decide),hg 6 (by decide),hg 7 (by decide)]
  · change ∀j : Fin 8,j≠(4:Fin 8)→ E j (E (4:Fin 8) q)=E (4:Fin 8) q at hg
    change composeEight E q=E (4:Fin 8) q
    simp only [composeEight,Homeomorph.trans_apply]
    rw [hf 0 (by decide),hf 1 (by decide),hf 2 (by decide),hf 3 (by decide),hg 5 (by decide),hg 6 (by decide),hg 7 (by decide)]
  · change ∀j : Fin 8,j≠(5:Fin 8)→ E j (E (5:Fin 8) q)=E (5:Fin 8) q at hg
    change composeEight E q=E (5:Fin 8) q
    simp only [composeEight,Homeomorph.trans_apply]
    rw [hf 0 (by decide),hf 1 (by decide),hf 2 (by decide),hf 3 (by decide),hf 4 (by decide),hg 6 (by decide),hg 7 (by decide)]
  · change ∀j : Fin 8,j≠(6:Fin 8)→ E j (E (6:Fin 8) q)=E (6:Fin 8) q at hg
    change composeEight E q=E (6:Fin 8) q
    simp only [composeEight,Homeomorph.trans_apply]
    rw [hf 0 (by decide),hf 1 (by decide),hf 2 (by decide),hf 3 (by decide),hf 4 (by decide),hf 5 (by decide),hg 7 (by decide)]
  · change ∀j : Fin 8,j≠(7:Fin 8)→ E j (E (7:Fin 8) q)=E (7:Fin 8) q at hg
    change composeEight E q=E (7:Fin 8) q
    simp only [composeEight,Homeomorph.trans_apply]
    rw [hf 0 (by decide),hf 1 (by decide),hf 2 (by decide),hf 3 (by decide),hf 4 (by decide),hf 5 (by decide),hf 6 (by decide)]

/-- Ordered eight actual homeomorphisms; topology only. -/
def cornerComposition (m : ℕ) : Plane≃ₜPlane :=
  (((((((cornerHomeomorph m 0).trans (cornerHomeomorph m 1)).trans (cornerHomeomorph m 2)).trans
    (cornerHomeomorph m 3)).trans (cornerHomeomorph m 4)).trans (cornerHomeomorph m 5)).trans
    (cornerHomeomorph m 6)).trans (cornerHomeomorph m 7)

/-- Actual rounded five-cell carrier. Its boundary identification is proved separately. -/
def outerPlanarCarrier (m : ℕ) (hm : 0<m) : Set Plane :=
  cornerComposition m ''unroundedCarrier m hm

def carrierHomeomorph (m : ℕ) (hm : 0<m) :
    ↥(unroundedCarrier m hm)≃ₜ↥(outerPlanarCarrier m hm) :=
  (cornerComposition m).image (unroundedCarrier m hm)

theorem outerPlanarCarrier_isCompact (m : ℕ) (hm : 0<m) : IsCompact (outerPlanarCarrier m hm) :=
  (unroundedCarrier_isCompact m hm).image (cornerComposition m).continuous

theorem outerPlanarCarrier_contractible (m : ℕ) (hm : 0<m) :
    ContractibleSpace ↥(outerPlanarCarrier m hm) := by
  let := unroundedCarrier_contractible m hm
  exact (carrierHomeomorph m hm).symm.contractibleSpace

private theorem corner_centres_gap (m : ℕ) (i j : Fin 8) (hij : i≠j) :
    ∃k : Fin 2,2≤|cornerPoint m i k.castSucc-cornerPoint m j k.castSucc| := by
  fin_cases i
  · fin_cases j
    · exact False.elim (hij rfl)
    · refine ⟨1,?_⟩
      norm_num [cornerPoint]
    · refine ⟨1,?_⟩
      norm_num [cornerPoint]
    · refine ⟨1,?_⟩
      norm_num [cornerPoint]
    · refine ⟨1,?_⟩
      norm_num [cornerPoint]
    · refine ⟨1,?_⟩
      norm_num [cornerPoint]
    · refine ⟨1,?_⟩
      norm_num [cornerPoint]
    · refine ⟨0,?_⟩
      change 2≤|(2*width m+6)-(-3)|
      have hW:=width_ge_two m
      rw [abs_of_nonneg (by linarith)]
      linarith
  · fin_cases j
    · refine ⟨1,?_⟩
      norm_num [cornerPoint]
    · exact False.elim (hij rfl)
    · refine ⟨0,?_⟩
      change 2≤|(2*width m+6)-(-2)|
      have hW:=width_ge_two m
      rw [abs_of_nonneg (by linarith)]
      linarith
    · refine ⟨1,?_⟩
      norm_num [cornerPoint]
    · refine ⟨1,?_⟩
      norm_num [cornerPoint]
    · refine ⟨1,?_⟩
      norm_num [cornerPoint]
    · refine ⟨1,?_⟩
      norm_num [cornerPoint]
    · refine ⟨1,?_⟩
      norm_num [cornerPoint]
  · fin_cases j
    · refine ⟨1,?_⟩
      norm_num [cornerPoint]
    · refine ⟨0,?_⟩
      change 2≤|(-2)-(2*width m+6)|
      have hW:=width_ge_two m
      rw [abs_of_nonpos (by linarith)]
      linarith
    · exact False.elim (hij rfl)
    · refine ⟨1,?_⟩
      norm_num [cornerPoint]
    · refine ⟨1,?_⟩
      norm_num [cornerPoint]
    · refine ⟨1,?_⟩
      norm_num [cornerPoint]
    · refine ⟨1,?_⟩
      norm_num [cornerPoint]
    · refine ⟨1,?_⟩
      norm_num [cornerPoint]
  · fin_cases j
    · refine ⟨1,?_⟩
      norm_num [cornerPoint]
    · refine ⟨1,?_⟩
      norm_num [cornerPoint]
    · refine ⟨1,?_⟩
      norm_num [cornerPoint]
    · exact False.elim (hij rfl)
    · refine ⟨0,?_⟩
      change 2≤|(-2)-(2*width m+7)|
      have hW:=width_ge_two m
      rw [abs_of_nonpos (by linarith)]
      linarith
    · refine ⟨1,?_⟩
      norm_num [cornerPoint]
    · refine ⟨1,?_⟩
      norm_num [cornerPoint]
    · refine ⟨1,?_⟩
      norm_num [cornerPoint]
  · fin_cases j
    · refine ⟨1,?_⟩
      norm_num [cornerPoint]
    · refine ⟨1,?_⟩
      norm_num [cornerPoint]
    · refine ⟨1,?_⟩
      norm_num [cornerPoint]
    · refine ⟨0,?_⟩
      change 2≤|(2*width m+7)-(-2)|
      have hW:=width_ge_two m
      rw [abs_of_nonneg (by linarith)]
      linarith
    · exact False.elim (hij rfl)
    · refine ⟨1,?_⟩
      norm_num [cornerPoint]
    · refine ⟨1,?_⟩
      norm_num [cornerPoint]
    · refine ⟨1,?_⟩
      norm_num [cornerPoint]
  · fin_cases j
    · refine ⟨1,?_⟩
      norm_num [cornerPoint]
    · refine ⟨1,?_⟩
      norm_num [cornerPoint]
    · refine ⟨1,?_⟩
      norm_num [cornerPoint]
    · refine ⟨1,?_⟩
      norm_num [cornerPoint]
    · refine ⟨1,?_⟩
      norm_num [cornerPoint]
    · exact False.elim (hij rfl)
    · refine ⟨0,?_⟩
      change 2≤|(2*width m+7)-(-3)|
      have hW:=width_ge_two m
      rw [abs_of_nonneg (by linarith)]
      linarith
    · refine ⟨1,?_⟩
      norm_num [cornerPoint]
  · fin_cases j
    · refine ⟨1,?_⟩
      norm_num [cornerPoint]
    · refine ⟨1,?_⟩
      norm_num [cornerPoint]
    · refine ⟨1,?_⟩
      norm_num [cornerPoint]
    · refine ⟨1,?_⟩
      norm_num [cornerPoint]
    · refine ⟨1,?_⟩
      norm_num [cornerPoint]
    · refine ⟨0,?_⟩
      change 2≤|(-3)-(2*width m+7)|
      have hW:=width_ge_two m
      rw [abs_of_nonpos (by linarith)]
      linarith
    · exact False.elim (hij rfl)
    · refine ⟨1,?_⟩
      norm_num [cornerPoint]
  · fin_cases j
    · refine ⟨0,?_⟩
      change 2≤|(-3)-(2*width m+6)|
      have hW:=width_ge_two m
      rw [abs_of_nonpos (by linarith)]
      linarith
    · refine ⟨1,?_⟩
      norm_num [cornerPoint]
    · refine ⟨1,?_⟩
      norm_num [cornerPoint]
    · refine ⟨1,?_⟩
      norm_num [cornerPoint]
    · refine ⟨1,?_⟩
      norm_num [cornerPoint]
    · refine ⟨1,?_⟩
      norm_num [cornerPoint]
    · refine ⟨1,?_⟩
      norm_num [cornerPoint]
    · exact False.elim (hij rfl)

theorem cornerChamber_disjoint (m : ℕ) (i j : Fin 8) (hij : i≠j) :
    Disjoint (cornerChamber m i) (cornerChamber m j) := by
  apply Set.disjoint_left.mpr
  intro q hi hj
  obtain ⟨k,hk⟩:=corner_centres_gap m i j hij
  have htri : |cornerPoint m i k.castSucc-cornerPoint m j k.castSucc|≤
      |q k-cornerPoint m i k.castSucc|+|q k-cornerPoint m j k.castSucc| := by
    calc |cornerPoint m i k.castSucc-cornerPoint m j k.castSucc|
          =|(cornerPoint m i k.castSucc-q k)+(q k-cornerPoint m j k.castSucc)| := by congr 1;ring
         _ ≤|cornerPoint m i k.castSucc-q k|+|q k-cornerPoint m j k.castSucc| := abs_add_le _ _
         _ =|q k-cornerPoint m i k.castSucc|+|q k-cornerPoint m j k.castSucc| := by rw [abs_sub_comm (cornerPoint m i k.castSucc)]
  have hiK:=hi k
  have hjK:=hj k
  norm_num [radius] at hiK hjK
  linarith

theorem cornerHomeomorph_fixed_other (m : ℕ) (i j : Fin 8) (hij : i≠j) (q : Plane)
    (hq : q∈cornerChamber m i) : cornerHomeomorph m j q=q :=
  cornerHomeomorph_fixed m j q (fun hj=>(Set.disjoint_left.mp (cornerChamber_disjoint m i j hij)) hq hj)

/-- Global topology-only normalization of a genuine positive-width graph strip. -/
def graphCoordinates (lo hi : ℝ→ℝ) (hlo : Continuous lo) (hhi : Continuous hi)
    (hw : ∀y,0<hi y-lo y) : Plane≃ₜ(ℝ×ℝ) where
  toFun q := ((q 0-lo (q 1))/(hi (q 1)-lo (q 1)),q 1)
  invFun q := ![lo q.2+(hi q.2-lo q.2)*q.1,q.2]
  left_inv q := by
    ext i
    fin_cases i
    · change lo (q 1)+(hi (q 1)-lo (q 1))*((q 0-lo (q 1))/(hi (q 1)-lo (q 1)))=q 0
      field_simp [(hw _).ne'];ring
    · rfl
  right_inv q := by
    apply Prod.ext
    · change (lo q.2+(hi q.2-lo q.2)*q.1-lo q.2)/(hi q.2-lo q.2)=q.1
      field_simp [(hw _).ne'];ring
    · rfl
  continuous_toFun := by
    have h0 : Continuous (fun q : Plane=>q 0) := continuous_apply 0
    have h1 : Continuous (fun q : Plane=>q 1) := continuous_apply 1
    exact ((h0.sub (hlo.comp h1)).div ((hhi.comp h1).sub (hlo.comp h1))
      (fun q=>(hw (q 1)).ne')).prodMk h1
  continuous_invFun := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact (hlo.comp continuous_snd).add
        (((hhi.comp continuous_snd).sub (hlo.comp continuous_snd)).mul continuous_fst)
    · exact continuous_snd

theorem graphCell_normalized (a b : ℝ) (lo hi : ℝ→ℝ) (hlo : Continuous lo) (hhi : Continuous hi)
    (hw : ∀y,0<hi y-lo y) :
    graphCell a b lo hi=(graphCoordinates lo hi hlo hhi hw) ⁻¹' (Icc (0:ℝ) 1×ˢIcc a b) := by
  ext q
  change (q 1∈Icc a b∧lo (q 1)≤ q 0∧q 0≤ hi (q 1))↔
    ((q 0-lo (q 1))/(hi (q 1)-lo (q 1))∈Icc (0:ℝ) 1∧q 1∈Icc a b)
  constructor
  · rintro ⟨hy,hx0,hx1⟩
    exact ⟨⟨div_nonneg (by linarith) (hw _).le,(div_le_one (hw _)).mpr (by linarith)⟩,hy⟩
  · rintro ⟨⟨hx0,hx1⟩,hy⟩
    refine ⟨hy,?_,?_⟩
    · have h:= (le_div_iff₀ (hw _)).mp hx0
      linarith
    · have h:= (div_le_one (hw _)).mp hx1
      linarith

theorem graphCell_interior (a b : ℝ) (lo hi : ℝ→ℝ) (hlo : Continuous lo) (hhi : Continuous hi)
    (hw : ∀y,0<hi y-lo y) :
    interior (graphCell a b lo hi)={q | q 1∈Ioo a b∧lo (q 1)<q 0∧q 0<hi (q 1)} := by
  rw [graphCell_normalized a b lo hi hlo hhi hw,←Homeomorph.preimage_interior,
    interior_prod_eq,interior_Icc,interior_Icc]
  ext q
  change ((q 0-lo (q 1))/(hi (q 1)-lo (q 1))∈Ioo (0:ℝ) 1∧q 1∈Ioo a b)↔
    (q 1∈Ioo a b∧lo (q 1)<q 0∧q 0<hi (q 1))
  constructor
  · rintro ⟨⟨hx0,hx1⟩,hy⟩
    refine ⟨hy,?_,?_⟩
    · have h:= (lt_div_iff₀ (hw _)).mp hx0
      linarith
    · have h:= (div_lt_one (hw _)).mp hx1
      linarith
  · rintro ⟨hy,hx0,hx1⟩
    exact ⟨⟨div_pos (by linarith) (hw _),(div_lt_one (hw _)).mpr (by linarith)⟩,hy⟩

theorem graphCell_frontier (a b : ℝ) (lo hi : ℝ→ℝ) (hlo : Continuous lo) (hhi : Continuous hi)
    (hw : ∀y,0<hi y-lo y) :
    frontier (graphCell a b lo hi)={q | q∈graphCell a b lo hi ∧
      (q 1=a∨q 1=b∨q 0=lo (q 1)∨q 0=hi (q 1))} := by
  rw [frontier,(graphCell_isCompact a b lo hi hlo hhi hw).isClosed.closure_eq,
    graphCell_interior a b lo hi hlo hhi hw]
  ext q
  change (q∈graphCell a b lo hi∧¬(q 1∈Ioo a b∧lo (q 1)<q 0∧q 0<hi (q 1)))↔
    (q∈graphCell a b lo hi∧(q 1=a∨q 1=b∨q 0=lo (q 1)∨q 0=hi (q 1)))
  constructor
  · rintro ⟨h,hnot⟩
    refine ⟨h,?_⟩
    by_contra hn
    push Not at hn
    apply hnot
    refine ⟨⟨lt_of_le_of_ne h.1.1 hn.1.symm,lt_of_le_of_ne h.1.2 hn.2.1⟩,
      lt_of_le_of_ne h.2.1 hn.2.2.1.symm,lt_of_le_of_ne h.2.2 hn.2.2.2⟩
  · rintro ⟨h,hE⟩
    refine ⟨h,?_⟩
    rintro ⟨hy,hx0,hx1⟩
    rcases hE with hE|hE|hE|hE <;> linarith [hy.1,hy.2]

private theorem unrounded_lower_iff (m : ℕ) (hm : 0<m) (q : Plane) (hy : q 1∈Ioo (-3) (-1)) :
    q∈unroundedCarrier m hm ↔ (-2≤ q 0∧q 0≤ lLeft m hm (q 1)) ∨
      (lRight m hm (q 1)≤ q 0∧q 0≤2*width m+7) := by
  constructor
  · intro h
    rcases h with (((hT|hK)|hR)|hLL)|hLR
    · exfalso;linarith [hT.1.1,hy.2]
    · exfalso;linarith [hK.1.1,hy.2]
    · exfalso;linarith [hR.1.1,hy.2]
    · exact Or.inl hLL.2
    · exact Or.inr hLR.2
  · intro h
    rcases h with hLL|hLR
    · exact Or.inl (Or.inr ⟨⟨hy.1.le,hy.2.le⟩,hLL⟩)
    · exact Or.inr ⟨⟨hy.1.le,hy.2.le⟩,hLR⟩
private theorem unrounded_middle_iff (m : ℕ) (hm : 0<m) (q : Plane) (hy : q 1∈Ioo (-1) 1) :
    q∈unroundedCarrier m hm ↔ (kLeft m hm (q 1)≤ q 0∧q 0≤ kRight m hm (q 1)) ∨
      (2*width m+6≤ q 0∧q 0≤2*width m+7) := by
  constructor
  · intro h
    rcases h with (((hT|hK)|hR)|hLL)|hLR
    · exfalso;linarith [hT.1.1,hy.2]
    · exact Or.inl hK.2
    · exact Or.inr hR.2
    · exfalso;linarith [hLL.1.2,hy.1]
    · exfalso;linarith [hLR.1.2,hy.1]
  · intro h
    rcases h with hK|hR
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨hy.1.le,hy.2.le⟩,hK⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨⟨hy.1.le,hy.2.le⟩,hR⟩))

/-- Actual physical cap normal chart order: L-last, K-first, L-first, K-last. -/
def localCapPoint (m : ℕ) (hm : 0<m) (a : Fin 4) (y r : ℝ) : Plane :=
  ![(![lRight m hm (y-2),kLeft m hm y,lLeft m hm (y-2),kRight m hm y] : Fin 4→ℝ) a+
      strandSign (DoubleTwistSeifertCarrierEndTrimming.attachingSides a)*r,
    (![y-2,y,y-2,y] : Fin 4→ℝ) a]

def insideSign : Fin 4→ℝ := ![1,-1,1,-1]

theorem localCapPoint_mem_unrounded_iff (m : ℕ) (hm : 0<m) (a : Fin 4) (y r : ℝ)
    (hy : |y|<1/8) (hr : |r|<1/8) :
    localCapPoint m hm a y r∈unroundedCarrier m hm ↔0≤ insideSign a*r := by
  have hmR : (1:ℝ)≤ m := by exact_mod_cast hm
  have hW : 4≤ width m := by dsimp [width];linarith
  have hyr:=abs_lt.mp hy
  have hrr:=abs_lt.mp hr
  have hk:=k_row_bounds m hm y
  have hl:=l_row_bounds m hm (y-2)
  fin_cases a
  · change localCapPoint m hm (0:Fin 4) y r∈unroundedCarrier m hm ↔ 0≤ insideSign 0*r
    have hq : localCapPoint m hm 0 y r 1∈Ioo (-3) (-1) := by
      norm_num [localCapPoint];constructor <;> linarith
    rw [unrounded_lower_iff m hm _ hq]
    norm_num [localCapPoint,insideSign,DoubleTwistSeifertCarrierEndTrimming.attachingSides,strandSign]
    constructor
    · intro h;rcases h with h|h <;> linarith [hl.2.1,hl.2.2.1]
    · intro h;apply Or.inr;constructor <;> linarith [hl.2.2.2]
  · change localCapPoint m hm (1:Fin 4) y r∈unroundedCarrier m hm ↔ 0≤ insideSign 1*r
    have hq : localCapPoint m hm 1 y r 1∈Ioo (-1) 1 := by
      norm_num [localCapPoint];constructor <;> linarith
    rw [unrounded_middle_iff m hm _ hq]
    norm_num [localCapPoint,insideSign,DoubleTwistSeifertCarrierEndTrimming.attachingSides,strandSign]
    constructor
    · intro h;rcases h with h|h <;> linarith [hk.2.1]
    · intro h;apply Or.inl;constructor <;> linarith [hk.2.1,hk.2.2.1]
  · change localCapPoint m hm (2:Fin 4) y r∈unroundedCarrier m hm ↔ 0≤ insideSign 2*r
    have hq : localCapPoint m hm 2 y r 1∈Ioo (-3) (-1) := by
      norm_num [localCapPoint];constructor <;> linarith
    rw [unrounded_lower_iff m hm _ hq]
    norm_num [localCapPoint,insideSign,DoubleTwistSeifertCarrierEndTrimming.attachingSides,strandSign]
    constructor
    · intro h;rcases h with h|h <;> linarith [hl.2.1,hl.2.2.1]
    · intro h;apply Or.inl;constructor <;> linarith [hl.1]
  · change localCapPoint m hm (3:Fin 4) y r∈unroundedCarrier m hm ↔ 0≤ insideSign 3*r
    have hq : localCapPoint m hm 3 y r 1∈Ioo (-1) 1 := by
      norm_num [localCapPoint];constructor <;> linarith
    rw [unrounded_middle_iff m hm _ hq]
    norm_num [localCapPoint,insideSign,DoubleTwistSeifertCarrierEndTrimming.attachingSides,strandSign]
    constructor
    · intro h;rcases h with h|h <;> linarith [hk.2.2.2]
    · intro h;apply Or.inl;constructor <;> linarith [hk.2.1,hk.2.2.1]

private theorem cornerComposition_fixed_low_slabs (m : ℕ) (q : Plane)
    (hq : |q 1|<1/8 ∨ |q 1+2|<1/8) : cornerComposition m q=q := by
  have hf : ∀i : Fin 8,cornerHomeomorph m i q=q := by
    intro i
    apply cornerHomeomorph_fixed
    intro hi
    have hc:=hi 1
    rcases hq with hq|hq
    · have hb:=abs_lt.mp hq
      fin_cases i <;> norm_num [cornerPoint,radius] at hc
      all_goals have he:=abs_lt.mp hc;linarith
    · have hb:=abs_lt.mp hq
      fin_cases i <;> norm_num [cornerPoint,radius] at hc
      all_goals have he:=abs_lt.mp hc;linarith
  simp only [cornerComposition,Homeomorph.trans_apply,hf]

private theorem outerPlanarCarrier_mem_of_fixed (m : ℕ) (hm : 0<m) (q : Plane)
    (hfix : cornerComposition m q=q) : q∈outerPlanarCarrier m hm ↔ q∈unroundedCarrier m hm := by
  constructor
  · rintro ⟨p,hp,he⟩
    have h:= (cornerComposition m).injective (he.trans hfix.symm)
    exact h ▸ hp
  · intro h
    exact ⟨q,h,hfix⟩

theorem localCapPoint_mem_carrier_iff (m : ℕ) (hm : 0<m) (a : Fin 4) (y r : ℝ)
    (hy : |y|<1/8) (hr : |r|<1/8) :
    localCapPoint m hm a y r∈outerPlanarCarrier m hm ↔0≤ insideSign a*r := by
  rw [outerPlanarCarrier_mem_of_fixed m hm _]
  · exact localCapPoint_mem_unrounded_iff m hm a y r hy hr
  · apply cornerComposition_fixed_low_slabs
    fin_cases a
    · apply Or.inr;simpa [localCapPoint] using hy
    · apply Or.inl;simpa [localCapPoint] using hy
    · apply Or.inr;simpa [localCapPoint] using hy
    · apply Or.inl;simpa [localCapPoint] using hy

open DoubleTwistSeifertCarrierEndTrimming
private theorem endRadius_eq_target (m : ℕ) (hm : 0<m) (a : Fin 4) :
    endRadius m hm a=targetRadius m (endRoot m hm a) := rfl
private theorem endRadius_le (m : ℕ) (hm : 0<m) (a : Fin 4) : endRadius m hm a≤1/64 :=
  targetRadius_le _ _

/-- The actual frozen end chart agrees with the true half-cell graph on its genuine root window. -/
theorem endPlaneForward_localCapPoint (m : ℕ) (hm : 0<m) (a : Fin 4) (y r : ℝ)
    (hy : |y|<2*endRadius m hm a) : endPlaneForward m hm a (y,r)=localCapPoint m hm a y r := by
  have hG : gap (endRadius m hm a) y∈Icc (0:ℝ) (4*endRadius m hm a) := by
    have hR:=endRadius_pos m hm a
    have hp:=capGap_pos (endRadius m hm a) (endRadius m hm a/2) (by linarith) y
    have hu:=capGap_window_bound (endRadius m hm a) (endRadius m hm a/2) hR
      (by linarith) (by linarith) y hy
    exact ⟨hp.le,by change capGap _ _ _≤_;linarith⟩
  fin_cases a
  · have hG' : gap (lastR m hm) y∈Icc (0:ℝ) (4*targetRadius m (lastHalf m hm)) := by
      simpa [endRadius_eq_target,endRoot_eq_vector,lastR] using hG
    have hInv := lastInverse_eq_actualInverse m hm _ hG'
    ext j
    fin_cases j
    · simp [endPlaneForward,endClock_formula,endRadius_eq_target,endRoot_eq_vector,endBox_eq_vector,
        localCapPoint,lRight,lastR,gap,physicalTranslation,attachingSides,strandSign]
      simpa only [gap,firstR,lastR,div_eq_mul_inv] using hInv.symm
    · simp [endPlaneForward,endBox_eq_vector,localCapPoint,physicalTranslation];ring
  · have hG' : gap (firstR m hm) y∈Icc (0:ℝ) (4*targetRadius m (zeroHalf m hm)) := by
      simpa [endRadius_eq_target,endRoot_eq_vector,firstR] using hG
    have hInv := firstInverse_eq_actualInverse m hm _ hG'
    ext j
    fin_cases j
    · simp [endPlaneForward,endClock_formula,endRadius_eq_target,endRoot_eq_vector,endBox_eq_vector,
        localCapPoint,kLeft,firstR,gap,physicalTranslation,attachingSides,strandSign]
      simpa only [gap,firstR,lastR,div_eq_mul_inv] using hInv.symm
    · simp [endPlaneForward,endBox_eq_vector,localCapPoint,physicalTranslation]
  · have hG' : gap (firstR m hm) y∈Icc (0:ℝ) (4*targetRadius m (zeroHalf m hm)) := by
      simpa [endRadius_eq_target,endRoot_eq_vector,firstR] using hG
    have hInv := firstInverse_eq_actualInverse m hm _ hG'
    ext j
    fin_cases j
    · simp [endPlaneForward,endClock_formula,endRadius_eq_target,endRoot_eq_vector,endBox_eq_vector,
        localCapPoint,lLeft,firstR,gap,physicalTranslation,attachingSides,strandSign]
      simpa only [gap,firstR,lastR,div_eq_mul_inv] using hInv.symm
    · simp [endPlaneForward,endBox_eq_vector,localCapPoint,physicalTranslation];ring
  · have hG' : gap (lastR m hm) y∈Icc (0:ℝ) (4*targetRadius m (lastHalf m hm)) := by
      simpa [endRadius_eq_target,endRoot_eq_vector,lastR] using hG
    have hInv := lastInverse_eq_actualInverse m hm _ hG'
    ext j
    fin_cases j
    · simp [endPlaneForward,endClock_formula,endRadius_eq_target,endRoot_eq_vector,endBox_eq_vector,
        localCapPoint,kRight,lastR,gap,physicalTranslation,attachingSides,strandSign]
      simpa only [gap,firstR,lastR,div_eq_mul_inv] using hInv.symm
    · simp [endPlaneForward,endBox_eq_vector,localCapPoint,physicalTranslation]

/-- Whole local membership, using the actual frozen physical chart and actual rounded carrier. -/
theorem cap_local_iff (m : ℕ) (hm : 0<m) (a : Fin 4) (y r : ℝ)
    (hy : |y|<2*endRadius m hm a) (hr : |r|<1/8) :
    endPlaneForward m hm a (y,r)∈outerPlanarCarrier m hm ↔ 0≤ insideSign a*r := by
  rw [endPlaneForward_localCapPoint m hm a y r hy]
  exact localCapPoint_mem_carrier_iff m hm a y r (by have:=endRadius_le m hm a;linarith) hr

/-- Genuine open neighborhood across the attaching line of two literal graph cells. -/
private theorem gluedGraph_edge_mem_interior (a b c : ℝ) (hab : a<b) (hbc : b<c)
    (lo₀ hi₀ lo₁ hi₁ : ℝ→ℝ) (hlo₀ : Continuous lo₀) (hhi₀ : Continuous hi₀)
    (hlo₁ : Continuous lo₁) (hhi₁ : Continuous hi₁) (q : Plane) (hy : q 1=b)
    (hx₀ : lo₀ b<q 0∧q 0<hi₀ b) (hx₁ : lo₁ b<q 0∧q 0<hi₁ b) :
    q∈interior (graphCell a b lo₀ hi₀∪graphCell b c lo₁ hi₁) := by
  let O : Set Plane := {p | a<p 1∧p 1<c∧lo₀ (p 1)<p 0∧p 0<hi₀ (p 1)∧
    lo₁ (p 1)<p 0∧p 0<hi₁ (p 1)}
  have h0 : Continuous (fun p : Plane=>p 0) := continuous_apply 0
  have h1 : Continuous (fun p : Plane=>p 1) := continuous_apply 1
  have hO : IsOpen O := (isOpen_lt continuous_const h1).inter
    ((isOpen_lt h1 continuous_const).inter ((isOpen_lt (hlo₀.comp h1) h0).inter
      ((isOpen_lt h0 (hhi₀.comp h1)).inter ((isOpen_lt (hlo₁.comp h1) h0).inter
        (isOpen_lt h0 (hhi₁.comp h1))))))
  have hq : q∈O := by
    change a<q 1∧q 1<c∧lo₀ (q 1)<q 0∧q 0<hi₀ (q 1)∧lo₁ (q 1)<q 0∧q 0<hi₁ (q 1)
    rw [hy]
    exact ⟨hab,hbc,hx₀.1,hx₀.2,hx₁.1,hx₁.2⟩
  apply mem_interior_iff_mem_nhds.mpr
  apply mem_of_superset (hO.mem_nhds hq)
  intro p hp
  by_cases hyb : p 1≤ b
  · exact Or.inl ⟨⟨hp.1.le,hyb⟩,hp.2.2.1.le,hp.2.2.2.1.le⟩
  · exact Or.inr ⟨⟨(lt_of_not_ge hyb).le,hp.2.1.le⟩,hp.2.2.2.2.1.le,hp.2.2.2.2.2.le⟩

private theorem k_top_mem_interior (m : ℕ) (hm : 0<m) (q : Plane) (hy : q 1=1)
    (hx : 1<q 0∧q 0<width m-1) : q∈interior (unroundedCarrier m hm) := by
  have hW:=width_ge_two m
  have hg:=gluedGraph_edge_mem_interior (-1) 1 4 (by norm_num) (by norm_num)
    (kLeft m hm) (kRight m hm) (fun _=>-3) (fun _=>2*width m+7)
    (kLeft_continuous m hm) (kRight_continuous m hm) continuous_const continuous_const q hy
    (by simpa only [kLeft_end,kRight_end] using hx) ⟨by linarith,by linarith⟩
  apply interior_mono (show kCell m hm∪topCell m⊆unroundedCarrier m hm from fun p hp=>by
    rcases hp with hK|hT
    · exact Or.inl (Or.inl (Or.inl (Or.inr hK)))
    · exact Or.inl (Or.inl (Or.inl (Or.inl hT)))) hg
private theorem k_bottom_mem_interior (m : ℕ) (hm : 0<m) (q : Plane) (hy : q 1= -1)
    (hx : 1<q 0∧q 0<width m-1) : q∈interior (unroundedCarrier m hm) := by
  have hg:=gluedGraph_edge_mem_interior (-3) (-1) 1 (by norm_num) (by norm_num)
    (fun _=>-2) (lLeft m hm) (kLeft m hm) (kRight m hm)
    continuous_const (lLeft_continuous m hm) (kLeft_continuous m hm) (kRight_continuous m hm) q hy
    (by rw [lLeft_neg_one];exact ⟨by linarith,by linarith⟩)
    (by simpa only [kLeft_neg_end,kRight_neg_end] using hx)
  apply interior_mono (show lowerLeftCell m hm∪kCell m hm⊆unroundedCarrier m hm from fun p hp=>by
    rcases hp with hL|hK
    · exact Or.inl (Or.inr hL)
    · exact Or.inl (Or.inl (Or.inl (Or.inr hK)))) hg
private theorem right_top_mem_interior (m : ℕ) (hm : 0<m) (q : Plane) (hy : q 1=1)
    (hx : 2*width m+6<q 0∧q 0<2*width m+7) : q∈interior (unroundedCarrier m hm) := by
  have hW:=width_ge_two m
  have hg:=gluedGraph_edge_mem_interior (-1) 1 4 (by norm_num) (by norm_num)
    (fun _=>2*width m+6) (fun _=>2*width m+7) (fun _=>-3) (fun _=>2*width m+7)
    continuous_const continuous_const continuous_const continuous_const q hy hx ⟨by linarith,hx.2⟩
  apply interior_mono (show rightCell m∪topCell m⊆unroundedCarrier m hm from fun p hp=>by
    rcases hp with hR|hT
    · exact Or.inl (Or.inl (Or.inr hR))
    · exact Or.inl (Or.inl (Or.inl (Or.inl hT)))) hg
private theorem right_bottom_mem_interior (m : ℕ) (hm : 0<m) (q : Plane) (hy : q 1= -1)
    (hx : 2*width m+6<q 0∧q 0<2*width m+7) : q∈interior (unroundedCarrier m hm) := by
  have hg:=gluedGraph_edge_mem_interior (-3) (-1) 1 (by norm_num) (by norm_num)
    (lRight m hm) (fun _=>2*width m+7) (fun _=>2*width m+6) (fun _=>2*width m+7)
    (lRight_continuous m hm) continuous_const continuous_const continuous_const q hy
    (by rw [lRight_neg_one];exact ⟨by linarith,hx.2⟩) hx
  apply interior_mono (show lowerRightCell m hm∪rightCell m⊆unroundedCarrier m hm from fun p hp=>by
    rcases hp with hL|hR
    · exact Or.inr hL
    · exact Or.inl (Or.inl (Or.inr hR))) hg

def horizontalEdge (y a b : ℝ) : Set Plane := {q | q 1=y∧q 0∈Icc a b}
def verticalEdge (x a b : ℝ) : Set Plane := {q | q 0=x∧q 1∈Icc a b}
def graphEdge (a b : ℝ) (g : ℝ→ℝ) : Set Plane := {q | q 1∈Icc a b∧q 0=g (q 1)}

/-- Literal sixteen closed portions, before topology-only corner rounding. -/
def unroundedEdge (m : ℕ) (hm : 0<m) : Fin 16→ Set Plane :=
  ![horizontalEdge 4 (-3) (2*width m+7),verticalEdge (-3) 1 4,
    verticalEdge (2*width m+7) (-3) 4,verticalEdge (-2) (-3) (-1),
    verticalEdge (2*width m+6) (-1) 1,horizontalEdge 1 (-3) 1,
    horizontalEdge 1 (width m-1) (2*width m+6),horizontalEdge (-1) (-2) 1,
    horizontalEdge (-1) (width m-1) (width m+5),horizontalEdge (-1) (2*width m+3) (2*width m+6),
    horizontalEdge (-3) (-2) (width m+5),horizontalEdge (-3) (2*width m+3) (2*width m+7),
    graphEdge (-1) 1 (kLeft m hm),graphEdge (-1) 1 (kRight m hm),
    graphEdge (-3) (-1) (lLeft m hm),graphEdge (-3) (-1) (lRight m hm)]
def unroundedBoundary (m : ℕ) (hm : 0<m) : Set Plane := ⋃i,unroundedEdge m hm i
private theorem edge_mem_boundary (m : ℕ) (hm : 0<m) (i : Fin 16) (q : Plane)
    (hq : q∈unroundedEdge m hm i) : q∈unroundedBoundary m hm := Set.mem_iUnion.mpr ⟨i,hq⟩

private theorem boundary_of_top_frontier (m : ℕ) (hm : 0<m) (q : Plane)
    (hq : q∈frontier (unroundedCarrier m hm)) (hT : q∈frontier (topCell m)) :
    q∈unroundedBoundary m hm := by
  have hW:=width_ge_two m
  change q∈frontier (graphCell 1 4 (fun _=>-3) (fun _=>2*width m+7)) at hT
  rw [graphCell_frontier 1 4 _ _ continuous_const continuous_const (fun y=>by linarith)] at hT
  rcases hT with ⟨hT,hy|hy|hx|hx⟩
  · by_cases hl : q 0≤1
    · apply edge_mem_boundary m hm 5
      change q 1=1∧q 0∈Icc (-3) 1
      exact ⟨hy,hT.2.1,hl⟩
    by_cases hk : q 0<width m-1
    · exact False.elim (hq.2 (k_top_mem_interior m hm q hy ⟨lt_of_not_ge hl,hk⟩))
    by_cases hr : q 0≤2*width m+6
    · apply edge_mem_boundary m hm 6
      change q 1=1∧q 0∈Icc (width m-1) (2*width m+6)
      exact ⟨hy,le_of_not_gt hk,hr⟩
    by_cases ho : q 0<2*width m+7
    · exact False.elim (hq.2 (right_top_mem_interior m hm q hy ⟨lt_of_not_ge hr,ho⟩))
    · apply edge_mem_boundary m hm 2
      change q 0=2*width m+7∧q 1∈Icc (-3) 4
      exact ⟨le_antisymm hT.2.2 (le_of_not_gt ho),by linarith [hT.1.1],hT.1.2⟩
  · apply edge_mem_boundary m hm 0
    change q 1=4∧q 0∈Icc (-3) (2*width m+7)
    exact ⟨hy,hT.2⟩
  · apply edge_mem_boundary m hm 1
    change q 0= -3∧q 1∈Icc 1 4
    exact ⟨hx,hT.1⟩
  · apply edge_mem_boundary m hm 2
    change q 0=2*width m+7∧q 1∈Icc (-3) 4
    exact ⟨hx,by linarith [hT.1.1],hT.1.2⟩

private theorem boundary_of_k_frontier (m : ℕ) (hm : 0<m) (q : Plane)
    (hq : q∈frontier (unroundedCarrier m hm)) (hK : q∈frontier (kCell m hm)) :
    q∈unroundedBoundary m hm := by
  change q∈frontier (graphCell (-1) 1 (kLeft m hm) (kRight m hm)) at hK
  rw [graphCell_frontier (-1) 1 _ _ (kLeft_continuous m hm) (kRight_continuous m hm) (k_width_pos m hm)] at hK
  rcases hK with ⟨hK,hy|hy|hx|hx⟩
  · have hb : 1≤ q 0∧q 0≤ width m-1 := by simpa only [hy,kLeft_neg_end,kRight_neg_end] using hK.2
    by_cases hl : q 0=1
    · apply edge_mem_boundary m hm 12
      change q 1∈Icc (-1) 1∧q 0=kLeft m hm (q 1)
      rw [hy,kLeft_neg_end];exact ⟨by norm_num,hl⟩
    by_cases hr : q 0=width m-1
    · apply edge_mem_boundary m hm 13
      change q 1∈Icc (-1) 1∧q 0=kRight m hm (q 1)
      rw [hy,kRight_neg_end];exact ⟨by norm_num,hr⟩
    exact False.elim (hq.2 (k_bottom_mem_interior m hm q hy
      ⟨lt_of_le_of_ne hb.1 (Ne.symm hl),lt_of_le_of_ne hb.2 hr⟩))
  · have hb : 1≤ q 0∧q 0≤ width m-1 := by simpa only [hy,kLeft_end,kRight_end] using hK.2
    by_cases hl : q 0=1
    · apply edge_mem_boundary m hm 12
      change q 1∈Icc (-1) 1∧q 0=kLeft m hm (q 1)
      rw [hy,kLeft_end];exact ⟨by norm_num,hl⟩
    by_cases hr : q 0=width m-1
    · apply edge_mem_boundary m hm 13
      change q 1∈Icc (-1) 1∧q 0=kRight m hm (q 1)
      rw [hy,kRight_end];exact ⟨by norm_num,hr⟩
    exact False.elim (hq.2 (k_top_mem_interior m hm q hy
      ⟨lt_of_le_of_ne hb.1 (Ne.symm hl),lt_of_le_of_ne hb.2 hr⟩))
  · apply edge_mem_boundary m hm 12
    change q 1∈Icc (-1) 1∧q 0=kLeft m hm (q 1)
    exact ⟨hK.1,hx⟩
  · apply edge_mem_boundary m hm 13
    change q 1∈Icc (-1) 1∧q 0=kRight m hm (q 1)
    exact ⟨hK.1,hx⟩

private theorem boundary_of_right_frontier (m : ℕ) (hm : 0<m) (q : Plane)
    (hq : q∈frontier (unroundedCarrier m hm)) (hR : q∈frontier (rightCell m)) :
    q∈unroundedBoundary m hm := by
  change q∈frontier (graphCell (-1) 1 (fun _=>2*width m+6) (fun _=>2*width m+7)) at hR
  rw [graphCell_frontier (-1) 1 _ _ continuous_const continuous_const (fun y=>by linarith)] at hR
  rcases hR with ⟨hR,hy|hy|hx|hx⟩
  · by_cases hl : q 0=2*width m+6
    · apply edge_mem_boundary m hm 4
      change q 0=2*width m+6∧q 1∈Icc (-1) 1
      exact ⟨hl,hR.1⟩
    by_cases hr : q 0=2*width m+7
    · apply edge_mem_boundary m hm 2
      change q 0=2*width m+7∧q 1∈Icc (-3) 4
      exact ⟨hr,by rw [hy];norm_num,by rw [hy];norm_num⟩
    exact False.elim (hq.2 (right_bottom_mem_interior m hm q hy
      ⟨lt_of_le_of_ne hR.2.1 (Ne.symm hl),lt_of_le_of_ne hR.2.2 hr⟩))
  · by_cases hl : q 0=2*width m+6
    · apply edge_mem_boundary m hm 4
      change q 0=2*width m+6∧q 1∈Icc (-1) 1
      exact ⟨hl,hR.1⟩
    by_cases hr : q 0=2*width m+7
    · apply edge_mem_boundary m hm 2
      change q 0=2*width m+7∧q 1∈Icc (-3) 4
      exact ⟨hr,by rw [hy];norm_num,by rw [hy];norm_num⟩
    exact False.elim (hq.2 (right_top_mem_interior m hm q hy
      ⟨lt_of_le_of_ne hR.2.1 (Ne.symm hl),lt_of_le_of_ne hR.2.2 hr⟩))
  · apply edge_mem_boundary m hm 4
    change q 0=2*width m+6∧q 1∈Icc (-1) 1
    exact ⟨hx,hR.1⟩
  · apply edge_mem_boundary m hm 2
    change q 0=2*width m+7∧q 1∈Icc (-3) 4
    exact ⟨hx,by linarith [hR.1.1],by linarith [hR.1.2]⟩

private theorem boundary_of_lowerLeft_frontier (m : ℕ) (hm : 0<m) (q : Plane)
    (hq : q∈frontier (unroundedCarrier m hm)) (hL : q∈frontier (lowerLeftCell m hm)) :
    q∈unroundedBoundary m hm := by
  have hW:=width_ge_two m
  change q∈frontier (graphCell (-3) (-1) (fun _=>-2) (lLeft m hm)) at hL
  rw [graphCell_frontier (-3) (-1) _ _ continuous_const (lLeft_continuous m hm)
    (fun y=>by have :=l_row_bounds m hm y;linarith)] at hL
  rcases hL with ⟨hL,hy|hy|hx|hx⟩
  · apply edge_mem_boundary m hm 10
    change q 1= -3∧q 0∈Icc (-2) (width m+5)
    refine ⟨hy,hL.2.1,?_⟩
    have h:=hL.2.2;rw [hy,lLeft_neg_three] at h;exact h
  · by_cases hl : q 0≤1
    · apply edge_mem_boundary m hm 7
      change q 1= -1∧q 0∈Icc (-2) 1
      exact ⟨hy,hL.2.1,hl⟩
    by_cases hr : q 0<width m-1
    · exact False.elim (hq.2 (k_bottom_mem_interior m hm q hy ⟨lt_of_not_ge hl,hr⟩))
    · apply edge_mem_boundary m hm 8
      change q 1= -1∧q 0∈Icc (width m-1) (width m+5)
      refine ⟨hy,le_of_not_gt hr,?_⟩
      have h:=hL.2.2;rw [hy,lLeft_neg_one] at h;exact h
  · apply edge_mem_boundary m hm 3
    change q 0= -2∧q 1∈Icc (-3) (-1)
    exact ⟨hx,hL.1⟩
  · apply edge_mem_boundary m hm 14
    change q 1∈Icc (-3) (-1)∧q 0=lLeft m hm (q 1)
    exact ⟨hL.1,hx⟩

private theorem boundary_of_lowerRight_frontier (m : ℕ) (hm : 0<m) (q : Plane)
    (hq : q∈frontier (unroundedCarrier m hm)) (hL : q∈frontier (lowerRightCell m hm)) :
    q∈unroundedBoundary m hm := by
  change q∈frontier (graphCell (-3) (-1) (lRight m hm) (fun _=>2*width m+7)) at hL
  rw [graphCell_frontier (-3) (-1) _ _ (lRight_continuous m hm) continuous_const
    (fun y=>by have :=l_row_bounds m hm y;linarith)] at hL
  rcases hL with ⟨hL,hy|hy|hx|hx⟩
  · apply edge_mem_boundary m hm 11
    change q 1= -3∧q 0∈Icc (2*width m+3) (2*width m+7)
    refine ⟨hy,?_,hL.2.2⟩
    have h:=hL.2.1;rw [hy,lRight_neg_three] at h;exact h
  · by_cases hl : q 0≤2*width m+6
    · apply edge_mem_boundary m hm 9
      change q 1= -1∧q 0∈Icc (2*width m+3) (2*width m+6)
      refine ⟨hy,?_,hl⟩
      have h:=hL.2.1;rw [hy,lRight_neg_one] at h;exact h
    by_cases hr : q 0<2*width m+7
    · exact False.elim (hq.2 (right_bottom_mem_interior m hm q hy ⟨lt_of_not_ge hl,hr⟩))
    · apply edge_mem_boundary m hm 2
      change q 0=2*width m+7∧q 1∈Icc (-3) 4
      exact ⟨le_antisymm hL.2.2 (le_of_not_gt hr),by rw [hy];norm_num,by rw [hy];norm_num⟩
  · apply edge_mem_boundary m hm 15
    change q 1∈Icc (-3) (-1)∧q 0=lRight m hm (q 1)
    exact ⟨hL.1,hx⟩
  · apply edge_mem_boundary m hm 2
    change q 0=2*width m+7∧q 1∈Icc (-3) 4
    exact ⟨hx,hL.1.1,by linarith [hL.1.2]⟩

private theorem frontier_union_simple (s t : Set Plane) : frontier (s∪t)⊆frontier s∪frontier t := by
  intro q hq
  rcases frontier_union_subset s t hq with hs|ht
  · exact Or.inl hs.1
  · exact Or.inr ht.2

/-- No internal attaching edge is silently counted as exterior frontier. -/
theorem unroundedCarrier_frontier_subset_boundary (m : ℕ) (hm : 0<m) :
    frontier (unroundedCarrier m hm)⊆unroundedBoundary m hm := by
  intro q hq
  change q∈frontier ((((topCell m∪kCell m hm)∪rightCell m)∪lowerLeftCell m hm)∪lowerRightCell m hm) at hq
  rcases frontier_union_simple _ _ hq with hP|hLR
  · rcases frontier_union_simple _ _ hP with hP|hLL
    · rcases frontier_union_simple _ _ hP with hP|hR
      · rcases frontier_union_simple _ _ hP with hT|hK
        · exact boundary_of_top_frontier m hm q hq hT
        · exact boundary_of_k_frontier m hm q hq hK
      · exact boundary_of_right_frontier m hm q hq hR
    · exact boundary_of_lowerLeft_frontier m hm q hq hLL
  · exact boundary_of_lowerRight_frontier m hm q hq hLR

private theorem unroundedCarrier_y_bounds (m : ℕ) (hm : 0<m) (q : Plane) (hq : q∈unroundedCarrier m hm) :
    -3≤ q 1∧q 1≤4 := by
  rcases hq with (((hT|hK)|hR)|hLL)|hLR
  · constructor <;> linarith [hT.1.1,hT.1.2]
  · constructor <;> linarith [hK.1.1,hK.1.2]
  · constructor <;> linarith [hR.1.1,hR.1.2]
  · constructor <;> linarith [hLL.1.1,hLL.1.2]
  · constructor <;> linarith [hLR.1.1,hLR.1.2]

private theorem unroundedCarrier_x_bounds (m : ℕ) (hm : 0<m) (q : Plane) (hq : q∈unroundedCarrier m hm) :
    -3≤ q 0∧q 0≤2*width m+7 := by
  have hk:=k_row_bounds m hm (q 1)
  have hl:=l_row_bounds m hm (q 1)
  have hW:=width_ge_two m
  rcases hq with (((hT|hK)|hR)|hLL)|hLR
  · exact hT.2
  · constructor <;> linarith [hK.2.1,hK.2.2,hk.1,hk.2.2.2]
  · constructor <;> linarith [hR.2.1,hR.2.2]
  · constructor <;> linarith [hLL.2.1,hLL.2.2,hl.2.1]
  · constructor <;> linarith [hLR.2.1,hLR.2.2,hl.2.2.1]

private theorem frontier_of_ray (s : Set Plane) (p : Plane) (d : Plane) (δ : ℝ) (hδ : 0<δ)
    (hp : p∈s) (hout : ∀t∈Ioo (0:ℝ) δ,p+t•d∉s) : p∈frontier s := by
  have hT : Tendsto (fun t : ℝ=>p+t•d) (𝓝[>] (0:ℝ)) (𝓝 p) := by
    have hc : Continuous (fun t : ℝ=>p+t•d) := continuous_const.add (continuous_id.smul continuous_const)
    have hc0 : ContinuousAt (fun t : ℝ=>p+t•d) (0:ℝ) := hc.continuousAt
    simpa using hc0.continuousWithinAt.tendsto
  have hδn : ∀ᶠt in 𝓝[>] (0:ℝ),t<δ := nhdsWithin_le_nhds (Iio_mem_nhds hδ)
  have hE : ∀ᶠt in 𝓝[>] (0:ℝ),p+t•d∈sᶜ := by
    filter_upwards [self_mem_nhdsWithin,hδn] with t ht0 ht1
    exact hout t ⟨ht0,ht1⟩
  rw [frontier_eq_closure_inter_closure]
  exact ⟨subset_closure hp,mem_closure_of_tendsto hT hE⟩

private theorem continuous_closed_interval (g : ℝ→ Plane) (hg : Continuous g) (s : Set Plane) (hs : IsClosed s)
    (a b : ℝ) (hab : a<b) (h : ∀t∈Ioo a b,g t∈s) : ∀t∈Icc a b,g t∈s := by
  have hc : closure (Ioo a b)⊆g ⁻¹' s := closure_minimal h (hs.preimage hg)
  rw [closure_Ioo hab.ne] at hc
  exact hc

private theorem outside_middle_left (m : ℕ) (hm : 0<m) (q : Plane) (hy : q 1∈Ioo (-1) 1)
    (hx : q 0<kLeft m hm (q 1)) : q∉unroundedCarrier m hm := by
  intro h
  have hb:=k_row_bounds m hm (q 1)
  have hW:=width_ge_two m
  rcases (unrounded_middle_iff m hm q hy).mp h with hK|hR
  · linarith [hK.1]
  · linarith [hR.1,hb.2.1]
private theorem outside_middle_between (m : ℕ) (hm : 0<m) (q : Plane) (hy : q 1∈Ioo (-1) 1)
    (hx : kRight m hm (q 1)<q 0∧q 0<2*width m+6) : q∉unroundedCarrier m hm := by
  intro h
  rcases (unrounded_middle_iff m hm q hy).mp h with hK|hR
  · linarith [hK.2]
  · linarith [hR.1]
private theorem outside_lower_left (m : ℕ) (hm : 0<m) (q : Plane) (hy : q 1∈Ioo (-3) (-1))
    (hx : q 0< -2) : q∉unroundedCarrier m hm := by
  intro h
  have hb:=l_row_bounds m hm (q 1)
  have hW:=width_ge_two m
  rcases (unrounded_lower_iff m hm q hy).mp h with hL|hR
  · linarith [hL.1]
  · linarith [hR.1,hb.2.2.1]
private theorem outside_lower_between (m : ℕ) (hm : 0<m) (q : Plane) (hy : q 1∈Ioo (-3) (-1))
    (hx : lLeft m hm (q 1)<q 0∧q 0<lRight m hm (q 1)) : q∉unroundedCarrier m hm := by
  intro h
  rcases (unrounded_lower_iff m hm q hy).mp h with hL|hR
  · linarith [hL.2]
  · linarith [hR.1]

def edgeCurve (m : ℕ) (hm : 0<m) : Fin 16→ℝ→ Plane :=
  ![fun x=>![x,4],fun y=>![-3,y],fun y=>![2*width m+7,y],fun y=>![-2,y],
    fun y=>![2*width m+6,y],fun x=>![x,1],fun x=>![x,1],fun x=>![x,-1],fun x=>![x,-1],
    fun x=>![x,-1],fun x=>![x,-3],fun x=>![x,-3],fun y=>![kLeft m hm y,y],
    fun y=>![kRight m hm y,y],fun y=>![lLeft m hm y,y],fun y=>![lRight m hm y,y]]
def edgeStart (m : ℕ) : Fin 16→ℝ :=
  ![-3,1,-3,-3,-1,-3,width m-1,-2,width m-1,2*width m+3,-2,2*width m+3,-1,-1,-3,-3]
def edgeEnd (m : ℕ) : Fin 16→ℝ :=
  ![2*width m+7,4,4,-1,1,1,2*width m+6,1,width m+5,2*width m+6,width m+5,2*width m+7,1,1,-1,-1]

theorem edge_interval_pos (m : ℕ) (i : Fin 16) : edgeStart m i<edgeEnd m i := by
  have hW:=width_ge_two m
  fin_cases i <;> norm_num [edgeStart,edgeEnd] <;> linarith

theorem edgeCurve_continuous (m : ℕ) (hm : 0<m) (i : Fin 16) : Continuous (edgeCurve m hm i) := by
  fin_cases i <;> apply continuous_pi <;> intro j <;> fin_cases j <;> simp only [edgeCurve]
  all_goals first | exact continuous_const | exact continuous_id |
    exact kLeft_continuous m hm | exact kRight_continuous m hm |
    exact lLeft_continuous m hm | exact lRight_continuous m hm

private theorem horizontalEdge_image (y a b : ℝ) :
    (fun x : ℝ=>![x,y]) ''Icc a b=horizontalEdge y a b := by
  ext q
  constructor
  · rintro ⟨x,hx,rfl⟩;exact ⟨rfl,hx⟩
  · rintro ⟨hy,hx⟩
    refine ⟨q 0,hx,?_⟩
    ext j
    fin_cases j
    · rfl
    · exact hy.symm
private theorem verticalEdge_image (x a b : ℝ) :
    (fun y : ℝ=>![x,y]) ''Icc a b=verticalEdge x a b := by
  ext q
  constructor
  · rintro ⟨y,hy,rfl⟩;exact ⟨rfl,hy⟩
  · rintro ⟨hx,hy⟩
    refine ⟨q 1,hy,?_⟩
    ext j
    fin_cases j
    · exact hx.symm
    · rfl
private theorem graphEdge_image (a b : ℝ) (g : ℝ→ℝ) :
    (fun y : ℝ=>![g y,y]) ''Icc a b=graphEdge a b g := by
  ext q
  constructor
  · rintro ⟨y,hy,rfl⟩;exact ⟨hy,rfl⟩
  · rintro ⟨hy,hx⟩
    refine ⟨q 1,hy,?_⟩
    ext j
    fin_cases j
    · exact hx.symm
    · rfl

theorem edgeCurve_image (m : ℕ) (hm : 0<m) (i : Fin 16) :
    edgeCurve m hm i ''Icc (edgeStart m i) (edgeEnd m i)=unroundedEdge m hm i := by
  fin_cases i <;> simp only [edgeCurve,edgeStart,edgeEnd,unroundedEdge]
  all_goals first | exact horizontalEdge_image _ _ _ | exact verticalEdge_image _ _ _ |
    exact graphEdge_image _ _ _

private theorem top_mem_carrier (m : ℕ) (hm : 0<m) (q : Plane) (hq : q∈topCell m) : q∈unroundedCarrier m hm :=
  Or.inl (Or.inl (Or.inl (Or.inl hq)))
private theorem k_mem_carrier (m : ℕ) (hm : 0<m) (q : Plane) (hq : q∈kCell m hm) : q∈unroundedCarrier m hm :=
  Or.inl (Or.inl (Or.inl (Or.inr hq)))
private theorem right_mem_carrier (m : ℕ) (hm : 0<m) (q : Plane) (hq : q∈rightCell m) : q∈unroundedCarrier m hm :=
  Or.inl (Or.inl (Or.inr hq))
private theorem lowerLeft_mem_carrier (m : ℕ) (hm : 0<m) (q : Plane) (hq : q∈lowerLeftCell m hm) : q∈unroundedCarrier m hm :=
  Or.inl (Or.inr hq)
private theorem lowerRight_mem_carrier (m : ℕ) (hm : 0<m) (q : Plane) (hq : q∈lowerRightCell m hm) : q∈unroundedCarrier m hm :=
  Or.inr hq

private theorem frontier_top_horizontal (m : ℕ) (hm : 0<m) (x : ℝ) (hx : x∈Ioo (-3) (2*width m+7)) :
    ![x,4]∈frontier (unroundedCarrier m hm) := by
  apply frontier_of_ray (unroundedCarrier m hm) ![x,4] ![0,1] 1 (by norm_num)
  · apply top_mem_carrier
    change (4:ℝ)∈Icc 1 4∧ -3≤ x∧x≤2*width m+7
    exact ⟨by norm_num,hx.1.le,hx.2.le⟩
  · intro t ht hq
    have hb:=unroundedCarrier_y_bounds m hm _ hq
    have he : (![x,4]+t•(![0,1]:Plane)) 1=4+t := by simp
    rw [he] at hb
    linarith [hb.2,ht.1]
private theorem frontier_left_vertical (m : ℕ) (hm : 0<m) (y : ℝ) (hy : y∈Ioo 1 4) :
    ![-3,y]∈frontier (unroundedCarrier m hm) := by
  have hW:=width_ge_two m
  apply frontier_of_ray (unroundedCarrier m hm) ![-3,y] ![-1,0] 1 (by norm_num)
  · apply top_mem_carrier
    change y∈Icc 1 4∧(-3:ℝ)≤-3∧ -3≤2*width m+7
    exact ⟨⟨hy.1.le,hy.2.le⟩,le_rfl,by linarith⟩
  · intro t ht hq
    have hb:=unroundedCarrier_x_bounds m hm _ hq
    have he : (![-3,y]+t•(![-1,0]:Plane)) 0= -3-t := by simp;ring
    rw [he] at hb
    linarith [hb.1,ht.1]
private theorem frontier_right_vertical (m : ℕ) (hm : 0<m) (y : ℝ) (hy : y∈Ioo (-3) 4) :
    ![2*width m+7,y]∈frontier (unroundedCarrier m hm) := by
  have hW:=width_ge_two m
  apply frontier_of_ray (unroundedCarrier m hm) ![2*width m+7,y] ![1,0] 1 (by norm_num)
  · by_cases ht : 1≤ y
    · apply top_mem_carrier
      change y∈Icc 1 4∧ -3≤2*width m+7∧2*width m+7≤2*width m+7
      exact ⟨⟨ht,hy.2.le⟩,by linarith,le_rfl⟩
    by_cases hr : -1≤ y
    · apply right_mem_carrier
      change y∈Icc (-1) 1∧2*width m+6≤2*width m+7∧2*width m+7≤2*width m+7
      exact ⟨⟨hr,(lt_of_not_ge ht).le⟩,by linarith,le_rfl⟩
    · apply lowerRight_mem_carrier
      change y∈Icc (-3) (-1)∧lRight m hm y≤2*width m+7∧2*width m+7≤2*width m+7
      have hl:=l_row_bounds m hm y
      exact ⟨⟨hy.1.le,(lt_of_not_ge hr).le⟩,by linarith [hl.2.2.2],le_rfl⟩
  · intro t ht hq
    have hb:=unroundedCarrier_x_bounds m hm _ hq
    have he : (![2*width m+7,y]+t•(![1,0]:Plane)) 0=2*width m+7+t := by simp
    rw [he] at hb
    linarith [hb.2,ht.1]
private theorem frontier_lower_left_vertical (m : ℕ) (hm : 0<m) (y : ℝ) (hy : y∈Ioo (-3) (-1)) :
    ![-2,y]∈frontier (unroundedCarrier m hm) := by
  have hW:=width_ge_two m
  have hl:=l_row_bounds m hm y
  apply frontier_of_ray (unroundedCarrier m hm) ![-2,y] ![-1,0] 1 (by norm_num)
  · apply lowerLeft_mem_carrier
    change y∈Icc (-3) (-1)∧(-2:ℝ)≤-2∧ -2≤ lLeft m hm y
    exact ⟨⟨hy.1.le,hy.2.le⟩,le_rfl,by linarith [hl.1]⟩
  · intro t ht
    apply outside_lower_left
    · simpa using hy
    · change (-2:ℝ)+t*(-1)< -2
      linarith [ht.1]
private theorem frontier_right_left_vertical (m : ℕ) (hm : 0<m) (y : ℝ) (hy : y∈Ioo (-1) 1) :
    ![2*width m+6,y]∈frontier (unroundedCarrier m hm) := by
  have hW:=width_ge_two m
  apply frontier_of_ray (unroundedCarrier m hm) ![2*width m+6,y] ![-1,0] 1 (by norm_num)
  · apply right_mem_carrier
    change y∈Icc (-1) 1∧2*width m+6≤2*width m+6∧2*width m+6≤2*width m+7
    exact ⟨⟨hy.1.le,hy.2.le⟩,le_rfl,by linarith⟩
  · intro t ht
    apply outside_middle_between
    · simpa using hy
    · have hk:=k_row_bounds m hm y
      change kRight m hm (y+t*0)<2*width m+6+t*(-1)∧2*width m+6+t*(-1)<2*width m+6
      simp only [mul_zero,add_zero]
      constructor <;> linarith [ht.1,ht.2,hk.2.2.2]

private theorem frontier_k_left_graph (m : ℕ) (hm : 0<m) (y : ℝ) (hy : y∈Ioo (-1) 1) :
    ![kLeft m hm y,y]∈frontier (unroundedCarrier m hm) := by
  have hw:=k_width_pos m hm y
  apply frontier_of_ray (unroundedCarrier m hm) ![kLeft m hm y,y] ![-1,0] 1 (by norm_num)
  · apply k_mem_carrier
    change y∈Icc (-1) 1∧kLeft m hm y≤ kLeft m hm y∧kLeft m hm y≤ kRight m hm y
    exact ⟨⟨hy.1.le,hy.2.le⟩,le_rfl,by linarith⟩
  · intro t ht
    apply outside_middle_left
    · simpa using hy
    · change kLeft m hm y+t*(-1)<kLeft m hm (y+t*0)
      simp only [mul_zero,add_zero]
      linarith [ht.1]
private theorem frontier_k_right_graph (m : ℕ) (hm : 0<m) (y : ℝ) (hy : y∈Ioo (-1) 1) :
    ![kRight m hm y,y]∈frontier (unroundedCarrier m hm) := by
  have hw:=k_width_pos m hm y
  have hW:=width_ge_two m
  apply frontier_of_ray (unroundedCarrier m hm) ![kRight m hm y,y] ![1,0] 1 (by norm_num)
  · apply k_mem_carrier
    change y∈Icc (-1) 1∧kLeft m hm y≤ kRight m hm y∧kRight m hm y≤ kRight m hm y
    exact ⟨⟨hy.1.le,hy.2.le⟩,by linarith,le_rfl⟩
  · intro t ht
    apply outside_middle_between
    · simpa using hy
    · have hk:=k_row_bounds m hm y
      change kRight m hm (y+t*0)<kRight m hm y+t*1∧kRight m hm y+t*1<2*width m+6
      simp only [mul_zero,add_zero,mul_one]
      constructor <;> linarith [ht.1,ht.2,hk.2.2.2]
private theorem frontier_l_left_graph (m : ℕ) (hm : 0<m) (y : ℝ) (hy : y∈Ioo (-3) (-1)) :
    ![lLeft m hm y,y]∈frontier (unroundedCarrier m hm) := by
  have hmR : (1:ℝ)≤ m := by exact_mod_cast hm
  have hW : 4≤ width m := by dsimp [width];linarith
  have hl:=l_row_bounds m hm y
  apply frontier_of_ray (unroundedCarrier m hm) ![lLeft m hm y,y] ![1,0] (1/2) (by norm_num)
  · apply lowerLeft_mem_carrier
    change y∈Icc (-3) (-1)∧ -2≤ lLeft m hm y∧lLeft m hm y≤ lLeft m hm y
    exact ⟨⟨hy.1.le,hy.2.le⟩,by linarith [hl.1],le_rfl⟩
  · intro t ht
    apply outside_lower_between
    · simpa using hy
    · change lLeft m hm (y+t*0)<lLeft m hm y+t*1∧lLeft m hm y+t*1<lRight m hm (y+t*0)
      simp only [mul_zero,add_zero,mul_one]
      constructor <;> linarith [ht.1,ht.2,hl.2.1,hl.2.2.1]
private theorem frontier_l_right_graph (m : ℕ) (hm : 0<m) (y : ℝ) (hy : y∈Ioo (-3) (-1)) :
    ![lRight m hm y,y]∈frontier (unroundedCarrier m hm) := by
  have hmR : (1:ℝ)≤ m := by exact_mod_cast hm
  have hW : 4≤ width m := by dsimp [width];linarith
  have hl:=l_row_bounds m hm y
  apply frontier_of_ray (unroundedCarrier m hm) ![lRight m hm y,y] ![-1,0] (1/2) (by norm_num)
  · apply lowerRight_mem_carrier
    change y∈Icc (-3) (-1)∧lRight m hm y≤ lRight m hm y∧lRight m hm y≤2*width m+7
    exact ⟨⟨hy.1.le,hy.2.le⟩,le_rfl,by linarith [hl.2.2.2]⟩
  · intro t ht
    apply outside_lower_between
    · simpa using hy
    · change lLeft m hm (y+t*0)<lRight m hm y+t*(-1)∧lRight m hm y+t*(-1)<lRight m hm (y+t*0)
      simp only [mul_zero,add_zero]
      constructor <;> linarith [ht.1,ht.2,hl.2.1,hl.2.2.1]
private theorem frontier_upper_join_horizontal (m : ℕ) (hm : 0<m) (x : ℝ)
    (hx : x∈Ioo (-3) 1 ∨x∈Ioo (width m-1) (2*width m+6)) :
    ![x,1]∈frontier (unroundedCarrier m hm) := by
  have hW:=width_ge_two m
  apply frontier_of_ray (unroundedCarrier m hm) ![x,1] ![0,-1] 1 (by norm_num)
  · apply top_mem_carrier
    change (1:ℝ)∈Icc 1 4∧ -3≤ x∧x≤2*width m+7
    rcases hx with hx|hx <;> exact ⟨by norm_num,by linarith [hx.1],by linarith [hx.2]⟩
  · intro t ht
    have hy : (![x,1]+t•(![0,-1]:Plane)) 1∈Ioo (-1) 1 := by
      change (1:ℝ)+t*(-1)∈Ioo (-1) 1
      constructor <;> linarith [ht.1,ht.2]
    have h0 : (![x,1]+t•(![0,-1]:Plane)) 0=x := by simp
    have hk:=k_row_bounds m hm ((![x,1]+t•(![0,-1]:Plane)) 1)
    rcases hx with hx|hx
    · apply outside_middle_left m hm _ hy
      rw [h0]
      linarith [hx.2,hk.1]
    · apply outside_middle_between m hm _ hy
      rw [h0]
      exact ⟨by linarith [hx.1,hk.2.2.2],hx.2⟩

private theorem frontier_lower_join_horizontal (m : ℕ) (hm : 0<m) (x : ℝ)
    (hx : x∈Ioo (-2) 1 ∨x∈Ioo (width m-1) (width m+5) ∨x∈Ioo (2*width m+3) (2*width m+6)) :
    ![x,-1]∈frontier (unroundedCarrier m hm) := by
  have hW:=width_ge_two m
  apply frontier_of_ray (unroundedCarrier m hm) ![x,-1] ![0,1] 1 (by norm_num)
  · rcases hx with hx|hx|hx
    · apply lowerLeft_mem_carrier
      change (-1:ℝ)∈Icc (-3) (-1)∧ -2≤ x∧x≤ lLeft m hm (-1)
      rw [lLeft_neg_one]
      exact ⟨by norm_num,hx.1.le,by linarith [hx.2]⟩
    · apply lowerLeft_mem_carrier
      change (-1:ℝ)∈Icc (-3) (-1)∧ -2≤ x∧x≤ lLeft m hm (-1)
      rw [lLeft_neg_one]
      exact ⟨by norm_num,by linarith [hx.1],hx.2.le⟩
    · apply lowerRight_mem_carrier
      change (-1:ℝ)∈Icc (-3) (-1)∧lRight m hm (-1)≤ x∧x≤2*width m+7
      rw [lRight_neg_one]
      exact ⟨by norm_num,hx.1.le,by linarith [hx.2]⟩
  · intro t ht
    have hy : (![x,-1]+t•(![0,1]:Plane)) 1∈Ioo (-1) 1 := by
      change (-1:ℝ)+t*1∈Ioo (-1) 1
      constructor <;> linarith [ht.1,ht.2]
    have h0 : (![x,-1]+t•(![0,1]:Plane)) 0=x := by simp
    have hk:=k_row_bounds m hm ((![x,-1]+t•(![0,1]:Plane)) 1)
    rcases hx with hx|hx|hx
    · apply outside_middle_left m hm _ hy
      rw [h0]
      linarith [hx.2,hk.1]
    · apply outside_middle_between m hm _ hy
      rw [h0]
      exact ⟨by linarith [hx.1,hk.2.2.2],by linarith [hx.2]⟩
    · apply outside_middle_between m hm _ hy
      rw [h0]
      exact ⟨by linarith [hx.1,hk.2.2.2],hx.2⟩

private theorem frontier_bottom_horizontal (m : ℕ) (hm : 0<m) (x : ℝ)
    (hx : x∈Ioo (-2) (width m+5) ∨x∈Ioo (2*width m+3) (2*width m+7)) :
    ![x,-3]∈frontier (unroundedCarrier m hm) := by
  apply frontier_of_ray (unroundedCarrier m hm) ![x,-3] ![0,-1] 1 (by norm_num)
  · rcases hx with hx|hx
    · apply lowerLeft_mem_carrier
      change (-3:ℝ)∈Icc (-3) (-1)∧ -2≤ x∧x≤ lLeft m hm (-3)
      rw [lLeft_neg_three]
      exact ⟨by norm_num,hx.1.le,hx.2.le⟩
    · apply lowerRight_mem_carrier
      change (-3:ℝ)∈Icc (-3) (-1)∧lRight m hm (-3)≤ x∧x≤2*width m+7
      rw [lRight_neg_three]
      exact ⟨by norm_num,hx.1.le,hx.2.le⟩
  · intro t ht hq
    have hb:=unroundedCarrier_y_bounds m hm _ hq
    have he : (![x,-3]+t•(![0,-1]:Plane)) 1= -3-t := by simp;ring
    rw [he] at hb
    linarith [hb.1,ht.1]

private theorem edgeCurve_open_mem_frontier (m : ℕ) (hm : 0<m) (i : Fin 16) (s : ℝ)
    (hs : s∈Ioo (edgeStart m i) (edgeEnd m i)) : edgeCurve m hm i s∈frontier (unroundedCarrier m hm) := by
  fin_cases i <;> simp only [edgeStart,edgeEnd] at hs
  · exact frontier_top_horizontal m hm s hs
  · exact frontier_left_vertical m hm s hs
  · exact frontier_right_vertical m hm s hs
  · exact frontier_lower_left_vertical m hm s hs
  · exact frontier_right_left_vertical m hm s hs
  · exact frontier_upper_join_horizontal m hm s (Or.inl hs)
  · exact frontier_upper_join_horizontal m hm s (Or.inr hs)
  · exact frontier_lower_join_horizontal m hm s (Or.inl hs)
  · exact frontier_lower_join_horizontal m hm s (Or.inr (Or.inl hs))
  · exact frontier_lower_join_horizontal m hm s (Or.inr (Or.inr hs))
  · exact frontier_bottom_horizontal m hm s (Or.inl hs)
  · exact frontier_bottom_horizontal m hm s (Or.inr hs)
  · exact frontier_k_left_graph m hm s hs
  · exact frontier_k_right_graph m hm s hs
  · exact frontier_l_left_graph m hm s hs
  · exact frontier_l_right_graph m hm s hs

/-- Closed endpoint parameters are recovered by actual continuity and closed frontier. -/
theorem edgeCurve_mem_frontier (m : ℕ) (hm : 0<m) (i : Fin 16) (s : ℝ)
    (hs : s∈Icc (edgeStart m i) (edgeEnd m i)) : edgeCurve m hm i s∈frontier (unroundedCarrier m hm) :=
  continuous_closed_interval (edgeCurve m hm i) (edgeCurve_continuous m hm i)
    (frontier (unroundedCarrier m hm)) isClosed_frontier _ _ (edge_interval_pos m i)
    (edgeCurve_open_mem_frontier m hm i) s hs

theorem unroundedBoundary_subset_frontier (m : ℕ) (hm : 0<m) :
    unroundedBoundary m hm⊆frontier (unroundedCarrier m hm) := by
  intro q hq
  obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hq
  rw [←edgeCurve_image] at hi
  obtain ⟨s,hs,rfl⟩:=hi
  exact edgeCurve_mem_frontier m hm i s hs

/-- Literal entire sixteen-piece exterior frontier of the actual five-cell carrier. -/
theorem unroundedCarrier_frontier (m : ℕ) (hm : 0<m) :
    frontier (unroundedCarrier m hm)=unroundedBoundary m hm :=
  Set.Subset.antisymm (unroundedCarrier_frontier_subset_boundary m hm) (unroundedBoundary_subset_frontier m hm)

theorem cornerComposition_on_chamber (m : ℕ) (i : Fin 8) (q : Plane) (hq : q∈cornerChamber m i) :
    cornerComposition m q=cornerHomeomorph m i q := by
  apply composeEight_only (cornerHomeomorph m) i q
  · intro j hj
    exact cornerHomeomorph_fixed_other m i j (Ne.symm hj) q hq
  · intro j hj
    exact cornerHomeomorph_fixed_other m i j (Ne.symm hj) _ (cornerHomeomorph_mapsTo_chamber m i hq)

theorem polygonCorner_mem_chamber (m : ℕ) (i : Fin 8) (t : ℝ) (ht : |t|≤ radius) :
    polygonCorner m i t∈cornerChamber m i := by
  intro j
  have hb:=cornerCoordinates_inverse_bound m i (![t,|t|]:Plane) j
  have he : (cornerCoordinates m i).symm (![t,|t|]:Plane)=polygonCorner m i t := rfl
  rw [he] at hb
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,abs_abs] at hb
  exact hb.trans_lt (by norm_num [radius] at ht ⊢;linarith)

/-- All eight literal complete closed corner clocks, after the full ordered composition. -/
theorem cornerComposition_polygon (m : ℕ) (i : Fin 8) (t : ℝ) (ht : |t|≤ radius) :
    cornerComposition m (polygonCorner m i t)=
      fun j : Fin 2=>corner radius (cornerPoint m i) (runVelocity i.castSucc) (runVelocity i.succ) t j.castSucc := by
  rw [cornerComposition_on_chamber m i _ (polygonCorner_mem_chamber m i t ht)]
  exact cornerHomeomorph_polygon m i t

theorem gap_open_bounds (R : ℝ) (hR : 0<R) (hsmall : R≤1/64) (y : ℝ) (hy : |y|<1) :
    gap R y∈Ioo (0:ℝ) 1 := by
  have hp:=capGap_pos R (R/2) (by linarith) y
  refine ⟨hp,?_⟩
  by_cases ho : R≤|y|
  · rw [gap,capGap_outside R (R/2) hR y ho]
    exact hy
  · have hu:=capGap_inner_bound R (R/2) hR (by linarith) (by linarith) y (le_of_not_ge ho)
    change capGap R (R/2) y<1
    linarith

theorem kLeft_smoothOn (m : ℕ) (hm : 0<m) : ContDiffOn ℝ ∞ (kLeft m hm) (Ioo (-1:ℝ) 1) := by
  have hg : ContDiff ℝ ∞ (gap (firstR m hm)) :=
    capGap_smooth _ _ (by have:=targetRadius_pos m (zeroHalf m hm);change 0<firstR m hm at this;linarith)
  apply ContDiffOn.add contDiffOn_const
  exact firstInverse_smoothOn.comp hg.contDiffOn (fun y hy=>
    gap_open_bounds _ (targetRadius_pos _ _) (targetRadius_le _ _) y (abs_lt.mpr hy))
theorem kRight_smoothOn (m : ℕ) (hm : 0<m) : ContDiffOn ℝ ∞ (kRight m hm) (Ioo (-1:ℝ) 1) := by
  have hg : ContDiff ℝ ∞ (gap (lastR m hm)) :=
    capGap_smooth _ _ (by have:=targetRadius_pos m (lastHalf m hm);change 0<lastR m hm at this;linarith)
  apply ContDiffOn.add contDiffOn_const
  exact (lastInverse_smoothOn m).comp hg.contDiffOn (fun y hy=>
    gap_open_bounds _ (targetRadius_pos _ _) (targetRadius_le _ _) y (abs_lt.mpr hy))
theorem lLeft_smoothOn (m : ℕ) (hm : 0<m) : ContDiffOn ℝ ∞ (lLeft m hm) (Ioo (-3:ℝ) (-1)) := by
  have hg : ContDiff ℝ ∞ (fun y : ℝ=>gap (firstR m hm) (y+2)) :=
    (capGap_smooth _ _ (by have:=targetRadius_pos m (zeroHalf m hm);change 0<firstR m hm at this;linarith)).comp
      (contDiff_id.add contDiff_const)
  apply ContDiffOn.add contDiffOn_const
  exact firstInverse_smoothOn.comp hg.contDiffOn (fun y hy=>
    gap_open_bounds _ (targetRadius_pos _ _) (targetRadius_le _ _) _ (by rw [abs_lt];constructor <;> linarith [hy.1,hy.2]))
theorem lRight_smoothOn (m : ℕ) (hm : 0<m) : ContDiffOn ℝ ∞ (lRight m hm) (Ioo (-3:ℝ) (-1)) := by
  have hg : ContDiff ℝ ∞ (fun y : ℝ=>gap (lastR m hm) (y+2)) :=
    (capGap_smooth _ _ (by have:=targetRadius_pos m (lastHalf m hm);change 0<lastR m hm at this;linarith)).comp
      (contDiff_id.add contDiff_const)
  apply ContDiffOn.add contDiffOn_const
  exact (lastInverse_smoothOn m).comp hg.contDiffOn (fun y hy=>
    gap_open_bounds _ (targetRadius_pos _ _) (targetRadius_le _ _) _ (by rw [abs_lt];constructor <;> linarith [hy.1,hy.2]))

theorem cosine_first_left_collar (m : ℕ) (s : ℝ) (hs : s≤0) : cosineCoordinate m s=1 := by
  rw [cosineCoordinate,fullPhase,pairPhase_left_collar m (-1) (-1) hs]
  exact Real.cos_zero
theorem cosine_last_right_collar (m : ℕ) (s : ℝ) (hs : 2*(m:ℝ)≤ s) : cosineCoordinate m s=1 := by
  rw [cosineCoordinate,fullPhase,pairPhase_right_collar m (-1) (-1) hs]
  have he : Real.pi*(m:ℝ)*((-1:ℝ)+(-1))= -((m:ℝ)*(2*Real.pi)) := by ring
  rw [he,Real.cos_neg,Real.cos_nat_mul_two_pi]

theorem tentShift_le_at_iff (A p q d : ℝ) (hp : |p|<A) (hq : |q|<A) :
    tentShift A p q d≤ q ↔ d≤ p := by
  have hap : 0<A-p := by have :=(abs_lt.mp hp).2;linarith
  have haq : 0<A-q := by have :=(abs_lt.mp hq).2;linarith
  constructor
  · intro h
    by_contra hn
    have hdp : 0<d-p := by have :=lt_of_not_ge hn;linarith
    by_cases hA : A≤ d
    · rw [tentShift_above _ _ _ _ hp hA] at h
      linarith [(abs_lt.mp hq).2]
    · rw [tentShift_upper _ _ _ _ hp ⟨(lt_of_not_ge hn).le,(lt_of_not_ge hA).le⟩] at h
      have hpos : 0<(d-p)*(A-q)/(A-p) := div_pos (mul_pos hdp haq) hap
      linarith
  · intro h
    by_cases hA : d≤-A
    · rw [tentShift_below _ _ _ _ hp hA]
      linarith [(abs_lt.mp hq).1]
    · exact (tentShift_lower_bounds _ _ _ _ hp hq ⟨(lt_of_not_ge hA).le,h⟩).2

theorem tentShift_eq_at_iff (A p q d : ℝ) (hp : |p|<A) (hq : |q|<A) :
    tentShift A p q d=q ↔ d=p := by
  constructor
  · intro h
    have he:=congrArg (tentShift A q p) h
    simpa only [tentShift_inverse A p q d hp hq,tentShift_at A q p hq] using he
  · intro h
    subst d
    exact tentShift_at A p q hp

theorem tentShift_at_le_iff (A p q d : ℝ) (hp : |p|<A) (hq : |q|<A) :
    q≤ tentShift A p q d ↔ p≤ d := by
  have hlt : tentShift A p q d<q ↔ d<p := by
    rw [lt_iff_le_and_ne,tentShift_le_at_iff A p q d hp hq]
    have hn : tentShift A p q d≠q ↔ d≠p := not_congr (tentShift_eq_at_iff A p q d hp hq)
    rw [hn,←lt_iff_le_and_ne]
  simpa only [not_lt] using not_congr hlt

/-- Regular-closedness of an actual positive-width closed graph cell; no differentiability of endpoint inverses. -/
theorem graphCell_regularClosed (a b : ℝ) (hab : a<b) (lo hi : ℝ→ℝ)
    (hlo : Continuous lo) (hhi : Continuous hi) (hw : ∀y,0<hi y-lo y) :
    closure (interior (graphCell a b lo hi))=graphCell a b lo hi := by
  rw [graphCell_normalized a b lo hi hlo hhi hw,←Homeomorph.preimage_interior,
    ←Homeomorph.preimage_closure,interior_prod_eq,interior_Icc,interior_Icc,
    closure_prod_eq,closure_Ioo (by norm_num : (0:ℝ)≠1),closure_Ioo hab.ne]

private theorem regularClosed_union (s t : Set Plane) (hs : closure (interior s)=s)
    (ht : closure (interior t)=t) : closure (interior (s∪t))=s∪t := by
  have hsc : IsClosed s := by rw [←hs];exact isClosed_closure
  have htc : IsClosed t := by rw [←ht];exact isClosed_closure
  apply Set.Subset.antisymm
  · exact closure_minimal interior_subset (hsc.union htc)
  · intro q hq
    rcases hq with hqs|hqt
    · have hsub:=closure_mono (interior_mono (show s⊆s∪t from Set.subset_union_left))
      rw [hs] at hsub
      exact hsub hqs
    · have hsub:=closure_mono (interior_mono (show t⊆s∪t from Set.subset_union_right))
      rw [ht] at hsub
      exact hsub hqt

theorem unroundedCarrier_regularClosed (m : ℕ) (hm : 0<m) :
    closure (interior (unroundedCarrier m hm))=unroundedCarrier m hm := by
  have hW:=width_ge_two m
  have hT := graphCell_regularClosed 1 4 (by norm_num) (fun _=>-3) (fun _=>2*width m+7)
    continuous_const continuous_const (fun y=>by linarith)
  have hK := graphCell_regularClosed (-1) 1 (by norm_num) (kLeft m hm) (kRight m hm)
    (kLeft_continuous m hm) (kRight_continuous m hm) (k_width_pos m hm)
  have hR := graphCell_regularClosed (-1) 1 (by norm_num) (fun _=>2*width m+6) (fun _=>2*width m+7)
    continuous_const continuous_const (fun y=>by linarith)
  have hLL := graphCell_regularClosed (-3) (-1) (by norm_num) (fun _=>-2) (lLeft m hm)
    continuous_const (lLeft_continuous m hm) (fun y=>by have:=l_row_bounds m hm y;linarith)
  have hLR := graphCell_regularClosed (-3) (-1) (by norm_num) (lRight m hm) (fun _=>2*width m+7)
    (lRight_continuous m hm) continuous_const (fun y=>by have:=l_row_bounds m hm y;linarith)
  exact regularClosed_union _ _ (regularClosed_union _ _ (regularClosed_union _ _
    (regularClosed_union _ _ hT hK) hR) hLL) hLR

theorem outerPlanarCarrier_regularClosed (m : ℕ) (hm : 0<m) :
    closure (interior (outerPlanarCarrier m hm))=outerPlanarCarrier m hm := by
  rw [outerPlanarCarrier,←Homeomorph.image_interior,←Homeomorph.image_closure,
    unroundedCarrier_regularClosed]

open DoubleTwistSeifertSourcePieces

/-- Literal positive old source clock covers its entire true closed surviving interval. -/
theorem oldClock_closed_image (m : ℕ) (d : CrossingDart m) :
    oldClock m d ''Icc (0:ℝ) 1=Icc (oldClockStart m d) (oldClockEnd m d) := by
  apply Set.Subset.antisymm
  · rintro q ⟨t,ht,rfl⟩
    exact oldClock_mem_interval m d t ht
  · intro q hq
    have hw:=sub_pos.mpr (oldClock_start_lt_end m d)
    refine ⟨(q-oldClockStart m d)/(oldClockEnd m d-oldClockStart m d),?_,?_⟩
    · exact ⟨div_nonneg (by linarith [hq.1]) hw.le,(div_le_one hw).mpr (by linarith [hq.2])⟩
    · rw [oldClock]
      field_simp [hw.ne'];ring

def outerOldImage (m : ℕ) (hm : 0<m) (a : Fin 4) : Set Plane :=
  oldArc m (globalCycleDart m hm a) ''Icc (0:ℝ) 1

def outerCapImage (m : ℕ) (hm : 0<m) (a : Fin 4) : Set Plane :=
  capArc m (sourceSuccessor m (globalCycleDart m hm a)) ''
    Icc (-KnotHolonomy.Geometry.OrientedSmoothingClockOrder.portalTime m (sourceSuccessor m (globalCycleDart m hm a)).1)
      (KnotHolonomy.Geometry.OrientedSmoothingClockOrder.portalTime m (sourceSuccessor m (globalCycleDart m hm a)).1)

/-- Exhaustion of ALL actual closed source pieces of the genuine none Circle. Geometry matching is separate. -/
theorem outerCircle_range_eq_four_pieces (m : ℕ) (hm : 0<m) :
    range (actualSeifertCircle m hm none)=(⋃a,outerOldImage m hm a)∪(⋃a,outerCapImage m hm a) := by
  rw [actualSeifertCircle_range]
  ext q
  constructor
  · intro h
    rcases h with h|h
    · obtain ⟨d,t,hd,ht,he⟩:=h
      obtain ⟨a,rfl⟩:=(global_cycle_label_iff m hm d).mp hd
      exact Or.inl (Set.mem_iUnion.mpr ⟨a,t,ht,he⟩)
    · obtain ⟨d,t,hd,ht,he⟩:=h
      obtain ⟨a,ha⟩:=(global_cycle_label_iff m hm ((sourceSuccessor m).symm d)).mp hd
      have hd' : d=sourceSuccessor m (globalCycleDart m hm a) := by
        calc d=sourceSuccessor m ((sourceSuccessor m).symm d) := ((sourceSuccessor m).apply_symm_apply d).symm
             _ =sourceSuccessor m (globalCycleDart m hm a) := congrArg (sourceSuccessor m) ha
      subst d
      exact Or.inr (Set.mem_iUnion.mpr ⟨a,t,ht,he⟩)
  · intro h
    rcases h with h|h
    · obtain ⟨a,t,ht,he⟩:=Set.mem_iUnion.mp h
      exact Or.inl ⟨globalCycleDart m hm a,t,globalCycleDart_label m hm a,ht,he⟩
    · obtain ⟨a,t,ht,he⟩:=Set.mem_iUnion.mp h
      exact Or.inr ⟨sourceSuccessor m (globalCycleDart m hm a),t,
        by simpa only [Equiv.symm_apply_apply] using globalCycleDart_label m hm a,ht,he⟩


open KnotHolonomy.Geometry.OrientedSmoothingClockOrder DoubleTwistSeifertGlobalBridgeCut

/-- The actual positive cap sheet evaluates the literal physical portal height, at either endpoint. -/
theorem positiveCapArgument_portal (m : ℕ) (q : CrossingIndex m) (sign : ℝ)
    (hs : |sign|=1) :
    actualCapArgument m q 0 (capSourceDirection m q*(sign*portalTime m q))=3*targetRadius m q.2/2 := by
  have ha : |capSourceDirection m q*(sign*portalTime m q)|=3*targetRadius m q.2/2 := by
    calc |capSourceDirection m q*(sign*portalTime m q)|=|sign| * |capSourceDirection m q*portalTime m q| := by
           rw [abs_mul,abs_mul,abs_mul];ring
         _ =3*targetRadius m q.2/2 := by rw [hs,one_mul,portalTime_scaled_abs]
  rw [actualCapArgument,show strandSign (0:Fin 2)=1 by rfl,one_mul,
    capGap_outside _ _ (targetRadius_pos m q.2) _ (by rw [ha];linarith [targetRadius_pos m q.2]),ha]

/-- A before portal uses the actual sheet-zero input, with its actual selected incoming branch. -/
theorem beforeClock_positive_sheet (m : ℕ) (q : CrossingIndex m) (j : Fin 2)
    (hs : capForIncoming m q j=0) :
    beforeClock m q j=traversalClock m (physicalBoxTraversal q.1 j)
      (actualInverse m q.2 (3*targetRadius m q.2/2)) := by
  unfold beforeClock incomingPortalClock directedPortalClock portalClock
  rw [capForIncoming_before_branch m q j _ (neg_neg_of_pos (portalTime_pos m q)),hs]
  have harg:=positiveCapArgument_portal m q (-1) (by norm_num)
  simpa only [neg_one_mul] using congrArg (fun v=>traversalClock m (physicalBoxTraversal q.1 j)
    (actualInverse m q.2 v)) harg

/-- An after portal uses the sheet paired to its actual outgoing branch; not an assumed portal size. -/
theorem afterClock_positive_sheet (m : ℕ) (q : CrossingIndex m) (j : Fin 2)
    (hs : capForIncoming m q (Fin.rev j)=0) :
    afterClock m q j=traversalClock m (physicalBoxTraversal q.1 j)
      (actualInverse m q.2 (3*targetRadius m q.2/2)) := by
  unfold afterClock incomingPortalClock directedPortalClock portalClock
  rw [capForIncoming_after_branch m q (Fin.rev j) _ (portalTime_pos m q),Fin.rev_rev,hs]
  have harg:=positiveCapArgument_portal m q 1 (by norm_num)
  simpa only [one_mul] using congrArg (fun v=>traversalClock m (physicalBoxTraversal q.1 j)
    (actualInverse m q.2 v)) harg

/-- Actual outgoing portals of ALL four none-cycle old arcs lie on the same positive cosine sheet. -/
theorem outerAfter_capSheet_zero (m : ℕ) (hm : 0<m) (a : Fin 4) :
    capForIncoming m (globalCycleDart m hm a).1 (Fin.rev (globalCycleDart m hm a).2)=0 := by
  have hparity : (2*m-1)%2=1 := by omega
  have hpi:=Real.pi_pos
  fin_cases a <;> norm_num [globalCycleDart_eq_globalDart,globalDart,capForIncoming,
    capSourceDirection,lastHalf,zeroHalf,hparity,Fin.rev]
  all_goals positivity

def firstCut (m : ℕ) (hm : 0<m) : ℝ := firstInverse (3*firstR m hm/2)
def lastCut (m : ℕ) (hm : 0<m) : ℝ := lastInverse m (3*lastR m hm/2)

theorem firstCut_eq_actual (m : ℕ) (hm : 0<m) :
    firstCut m hm=actualInverse m (zeroHalf m hm) (3*targetRadius m (zeroHalf m hm)/2) := by
  apply firstInverse_eq_actualInverse m hm
  change 0≤3*firstR m hm/2 ∧3*firstR m hm/2≤4*firstR m hm
  have h : 0<firstR m hm:=targetRadius_pos m (zeroHalf m hm)
  constructor <;> linarith

theorem lastCut_eq_actual (m : ℕ) (hm : 0<m) :
    lastCut m hm=actualInverse m (lastHalf m hm) (3*targetRadius m (lastHalf m hm)/2) := by
  apply lastInverse_eq_actualInverse m hm
  change 0≤3*lastR m hm/2 ∧3*lastR m hm/2≤4*lastR m hm
  have h : 0<lastR m hm:=targetRadius_pos m (lastHalf m hm)
  constructor <;> linarith

theorem firstCut_bounds (m : ℕ) (hm : 0<m) : firstCut m hm∈Ioo (1/4:ℝ) (1/2) := by
  rw [firstCut_eq_actual]
  exact ⟨DoubleTwistSeifertCarrierEndTrimming.coarseLower_quarter m hm,
    by simpa only [DoubleTwistSeifertCarrierEndTrimming.firstClock_eq,
        DoubleTwistSeifertCarrierEndTrimming.coarseLower,DoubleTwistSeifertCarrierEndTrimming.firstRadius] using
      DoubleTwistSeifertCarrierEndTrimming.coarseLower_lt_first m hm⟩

theorem lastCut_bounds (m : ℕ) (hm : 0<m) : lastCut m hm∈Ioo (2*(m:ℝ)-1/2) (2*(m:ℝ)-1/4) := by
  rw [lastCut_eq_actual]
  exact ⟨by simpa only [DoubleTwistSeifertCarrierEndTrimming.lastClock_eq,
        DoubleTwistSeifertCarrierEndTrimming.coarseUpper,DoubleTwistSeifertCarrierEndTrimming.lastRadius] using
      DoubleTwistSeifertCarrierEndTrimming.last_lt_coarseUpper m hm,
    DoubleTwistSeifertCarrierEndTrimming.coarseUpper_quarter m hm⟩

/-- The actual positive portal clocks, in the original unwrapped clock. -/
theorem outerOld_start_clock (m : ℕ) (hm : 0<m) (a : Fin 4) :
    oldClockStart m (globalCycleDart m hm a)=
      (![1+lastCut m hm,5*width m+25+lastCut m hm,
        4*width m+13-firstCut m hm,3*width m+9-firstCut m hm] : Fin 4→ℝ) a := by
  rw [oldClockStart,afterClock_positive_sheet m _ _ (outerAfter_capSheet_zero m hm a)]
  fin_cases a <;> norm_num [globalCycleDart_eq_globalDart,globalDart,physicalBoxTraversal,traversalClock]
  all_goals simp only [←firstCut_eq_actual,←lastCut_eq_actual] <;> ring

/-- The actual next incoming portals, with the genuine wrap of the second old arc. -/
theorem outerOld_end_clock (m : ℕ) (hm : 0<m) (a : Fin 4) :
    oldClockEnd m (globalCycleDart m hm a)=
      (![3*width m+9-lastCut m hm,period m+1+firstCut m hm,
        5*width m+25+firstCut m hm,4*width m+13-lastCut m hm] : Fin 4→ℝ) a := by
  have hs : capForIncoming m (sourceSuccessor m (globalCycleDart m hm a)).1
      (sourceSuccessor m (globalCycleDart m hm a)).2=0 := endCapSheet_eq_zero m hm a
  rw [oldClockEnd,beforeClock_positive_sheet m _ _ hs,global_wrapOffset]
  change traversalClock m (physicalBoxTraversal (DoubleTwistSeifertGlobalPortSources.portDart m hm a).1.1
    (DoubleTwistSeifertGlobalPortSources.portDart m hm a).2)
    (actualInverse m (DoubleTwistSeifertGlobalPortSources.portDart m hm a).1.2
      (3*targetRadius m (DoubleTwistSeifertGlobalPortSources.portDart m hm a).1.2/2))+
    (if a=1 then period m else 0)=_
  rw [DoubleTwistSeifertGlobalPortSeparation.portDart_eq_vector]
  fin_cases a <;> norm_num [physicalBoxTraversal,traversalClock]
  all_goals simp only [←firstCut_eq_actual,←lastCut_eq_actual] <;> ring


open DoubleTwistSeifertGlobalPortSources

/-- Literal actual cap on the axis of the frozen physical end chart, at every physical y. -/
theorem endPlaneForward_axis_cap (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ) :
    endPlaneForward m hm a (y,0)=capArc m (portDart m hm a) (portParameter m hm a y) := by
  rw [capArc_portParameter]
  ext j
  fin_cases j <;> simp [endPlaneForward,endClock,portX,endBox,actualCap]

/-- The entire ACTUAL closed cap source, including both endpoints, has the true local graph image. -/
theorem outerCapImage_eq_localCap_image (m : ℕ) (hm : 0<m) (a : Fin 4) :
    outerCapImage m hm a=(fun y=>localCapPoint m hm a y 0) ''
      Icc (-(3*endRadius m hm a/2)) (3*endRadius m hm a/2) := by
  ext q
  constructor
  · rintro ⟨t,ht,hq⟩
    let y:=portDirection m hm a*t
    have hT : |t|≤portalTime m (portDart m hm a).1:=abs_le.mpr ht
    have hp:=mul_le_mul_of_nonneg_left hT (abs_nonneg (portDirection m hm a))
    have hy : |y|≤3*endRadius m hm a/2 := by
      have hs:=portalTime_scaled_abs m (portDart m hm a).1
      rw [abs_mul,abs_of_pos (portalTime_pos m (portDart m hm a).1)] at hs
      change |portDirection m hm a| * portalTime m (portDart m hm a).1=3*endRadius m hm a/2 at hs
      dsimp [y];rw [abs_mul];exact hp.trans hs.le
    refine ⟨y,abs_le.mp hy,?_⟩
    have hinv : portParameter m hm a y=t := by
      change (portDirection m hm a*t)/portDirection m hm a=t
      exact mul_div_cancel_left₀ t (portDirection_ne_zero m hm a)
    calc localCapPoint m hm a y 0=endPlaneForward m hm a (y,0) :=
           (endPlaneForward_localCapPoint m hm a y 0 (by linarith [endRadius_pos m hm a])).symm
         _ =capArc m (portDart m hm a) t := by rw [endPlaneForward_axis_cap,hinv]
         _ =q := hq
  · rintro ⟨y,hy,hq⟩
    have hyabs : |y|≤3*endRadius m hm a/2:=abs_le.mpr hy
    have hparam:=portParameter_mem m hm a y hy
    refine ⟨portParameter m hm a y,hparam,?_⟩
    calc capArc m (portDart m hm a) (portParameter m hm a y)=endPlaneForward m hm a (y,0) :=
           (endPlaneForward_axis_cap m hm a y).symm
         _ =localCapPoint m hm a y 0 :=
           endPlaneForward_localCapPoint m hm a y 0 (by linarith [endRadius_pos m hm a])
         _ =q := hq

/-- Actual whole closed cap graph lies on the literal unrounded outline. -/
theorem localCapPoint_axis_mem_boundary (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
    (hy : |y|≤3*endRadius m hm a/2) : localCapPoint m hm a y 0∈unroundedBoundary m hm := by
  have hb:=abs_le.mp hy
  have hR:=endRadius_le m hm a
  fin_cases a
  · apply edge_mem_boundary m hm 15
    change (localCapPoint m hm 0 y 0) 1∈Icc (-3) (-1) ∧
      (localCapPoint m hm 0 y 0) 0=lRight m hm ((localCapPoint m hm 0 y 0) 1)
    norm_num [localCapPoint]
    constructor <;> linarith [hb.1,hb.2]
  · apply edge_mem_boundary m hm 12
    change (localCapPoint m hm 1 y 0) 1∈Icc (-1) 1 ∧
      (localCapPoint m hm 1 y 0) 0=kLeft m hm ((localCapPoint m hm 1 y 0) 1)
    norm_num [localCapPoint]
    constructor <;> linarith [hb.1,hb.2]
  · apply edge_mem_boundary m hm 14
    change (localCapPoint m hm 2 y 0) 1∈Icc (-3) (-1) ∧
      (localCapPoint m hm 2 y 0) 0=lLeft m hm ((localCapPoint m hm 2 y 0) 1)
    norm_num [localCapPoint]
    constructor <;> linarith [hb.1,hb.2]
  · apply edge_mem_boundary m hm 13
    change (localCapPoint m hm 3 y 0) 1∈Icc (-1) 1 ∧
      (localCapPoint m hm 3 y 0) 0=kRight m hm ((localCapPoint m hm 3 y 0) 1)
    norm_num [localCapPoint]
    constructor <;> linarith [hb.1,hb.2]

/-- None of the eight corner motions alters any point of any actual closed cap. -/
theorem cornerComposition_fixed_cap (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
    (hy : |y|≤3*endRadius m hm a/2) :
    cornerComposition m (localCapPoint m hm a y 0)=localCapPoint m hm a y 0 := by
  have hR:=endRadius_le m hm a
  have hb:=abs_le.mp hy
  have hy' : |y|<1/8 := abs_lt.mpr ⟨by linarith [hb.1],by linarith [hb.2]⟩
  apply cornerComposition_fixed_low_slabs
  fin_cases a
  · apply Or.inr;simpa [localCapPoint] using hy'
  · apply Or.inl;simpa [localCapPoint] using hy'
  · apply Or.inr;simpa [localCapPoint] using hy'
  · apply Or.inl;simpa [localCapPoint] using hy'

/-- Full rounded frontier is the homeomorphic image of the genuine sixteen-piece outline. -/
theorem outerPlanarCarrier_frontier_eq_rounded_outline (m : ℕ) (hm : 0<m) :
    frontier (outerPlanarCarrier m hm)=cornerComposition m ''unroundedBoundary m hm := by
  rw [outerPlanarCarrier,←Homeomorph.image_frontier,unroundedCarrier_frontier]

/-- All four whole actual closed cap images are on the actual rounded carrier frontier. -/
theorem outerCapImage_subset_frontier (m : ℕ) (hm : 0<m) (a : Fin 4) :
    outerCapImage m hm a⊆frontier (outerPlanarCarrier m hm) := by
  rw [outerCapImage_eq_localCap_image,outerPlanarCarrier_frontier_eq_rounded_outline]
  rintro q ⟨y,hy,rfl⟩
  have hyabs : |y|≤3*endRadius m hm a/2:=abs_le.mpr hy
  exact ⟨localCapPoint m hm a y 0,localCapPoint_axis_mem_boundary m hm a y hyabs,
    cornerComposition_fixed_cap m hm a y hyabs⟩


/-- The entire retained first half-sheet has exactly the actual portal-to-one height range. -/
theorem firstSheet_cosine_image (m : ℕ) (hm : 0<m) :
    cosineCoordinate m ''Icc (0:ℝ) (firstCut m hm)=Icc (3*firstR m hm/2) 1 := by
  have hcut:=firstCut_bounds m hm
  have hA : 3*firstR m hm/2∈Icc (0:ℝ) 1 := by
    have hp : 0<firstR m hm:=targetRadius_pos _ _
    have hu : firstR m hm≤1/64:=targetRadius_le _ _
    constructor <;> linarith
  have hb : ∀s∈Icc (0:ℝ) (firstCut m hm),s∈Icc (0:ℝ) 1 := by
    intro s hs;exact ⟨hs.1,by linarith [hs.2,hcut.2]⟩
  have ha : AntitoneOn (cosineCoordinate m) (Icc (0:ℝ) (firstCut m hm)) := by
    intro s hs t ht hst
    rw [cosine_firstCell m hm s (hb s hs),cosine_firstCell m hm t (hb t ht)]
    exact halfCos_strictAntiOn.antitoneOn (hb s hs) (hb t ht) hst
  rw [(cosineCoordinate_smooth m).continuous.continuousOn.image_Icc_of_antitoneOn (by linarith [hcut.1] : (0:ℝ)≤firstCut m hm) ha]
  rw [cosine_first_left_collar m 0 le_rfl]
  change Icc (cosineCoordinate m (firstInverse (3*firstR m hm/2))) 1=Icc (3*firstR m hm/2) 1
  rw [cosine_firstInverse m hm _ hA]

/-- The retained last sheet uses the actual reversed first-half clock, including its endpoint. -/
theorem lastSheet_cosine_image (m : ℕ) (hm : 0<m) :
    cosineCoordinate m ''Icc (lastCut m hm) (2*(m:ℝ))=Icc (3*lastR m hm/2) 1 := by
  have hcut:=lastCut_bounds m hm
  have hA : 3*lastR m hm/2∈Icc (0:ℝ) 1 := by
    have hp : 0<lastR m hm:=targetRadius_pos _ _
    have hu : lastR m hm≤1/64:=targetRadius_le _ _
    constructor <;> linarith
  have hb : ∀s∈Icc (lastCut m hm) (2*(m:ℝ)),s∈Icc (2*(m:ℝ)-1) (2*(m:ℝ)) := by
    intro s hs;exact ⟨by linarith [hs.1,hcut.1],hs.2⟩
  have ha : MonotoneOn (cosineCoordinate m) (Icc (lastCut m hm) (2*(m:ℝ))) := by
    intro s hs t ht hst
    rw [cosine_lastCell m hm s (hb s hs),cosine_lastCell m hm t (hb t ht)]
    apply halfCos_strictAntiOn.antitoneOn
    · exact ⟨by linarith [ht.2],by linarith [(hb t ht).1]⟩
    · exact ⟨by linarith [hs.2],by linarith [(hb s hs).1]⟩
    · linarith
  rw [(cosineCoordinate_smooth m).continuous.continuousOn.image_Icc_of_monotoneOn (by linarith [hcut.2] : lastCut m hm≤2*(m:ℝ)) ha]
  rw [cosine_last_right_collar m (2*(m:ℝ)) le_rfl]
  change Icc (cosineCoordinate m (lastInverse m (3*lastR m hm/2))) 1=Icc (3*lastR m hm/2) 1
  rw [cosine_lastInverse m hm _ hA]

theorem firstSheet_cosine_bounds (m : ℕ) (hm : 0<m) (s : ℝ) (hs : s∈Icc (0:ℝ) (firstCut m hm)) :
    cosineCoordinate m s∈Icc (3*firstR m hm/2) 1 := by
  rw [←firstSheet_cosine_image m hm]
  exact ⟨s,hs,rfl⟩

theorem lastSheet_cosine_bounds (m : ℕ) (hm : 0<m) (s : ℝ) (hs : s∈Icc (lastCut m hm) (2*(m:ℝ))) :
    cosineCoordinate m s∈Icc (3*lastR m hm/2) 1 := by
  rw [←lastSheet_cosine_image m hm]
  exact ⟨s,hs,rfl⟩

theorem firstInverse_cosine_firstSheet (m : ℕ) (hm : 0<m) (s : ℝ)
    (hs : s∈Icc (0:ℝ) (firstCut m hm)) : firstInverse (cosineCoordinate m s)=s := by
  have hcut:=firstCut_bounds m hm
  rw [cosine_firstCell m hm s ⟨hs.1,by linarith [hs.2,hcut.2]⟩]
  exact firstInverse_halfCos s ⟨hs.1,by linarith [hs.2,hcut.2]⟩

theorem lastInverse_cosine_lastSheet (m : ℕ) (hm : 0<m) (s : ℝ)
    (hs : s∈Icc (lastCut m hm) (2*(m:ℝ))) : lastInverse m (cosineCoordinate m s)=s := by
  have hcut:=lastCut_bounds m hm
  rw [cosine_lastCell m hm s ⟨by linarith [hs.1,hcut.1],hs.2⟩,lastInverse,
    firstInverse_halfCos _ ⟨by linarith [hs.2],by linarith [hs.1,hcut.1]⟩]
  ring

/-- Literal first inverse row matches either signed retained first sheet, not an arbitrary clamped inverse. -/
theorem firstSheet_rows (m : ℕ) (hm : 0<m) (s y : ℝ)
    (hs : s∈Icc (0:ℝ) (firstCut m hm)) (hy : |y|=cosineCoordinate m s) :
    kLeft m hm y=1+s ∧lLeft m hm (y-2)=width m+5+s := by
  have hc:=firstSheet_cosine_bounds m hm s hs
  have hp : 0<firstR m hm:=targetRadius_pos _ _
  have hg : gap (firstR m hm) y=cosineCoordinate m s := by
    rw [gap,capGap_outside _ _ hp y (by rw [hy];linarith [hc.1]),hy]
  constructor
  · rw [kLeft,hg,firstInverse_cosine_firstSheet m hm s hs]
  · rw [lLeft,show y-2+2=y by ring,hg,firstInverse_cosine_firstSheet m hm s hs]

/-- Literal last inverse row matches either signed retained last sheet, on its proved actual phase interval. -/
theorem lastSheet_rows (m : ℕ) (hm : 0<m) (s y : ℝ)
    (hs : s∈Icc (lastCut m hm) (2*(m:ℝ))) (hy : |y|=cosineCoordinate m s) :
    kRight m hm y=1+s ∧lRight m hm (y-2)=width m+5+s := by
  have hc:=lastSheet_cosine_bounds m hm s hs
  have hp : 0<lastR m hm:=targetRadius_pos _ _
  have hg : gap (lastR m hm) y=cosineCoordinate m s := by
    rw [gap,capGap_outside _ _ hp y (by rw [hy];linarith [hc.1]),hy]
  constructor
  · rw [kRight,hg,lastInverse_cosine_lastSheet m hm s hs]
  · rw [lRight,show y-2+2=y by ring,hg,lastInverse_cosine_lastSheet m hm s hs]

/-- All corner supports are outside both entire literal twist-box horizontal slabs. -/
theorem cornerComposition_fixed_twistSlabs (m : ℕ) (q : Plane)
    (hq : q 0∈Icc (0:ℝ) (width m) ∨q 0∈Icc (width m+4) (2*width m+4)) :
    cornerComposition m q=q := by
  have hW:=width_ge_two m
  have hf : ∀i : Fin 8,cornerHomeomorph m i q=q := by
    intro i
    apply cornerHomeomorph_fixed
    intro hi
    have hc:=abs_lt.mp (hi 0)
    rcases hq with hq|hq
    · fin_cases i <;> norm_num [cornerPoint,radius] at hc
      all_goals linarith [hq.1,hq.2]
    · fin_cases i <;> norm_num [cornerPoint,radius] at hc
      all_goals linarith [hq.1,hq.2]
  simp only [cornerComposition,Homeomorph.trans_apply,hf]


open DoubleTwistCurve DoubleTwistIntervals DoubleTwistPieceData DoubleTwistProjection

def cornerIncomingEdge : Fin 8→Fin 16 := ![6,4,7,3,11,2,0,1]
def cornerOutgoingEdge : Fin 8→Fin 16 := ![4,9,3,10,2,0,1,5]

/-- Every literal signed polygon corner parameter lies on its actual incident closed outline edge. -/
theorem polygonCorner_mem_boundary (m : ℕ) (hm : 0<m) (i : Fin 8) (t : ℝ) (ht : |t|≤radius) :
    polygonCorner m i t∈unroundedBoundary m hm := by
  have hb:=abs_le.mp ht
  have hW:=width_ge_two m
  by_cases hneg : t≤0
  · apply edge_mem_boundary m hm (cornerIncomingEdge i)
    fin_cases i <;> norm_num [cornerIncomingEdge,unroundedEdge,horizontalEdge,verticalEdge,
      polygonCorner,cornerPoint,runVelocity,abs_of_nonpos hneg,radius] at hb ⊢
    all_goals constructor <;> linarith [hb.1,hb.2]
  · have hpos : 0≤t:=(lt_of_not_ge hneg).le
    apply edge_mem_boundary m hm (cornerOutgoingEdge i)
    fin_cases i <;> norm_num [cornerOutgoingEdge,unroundedEdge,horizontalEdge,verticalEdge,
      polygonCorner,cornerPoint,runVelocity,abs_of_nonneg hpos,radius] at hb ⊢
    all_goals constructor <;> linarith [hb.1,hb.2]

/-- All eight actual complete rounded corner images lie on the whole rounded frontier. -/
theorem roundedCorner_mem_frontier (m : ℕ) (hm : 0<m) (i : Fin 8) (t : ℝ) (ht : |t|≤radius) :
    (fun j : Fin 2=>corner radius (cornerPoint m i) (runVelocity i.castSucc) (runVelocity i.succ) t j.castSucc)
      ∈frontier (outerPlanarCarrier m hm) := by
  rw [outerPlanarCarrier_frontier_eq_rounded_outline]
  exact ⟨polygonCorner m i t,polygonCorner_mem_boundary m hm i t ht,cornerComposition_polygon m i t ht⟩

/-- Literal frozen global raw curve on an actual closed corner source has the proved carrier boundary value. -/
theorem rawProjected_corner_mem_frontier (m : ℕ) (hm : 0<m) (i : Fin 8) (v : ℝ)
    (hv : v∈cornerInterval m i) : rawProjected m v∈frontier (outerPlanarCarrier m hm) := by
  have ht : |v-cornerTime m i|≤radius := by
    apply abs_le.mpr
    constructor <;> have h0:=hv.1 <;> have h1:=hv.2 <;> dsimp [cornerStart,cornerEnd] at h0 h1 <;> linarith
  rw [rawProjected,Function.comp_apply,DoubleTwistPieceEvaluations.rawCurve_eq_cornerCurve m i v hv]
  change (fun j : Fin 2=>corner radius (cornerPoint m i) (runVelocity i.castSucc)
    (runVelocity i.succ) (v-cornerTime m i) j.castSucc)∈frontier (outerPlanarCarrier m hm)
  exact roundedCorner_mem_frontier m hm i _ ht


/-- Literal physical planar strand point; y is a signed cosine height, not a source clock. -/
def physicalSheetPoint (m : ℕ) (p : Fin 2) (s y : ℝ) : Plane :=
  ![physicalTranslation m p 0+s,physicalTranslation m p 1+y]

/-- Any point of the retained first sheet lies on the true first graph edge of its actual box. -/
theorem firstSheetPoint_mem_frontier (m : ℕ) (hm : 0<m) (p : Fin 2) (s y : ℝ)
    (hs : s∈Icc (0:ℝ) (firstCut m hm)) (hy : |y|=cosineCoordinate m s) :
    physicalSheetPoint m p s y∈frontier (outerPlanarCarrier m hm) := by
  have hc:=firstSheet_cosine_bounds m hm s hs
  have rows:=firstSheet_rows m hm s y hs hy
  have hyabs : |y|≤1:=hy.trans_le hc.2
  have hyb:=abs_le.mp hyabs
  have cut:=firstCut_bounds m hm
  have hW:=width_ge_two m
  have hfix : cornerComposition m (physicalSheetPoint m p s y)=physicalSheetPoint m p s y := by
    apply cornerComposition_fixed_twistSlabs
    fin_cases p
    · apply Or.inl
      change 1+s∈Icc (0:ℝ) (width m)
      constructor <;> linarith [hs.1,hs.2,cut.2]
    · apply Or.inr
      change width m+5+s∈Icc (width m+4) (2*width m+4)
      constructor <;> linarith [hs.1,hs.2,cut.2]
  rw [outerPlanarCarrier_frontier_eq_rounded_outline]
  refine ⟨physicalSheetPoint m p s y,?_,hfix⟩
  fin_cases p
  · apply edge_mem_boundary m hm 12
    simpa [physicalSheetPoint,physicalTranslation,unroundedEdge,graphEdge] using And.intro hyb rows.1.symm
  · apply edge_mem_boundary m hm 14
    change -2+y∈Icc (-3:ℝ) (-1) ∧width m+5+s=lLeft m hm (-2+y)
    exact ⟨⟨by linarith [hyb.1],by linarith [hyb.2]⟩,by simpa only [sub_eq_add_neg,add_comm] using rows.2.symm⟩

/-- Any point of the retained last sheet lies on the true last graph edge of its actual box. -/
theorem lastSheetPoint_mem_frontier (m : ℕ) (hm : 0<m) (p : Fin 2) (s y : ℝ)
    (hs : s∈Icc (lastCut m hm) (2*(m:ℝ))) (hy : |y|=cosineCoordinate m s) :
    physicalSheetPoint m p s y∈frontier (outerPlanarCarrier m hm) := by
  have hc:=lastSheet_cosine_bounds m hm s hs
  have rows:=lastSheet_rows m hm s y hs hy
  have hyabs : |y|≤1:=hy.trans_le hc.2
  have hyb:=abs_le.mp hyabs
  have cut:=lastCut_bounds m hm
  have hW:=width_ge_two m
  have hwm : width m=2*(m:ℝ)+2:=rfl
  have hfix : cornerComposition m (physicalSheetPoint m p s y)=physicalSheetPoint m p s y := by
    apply cornerComposition_fixed_twistSlabs
    fin_cases p
    · apply Or.inl
      change 1+s∈Icc (0:ℝ) (width m)
      constructor <;> linarith [hs.1,hs.2,cut.1]
    · apply Or.inr
      change width m+5+s∈Icc (width m+4) (2*width m+4)
      constructor <;> linarith [hs.1,hs.2,cut.1]
  rw [outerPlanarCarrier_frontier_eq_rounded_outline]
  refine ⟨physicalSheetPoint m p s y,?_,hfix⟩
  fin_cases p
  · apply edge_mem_boundary m hm 13
    simpa [physicalSheetPoint,physicalTranslation,unroundedEdge,graphEdge] using And.intro hyb rows.1.symm
  · apply edge_mem_boundary m hm 15
    change -2+y∈Icc (-3:ℝ) (-1) ∧width m+5+s=lRight m hm (-2+y)
    exact ⟨⟨by linarith [hyb.1],by linarith [hyb.2]⟩,by simpa only [sub_eq_add_neg,add_comm] using rows.2.symm⟩

/-- Explicit diagonal support criterion, including points inside the enlarged bookkeeping chamber. -/
theorem cornerHomeomorph_fixed_of_diagonal (m : ℕ) (i : Fin 8) (q : Plane)
    (hq : radius≤|(cornerCoordinates m i q) 0| ∨2*radius≤|(cornerCoordinates m i q) 1|) :
    cornerHomeomorph m i q=q := by
  rw [cornerHomeomorph,Homeomorph.trans_apply,Homeomorph.trans_apply,
    roundedDiagonal_fixed _ hq,Homeomorph.symm_apply_apply]

private theorem affineRun_diagonal_0 (m : ℕ) (i : Fin 8) (t : ℝ) (ht : t∈runInterval m 0) :
    radius≤|(cornerCoordinates m i (fun j : Fin 2=>runAffine m 0 t j.castSucc)) 0| ∨
      2*radius≤|(cornerCoordinates m i (fun j : Fin 2=>runAffine m 0 t j.castSucc)) 1| := by
  have hlo:=ht.1
  have hhi:=ht.2
  have hW:=width_ge_two m
  norm_num [runInterval,runStart,runEnd,cornerStart,cornerEnd,cornerTime,radius,period] at hlo hhi
  by_contra hn
  push Not at hn
  have h0:=abs_lt.mp hn.1
  have h1:=abs_lt.mp hn.2
  fin_cases i <;> norm_num [cornerCoordinates,cornerPoint,runVelocity,runAffine,radius,period] at h0 h1
  all_goals linarith [h0.1,h0.2,h1.1,h1.2]

private theorem affineRun_diagonal_1 (m : ℕ) (i : Fin 8) (t : ℝ) (ht : t∈runInterval m 1) :
    radius≤|(cornerCoordinates m i (fun j : Fin 2=>runAffine m 1 t j.castSucc)) 0| ∨
      2*radius≤|(cornerCoordinates m i (fun j : Fin 2=>runAffine m 1 t j.castSucc)) 1| := by
  have hlo:=ht.1
  have hhi:=ht.2
  have hW:=width_ge_two m
  norm_num [runInterval,runStart,runEnd,cornerStart,cornerEnd,cornerTime,radius,period] at hlo hhi
  by_contra hn
  push Not at hn
  have h0:=abs_lt.mp hn.1
  have h1:=abs_lt.mp hn.2
  fin_cases i <;> norm_num [cornerCoordinates,cornerPoint,runVelocity,runAffine,radius,period] at h0 h1
  all_goals linarith [h0.1,h0.2,h1.1,h1.2]

private theorem affineRun_diagonal_2 (m : ℕ) (i : Fin 8) (t : ℝ) (ht : t∈runInterval m 2) :
    radius≤|(cornerCoordinates m i (fun j : Fin 2=>runAffine m 2 t j.castSucc)) 0| ∨
      2*radius≤|(cornerCoordinates m i (fun j : Fin 2=>runAffine m 2 t j.castSucc)) 1| := by
  have hlo:=ht.1
  have hhi:=ht.2
  have hW:=width_ge_two m
  norm_num [runInterval,runStart,runEnd,cornerStart,cornerEnd,cornerTime,radius,period] at hlo hhi
  by_contra hn
  push Not at hn
  have h0:=abs_lt.mp hn.1
  have h1:=abs_lt.mp hn.2
  fin_cases i <;> norm_num [cornerCoordinates,cornerPoint,runVelocity,runAffine,radius,period] at h0 h1
  all_goals linarith [h0.1,h0.2,h1.1,h1.2]

private theorem affineRun_diagonal_3 (m : ℕ) (i : Fin 8) (t : ℝ) (ht : t∈runInterval m 3) :
    radius≤|(cornerCoordinates m i (fun j : Fin 2=>runAffine m 3 t j.castSucc)) 0| ∨
      2*radius≤|(cornerCoordinates m i (fun j : Fin 2=>runAffine m 3 t j.castSucc)) 1| := by
  have hlo:=ht.1
  have hhi:=ht.2
  have hW:=width_ge_two m
  norm_num [runInterval,runStart,runEnd,cornerStart,cornerEnd,cornerTime,radius,period] at hlo hhi
  by_contra hn
  push Not at hn
  have h0:=abs_lt.mp hn.1
  have h1:=abs_lt.mp hn.2
  fin_cases i <;> norm_num [cornerCoordinates,cornerPoint,runVelocity,runAffine,radius,period] at h0 h1
  all_goals linarith [h0.1,h0.2,h1.1,h1.2]

private theorem affineRun_diagonal_4 (m : ℕ) (i : Fin 8) (t : ℝ) (ht : t∈runInterval m 4) :
    radius≤|(cornerCoordinates m i (fun j : Fin 2=>runAffine m 4 t j.castSucc)) 0| ∨
      2*radius≤|(cornerCoordinates m i (fun j : Fin 2=>runAffine m 4 t j.castSucc)) 1| := by
  have hlo:=ht.1
  have hhi:=ht.2
  have hW:=width_ge_two m
  norm_num [runInterval,runStart,runEnd,cornerStart,cornerEnd,cornerTime,radius,period] at hlo hhi
  by_contra hn
  push Not at hn
  have h0:=abs_lt.mp hn.1
  have h1:=abs_lt.mp hn.2
  fin_cases i <;> norm_num [cornerCoordinates,cornerPoint,runVelocity,runAffine,radius,period] at h0 h1
  all_goals linarith [h0.1,h0.2,h1.1,h1.2]

private theorem affineRun_diagonal_5 (m : ℕ) (i : Fin 8) (t : ℝ) (ht : t∈runInterval m 5) :
    radius≤|(cornerCoordinates m i (fun j : Fin 2=>runAffine m 5 t j.castSucc)) 0| ∨
      2*radius≤|(cornerCoordinates m i (fun j : Fin 2=>runAffine m 5 t j.castSucc)) 1| := by
  have hlo:=ht.1
  have hhi:=ht.2
  have hW:=width_ge_two m
  norm_num [runInterval,runStart,runEnd,cornerStart,cornerEnd,cornerTime,radius,period] at hlo hhi
  by_contra hn
  push Not at hn
  have h0:=abs_lt.mp hn.1
  have h1:=abs_lt.mp hn.2
  fin_cases i <;> norm_num [cornerCoordinates,cornerPoint,runVelocity,runAffine,radius,period] at h0 h1
  all_goals linarith [h0.1,h0.2,h1.1,h1.2]

private theorem affineRun_diagonal_6 (m : ℕ) (i : Fin 8) (t : ℝ) (ht : t∈runInterval m 6) :
    radius≤|(cornerCoordinates m i (fun j : Fin 2=>runAffine m 6 t j.castSucc)) 0| ∨
      2*radius≤|(cornerCoordinates m i (fun j : Fin 2=>runAffine m 6 t j.castSucc)) 1| := by
  have hlo:=ht.1
  have hhi:=ht.2
  have hW:=width_ge_two m
  norm_num [runInterval,runStart,runEnd,cornerStart,cornerEnd,cornerTime,radius,period] at hlo hhi
  by_contra hn
  push Not at hn
  have h0:=abs_lt.mp hn.1
  have h1:=abs_lt.mp hn.2
  fin_cases i <;> norm_num [cornerCoordinates,cornerPoint,runVelocity,runAffine,radius,period] at h0 h1
  all_goals linarith [h0.1,h0.2,h1.1,h1.2]

private theorem affineRun_diagonal_7 (m : ℕ) (i : Fin 8) (t : ℝ) (ht : t∈runInterval m 7) :
    radius≤|(cornerCoordinates m i (fun j : Fin 2=>runAffine m 7 t j.castSucc)) 0| ∨
      2*radius≤|(cornerCoordinates m i (fun j : Fin 2=>runAffine m 7 t j.castSucc)) 1| := by
  have hlo:=ht.1
  have hhi:=ht.2
  have hW:=width_ge_two m
  norm_num [runInterval,runStart,runEnd,cornerStart,cornerEnd,cornerTime,radius,period] at hlo hhi
  by_contra hn
  push Not at hn
  have h0:=abs_lt.mp hn.1
  have h1:=abs_lt.mp hn.2
  fin_cases i <;> norm_num [cornerCoordinates,cornerPoint,runVelocity,runAffine,radius,period] at h0 h1
  all_goals linarith [h0.1,h0.2,h1.1,h1.2]

private theorem affineRun_diagonal_8 (m : ℕ) (i : Fin 8) (t : ℝ) (ht : t∈runInterval m 8) :
    radius≤|(cornerCoordinates m i (fun j : Fin 2=>runAffine m 8 t j.castSucc)) 0| ∨
      2*radius≤|(cornerCoordinates m i (fun j : Fin 2=>runAffine m 8 t j.castSucc)) 1| := by
  have hlo:=ht.1
  have hhi:=ht.2
  have hW:=width_ge_two m
  norm_num [runInterval,runStart,runEnd,cornerStart,cornerEnd,cornerTime,radius,period] at hlo hhi
  by_contra hn
  push Not at hn
  have h0:=abs_lt.mp hn.1
  have h1:=abs_lt.mp hn.2
  fin_cases i <;> norm_num [cornerCoordinates,cornerPoint,runVelocity,runAffine,radius,period] at h0 h1
  all_goals linarith [h0.1,h0.2,h1.1,h1.2]

/-- Actual closed affine run intervals avoid every genuine diagonal shear support, including the endpoints. -/
theorem cornerComposition_fixed_affineRun (m : ℕ) (r : Fin 9) (t : ℝ) (ht : t∈runInterval m r) :
    cornerComposition m (fun j : Fin 2=>runAffine m r t j.castSucc)=(fun j : Fin 2=>runAffine m r t j.castSucc) := by
  have hf : ∀i : Fin 8,cornerHomeomorph m i (fun j : Fin 2=>runAffine m r t j.castSucc)=
      (fun j : Fin 2=>runAffine m r t j.castSucc) := by
    intro i
    apply cornerHomeomorph_fixed_of_diagonal
    fin_cases r
    · exact affineRun_diagonal_0 m i t ht
    · exact affineRun_diagonal_1 m i t ht
    · exact affineRun_diagonal_2 m i t ht
    · exact affineRun_diagonal_3 m i t ht
    · exact affineRun_diagonal_4 m i t ht
    · exact affineRun_diagonal_5 m i t ht
    · exact affineRun_diagonal_6 m i t ht
    · exact affineRun_diagonal_7 m i t ht
    · exact affineRun_diagonal_8 m i t ht
  simp only [cornerComposition,Homeomorph.trans_apply,hf]


/-- Literal clock windows of the retained outer source, including the two seam representatives. -/
def outerSelectedClockInterval (m : ℕ) (hm : 0<m) : Fin 5→Set ℝ :=
  ![Icc (1+lastCut m hm) (3*width m+9-lastCut m hm),
    Icc (5*width m+25+lastCut m hm) (period m),Icc 0 (1+firstCut m hm),
    Icc (4*width m+13-firstCut m hm) (5*width m+25+firstCut m hm),
    Icc (3*width m+9-firstCut m hm) (4*width m+13-lastCut m hm)]

def outerSelectedClockSet (m : ℕ) (hm : 0<m) : Set ℝ := ⋃i,outerSelectedClockInterval m hm i

/-- Actual affine old source reparametrization has exactly its closed original-clock image. -/
theorem outerOldImage_eq_clock_image (m : ℕ) (hm : 0<m) (a : Fin 4) :
    outerOldImage m hm a=clockCurve m ''Icc (oldClockStart m (globalCycleDart m hm a))
      (oldClockEnd m (globalCycleDart m hm a)) := by
  change (clockCurve m∘oldClock m (globalCycleDart m hm a)) ''Icc (0:ℝ) 1=_
  calc (clockCurve m∘oldClock m (globalCycleDart m hm a)) ''Icc (0:ℝ) 1=
      clockCurve m ''(oldClock m (globalCycleDart m hm a) ''Icc (0:ℝ) 1) := by
        simpa only [Function.comp_def] using
          (Set.image_image (clockCurve m) (oldClock m (globalCycleDart m hm a)) (Icc (0:ℝ) 1)).symm
       _ =_ := by rw [oldClock_closed_image]

private theorem periodic_image_wrapped (f : ℝ→Plane) (P u v : ℝ) (hper : Function.Periodic f P)
    (hu : u≤P) (hv : 0≤v) : f ''Icc u (P+v)=(f ''Icc u P)∪(f ''Icc 0 v) := by
  ext q
  constructor
  · rintro ⟨x,hx,rfl⟩
    by_cases hxp : x≤P
    · exact Or.inl ⟨x,⟨hx.1,hxp⟩,rfl⟩
    · exact Or.inr ⟨x-P,⟨by linarith,by linarith [hx.2]⟩,hper.sub_eq x⟩
  · intro hq
    rcases hq with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
    · exact ⟨x,⟨hx.1,by linarith [hx.2]⟩,rfl⟩
    · exact ⟨x+P,⟨by linarith [hx.1],by linarith [hx.2]⟩,hper x⟩

private theorem outerOldImage_zero (m : ℕ) (hm : 0<m) :
    outerOldImage m hm 0=clockCurve m ''outerSelectedClockInterval m hm 0 := by
  rw [outerOldImage_eq_clock_image,outerOld_start_clock,outerOld_end_clock]
  rfl
private theorem outerOldImage_two (m : ℕ) (hm : 0<m) :
    outerOldImage m hm 2=clockCurve m ''outerSelectedClockInterval m hm 3 := by
  rw [outerOldImage_eq_clock_image,outerOld_start_clock,outerOld_end_clock]
  rfl
private theorem outerOldImage_three (m : ℕ) (hm : 0<m) :
    outerOldImage m hm 3=clockCurve m ''outerSelectedClockInterval m hm 4 := by
  rw [outerOldImage_eq_clock_image,outerOld_start_clock,outerOld_end_clock]
  rfl
private theorem outerOldImage_one (m : ℕ) (hm : 0<m) :
    outerOldImage m hm 1=(clockCurve m ''outerSelectedClockInterval m hm 1)∪
      (clockCurve m ''outerSelectedClockInterval m hm 2) := by
  rw [outerOldImage_eq_clock_image,outerOld_start_clock,outerOld_end_clock]
  change clockCurve m ''Icc (5*width m+25+lastCut m hm) (period m+1+firstCut m hm)=_
  rw [show period m+1+firstCut m hm=period m+(1+firstCut m hm) by ring]
  apply periodic_image_wrapped (clockCurve m) _ _ _ (clockCurve_periodic m)
  · have hcut:=lastCut_bounds m hm
    have hW:=width_ge_two m
    have hwm : width m=2*(m:ℝ)+2:=rfl
    change 5*width m+25+lastCut m hm≤8*width m+50
    linarith [hcut.2]
  · have hcut:=firstCut_bounds m hm
    linarith [hcut.1]

/-- ALL4 actual closed old sources are the literal five retained clock windows; no geometry is assumed. -/
theorem outerOldUnion_eq_clock_selected (m : ℕ) (hm : 0<m) :
    (⋃a,outerOldImage m hm a)=⋃i,clockCurve m ''outerSelectedClockInterval m hm i := by
  ext q
  constructor
  · intro hq
    obtain ⟨a,ha⟩:=Set.mem_iUnion.mp hq
    fin_cases a
    · change q∈outerOldImage m hm (0:Fin 4) at ha
      rw [outerOldImage_zero m hm] at ha
      exact Set.mem_iUnion.mpr ⟨0,ha⟩
    · change q∈outerOldImage m hm (1:Fin 4) at ha
      rw [outerOldImage_one m hm] at ha
      rcases ha with ha|ha
      · exact Set.mem_iUnion.mpr ⟨1,ha⟩
      · exact Set.mem_iUnion.mpr ⟨2,ha⟩
    · change q∈outerOldImage m hm (2:Fin 4) at ha
      rw [outerOldImage_two m hm] at ha
      exact Set.mem_iUnion.mpr ⟨3,ha⟩
    · change q∈outerOldImage m hm (3:Fin 4) at ha
      rw [outerOldImage_three m hm] at ha
      exact Set.mem_iUnion.mpr ⟨4,ha⟩
  · intro hq
    obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hq
    fin_cases i
    · apply Set.mem_iUnion.mpr;refine ⟨0,?_⟩
      rw [outerOldImage_zero];exact hi
    · apply Set.mem_iUnion.mpr;refine ⟨1,?_⟩
      rw [outerOldImage_one];exact Or.inl hi
    · apply Set.mem_iUnion.mpr;refine ⟨1,?_⟩
      rw [outerOldImage_one];exact Or.inr hi
    · apply Set.mem_iUnion.mpr;refine ⟨2,?_⟩
      rw [outerOldImage_two];exact hi
    · apply Set.mem_iUnion.mpr;refine ⟨3,?_⟩
      rw [outerOldImage_three];exact hi

theorem outerSelectedClockInterval_subset (m : ℕ) (hm : 0<m) (i : Fin 5) :
    outerSelectedClockInterval m hm i⊆Icc (0:ℝ) (period m) := by
  intro v hv
  have hF:=firstCut_bounds m hm
  have hL:=lastCut_bounds m hm
  have hW:=width_ge_two m
  have hwm : width m=2*(m:ℝ)+2:=rfl
  have hP : period m=8*width m+50:=rfl
  fin_cases i <;> norm_num [outerSelectedClockInterval] at hv
  all_goals constructor <;> linarith [hv.1,hv.2,hF.1,hF.2,hL.1,hL.2]

/-- The seam endpoint is proved by the frozen actual seam, not discarded by a half-open convention. -/
theorem clockCurve_eq_raw_Icc (m : ℕ) (v : ℝ) (hv : v∈Icc (0:ℝ) (period m)) :
    clockCurve m v=rawProjected m v := by
  rcases lt_or_eq_of_le hv.2 with hl|he
  · exact clockCurve_eq_raw_Ico m v ⟨hv.1,hl⟩
  · subst v
    have hc : clockCurve m (period m)=clockCurve m 0 := by simpa only [zero_add] using clockCurve_periodic m 0
    have hr : rawProjected m (period m)=rawProjected m 0 := by
      simpa only [zero_add] using rawProjected_seam m 0 (by exact ⟨neg_neg_of_pos radius_pos,radius_pos⟩)
    exact hc.trans ((clockCurve_eq_raw_Ico m 0 ⟨le_rfl,period_pos m⟩).trans hr.symm)

/-- Exact whole old range as an actual raw curve image, with both closed seam endpoints. -/
theorem outerOldUnion_eq_raw_selected (m : ℕ) (hm : 0<m) :
    (⋃a,outerOldImage m hm a)=rawProjected m ''outerSelectedClockSet m hm := by
  rw [outerOldUnion_eq_clock_selected]
  ext q
  constructor
  · intro hq
    obtain ⟨i,v,hv,he⟩:=Set.mem_iUnion.mp hq
    refine ⟨v,Set.mem_iUnion.mpr ⟨i,hv⟩,?_⟩
    exact (clockCurve_eq_raw_Icc m v (outerSelectedClockInterval_subset m hm i hv)).symm.trans he
  · rintro ⟨v,hv,he⟩
    obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hv
    exact Set.mem_iUnion.mpr ⟨i,v,hi,(clockCurve_eq_raw_Icc m v (outerSelectedClockInterval_subset m hm i hi)).trans he⟩

/-- Whole genuine outer Circle source range: actual retained raw-clock curve plus actual closed caps. -/
theorem outerCircle_range_eq_raw_selected_caps (m : ℕ) (hm : 0<m) :
    range (actualSeifertCircle m hm none)=
      (rawProjected m ''outerSelectedClockSet m hm)∪(⋃a,outerCapImage m hm a) := by
  rw [outerCircle_range_eq_four_pieces,outerOldUnion_eq_raw_selected]


def cornerOuterWindowIndex : Fin 8→Fin 5 := ![0,0,3,3,1,1,1,1]

/-- All eight true closed corner source intervals belong to the genuine retained old clocks. -/
theorem cornerInterval_subset_selected (m : ℕ) (hm : 0<m) (i : Fin 8) :
    cornerInterval m i⊆outerSelectedClockInterval m hm (cornerOuterWindowIndex i) := by
  intro v hv
  have hF:=firstCut_bounds m hm
  have hL:=lastCut_bounds m hm
  have hW:=width_ge_two m
  have hwm : width m=2*(m:ℝ)+2:=rfl
  fin_cases i <;> norm_num [cornerInterval,cornerStart,cornerEnd,cornerTime,radius,
    cornerOuterWindowIndex,outerSelectedClockInterval,period] at hv ⊢
  all_goals constructor <;> linarith [hv.1,hv.2,hF.1,hF.2,hL.1,hL.2]

/-- These are literal original outer Circle points, not arbitrary rounded arcs in a proposed carrier. -/
theorem rawProjected_corner_mem_actualCircle (m : ℕ) (hm : 0<m) (i : Fin 8) (v : ℝ)
    (hv : v∈cornerInterval m i) : rawProjected m v∈range (actualSeifertCircle m hm none) := by
  rw [outerCircle_range_eq_raw_selected_caps]
  exact Or.inl ⟨v,Set.mem_iUnion.mpr ⟨cornerOuterWindowIndex i,cornerInterval_subset_selected m hm i hv⟩,rfl⟩

/-- Whole ordered corner motion sends each actual polygon clock to the SAME actual outer Circle. -/
theorem cornerComposition_polygon_mem_actualCircle (m : ℕ) (hm : 0<m) (i : Fin 8) (t : ℝ)
    (ht : |t|≤radius) : cornerComposition m (polygonCorner m i t)∈range (actualSeifertCircle m hm none) := by
  have hb:=abs_le.mp ht
  have hv : cornerTime m i+t∈cornerInterval m i := by
    change cornerTime m i-radius≤cornerTime m i+t ∧cornerTime m i+t≤cornerTime m i+radius
    constructor <;> linarith [hb.1,hb.2]
  have hr:=DoubleTwistPieceEvaluations.rawCurve_eq_cornerCurve m i (cornerTime m i+t) hv
  have he : rawProjected m (cornerTime m i+t)=cornerComposition m (polygonCorner m i t) := by
    rw [rawProjected,Function.comp_apply,hr]
    change (fun j : Fin 2=>corner radius (cornerPoint m i) (runVelocity i.castSucc) (runVelocity i.succ)
      (cornerTime m i+t-cornerTime m i) j.castSucc)=_
    rw [show cornerTime m i+t-cornerTime m i=t by ring]
    exact (cornerComposition_polygon m i t ht).symm
  exact he ▸ rawProjected_corner_mem_actualCircle m hm i (cornerTime m i+t) hv

/-- Literal raw projected formulas on the three horizontal twist-carrying runs. -/
theorem runProjection_zero (m : ℕ) (t : ℝ) :
    (fun j : Fin 2=>runPoint m 0 t j.castSucc)=![t,cosineCoordinate m (t-1)] := by
  ext j;fin_cases j <;> simp [runPoint,runAffine,runCorrection,correction,strand,straight,strandSign,cosineCoordinate]

theorem runProjection_two (m : ℕ) (t : ℝ) :
    (fun j : Fin 2=>runPoint m 2 t j.castSucc)=
      ![4*width m+14-t,cosineCoordinate m (3*width m+9-t)-cosineCoordinate m (4*width m+13-t)-1] := by
  ext j;fin_cases j
  · simp [runPoint,runAffine,runCorrection,correction,strand,straight,strandSign,cosineCoordinate]
  · simp [runPoint,runAffine,runCorrection,correction,strand,straight,strandSign,cosineCoordinate];ring

theorem runProjection_four (m : ℕ) (t : ℝ) :
    (fun j : Fin 2=>runPoint m 4 t j.castSucc)=![t-4*width m-20,-2-cosineCoordinate m (t-5*width m-25)] := by
  ext j;fin_cases j
  · simp [runPoint,runAffine,runCorrection,correction,strand,straight,strandSign,cosineCoordinate]
  · simp [runPoint,runAffine,runCorrection,correction,strand,straight,strandSign,cosineCoordinate];ring



private theorem selectedBoxRemainder_0 (m : ℕ) (hm : 0<m) (s : ℝ)
    (hs : s∈Icc (0:ℝ) (2*(m:ℝ))) (hv : traversalClock m 0 s∈outerSelectedClockSet m hm) :
    s≤firstCut m hm ∨lastCut m hm≤s := by
  obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hv
  have hF:=firstCut_bounds m hm
  have hL:=lastCut_bounds m hm
  have hW:=width_ge_two m
  have hwm : width m=2*(m:ℝ)+2:=rfl
  fin_cases i <;> norm_num [outerSelectedClockInterval,traversalClock,period] at hi
  all_goals first | (left;linarith [hi.1,hi.2,hs.1,hs.2,hF.1,hF.2,hL.1,hL.2]) |
    (right;linarith [hi.1,hi.2,hs.1,hs.2,hF.1,hF.2,hL.1,hL.2])

private theorem selectedBoxRemainder_1 (m : ℕ) (hm : 0<m) (s : ℝ)
    (hs : s∈Icc (0:ℝ) (2*(m:ℝ))) (hv : traversalClock m 1 s∈outerSelectedClockSet m hm) :
    s≤firstCut m hm ∨lastCut m hm≤s := by
  obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hv
  have hF:=firstCut_bounds m hm
  have hL:=lastCut_bounds m hm
  have hW:=width_ge_two m
  have hwm : width m=2*(m:ℝ)+2:=rfl
  fin_cases i <;> norm_num [outerSelectedClockInterval,traversalClock,period] at hi
  all_goals first | (left;linarith [hi.1,hi.2,hs.1,hs.2,hF.1,hF.2,hL.1,hL.2]) |
    (right;linarith [hi.1,hi.2,hs.1,hs.2,hF.1,hF.2,hL.1,hL.2])

private theorem selectedBoxRemainder_2 (m : ℕ) (hm : 0<m) (s : ℝ)
    (hs : s∈Icc (0:ℝ) (2*(m:ℝ))) (hv : traversalClock m 2 s∈outerSelectedClockSet m hm) :
    s≤firstCut m hm ∨lastCut m hm≤s := by
  obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hv
  have hF:=firstCut_bounds m hm
  have hL:=lastCut_bounds m hm
  have hW:=width_ge_two m
  have hwm : width m=2*(m:ℝ)+2:=rfl
  fin_cases i <;> norm_num [outerSelectedClockInterval,traversalClock,period] at hi
  all_goals first | (left;linarith [hi.1,hi.2,hs.1,hs.2,hF.1,hF.2,hL.1,hL.2]) |
    (right;linarith [hi.1,hi.2,hs.1,hs.2,hF.1,hF.2,hL.1,hL.2])

private theorem selectedBoxRemainder_3 (m : ℕ) (hm : 0<m) (s : ℝ)
    (hs : s∈Icc (0:ℝ) (2*(m:ℝ))) (hv : traversalClock m 3 s∈outerSelectedClockSet m hm) :
    s≤firstCut m hm ∨lastCut m hm≤s := by
  obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hv
  have hF:=firstCut_bounds m hm
  have hL:=lastCut_bounds m hm
  have hW:=width_ge_two m
  have hwm : width m=2*(m:ℝ)+2:=rfl
  fin_cases i <;> norm_num [outerSelectedClockInterval,traversalClock,period] at hi
  all_goals first | (left;linarith [hi.1,hi.2,hs.1,hs.2,hF.1,hF.2,hL.1,hL.2]) |
    (right;linarith [hi.1,hi.2,hs.1,hs.2,hF.1,hF.2,hL.1,hL.2])

/-- Actual original outer windows exclude every internal box phase; arithmetic supplier, not a geometry certificate. -/
theorem selectedClock_box_phase_remainder (m : ℕ) (hm : 0<m) (b : Fin 4) (s : ℝ)
    (hs : s∈Icc (0:ℝ) (2*(m:ℝ))) (hv : traversalClock m b s∈outerSelectedClockSet m hm) :
    s≤firstCut m hm ∨lastCut m hm≤s := by
  fin_cases b
  · exact selectedBoxRemainder_0 m hm s hs hv
  · exact selectedBoxRemainder_1 m hm s hs hv
  · exact selectedBoxRemainder_2 m hm s hs hv
  · exact selectedBoxRemainder_3 m hm s hs hv

/-- Exact elementary source inequalities for the straight remnants of the nine literal runs. -/
def affineRunGate (m : ℕ) (r : Fin 9) (t : ℝ) : Prop :=
  (![t≤1 ∨width m-1≤t,True,
    4*width m+13≤t ∨(3*width m+9≤t ∧t≤3*width m+15) ∨t≤2*width m+11,
    True,t≤5*width m+25 ∨6*width m+23≤t,True,True,True,True] : Fin 9→Prop) r

/-- ALL straight remnants lie on their actual closed incident outline edges. -/
theorem affineRunGate_mem_boundary (m : ℕ) (hm : 0<m) (r : Fin 9) (t : ℝ)
    (ht : t∈runInterval m r) (hg : affineRunGate m r t) :
    (fun j : Fin 2=>runAffine m r t j.castSucc)∈unroundedBoundary m hm := by
  have hlo:=ht.1
  have hhi:=ht.2
  have hW:=width_ge_two m
  fin_cases r
  · norm_num [runStart,runEnd,cornerStart,cornerEnd,cornerTime,radius,period] at hlo hhi
    change t≤1 ∨width m-1≤t at hg
    rcases hg with h0|h1
    · apply edge_mem_boundary m hm 5
      norm_num [unroundedEdge,horizontalEdge,verticalEdge,runAffine] 
      constructor <;> linarith [hlo,hhi,h0]
    · apply edge_mem_boundary m hm 6
      norm_num [unroundedEdge,horizontalEdge,verticalEdge,runAffine] 
      constructor <;> linarith [hlo,hhi,h1]
  · norm_num [runStart,runEnd,cornerStart,cornerEnd,cornerTime,radius,period] at hlo hhi
    apply edge_mem_boundary m hm 4
    norm_num [unroundedEdge,horizontalEdge,verticalEdge,runAffine,period]
    constructor <;> linarith [hlo,hhi]
  · norm_num [runStart,runEnd,cornerStart,cornerEnd,cornerTime,radius,period] at hlo hhi
    change 4*width m+13≤t ∨(3*width m+9≤t ∧t≤3*width m+15) ∨t≤2*width m+11 at hg
    rcases hg with h0|h1|h2
    · apply edge_mem_boundary m hm 7
      norm_num [unroundedEdge,horizontalEdge,verticalEdge,runAffine] 
      constructor <;> linarith [hlo,hhi,h0]
    · apply edge_mem_boundary m hm 8
      norm_num [unroundedEdge,horizontalEdge,verticalEdge,runAffine] 
      constructor <;> linarith [hlo,hhi,h1.1,h1.2]
    · apply edge_mem_boundary m hm 9
      norm_num [unroundedEdge,horizontalEdge,verticalEdge,runAffine] 
      constructor <;> linarith [hlo,hhi,h2]
  · norm_num [runStart,runEnd,cornerStart,cornerEnd,cornerTime,radius,period] at hlo hhi
    apply edge_mem_boundary m hm 3
    norm_num [unroundedEdge,horizontalEdge,verticalEdge,runAffine,period]
    constructor <;> linarith [hlo,hhi]
  · norm_num [runStart,runEnd,cornerStart,cornerEnd,cornerTime,radius,period] at hlo hhi
    change t≤5*width m+25 ∨6*width m+23≤t at hg
    rcases hg with h0|h1
    · apply edge_mem_boundary m hm 10
      norm_num [unroundedEdge,horizontalEdge,verticalEdge,runAffine] 
      constructor <;> linarith [hlo,hhi,h0]
    · apply edge_mem_boundary m hm 11
      norm_num [unroundedEdge,horizontalEdge,verticalEdge,runAffine] 
      constructor <;> linarith [hlo,hhi,h1]
  · norm_num [runStart,runEnd,cornerStart,cornerEnd,cornerTime,radius,period] at hlo hhi
    apply edge_mem_boundary m hm 2
    norm_num [unroundedEdge,horizontalEdge,verticalEdge,runAffine,period]
    constructor <;> linarith [hlo,hhi]
  · norm_num [runStart,runEnd,cornerStart,cornerEnd,cornerTime,radius,period] at hlo hhi
    apply edge_mem_boundary m hm 0
    norm_num [unroundedEdge,horizontalEdge,verticalEdge,runAffine,period]
    constructor <;> linarith [hlo,hhi]
  · norm_num [runStart,runEnd,cornerStart,cornerEnd,cornerTime,radius,period] at hlo hhi
    apply edge_mem_boundary m hm 1
    norm_num [unroundedEdge,horizontalEdge,verticalEdge,runAffine,period]
    constructor <;> linarith [hlo,hhi]
  · norm_num [runStart,runEnd,cornerStart,cornerEnd,cornerTime,radius,period] at hlo hhi
    apply edge_mem_boundary m hm 5
    norm_num [unroundedEdge,horizontalEdge,verticalEdge,runAffine,period]
    constructor <;> linarith [hlo,hhi]

/-- Real elementary gate and true source bounds imply the affine point is on the rounded frontier. -/
theorem affineRunGate_mem_frontier (m : ℕ) (hm : 0<m) (r : Fin 9) (t : ℝ)
    (ht : t∈runInterval m r) (hg : affineRunGate m r t) :
    (fun j : Fin 2=>runAffine m r t j.castSucc)∈frontier (outerPlanarCarrier m hm) := by
  rw [outerPlanarCarrier_frontier_eq_rounded_outline]
  exact ⟨(fun j : Fin 2=>runAffine m r t j.castSucc),affineRunGate_mem_boundary m hm r t ht hg,
    cornerComposition_fixed_affineRun m r t ht⟩


/-- The literal elementary straight-remnant inequalities force every active twist correction to vanish. -/
theorem runPoint_eq_affine_of_gate (m : ℕ) (r : Fin 9) (t : ℝ) (hg : affineRunGate m r t) :
    runPoint m r t=runAffine m r t := by
  rw [runPoint]
  suffices hz : runCorrection m t r=0 by rw [hz,add_zero]
  have hwm : width m=2*(m:ℝ)+2:=rfl
  fin_cases r
  · change correction m 0 (t-1)=0
    apply correction_zero_collar
    rcases hg with h|h
    · left;linarith
    · right;linarith
  · simp [runCorrection]
  · change correction m 0 (3*width m+9-t)+correction m 1 (4*width m+13-t)=0
    have ha : 3*width m+9-t≤0 ∨2*(m:ℝ)≤3*width m+9-t := by
      rcases hg with h|h|h
      · left;linarith
      · left;linarith [h.1]
      · right;linarith
    have hb : 4*width m+13-t≤0 ∨2*(m:ℝ)≤4*width m+13-t := by
      rcases hg with h|h|h
      · left;linarith
      · right;linarith [h.2]
      · right;linarith
    rw [correction_zero_collar m 0 _ ha,correction_zero_collar m 1 _ hb,add_zero]
  · simp [runCorrection]
  · change correction m 1 (t-5*width m-25)=0
    apply correction_zero_collar
    rcases hg with h|h
    · left;linarith
    · right;linarith
  · simp [runCorrection]
  · simp [runCorrection]
  · simp [runCorrection]
  · simp [runCorrection]

/-- Actual closed source evaluation and proved support exclusion give the straight remnant boundary value. -/
theorem rawProjected_run_gate_mem_frontier (m : ℕ) (hm : 0<m) (r : Fin 9) (t : ℝ)
    (ht : t∈runInterval m r) (hg : affineRunGate m r t) :
    rawProjected m t∈frontier (outerPlanarCarrier m hm) := by
  rw [rawProjected,Function.comp_apply,DoubleTwistPieceEvaluations.rawCurve_eq_runPoint m r t ht,
    runPoint_eq_affine_of_gate m r t hg]
  exact affineRunGate_mem_frontier m hm r t ht hg

/-- Literal frozen actual box-source formula in the explicitly separated raw planar coordinates. -/
theorem rawProjected_traversal_eq_physicalSheetPoint (m : ℕ) (p j : Fin 2) (s : ℝ)
    (hs : s∈Icc (0:ℝ) (2*(m:ℝ))) :
    rawProjected m (traversalClock m (physicalBoxTraversal p j) s)=
      physicalSheetPoint m p s (strandSign j*cosineCoordinate m s) := by
  have hwm : width m=2*(m:ℝ)+2:=rfl
  have hb:=traversalClock_mem_box m (physicalBoxTraversal p j) s
    (show s∈Icc (-1:ℝ) (width m-1) from ⟨by linarith [hs.1],by linarith [hs.2]⟩)
  rw [rawProjected,Function.comp_apply,DoubleTwistEmbedding.rawCurve_box_source m _ _ hb,
    traversalClock_parameter,physicalBoxTraversal_translation,physicalBoxTraversal_label]
  ext a;fin_cases a <;> rfl

/-- An actual original retained box phase gives a boundary point on its proved true first or last row. -/
theorem rawProjected_box_clock_mem_frontier (m : ℕ) (hm : 0<m) (p j : Fin 2) (s : ℝ)
    (hs : s∈Icc (0:ℝ) (2*(m:ℝ)))
    (hv : traversalClock m (physicalBoxTraversal p j) s∈outerSelectedClockSet m hm) :
    rawProjected m (traversalClock m (physicalBoxTraversal p j) s)∈frontier (outerPlanarCarrier m hm) := by
  rw [rawProjected_traversal_eq_physicalSheetPoint m p j s hs]
  have hsign : |strandSign j|=1 := by fin_cases j <;> norm_num [strandSign]
  obtain hF|hL:=selectedClock_box_phase_remainder m hm (physicalBoxTraversal p j) s hs hv
  · have hsF : s∈Icc (0:ℝ) (firstCut m hm):=⟨hs.1,hF⟩
    have hc:=firstSheet_cosine_bounds m hm s hsF
    have hp : 0<firstR m hm:=targetRadius_pos _ _
    apply firstSheetPoint_mem_frontier m hm p s _ hsF
    rw [abs_mul,hsign,one_mul,abs_of_nonneg (by linarith [hc.1])]
  · have hsL : s∈Icc (lastCut m hm) (2*(m:ℝ)):=⟨hL,hs.2⟩
    have hc:=lastSheet_cosine_bounds m hm s hsL
    have hp : 0<lastR m hm:=targetRadius_pos _ _
    apply lastSheetPoint_mem_frontier m hm p s _ hsL
    rw [abs_mul,hsign,one_mul,abs_of_nonneg (by linarith [hc.1])]

private theorem rawProjected_selected_run_zero (m : ℕ) (hm : 0<m) (t : ℝ)
    (ht : t∈runInterval m 0) (hv : t∈outerSelectedClockSet m hm) :
    rawProjected m t∈frontier (outerPlanarCarrier m hm) := by
  by_cases hg : affineRunGate m 0 t
  · exact rawProjected_run_gate_mem_frontier m hm 0 t ht hg
  · have hwm : width m=2*(m:ℝ)+2:=rfl
    have h0 : 1<t:=lt_of_not_ge (fun h=>hg (Or.inl h))
    have h1 : t<width m-1:=lt_of_not_ge (fun h=>hg (Or.inr h))
    have hs : t-1∈Icc (0:ℝ) (2*(m:ℝ)):=⟨by linarith,by linarith⟩
    have he : t=traversalClock m (physicalBoxTraversal 0 0) (t-1) := by
      norm_num [traversalClock,physicalBoxTraversal]
    have hb:=rawProjected_box_clock_mem_frontier m hm 0 0 (t-1) hs (he ▸ hv)
    rw [←he] at hb;exact hb

private theorem rawProjected_selected_run_two (m : ℕ) (hm : 0<m) (t : ℝ)
    (ht : t∈runInterval m 2) (hv : t∈outerSelectedClockSet m hm) :
    rawProjected m t∈frontier (outerPlanarCarrier m hm) := by
  by_cases hg : affineRunGate m 2 t
  · exact rawProjected_run_gate_mem_frontier m hm 2 t ht hg
  · have hwm : width m=2*(m:ℝ)+2:=rfl
    have h0 : t<4*width m+13:=lt_of_not_ge (fun h=>hg (Or.inl h))
    have h1 : 2*width m+11<t:=lt_of_not_ge (fun h=>hg (Or.inr (Or.inr h)))
    by_cases hL : t<3*width m+9
    · have hs : 3*width m+9-t∈Icc (0:ℝ) (2*(m:ℝ)):=⟨by linarith,by linarith⟩
      have he : t=traversalClock m (physicalBoxTraversal 1 0) (3*width m+9-t) := by
        norm_num [traversalClock,physicalBoxTraversal]
      have hb:=rawProjected_box_clock_mem_frontier m hm 1 0 _ hs (he ▸ hv)
      rw [←he] at hb;exact hb
    · have hK : 3*width m+15<t := by
        apply lt_of_not_ge
        intro h
        exact hg (Or.inr (Or.inl ⟨le_of_not_gt hL,h⟩))
      have hs : 4*width m+13-t∈Icc (0:ℝ) (2*(m:ℝ)):=⟨by linarith,by linarith⟩
      have he : t=traversalClock m (physicalBoxTraversal 0 1) (4*width m+13-t) := by
        norm_num [traversalClock,physicalBoxTraversal]
      have hb:=rawProjected_box_clock_mem_frontier m hm 0 1 _ hs (he ▸ hv)
      rw [←he] at hb;exact hb

private theorem rawProjected_selected_run_four (m : ℕ) (hm : 0<m) (t : ℝ)
    (ht : t∈runInterval m 4) (hv : t∈outerSelectedClockSet m hm) :
    rawProjected m t∈frontier (outerPlanarCarrier m hm) := by
  by_cases hg : affineRunGate m 4 t
  · exact rawProjected_run_gate_mem_frontier m hm 4 t ht hg
  · have hwm : width m=2*(m:ℝ)+2:=rfl
    have h0 : 5*width m+25<t:=lt_of_not_ge (fun h=>hg (Or.inl h))
    have h1 : t<6*width m+23:=lt_of_not_ge (fun h=>hg (Or.inr h))
    have hs : t-5*width m-25∈Icc (0:ℝ) (2*(m:ℝ)):=⟨by linarith,by linarith⟩
    have he : t=traversalClock m (physicalBoxTraversal 1 1) (t-5*width m-25) := by
      norm_num [traversalClock,physicalBoxTraversal]
    have hb:=rawProjected_box_clock_mem_frontier m hm 1 1 _ hs (he ▸ hv)
    rw [←he] at hb;exact hb

/-- All actual nine retained old run sources have genuine carrier boundary values. -/
theorem rawProjected_selected_run_mem_frontier (m : ℕ) (hm : 0<m) (r : Fin 9) (t : ℝ)
    (ht : t∈runInterval m r) (hv : t∈outerSelectedClockSet m hm) :
    rawProjected m t∈frontier (outerPlanarCarrier m hm) := by
  fin_cases r
  · exact rawProjected_selected_run_zero m hm t ht hv
  · exact rawProjected_run_gate_mem_frontier m hm 1 t ht trivial
  · exact rawProjected_selected_run_two m hm t ht hv
  · exact rawProjected_run_gate_mem_frontier m hm 3 t ht trivial
  · exact rawProjected_selected_run_four m hm t ht hv
  · exact rawProjected_run_gate_mem_frontier m hm 5 t ht trivial
  · exact rawProjected_run_gate_mem_frontier m hm 6 t ht trivial
  · exact rawProjected_run_gate_mem_frontier m hm 7 t ht trivial
  · exact rawProjected_run_gate_mem_frontier m hm 8 t ht trivial

/-- WHOLE actual retained raw source, including all internal run/corner seams and both period endpoints. -/
theorem rawProjected_selected_mem_frontier (m : ℕ) (hm : 0<m) (t : ℝ)
    (ht : t∈outerSelectedClockSet m hm) : rawProjected m t∈frontier (outerPlanarCarrier m hm) := by
  obtain ⟨i,hi⟩:=Set.mem_iUnion.mp ht
  have hb:=outerSelectedClockInterval_subset m hm i hi
  obtain ⟨r,hr⟩|⟨j,hj⟩:=source_interval_cover_closed m t hb
  · exact rawProjected_selected_run_mem_frontier m hm r t hr ht
  · exact rawProjected_corner_mem_frontier m hm j t hj

/-- Every point of the SAME genuine actual outer Circle is on the rounded carrier frontier. -/
theorem outerCircle_range_subset_frontier (m : ℕ) (hm : 0<m) :
    range (actualSeifertCircle m hm none)⊆frontier (outerPlanarCarrier m hm) := by
  rw [outerCircle_range_eq_raw_selected_caps]
  rintro q (hq|hq)
  · obtain ⟨t,ht,rfl⟩:=hq
    exact rawProjected_selected_mem_frontier m hm t ht
  · obtain ⟨a,ha⟩:=Set.mem_iUnion.mp hq
    exact outerCapImage_subset_frontier m hm a ha


/-- Both signed first sheets belong to their actual retained original-clock window. -/
theorem firstSheet_clock_mem_selected (m : ℕ) (hm : 0<m) (p j : Fin 2) (s : ℝ)
    (hs : s∈Icc (0:ℝ) (firstCut m hm)) :
    traversalClock m (physicalBoxTraversal p j) s∈outerSelectedClockSet m hm := by
  have hF:=firstCut_bounds m hm
  have hL:=lastCut_bounds m hm
  have hW:=width_ge_two m
  have hwm : width m=2*(m:ℝ)+2:=rfl
  fin_cases p <;> fin_cases j
  · apply Set.mem_iUnion.mpr;refine ⟨2,?_⟩
    norm_num [outerSelectedClockInterval,traversalClock,physicalBoxTraversal]
    constructor <;> linarith [hs.1,hs.2,hF.1,hF.2,hL.1,hL.2]
  · apply Set.mem_iUnion.mpr;refine ⟨3,?_⟩
    norm_num [outerSelectedClockInterval,traversalClock,physicalBoxTraversal]
    constructor <;> linarith [hs.1,hs.2,hF.1,hF.2,hL.1,hL.2]
  · apply Set.mem_iUnion.mpr;refine ⟨4,?_⟩
    norm_num [outerSelectedClockInterval,traversalClock,physicalBoxTraversal]
    constructor <;> linarith [hs.1,hs.2,hF.1,hF.2,hL.1,hL.2]
  · apply Set.mem_iUnion.mpr;refine ⟨3,?_⟩
    norm_num [outerSelectedClockInterval,traversalClock,physicalBoxTraversal]
    constructor <;> linarith [hs.1,hs.2,hF.1,hF.2,hL.1,hL.2]

/-- Both signed last sheets belong to their actual retained original-clock window. -/
theorem lastSheet_clock_mem_selected (m : ℕ) (hm : 0<m) (p j : Fin 2) (s : ℝ)
    (hs : s∈Icc (lastCut m hm) (2*(m:ℝ))) :
    traversalClock m (physicalBoxTraversal p j) s∈outerSelectedClockSet m hm := by
  have hF:=firstCut_bounds m hm
  have hL:=lastCut_bounds m hm
  have hW:=width_ge_two m
  have hwm : width m=2*(m:ℝ)+2:=rfl
  fin_cases p <;> fin_cases j
  · apply Set.mem_iUnion.mpr;refine ⟨0,?_⟩
    norm_num [outerSelectedClockInterval,traversalClock,physicalBoxTraversal]
    constructor <;> linarith [hs.1,hs.2,hF.1,hF.2,hL.1,hL.2]
  · apply Set.mem_iUnion.mpr;refine ⟨4,?_⟩
    norm_num [outerSelectedClockInterval,traversalClock,physicalBoxTraversal]
    constructor <;> linarith [hs.1,hs.2,hF.1,hF.2,hL.1,hL.2]
  · apply Set.mem_iUnion.mpr;refine ⟨0,?_⟩
    norm_num [outerSelectedClockInterval,traversalClock,physicalBoxTraversal]
    constructor <;> linarith [hs.1,hs.2,hF.1,hF.2,hL.1,hL.2]
  · apply Set.mem_iUnion.mpr;refine ⟨1,?_⟩
    norm_num [outerSelectedClockInterval,traversalClock,physicalBoxTraversal,period]
    constructor <;> linarith [hs.1,hs.2,hF.1,hF.2,hL.1,hL.2]

/-- A retained true first sheet point is a literal SAME actual outer Circle value. -/
theorem firstSheetPoint_mem_actualCircle (m : ℕ) (hm : 0<m) (p j : Fin 2) (s : ℝ)
    (hs : s∈Icc (0:ℝ) (firstCut m hm)) :
    physicalSheetPoint m p s (strandSign j*cosineCoordinate m s)∈range (actualSeifertCircle m hm none) := by
  have hF:=firstCut_bounds m hm
  have hmR : (1:ℝ)≤m:=by exact_mod_cast hm
  have hsbox : s∈Icc (0:ℝ) (2*(m:ℝ)):=⟨hs.1,by linarith [hs.2,hF.2]⟩
  rw [outerCircle_range_eq_raw_selected_caps]
  exact Or.inl ⟨traversalClock m (physicalBoxTraversal p j) s,firstSheet_clock_mem_selected m hm p j s hs,
    rawProjected_traversal_eq_physicalSheetPoint m p j s hsbox⟩

/-- A retained true last sheet point is a literal SAME actual outer Circle value. -/
theorem lastSheetPoint_mem_actualCircle (m : ℕ) (hm : 0<m) (p j : Fin 2) (s : ℝ)
    (hs : s∈Icc (lastCut m hm) (2*(m:ℝ))) :
    physicalSheetPoint m p s (strandSign j*cosineCoordinate m s)∈range (actualSeifertCircle m hm none) := by
  have hL:=lastCut_bounds m hm
  have hmR : (1:ℝ)≤m:=by exact_mod_cast hm
  have hsbox : s∈Icc (0:ℝ) (2*(m:ℝ)):=⟨by linarith [hs.1,hL.1],hs.2⟩
  rw [outerCircle_range_eq_raw_selected_caps]
  exact Or.inl ⟨traversalClock m (physicalBoxTraversal p j) s,lastSheet_clock_mem_selected m hm p j s hs,
    rawProjected_traversal_eq_physicalSheetPoint m p j s hsbox⟩

def firstRowPoint (m : ℕ) (hm : 0<m) (p : Fin 2) (y : ℝ) : Plane :=
  physicalSheetPoint m p (firstInverse (gap (firstR m hm) y)) y

def lastRowPoint (m : ℕ) (hm : 0<m) (p : Fin 2) (y : ℝ) : Plane :=
  physicalSheetPoint m p (lastInverse m (gap (lastR m hm) y)) y

def firstCapIndex : Fin 2→Fin 4 := ![1,2]
def lastCapIndex : Fin 2→Fin 4 := ![3,0]

theorem firstRowPoint_eq_localCap (m : ℕ) (hm : 0<m) (p : Fin 2) (y : ℝ) :
    firstRowPoint m hm p y=localCapPoint m hm (firstCapIndex p) y 0 := by
  fin_cases p <;> ext j <;> fin_cases j <;>
    simp [firstRowPoint,firstCapIndex,physicalSheetPoint,physicalTranslation,localCapPoint,kLeft,lLeft,
      sub_eq_add_neg,add_assoc,add_comm,add_left_comm]

theorem lastRowPoint_eq_localCap (m : ℕ) (hm : 0<m) (p : Fin 2) (y : ℝ) :
    lastRowPoint m hm p y=localCapPoint m hm (lastCapIndex p) y 0 := by
  fin_cases p <;> ext j <;> fin_cases j <;>
    simp [lastRowPoint,lastCapIndex,physicalSheetPoint,physicalTranslation,localCapPoint,kRight,lRight,
      sub_eq_add_neg,add_assoc,add_comm,add_left_comm]

theorem firstCapIndex_radius (m : ℕ) (hm : 0<m) (p : Fin 2) :
    endRadius m hm (firstCapIndex p)=firstR m hm := by
  rw [endRadius_eq_target,endRoot_eq_vector]
  fin_cases p <;> simp [firstCapIndex,firstR]

theorem lastCapIndex_radius (m : ℕ) (hm : 0<m) (p : Fin 2) :
    endRadius m hm (lastCapIndex p)=lastR m hm := by
  rw [endRadius_eq_target,endRoot_eq_vector]
  fin_cases p <;> simp [lastCapIndex,lastR]

/-- Full actual cap points are SAME original Circle values on the true physical interval. -/
theorem localCapPoint_mem_actualCircle (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
    (hy : |y|≤3*endRadius m hm a/2) :
    localCapPoint m hm a y 0∈range (actualSeifertCircle m hm none) := by
  rw [outerCircle_range_eq_four_pieces]
  apply Or.inr;apply Set.mem_iUnion.mpr;refine ⟨a,?_⟩
  rw [outerCapImage_eq_localCap_image]
  exact ⟨y,abs_le.mp hy,rfl⟩

/-- Entire first graph row, including both non-C1 graph endpoints, has actual old/cap source witnesses. -/
theorem firstRowPoint_mem_actualCircle (m : ℕ) (hm : 0<m) (p : Fin 2) (y : ℝ) (hy : |y|≤1) :
    firstRowPoint m hm p y∈range (actualSeifertCircle m hm none) := by
  by_cases hcap : |y|≤3*firstR m hm/2
  · rw [firstRowPoint_eq_localCap]
    apply localCapPoint_mem_actualCircle
    simpa only [firstCapIndex_radius] using hcap
  · have hR : 0<firstR m hm:=targetRadius_pos _ _
    have hu : firstR m hm≤1/64:=targetRadius_le _ _
    have hA : 3*firstR m hm/2∈Icc (0:ℝ) 1:=⟨by linarith,by linarith⟩
    have hv : |y|∈Icc (0:ℝ) 1:=⟨abs_nonneg y,hy⟩
    have hlo : 3*firstR m hm/2≤|y|:=(lt_of_not_ge hcap).le
    have hs : firstInverse |y|∈Icc (0:ℝ) (firstCut m hm) :=
      ⟨(firstInverse_bounds _).1,firstInverse_strictAntiOn.antitoneOn hA hv hlo⟩
    let j : Fin 2:=if 0≤y then 0 else 1
    have he : strandSign j*cosineCoordinate m (firstInverse |y|)=y := by
      rw [cosine_firstInverse m hm _ hv]
      by_cases hn : 0≤y
      · simp [j,hn,strandSign,abs_of_nonneg hn]
      · simp [j,hn,strandSign,abs_of_neg (not_le.mp hn)]
    have hp:=firstSheetPoint_mem_actualCircle m hm p j (firstInverse |y|) hs
    rw [he] at hp
    rw [firstRowPoint,gap,capGap_outside _ _ hR y (by linarith)]
    exact hp

/-- Entire last graph row has actual old/cap source witnesses on its true last-half phase. -/
theorem lastRowPoint_mem_actualCircle (m : ℕ) (hm : 0<m) (p : Fin 2) (y : ℝ) (hy : |y|≤1) :
    lastRowPoint m hm p y∈range (actualSeifertCircle m hm none) := by
  by_cases hcap : |y|≤3*lastR m hm/2
  · rw [lastRowPoint_eq_localCap]
    apply localCapPoint_mem_actualCircle
    simpa only [lastCapIndex_radius] using hcap
  · have hR : 0<lastR m hm:=targetRadius_pos _ _
    have hu : lastR m hm≤1/64:=targetRadius_le _ _
    have hA : 3*lastR m hm/2∈Icc (0:ℝ) 1:=⟨by linarith,by linarith⟩
    have hv : |y|∈Icc (0:ℝ) 1:=⟨abs_nonneg y,hy⟩
    have hlo : 3*lastR m hm/2≤|y|:=(lt_of_not_ge hcap).le
    have hs : lastInverse m |y|∈Icc (lastCut m hm) (2*(m:ℝ)) :=
      ⟨(lastInverse_strictMonoOn m).monotoneOn hA hv hlo,(lastInverse_bounds _ _).2⟩
    let j : Fin 2:=if 0≤y then 0 else 1
    have he : strandSign j*cosineCoordinate m (lastInverse m |y|)=y := by
      rw [cosine_lastInverse m hm _ hv]
      by_cases hn : 0≤y
      · simp [j,hn,strandSign,abs_of_nonneg hn]
      · simp [j,hn,strandSign,abs_of_neg (not_le.mp hn)]
    have hp:=lastSheetPoint_mem_actualCircle m hm p j (lastInverse m |y|) hs
    rw [he] at hp
    rw [lastRowPoint,gap,capGap_outside _ _ hR y (by linarith)]
    exact hp


/-- Full topology-only polygon clock runs. The actual smooth runs shorten each incident end by rho. -/
def unroundedRunStart (m : ℕ) : Fin 9→ℝ :=
  ![0,cornerTime m 0,cornerTime m 1,cornerTime m 2,cornerTime m 3,
    cornerTime m 4,cornerTime m 5,cornerTime m 6,cornerTime m 7]
def unroundedRunEnd (m : ℕ) : Fin 9→ℝ :=
  ![cornerTime m 0,cornerTime m 1,cornerTime m 2,cornerTime m 3,cornerTime m 4,
    cornerTime m 5,cornerTime m 6,cornerTime m 7,period m]
def unroundedRunInterval (m : ℕ) (r : Fin 9) : Set ℝ := Icc (unroundedRunStart m r) (unroundedRunEnd m r)

/-- Literal affine incoming corner clock agrees with the signed polygon formula. -/
theorem affineIncoming_eq_polygon (m : ℕ) (i : Fin 8) (t : ℝ) (ht : t≤0) :
    (fun j : Fin 2=>runAffine m i.castSucc (cornerTime m i+t) j.castSucc)=polygonCorner m i t := by
  fin_cases i <;> ext j <;> fin_cases j <;>
    simp [runAffine,cornerTime,polygonCorner,cornerPoint,runVelocity,abs_of_nonpos ht,period]
  all_goals ring

/-- Literal affine outgoing clock agrees on the actual other signed half of the polygon corner. -/
theorem affineOutgoing_eq_polygon (m : ℕ) (i : Fin 8) (t : ℝ) (ht : 0≤t) :
    (fun j : Fin 2=>runAffine m i.succ (cornerTime m i+t) j.castSucc)=polygonCorner m i t := by
  fin_cases i <;> ext j <;> fin_cases j <;>
    simp [runAffine,cornerTime,polygonCorner,cornerPoint,runVelocity,abs_of_nonneg ht,period]
  all_goals ring

/-- Every straight outline remnant uses a literal retained original clock, including all corner endpoints. -/
theorem unroundedRun_gate_mem_selected (m : ℕ) (hm : 0<m) (r : Fin 9) (t : ℝ)
    (ht : t∈unroundedRunInterval m r) (hg : affineRunGate m r t) : t∈outerSelectedClockSet m hm := by
  have hlo:=ht.1
  have hhi:=ht.2
  have hF:=firstCut_bounds m hm
  have hL:=lastCut_bounds m hm
  have hW:=width_ge_two m
  have hwm : width m=2*(m:ℝ)+2:=rfl
  fin_cases r
  · norm_num [unroundedRunInterval,unroundedRunStart,unroundedRunEnd,cornerTime,period] at hlo hhi
    change t≤1 ∨width m-1≤t at hg
    rcases hg with h0|h1
    · apply Set.mem_iUnion.mpr;refine ⟨2,?_⟩
      norm_num [outerSelectedClockInterval,period]
      constructor <;> linarith [hlo,hhi,h0,hF.1,hF.2,hL.1,hL.2]
    · apply Set.mem_iUnion.mpr;refine ⟨0,?_⟩
      norm_num [outerSelectedClockInterval,period]
      constructor <;> linarith [hlo,hhi,h1,hF.1,hF.2,hL.1,hL.2]
  · norm_num [unroundedRunInterval,unroundedRunStart,unroundedRunEnd,cornerTime,period] at hlo hhi
    apply Set.mem_iUnion.mpr;refine ⟨0,?_⟩
    norm_num [outerSelectedClockInterval,period]
    constructor <;> linarith [hlo,hhi,hF.1,hF.2,hL.1,hL.2]
  · norm_num [unroundedRunInterval,unroundedRunStart,unroundedRunEnd,cornerTime,period] at hlo hhi
    change 4*width m+13≤t ∨(3*width m+9≤t ∧t≤3*width m+15) ∨t≤2*width m+11 at hg
    rcases hg with h0|h1|h2
    · apply Set.mem_iUnion.mpr;refine ⟨3,?_⟩
      norm_num [outerSelectedClockInterval,period]
      constructor <;> linarith [hlo,hhi,h0,hF.1,hF.2,hL.1,hL.2]
    · apply Set.mem_iUnion.mpr;refine ⟨4,?_⟩
      norm_num [outerSelectedClockInterval,period]
      constructor <;> linarith [hlo,hhi,h1.1,h1.2,hF.1,hF.2,hL.1,hL.2]
    · apply Set.mem_iUnion.mpr;refine ⟨0,?_⟩
      norm_num [outerSelectedClockInterval,period]
      constructor <;> linarith [hlo,hhi,h2,hF.1,hF.2,hL.1,hL.2]
  · norm_num [unroundedRunInterval,unroundedRunStart,unroundedRunEnd,cornerTime,period] at hlo hhi
    apply Set.mem_iUnion.mpr;refine ⟨3,?_⟩
    norm_num [outerSelectedClockInterval,period]
    constructor <;> linarith [hlo,hhi,hF.1,hF.2,hL.1,hL.2]
  · norm_num [unroundedRunInterval,unroundedRunStart,unroundedRunEnd,cornerTime,period] at hlo hhi
    change t≤5*width m+25 ∨6*width m+23≤t at hg
    rcases hg with h0|h1
    · apply Set.mem_iUnion.mpr;refine ⟨3,?_⟩
      norm_num [outerSelectedClockInterval,period]
      constructor <;> linarith [hlo,hhi,h0,hF.1,hF.2,hL.1,hL.2]
    · apply Set.mem_iUnion.mpr;refine ⟨1,?_⟩
      norm_num [outerSelectedClockInterval,period]
      constructor <;> linarith [hlo,hhi,h1,hF.1,hF.2,hL.1,hL.2]
  · norm_num [unroundedRunInterval,unroundedRunStart,unroundedRunEnd,cornerTime,period] at hlo hhi
    apply Set.mem_iUnion.mpr;refine ⟨1,?_⟩
    norm_num [outerSelectedClockInterval,period]
    constructor <;> linarith [hlo,hhi,hF.1,hF.2,hL.1,hL.2]
  · norm_num [unroundedRunInterval,unroundedRunStart,unroundedRunEnd,cornerTime,period] at hlo hhi
    apply Set.mem_iUnion.mpr;refine ⟨1,?_⟩
    norm_num [outerSelectedClockInterval,period]
    constructor <;> linarith [hlo,hhi,hF.1,hF.2,hL.1,hL.2]
  · norm_num [unroundedRunInterval,unroundedRunStart,unroundedRunEnd,cornerTime,period] at hlo hhi
    apply Set.mem_iUnion.mpr;refine ⟨1,?_⟩
    norm_num [outerSelectedClockInterval,period]
    constructor <;> linarith [hlo,hhi,hF.1,hF.2,hL.1,hL.2]
  · norm_num [unroundedRunInterval,unroundedRunStart,unroundedRunEnd,cornerTime,period] at hlo hhi
    apply Set.mem_iUnion.mpr;refine ⟨1,?_⟩
    norm_num [outerSelectedClockInterval,period]
    constructor <;> linarith [hlo,hhi,hF.1,hF.2,hL.1,hL.2]

/-- Any full PL run point before its genuine smooth run has an explicit outgoing corner clock. -/
theorem unroundedRun_before_start_polygon (m : ℕ) (r : Fin 9) (v : ℝ)
    (hv : v∈unroundedRunInterval m r) (hl : v<runStart m r) :
    ∃i : Fin 8,∃t : ℝ,0≤t ∧t≤radius ∧
      (fun j : Fin 2=>runAffine m r v j.castSucc)=polygonCorner m i t := by
  have hlo:=hv.1
  fin_cases r
  · norm_num [runStart] at hl
    change 0≤v at hlo
    linarith
  · refine ⟨0,v-cornerTime m 0,?_,?_,?_⟩
    · change cornerTime m 0≤v at hlo;linarith
    · change v<cornerTime m 0+radius at hl;linarith
    · have he:=affineOutgoing_eq_polygon m (0:Fin 8) (v-cornerTime m 0) (by change cornerTime m 0≤v at hlo;linarith)
      rw [show (0:Fin 8).succ=(1:Fin 9) by decide] at he
      change (fun j : Fin 2=>runAffine m (1:Fin 9) v j.castSucc)=_
      simpa only [add_sub_cancel] using he
  · refine ⟨1,v-cornerTime m 1,?_,?_,?_⟩
    · change cornerTime m 1≤v at hlo;linarith
    · change v<cornerTime m 1+radius at hl;linarith
    · have he:=affineOutgoing_eq_polygon m (1:Fin 8) (v-cornerTime m 1) (by change cornerTime m 1≤v at hlo;linarith)
      rw [show (1:Fin 8).succ=(2:Fin 9) by decide] at he
      change (fun j : Fin 2=>runAffine m (2:Fin 9) v j.castSucc)=_
      simpa only [add_sub_cancel] using he
  · refine ⟨2,v-cornerTime m 2,?_,?_,?_⟩
    · change cornerTime m 2≤v at hlo;linarith
    · change v<cornerTime m 2+radius at hl;linarith
    · have he:=affineOutgoing_eq_polygon m (2:Fin 8) (v-cornerTime m 2) (by change cornerTime m 2≤v at hlo;linarith)
      rw [show (2:Fin 8).succ=(3:Fin 9) by decide] at he
      change (fun j : Fin 2=>runAffine m (3:Fin 9) v j.castSucc)=_
      simpa only [add_sub_cancel] using he
  · refine ⟨3,v-cornerTime m 3,?_,?_,?_⟩
    · change cornerTime m 3≤v at hlo;linarith
    · change v<cornerTime m 3+radius at hl;linarith
    · have he:=affineOutgoing_eq_polygon m (3:Fin 8) (v-cornerTime m 3) (by change cornerTime m 3≤v at hlo;linarith)
      rw [show (3:Fin 8).succ=(4:Fin 9) by decide] at he
      change (fun j : Fin 2=>runAffine m (4:Fin 9) v j.castSucc)=_
      simpa only [add_sub_cancel] using he
  · refine ⟨4,v-cornerTime m 4,?_,?_,?_⟩
    · change cornerTime m 4≤v at hlo;linarith
    · change v<cornerTime m 4+radius at hl;linarith
    · have he:=affineOutgoing_eq_polygon m (4:Fin 8) (v-cornerTime m 4) (by change cornerTime m 4≤v at hlo;linarith)
      rw [show (4:Fin 8).succ=(5:Fin 9) by decide] at he
      change (fun j : Fin 2=>runAffine m (5:Fin 9) v j.castSucc)=_
      simpa only [add_sub_cancel] using he
  · refine ⟨5,v-cornerTime m 5,?_,?_,?_⟩
    · change cornerTime m 5≤v at hlo;linarith
    · change v<cornerTime m 5+radius at hl;linarith
    · have he:=affineOutgoing_eq_polygon m (5:Fin 8) (v-cornerTime m 5) (by change cornerTime m 5≤v at hlo;linarith)
      rw [show (5:Fin 8).succ=(6:Fin 9) by decide] at he
      change (fun j : Fin 2=>runAffine m (6:Fin 9) v j.castSucc)=_
      simpa only [add_sub_cancel] using he
  · refine ⟨6,v-cornerTime m 6,?_,?_,?_⟩
    · change cornerTime m 6≤v at hlo;linarith
    · change v<cornerTime m 6+radius at hl;linarith
    · have he:=affineOutgoing_eq_polygon m (6:Fin 8) (v-cornerTime m 6) (by change cornerTime m 6≤v at hlo;linarith)
      rw [show (6:Fin 8).succ=(7:Fin 9) by decide] at he
      change (fun j : Fin 2=>runAffine m (7:Fin 9) v j.castSucc)=_
      simpa only [add_sub_cancel] using he
  · refine ⟨7,v-cornerTime m 7,?_,?_,?_⟩
    · change cornerTime m 7≤v at hlo;linarith
    · change v<cornerTime m 7+radius at hl;linarith
    · have he:=affineOutgoing_eq_polygon m (7:Fin 8) (v-cornerTime m 7) (by change cornerTime m 7≤v at hlo;linarith)
      rw [show (7:Fin 8).succ=(8:Fin 9) by decide] at he
      change (fun j : Fin 2=>runAffine m (8:Fin 9) v j.castSucc)=_
      simpa only [add_sub_cancel] using he

theorem unroundedRunEnd_castSucc (m : ℕ) (i : Fin 8) :
    unroundedRunEnd m i.castSucc=cornerTime m i := by fin_cases i <;> rfl

private theorem unroundedRun_cast_after_end_polygon (m : ℕ) (i : Fin 8) (v : ℝ)
    (hv : v∈unroundedRunInterval m i.castSucc) (hh : runEnd m i.castSucc<v) :
    ∃j : Fin 8,∃t : ℝ,-radius≤t ∧t≤0 ∧
      (fun k : Fin 2=>runAffine m i.castSucc v k.castSucc)=polygonCorner m j t := by
  have hhi : v≤cornerTime m i := by
    have h:=hv.2
    change v≤unroundedRunEnd m i.castSucc at h
    rw [unroundedRunEnd_castSucc] at h
    exact h
  have hlo : cornerTime m i-radius<v := by
    simpa only [runEnd_castSucc,cornerStart] using hh
  refine ⟨i,v-cornerTime m i,by linarith,by linarith,?_⟩
  have he:=affineIncoming_eq_polygon m i (v-cornerTime m i) (by linarith)
  simpa only [add_sub_cancel] using he

/-- Any full PL run point after its genuine smooth run has an explicit incoming corner clock. -/
theorem unroundedRun_after_end_polygon (m : ℕ) (r : Fin 9) (v : ℝ)
    (hv : v∈unroundedRunInterval m r) (hh : runEnd m r<v) :
    ∃i : Fin 8,∃t : ℝ,-radius≤t ∧t≤0 ∧
      (fun j : Fin 2=>runAffine m r v j.castSucc)=polygonCorner m i t := by
  revert hv hh
  refine Fin.lastCases ?_ (fun i=>?_) r
  · intro hv hh
    change period m<v at hh
    have hhi:=hv.2
    change v≤period m at hhi
    linarith
  · intro hv hh
    exact unroundedRun_cast_after_end_polygon m i v hv hh

/-- WHOLE PL straight-remnant points, including both rounded end clocks, map to the SAME actual outer Circle. -/
theorem cornerComposition_unroundedRun_mem_actualCircle (m : ℕ) (hm : 0<m) (r : Fin 9) (v : ℝ)
    (hv : v∈unroundedRunInterval m r) (hg : affineRunGate m r v) :
    cornerComposition m (fun j : Fin 2=>runAffine m r v j.castSucc)∈range (actualSeifertCircle m hm none) := by
  by_cases hact : v∈runInterval m r
  · have hsel:=unroundedRun_gate_mem_selected m hm r v hv hg
    have hcircle : rawProjected m v∈range (actualSeifertCircle m hm none) := by
      rw [outerCircle_range_eq_raw_selected_caps]
      exact Or.inl ⟨v,hsel,rfl⟩
    rw [rawProjected,Function.comp_apply,DoubleTwistPieceEvaluations.rawCurve_eq_runPoint m r v hact,
      runPoint_eq_affine_of_gate m r v hg] at hcircle
    rw [cornerComposition_fixed_affineRun m r v hact]
    exact hcircle
  · by_cases hl : v<runStart m r
    · obtain ⟨i,t,h0,h1,he⟩:=unroundedRun_before_start_polygon m r v hv hl
      rw [he]
      exact cornerComposition_polygon_mem_actualCircle m hm i t (by rw [abs_of_nonneg h0];exact h1)
    · have hh : runEnd m r<v := by
        apply lt_of_not_ge
        intro h
        exact hact ⟨le_of_not_gt hl,h⟩
      obtain ⟨i,t,h0,h1,he⟩:=unroundedRun_after_end_polygon m r v hv hh
      rw [he]
      exact cornerComposition_polygon_mem_actualCircle m hm i t (by rw [abs_of_nonpos h1];linarith)


/-- Actual coordinate inverses of all12 straight outline pieces, including the full seam and cap endpoints. -/
theorem straightEdge_has_full_run_clock (m : ℕ) (hm : 0<m) (i : Fin 12) (q : Plane)
    (hq : q∈unroundedEdge m hm (i.castLE (by decide : 12≤16))) :
    ∃r : Fin 9,∃v : ℝ,v∈unroundedRunInterval m r ∧affineRunGate m r v ∧
      (fun j : Fin 2=>runAffine m r v j.castSucc)=q := by
  have hW:=width_ge_two m
  fin_cases i
  · norm_num [unroundedEdge,horizontalEdge,verticalEdge] at hq
    refine ⟨6,8*width m+41-q 0,?_,?_,?_⟩
    · norm_num [unroundedRunInterval,unroundedRunStart,unroundedRunEnd,cornerTime,period]
      constructor <;> linarith [hq.2.1,hq.2.2]
    · trivial
    · ext j;fin_cases j <;> norm_num [runAffine,period]
      all_goals linarith [hq.1]
  · norm_num [unroundedEdge,horizontalEdge,verticalEdge] at hq
    refine ⟨7,8*width m+48-q 1,?_,?_,?_⟩
    · norm_num [unroundedRunInterval,unroundedRunStart,unroundedRunEnd,cornerTime,period]
      constructor <;> linarith [hq.2.1,hq.2.2]
    · trivial
    · ext j;fin_cases j <;> norm_num [runAffine,period]
      all_goals linarith [hq.1]
  · norm_num [unroundedEdge,horizontalEdge,verticalEdge] at hq
    refine ⟨5,6*width m+30+q 1,?_,?_,?_⟩
    · norm_num [unroundedRunInterval,unroundedRunStart,unroundedRunEnd,cornerTime,period]
      constructor <;> linarith [hq.2.1,hq.2.2]
    · trivial
    · ext j;fin_cases j <;> norm_num [runAffine,period]
      all_goals linarith [hq.1]
  · norm_num [unroundedEdge,horizontalEdge,verticalEdge] at hq
    refine ⟨3,4*width m+15-q 1,?_,?_,?_⟩
    · norm_num [unroundedRunInterval,unroundedRunStart,unroundedRunEnd,cornerTime,period]
      constructor <;> linarith [hq.2.1,hq.2.2]
    · trivial
    · ext j;fin_cases j <;> norm_num [runAffine,period]
      all_goals linarith [hq.1]
  · norm_num [unroundedEdge,horizontalEdge,verticalEdge] at hq
    refine ⟨1,2*width m+7-q 1,?_,?_,?_⟩
    · norm_num [unroundedRunInterval,unroundedRunStart,unroundedRunEnd,cornerTime,period]
      constructor <;> linarith [hq.2.1,hq.2.2]
    · trivial
    · ext j;fin_cases j <;> norm_num [runAffine,period]
      all_goals linarith [hq.1]
  · norm_num [unroundedEdge,horizontalEdge,verticalEdge] at hq
    by_cases hx : q 0≤0
    · refine ⟨8,period m+q 0,?_,?_,?_⟩
      · norm_num [unroundedRunInterval,unroundedRunStart,unroundedRunEnd,cornerTime,period]
        constructor <;> linarith [hq.2.1,hq.2.2,hx]
      · trivial
      · ext j;fin_cases j <;> norm_num [runAffine,period]
        all_goals linarith [hq.1]
    · refine ⟨0,q 0,?_,?_,?_⟩
      · norm_num [unroundedRunInterval,unroundedRunStart,unroundedRunEnd,cornerTime,period]
        constructor <;> linarith [hq.2.1,hq.2.2,le_of_not_ge hx]
      · apply Or.inl;linarith [hq.2.1,hq.2.2]
      · ext j;fin_cases j <;> norm_num [runAffine,period]
        all_goals linarith [hq.1]
  · norm_num [unroundedEdge,horizontalEdge,verticalEdge] at hq
    refine ⟨0,q 0,?_,?_,?_⟩
    · norm_num [unroundedRunInterval,unroundedRunStart,unroundedRunEnd,cornerTime,period]
      constructor <;> linarith [hq.2.1,hq.2.2]
    · apply Or.inr;linarith [hq.2.1,hq.2.2]
    · ext j;fin_cases j <;> norm_num [runAffine,period]
      all_goals linarith [hq.1]
  · norm_num [unroundedEdge,horizontalEdge,verticalEdge] at hq
    refine ⟨2,4*width m+14-q 0,?_,?_,?_⟩
    · norm_num [unroundedRunInterval,unroundedRunStart,unroundedRunEnd,cornerTime,period]
      constructor <;> linarith [hq.2.1,hq.2.2]
    · apply Or.inl;linarith [hq.2.1,hq.2.2]
    · ext j;fin_cases j <;> norm_num [runAffine,period]
      all_goals linarith [hq.1]
  · norm_num [unroundedEdge,horizontalEdge,verticalEdge] at hq
    refine ⟨2,4*width m+14-q 0,?_,?_,?_⟩
    · norm_num [unroundedRunInterval,unroundedRunStart,unroundedRunEnd,cornerTime,period]
      constructor <;> linarith [hq.2.1,hq.2.2]
    · apply Or.inr;apply Or.inl
      constructor <;> linarith [hq.2.1,hq.2.2]
    · ext j;fin_cases j <;> norm_num [runAffine,period]
      all_goals linarith [hq.1]
  · norm_num [unroundedEdge,horizontalEdge,verticalEdge] at hq
    refine ⟨2,4*width m+14-q 0,?_,?_,?_⟩
    · norm_num [unroundedRunInterval,unroundedRunStart,unroundedRunEnd,cornerTime,period]
      constructor <;> linarith [hq.2.1,hq.2.2]
    · apply Or.inr;apply Or.inr;linarith [hq.2.1,hq.2.2]
    · ext j;fin_cases j <;> norm_num [runAffine,period]
      all_goals linarith [hq.1]
  · norm_num [unroundedEdge,horizontalEdge,verticalEdge] at hq
    refine ⟨4,4*width m+20+q 0,?_,?_,?_⟩
    · norm_num [unroundedRunInterval,unroundedRunStart,unroundedRunEnd,cornerTime,period]
      constructor <;> linarith [hq.2.1,hq.2.2]
    · apply Or.inl;linarith [hq.2.1,hq.2.2]
    · ext j;fin_cases j <;> norm_num [runAffine,period]
      all_goals linarith [hq.1]
  · norm_num [unroundedEdge,horizontalEdge,verticalEdge] at hq
    refine ⟨4,4*width m+20+q 0,?_,?_,?_⟩
    · norm_num [unroundedRunInterval,unroundedRunStart,unroundedRunEnd,cornerTime,period]
      constructor <;> linarith [hq.2.1,hq.2.2]
    · apply Or.inr;linarith [hq.2.1,hq.2.2]
    · ext j;fin_cases j <;> norm_num [runAffine,period]
      all_goals linarith [hq.1]

/-- Whole ordered corner motion carries each actual straight outline point to a literal SAME original Circle point. -/
theorem cornerComposition_straightEdge_mem_actualCircle (m : ℕ) (hm : 0<m) (i : Fin 12) (q : Plane)
    (hq : q∈unroundedEdge m hm (i.castLE (by decide : 12≤16))) :
    cornerComposition m q∈range (actualSeifertCircle m hm none) := by
  obtain ⟨r,v,hv,hg,he⟩:=straightEdge_has_full_run_clock m hm i q hq
  rw [←he]
  exact cornerComposition_unroundedRun_mem_actualCircle m hm r v hv hg


def firstRowEdge : Fin 2→Fin 16 := ![12,14]
def lastRowEdge : Fin 2→Fin 16 := ![13,15]

/-- Actual complete first-row edge inverse, with its physical box translation. -/
theorem firstRowEdge_has_row_point (m : ℕ) (hm : 0<m) (p : Fin 2) (q : Plane)
    (hq : q∈unroundedEdge m hm (firstRowEdge p)) : ∃y : ℝ,|y|≤1 ∧q=firstRowPoint m hm p y := by
  fin_cases p
  · change q 1∈Icc (-1:ℝ) 1 ∧q 0=kLeft m hm (q 1) at hq
    refine ⟨q 1,abs_le.mpr hq.1,?_⟩
    ext j;fin_cases j
    · simpa [firstRowPoint,physicalSheetPoint,physicalTranslation,kLeft] using hq.2
    · simp [firstRowPoint,physicalSheetPoint,physicalTranslation]
  · change q 1∈Icc (-3:ℝ) (-1) ∧q 0=lLeft m hm (q 1) at hq
    refine ⟨q 1+2,abs_le.mpr ⟨by linarith [hq.1.1],by linarith [hq.1.2]⟩,?_⟩
    ext j;fin_cases j
    · simpa [firstRowPoint,physicalSheetPoint,physicalTranslation,lLeft] using hq.2
    · change q 1=(-2:ℝ)+(q 1+2)
      ring

/-- Actual complete last-row edge inverse, with its physical box translation. -/
theorem lastRowEdge_has_row_point (m : ℕ) (hm : 0<m) (p : Fin 2) (q : Plane)
    (hq : q∈unroundedEdge m hm (lastRowEdge p)) : ∃y : ℝ,|y|≤1 ∧q=lastRowPoint m hm p y := by
  fin_cases p
  · change q 1∈Icc (-1:ℝ) 1 ∧q 0=kRight m hm (q 1) at hq
    refine ⟨q 1,abs_le.mpr hq.1,?_⟩
    ext j;fin_cases j
    · simpa [lastRowPoint,physicalSheetPoint,physicalTranslation,kRight] using hq.2
    · simp [lastRowPoint,physicalSheetPoint,physicalTranslation]
  · change q 1∈Icc (-3:ℝ) (-1) ∧q 0=lRight m hm (q 1) at hq
    refine ⟨q 1+2,abs_le.mpr ⟨by linarith [hq.1.1],by linarith [hq.1.2]⟩,?_⟩
    ext j;fin_cases j
    · simpa [lastRowPoint,physicalSheetPoint,physicalTranslation,lRight] using hq.2
    · change q 1=(-2:ℝ)+(q 1+2)
      ring

/-- Complete first row is untouched by all actual corner supports, including the two endpoint germs. -/
theorem cornerComposition_fixed_firstRowPoint (m : ℕ) (hm : 0<m) (p : Fin 2) (y : ℝ) :
    cornerComposition m (firstRowPoint m hm p y)=firstRowPoint m hm p y := by
  have hb:=firstInverse_bounds (gap (firstR m hm) y)
  have hW:=width_ge_two m
  apply cornerComposition_fixed_twistSlabs
  fin_cases p
  · apply Or.inl
    change 1+firstInverse (gap (firstR m hm) y)∈Icc (0:ℝ) (width m)
    constructor <;> linarith [hb.1,hb.2]
  · apply Or.inr
    change width m+5+firstInverse (gap (firstR m hm) y)∈Icc (width m+4) (2*width m+4)
    constructor <;> linarith [hb.1,hb.2]

/-- Complete last row is untouched by the actual ordered corner composition. -/
theorem cornerComposition_fixed_lastRowPoint (m : ℕ) (hm : 0<m) (p : Fin 2) (y : ℝ) :
    cornerComposition m (lastRowPoint m hm p y)=lastRowPoint m hm p y := by
  have hb:=lastInverse_bounds m (gap (lastR m hm) y)
  have hwm : width m=2*(m:ℝ)+2:=rfl
  have hm0 : (0:ℝ)≤m:=Nat.cast_nonneg m
  apply cornerComposition_fixed_twistSlabs
  fin_cases p
  · apply Or.inl
    change 1+lastInverse m (gap (lastR m hm) y)∈Icc (0:ℝ) (width m)
    constructor <;> linarith [hb.1,hb.2]
  · apply Or.inr
    change width m+5+lastInverse m (gap (lastR m hm) y)∈Icc (width m+4) (2*width m+4)
    constructor <;> linarith [hb.1,hb.2]

/-- ALL16 actual outline pieces, after ordered corner motion, are SAME original outer Circle points. -/
theorem cornerComposition_edge_mem_actualCircle (m : ℕ) (hm : 0<m) (i : Fin 16) (q : Plane)
    (hq : q∈unroundedEdge m hm i) : cornerComposition m q∈range (actualSeifertCircle m hm none) := by
  fin_cases i
  · change q∈unroundedEdge m hm (0:Fin 16) at hq
    have he : (0:Fin 12).castLE (by decide : 12≤16)=(0:Fin 16):=by decide
    rw [←he] at hq
    exact cornerComposition_straightEdge_mem_actualCircle m hm (0:Fin 12) q hq
  · change q∈unroundedEdge m hm (1:Fin 16) at hq
    have he : (1:Fin 12).castLE (by decide : 12≤16)=(1:Fin 16):=by decide
    rw [←he] at hq
    exact cornerComposition_straightEdge_mem_actualCircle m hm (1:Fin 12) q hq
  · change q∈unroundedEdge m hm (2:Fin 16) at hq
    have he : (2:Fin 12).castLE (by decide : 12≤16)=(2:Fin 16):=by decide
    rw [←he] at hq
    exact cornerComposition_straightEdge_mem_actualCircle m hm (2:Fin 12) q hq
  · change q∈unroundedEdge m hm (3:Fin 16) at hq
    have he : (3:Fin 12).castLE (by decide : 12≤16)=(3:Fin 16):=by decide
    rw [←he] at hq
    exact cornerComposition_straightEdge_mem_actualCircle m hm (3:Fin 12) q hq
  · change q∈unroundedEdge m hm (4:Fin 16) at hq
    have he : (4:Fin 12).castLE (by decide : 12≤16)=(4:Fin 16):=by decide
    rw [←he] at hq
    exact cornerComposition_straightEdge_mem_actualCircle m hm (4:Fin 12) q hq
  · change q∈unroundedEdge m hm (5:Fin 16) at hq
    have he : (5:Fin 12).castLE (by decide : 12≤16)=(5:Fin 16):=by decide
    rw [←he] at hq
    exact cornerComposition_straightEdge_mem_actualCircle m hm (5:Fin 12) q hq
  · change q∈unroundedEdge m hm (6:Fin 16) at hq
    have he : (6:Fin 12).castLE (by decide : 12≤16)=(6:Fin 16):=by decide
    rw [←he] at hq
    exact cornerComposition_straightEdge_mem_actualCircle m hm (6:Fin 12) q hq
  · change q∈unroundedEdge m hm (7:Fin 16) at hq
    have he : (7:Fin 12).castLE (by decide : 12≤16)=(7:Fin 16):=by decide
    rw [←he] at hq
    exact cornerComposition_straightEdge_mem_actualCircle m hm (7:Fin 12) q hq
  · change q∈unroundedEdge m hm (8:Fin 16) at hq
    have he : (8:Fin 12).castLE (by decide : 12≤16)=(8:Fin 16):=by decide
    rw [←he] at hq
    exact cornerComposition_straightEdge_mem_actualCircle m hm (8:Fin 12) q hq
  · change q∈unroundedEdge m hm (9:Fin 16) at hq
    have he : (9:Fin 12).castLE (by decide : 12≤16)=(9:Fin 16):=by decide
    rw [←he] at hq
    exact cornerComposition_straightEdge_mem_actualCircle m hm (9:Fin 12) q hq
  · change q∈unroundedEdge m hm (10:Fin 16) at hq
    have he : (10:Fin 12).castLE (by decide : 12≤16)=(10:Fin 16):=by decide
    rw [←he] at hq
    exact cornerComposition_straightEdge_mem_actualCircle m hm (10:Fin 12) q hq
  · change q∈unroundedEdge m hm (11:Fin 16) at hq
    have he : (11:Fin 12).castLE (by decide : 12≤16)=(11:Fin 16):=by decide
    rw [←he] at hq
    exact cornerComposition_straightEdge_mem_actualCircle m hm (11:Fin 12) q hq
  · have hh : q∈unroundedEdge m hm (firstRowEdge (0:Fin 2)):=hq
    obtain ⟨y,hy,he⟩:=firstRowEdge_has_row_point m hm (0:Fin 2) q hh
    rw [he,cornerComposition_fixed_firstRowPoint]
    exact firstRowPoint_mem_actualCircle m hm (0:Fin 2) y hy
  · have hh : q∈unroundedEdge m hm (lastRowEdge (0:Fin 2)):=hq
    obtain ⟨y,hy,he⟩:=lastRowEdge_has_row_point m hm (0:Fin 2) q hh
    rw [he,cornerComposition_fixed_lastRowPoint]
    exact lastRowPoint_mem_actualCircle m hm (0:Fin 2) y hy
  · have hh : q∈unroundedEdge m hm (firstRowEdge (1:Fin 2)):=hq
    obtain ⟨y,hy,he⟩:=firstRowEdge_has_row_point m hm (1:Fin 2) q hh
    rw [he,cornerComposition_fixed_firstRowPoint]
    exact firstRowPoint_mem_actualCircle m hm (1:Fin 2) y hy
  · have hh : q∈unroundedEdge m hm (lastRowEdge (1:Fin 2)):=hq
    obtain ⟨y,hy,he⟩:=lastRowEdge_has_row_point m hm (1:Fin 2) q hh
    rw [he,cornerComposition_fixed_lastRowPoint]
    exact lastRowPoint_mem_actualCircle m hm (1:Fin 2) y hy

/-- Genuine WHOLE outline coverage, with every original closed old/cap source and every incident endpoint handled. -/
theorem outerPlanarCarrier_frontier_subset_circle (m : ℕ) (hm : 0<m) :
    frontier (outerPlanarCarrier m hm)⊆range (actualSeifertCircle m hm none) := by
  rw [outerPlanarCarrier_frontier_eq_rounded_outline]
  rintro q ⟨p,hp,rfl⟩
  obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hp
  exact cornerComposition_edge_mem_actualCircle m hm i p hi

/-- Exact outer frontier of the actual compact contractible rounded carrier, the SAME genuine none Circle. -/
theorem outerPlanarCarrier_frontier (m : ℕ) (hm : 0<m) :
    frontier (outerPlanarCarrier m hm)=range (actualSeifertCircle m hm none) :=
  Set.Subset.antisymm (outerPlanarCarrier_frontier_subset_circle m hm) (outerCircle_range_subset_frontier m hm)


/-- Compact source-complement excludes every nonincident arc of the WHOLE true outer frontier. -/
theorem exists_boundary_single_arc_neighborhood (m : ℕ) (hm : 0<m) (z : Circle) (U : Set Circle)
    (hU : IsOpen U) (hz : z∈U) :
    ∃V : Set Plane,IsOpen V ∧actualSeifertCircle m hm none z∈V ∧
      frontier (outerPlanarCarrier m hm)∩V⊆actualSeifertCircle m hm none ''U := by
  let γ:=actualSeifertCircle m hm none
  have hEmbedding:=(actualSeifertCircle_isSmoothEmbedding m hm none).2
  have hK : IsCompact (γ ''Uᶜ):=hU.isClosed_compl.isCompact.image hEmbedding.continuous
  refine ⟨(γ ''Uᶜ)ᶜ,hK.isClosed.isOpen_compl,?_,?_⟩
  · rintro ⟨w,hw,he⟩
    have hwz : w=z:=hEmbedding.injective he
    exact hw (hwz.symm ▸ hz)
  · rintro q ⟨hq,hV⟩
    rw [outerPlanarCarrier_frontier] at hq
    obtain ⟨w,rfl⟩:=hq
    refine ⟨w,?_,rfl⟩
    by_contra hw
    exact hV ⟨w,hw,rfl⟩

/-- Actual positive target ball retaining only the chosen genuine source arc. -/
theorem exists_boundary_single_arc_ball (m : ℕ) (hm : 0<m) (z : Circle) (U : Set Circle)
    (hU : IsOpen U) (hz : z∈U) :
    ∃δ : ℝ,0<δ ∧frontier (outerPlanarCarrier m hm)∩Metric.ball (actualSeifertCircle m hm none z) δ
      ⊆actualSeifertCircle m hm none ''U := by
  obtain ⟨V,hV,hzV,hsub⟩:=exists_boundary_single_arc_neighborhood m hm z U hU hz
  obtain ⟨δ,hδ,hball⟩:=Metric.isOpen_iff.mp hV _ hzV
  exact ⟨δ,hδ,fun q hq=>hsub ⟨hq.1,hball hq.2⟩⟩

theorem actualCircle_mem_frontier (m : ℕ) (hm : 0<m) (z : Circle) :
    actualSeifertCircle m hm none z∈frontier (outerPlanarCarrier m hm) := by
  rw [outerPlanarCarrier_frontier]
  exact ⟨z,rfl⟩

theorem actualCircle_mem_carrier (m : ℕ) (hm : 0<m) (z : Circle) :
    actualSeifertCircle m hm none z∈outerPlanarCarrier m hm := by
  have h:=actualCircle_mem_frontier m hm z
  rw [frontier,(outerPlanarCarrier_isCompact m hm).isClosed.closure_eq] at h
  exact h.1

/-- Every real ambient neighbourhood of an actual boundary point contains genuine inside AND outside points. -/
theorem actualBoundary_neighborhood_inside_outside (m : ℕ) (hm : 0<m) (z : Circle) (O : Set Plane)
    (hO : IsOpen O) (hz : actualSeifertCircle m hm none z∈O) :
    (∃p∈O,p∈interior (outerPlanarCarrier m hm)) ∧(∃q∈O,q∉outerPlanarCarrier m hm) := by
  have hcl : actualSeifertCircle m hm none z∈closure (interior (outerPlanarCarrier m hm)) := by
    rw [outerPlanarCarrier_regularClosed]
    exact actualCircle_mem_carrier m hm z
  obtain ⟨p,hpO,hpI⟩:=mem_closure_iff.mp hcl O hO hz
  refine ⟨⟨p,hpO,hpI⟩,?_⟩
  by_contra hn
  have hsub : O⊆outerPlanarCarrier m hm := by
    intro q hq
    by_contra hqc
    exact hn ⟨q,hq,hqc⟩
  have hint : actualSeifertCircle m hm none z∈interior (outerPlanarCarrier m hm) :=
    mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hO.mem_nhds hz) hsub)
  exact (actualCircle_mem_frontier m hm z).2 hint

/-- A connected actual region outside the WHOLE frontier has constant actual inside/outside membership.
The chart producer must prove its half-box is connected and disjoint from the frontier. -/
theorem preconnected_off_frontier_constant (m : ℕ) (hm : 0<m) (C : Set Plane)
    (hC : IsPreconnected C) (havoid : C⊆(frontier (outerPlanarCarrier m hm))ᶜ) :
    C⊆interior (outerPlanarCarrier m hm) ∨C⊆(outerPlanarCarrier m hm)ᶜ := by
  have hclosed:=(outerPlanarCarrier_isCompact m hm).isClosed
  have hcover : C⊆interior (outerPlanarCarrier m hm)∪(outerPlanarCarrier m hm)ᶜ := by
    intro q hq
    by_cases hmem : q∈outerPlanarCarrier m hm
    · apply Or.inl
      by_contra hint
      apply havoid hq
      rw [frontier,hclosed.closure_eq]
      exact ⟨hmem,hint⟩
    · exact Or.inr hmem
  apply IsPreconnected.subset_or_subset isOpen_interior hclosed.isOpen_compl _ hcover hC
  exact Set.disjoint_left.mpr (fun q hi hc=>hc (interior_subset hi))


abbrev BoundaryAxis := EuclideanSpace ℝ (Fin 1)

/-- The complement of the actual strong Circle-to-plane immersion is genuinely one-dimensional.
This normalizes the PROVED frozen immersion; no normal form is an input field. -/
theorem actualCircle_isImmersionAt_axisComplement (m : ℕ) (hm : 0<m) (z : Circle) :
    Manifold.IsImmersionAtOfComplement BoundaryAxis (𝓡 1) 𝓘(ℝ, Plane) ∞
      (actualSeifertCircle m hm none) z := by
  obtain ⟨F,instG,instS,hF⟩:=(actualSeifertCircle_isSmoothEmbedding m hm none).1
  let _ :=instG
  let _ :=instS
  have hAt:=hF z
  let ε : (BoundaryAxis×F) ≃L[ℝ] Plane:=hAt.equiv
  let l : F→ₗ[ℝ] Plane:=ε.toLinearMap.comp (LinearMap.inr ℝ BoundaryAxis F)
  have hl : Function.Injective l := by
    intro a b hab
    have he:=ε.injective hab
    simpa using congrArg Prod.snd he
  let _ : FiniteDimensional ℝ F:=FiniteDimensional.of_injective l hl
  have hdim:=ε.toLinearEquiv.finrank_eq
  have h1 : Module.finrank ℝ BoundaryAxis=1:=by simp [BoundaryAxis]
  have h2 : Module.finrank ℝ Plane=2:=by simp [Plane]
  have heq : Module.finrank ℝ F=Module.finrank ℝ BoundaryAxis := by
    rw [Module.finrank_prod,h1,h2] at hdim
    rw [h1]
    omega
  let e : F≃L[ℝ] BoundaryAxis:=ContinuousLinearEquiv.ofFinrankEq heq
  exact hAt.trans_F e


/-- Literal real coordinate of the actual one-dimensional native model. -/
def axisReal : BoundaryAxis≃L[ℝ] ℝ :=
  (EuclideanSpace.equiv (𝕜:=ℝ) (ι:=Fin 1)).trans (ContinuousLinearEquiv.piUnique ℝ (fun _ : Fin 1=>ℝ))

@[simp] theorem axisReal_apply (u : BoundaryAxis) : axisReal u=u 0 := rfl

/-- Actual continuous-linear adapter: complement normal first, original Circle tangent second.
Product max norm and Euclidean L2 norm are related by a genuine CL equivalence, not identified. -/
def axisPairToEuclidean : (BoundaryAxis×BoundaryAxis)≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((axisReal.prodCongr axisReal).trans (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)).trans
    ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans rawToEuclidean)

@[simp] theorem axisPairToEuclidean_normal (u v : BoundaryAxis) : axisPairToEuclidean (u,v) 0=v 0 := rfl
@[simp] theorem axisPairToEuclidean_tangent (u v : BoundaryAxis) : axisPairToEuclidean (u,v) 1=u 0 := rfl


/-- Actual target coordinate adapter of a genuine strong immersion chart. -/
def immersionTargetCoordinates (m : ℕ) (hm : 0<m) (z : Circle)
    (h : Manifold.IsImmersionAtOfComplement BoundaryAxis (𝓡 1) 𝓘(ℝ, Plane) ∞
      (actualSeifertCircle m hm none) z) : Plane≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  h.equiv.symm.trans axisPairToEuclidean

/-- The genuine ambient target chart, normalized to normal-first native Euclidean2 coordinates. -/
def normalizedBoundaryTargetChart (m : ℕ) (hm : 0<m) (z : Circle)
    (h : Manifold.IsImmersionAtOfComplement BoundaryAxis (𝓡 1) 𝓘(ℝ, Plane) ∞
      (actualSeifertCircle m hm none) z) : OpenPartialHomeomorph Plane (EuclideanSpace ℝ (Fin 2)) :=
  h.codChart.trans (immersionTargetCoordinates m hm z h).toHomeomorph.toOpenPartialHomeomorph

@[simp] theorem normalizedBoundaryTargetChart_apply (m : ℕ) (hm : 0<m) (z : Circle)
    (h : Manifold.IsImmersionAtOfComplement BoundaryAxis (𝓡 1) 𝓘(ℝ, Plane) ∞
      (actualSeifertCircle m hm none) z) (q : Plane) :
    normalizedBoundaryTargetChart m hm z h q=immersionTargetCoordinates m hm z h (h.codChart q) := rfl

@[simp] theorem normalizedBoundaryTargetChart_source (m : ℕ) (hm : 0<m) (z : Circle)
    (h : Manifold.IsImmersionAtOfComplement BoundaryAxis (𝓡 1) 𝓘(ℝ, Plane) ∞
      (actualSeifertCircle m hm none) z) :
    (normalizedBoundaryTargetChart m hm z h).source=h.codChart.source := by
  simp [normalizedBoundaryTargetChart]

/-- True written coordinates on the actual source chart target, using the PROVED native normal form. -/
theorem normalizedBoundaryTargetChart_source_normalform (m : ℕ) (hm : 0<m) (z : Circle)
    (h : Manifold.IsImmersionAtOfComplement BoundaryAxis (𝓡 1) 𝓘(ℝ, Plane) ∞
      (actualSeifertCircle m hm none) z) (u : BoundaryAxis) (hu : u∈h.domChart.target) :
    normalizedBoundaryTargetChart m hm z h (actualSeifertCircle m hm none (h.domChart.symm u))=
      axisPairToEuclidean (u,0) := by
  have hu' : u∈(h.domChart.extend (𝓡 1)).target :=by simpa only [mfld_simps] using hu
  have he:=h.writtenInCharts hu'
  have he' : h.codChart (actualSeifertCircle m hm none (h.domChart.symm u))=h.equiv (u,0) := by
    simpa only [Function.comp_apply,mfld_simps] using he
  rw [normalizedBoundaryTargetChart_apply,he']
  simp only [immersionTargetCoordinates,ContinuousLinearEquiv.trans_apply,ContinuousLinearEquiv.symm_apply_apply]

/-- Literal actual family producer; its normal form comes from the frozen native strong embedding. -/
def actualBoundaryAmbientChart (m : ℕ) (hm : 0<m) (z : Circle) :
    OpenPartialHomeomorph Plane (EuclideanSpace ℝ (Fin 2)) :=
  normalizedBoundaryTargetChart m hm z (actualCircle_isImmersionAt_axisComplement m hm z)


@[simp] theorem normalizedBoundaryTargetChart_symm_apply (m : ℕ) (hm : 0<m) (z : Circle)
    (h : Manifold.IsImmersionAtOfComplement BoundaryAxis (𝓡 1) 𝓘(ℝ, Plane) ∞
      (actualSeifertCircle m hm none) z) (u : EuclideanSpace ℝ (Fin 2)) :
    (normalizedBoundaryTargetChart m hm z h).symm u=
      h.codChart.symm ((immersionTargetCoordinates m hm z h).symm u) := rfl

@[simp] theorem normalizedBoundaryTargetChart_target (m : ℕ) (hm : 0<m) (z : Circle)
    (h : Manifold.IsImmersionAtOfComplement BoundaryAxis (𝓡 1) 𝓘(ℝ, Plane) ∞
      (actualSeifertCircle m hm none) z) :
    (normalizedBoundaryTargetChart m hm z h).target=
      immersionTargetCoordinates m hm z h ''h.codChart.target := by
  rw [←(normalizedBoundaryTargetChart m hm z h).image_source_eq_target,normalizedBoundaryTargetChart_source]
  calc normalizedBoundaryTargetChart m hm z h ''h.codChart.source=
      immersionTargetCoordinates m hm z h ''(h.codChart ''h.codChart.source) := by
        change (fun q=>immersionTargetCoordinates m hm z h (h.codChart q)) ''h.codChart.source=
          immersionTargetCoordinates m hm z h ''(h.codChart ''h.codChart.source)
        exact (Set.image_image (immersionTargetCoordinates m hm z h) h.codChart h.codChart.source).symm
       _ =_ := by rw [h.codChart.image_source_eq_target]

/-- True ambient C∞ on the actual OPEN chart source, from the genuine native maximal atlas. -/
theorem normalizedBoundaryTargetChart_contDiffOn (m : ℕ) (hm : 0<m) (z : Circle)
    (h : Manifold.IsImmersionAtOfComplement BoundaryAxis (𝓡 1) 𝓘(ℝ, Plane) ∞
      (actualSeifertCircle m hm none) z) :
    ContDiffOn ℝ ∞ (normalizedBoundaryTargetChart m hm z h) (normalizedBoundaryTargetChart m hm z h).source := by
  have hc : ContDiffOn ℝ ∞ h.codChart h.codChart.source :=
    (contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).contDiffOn
  have hl : ContDiff ℝ ∞ (immersionTargetCoordinates m hm z h):=(immersionTargetCoordinates m hm z h).contDiff
  rw [normalizedBoundaryTargetChart_source]
  change ContDiffOn ℝ ∞ (fun q=>immersionTargetCoordinates m hm z h (h.codChart q)) h.codChart.source
  exact hl.comp_contDiffOn hc

/-- True ambient C∞ inverse on its actual OPEN image, not a clamped halfspace inverse assumption. -/
theorem normalizedBoundaryTargetChart_symm_contDiffOn (m : ℕ) (hm : 0<m) (z : Circle)
    (h : Manifold.IsImmersionAtOfComplement BoundaryAxis (𝓡 1) 𝓘(ℝ, Plane) ∞
      (actualSeifertCircle m hm none) z) :
    ContDiffOn ℝ ∞ (normalizedBoundaryTargetChart m hm z h).symm (normalizedBoundaryTargetChart m hm z h).target := by
  have hc : ContDiffOn ℝ ∞ h.codChart.symm h.codChart.target :=
    (contMDiffOn_symm_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).contDiffOn
  have hl : ContDiff ℝ ∞ (immersionTargetCoordinates m hm z h).symm :=
    (immersionTargetCoordinates m hm z h).symm.contDiff
  rw [normalizedBoundaryTargetChart_target]
  change ContDiffOn ℝ ∞ (fun u=>h.codChart.symm ((immersionTargetCoordinates m hm z h).symm u))
    (immersionTargetCoordinates m hm z h ''h.codChart.target)
  apply hc.comp hl.contDiffOn
  rintro u ⟨v,hv,rfl⟩
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using hv



/-- Actual normal form on the TRUE Circle-chart source, including original clock endpoints. -/
theorem normalizedBoundaryTargetChart_on_domSource (m : ℕ) (hm : 0<m) (z : Circle)
    (h : Manifold.IsImmersionAtOfComplement BoundaryAxis (𝓡 1) 𝓘(ℝ, Plane) ∞
      (actualSeifertCircle m hm none) z) (w : Circle) (hw : w∈h.domChart.source) :
    normalizedBoundaryTargetChart m hm z h (actualSeifertCircle m hm none w)=
      axisPairToEuclidean (h.domChart w,0) := by
  have hn:=normalizedBoundaryTargetChart_source_normalform m hm z h (h.domChart w) (h.domChart.map_source hw)
  simpa only [h.domChart.left_inv hw] using hn

/-- Literal tangent projection in normalized ambient coordinates; it is a genuine CL map. -/
def boundaryTangentCoordinate : EuclideanSpace ℝ (Fin 2)→L[ℝ] BoundaryAxis :=
  (ContinuousLinearMap.fst ℝ BoundaryAxis BoundaryAxis).comp axisPairToEuclidean.symm.toContinuousLinearMap

@[simp] theorem boundaryTangentCoordinate_axis (u v : BoundaryAxis) :
    boundaryTangentCoordinate (axisPairToEuclidean (u,v))=u := by
  simp [boundaryTangentCoordinate,ContinuousLinearMap.comp_apply]

@[simp] theorem boundaryTangentCoordinate_apply (w : EuclideanSpace ℝ (Fin 2)) :
    boundaryTangentCoordinate w 0=w 1 := by
  obtain ⟨⟨u,v⟩,rfl⟩:=axisPairToEuclidean.surjective w
  simp only [boundaryTangentCoordinate_axis,axisPairToEuclidean_tangent]

/-- A zero actual normal coordinate is exactly a point on the native tangent axis. -/
theorem boundary_normal_zero_reconstruct (w : EuclideanSpace ℝ (Fin 2)) (hw : w 0=0) :
    w=axisPairToEuclidean (boundaryTangentCoordinate w,0) := by
  obtain ⟨⟨u,v⟩,rfl⟩:=axisPairToEuclidean.surjective w
  have hv : v=0 := by
    apply axisReal.injective
    simpa only [map_zero,axisReal_apply,axisPairToEuclidean_normal] using hw
  rw [hv,boundaryTangentCoordinate_axis]

@[simp] theorem normalizedBoundaryTargetChart_center_normal (m : ℕ) (hm : 0<m) (z : Circle)
    (h : Manifold.IsImmersionAtOfComplement BoundaryAxis (𝓡 1) 𝓘(ℝ, Plane) ∞
      (actualSeifertCircle m hm none) z) :
    normalizedBoundaryTargetChart m hm z h (actualSeifertCircle m hm none z) 0=0 := by
  rw [normalizedBoundaryTargetChart_on_domSource m hm z h z h.mem_domChart_source]
  simp only [axisPairToEuclidean_normal,WithLp.ofLp_zero,Pi.zero_apply]

/-- Converse axis equation with BOTH genuine chart-domain guards. No junk inverse is used. -/
theorem normalizedBoundaryTargetChart_axis_inverse (m : ℕ) (hm : 0<m) (z : Circle)
    (h : Manifold.IsImmersionAtOfComplement BoundaryAxis (𝓡 1) 𝓘(ℝ, Plane) ∞
      (actualSeifertCircle m hm none) z) (q : Plane)
    (hq : q∈(normalizedBoundaryTargetChart m hm z h).source)
    (hn : normalizedBoundaryTargetChart m hm z h q 0=0)
    (ht : boundaryTangentCoordinate (normalizedBoundaryTargetChart m hm z h q)∈h.domChart.target) :
    q∈actualSeifertCircle m hm none ''h.domChart.source := by
  let κ:=normalizedBoundaryTargetChart m hm z h
  let u:=boundaryTangentCoordinate (κ q)
  have hu : u∈h.domChart.target:=ht
  have hw : h.domChart.symm u∈h.domChart.source:=h.domChart.map_target hu
  have hγ : actualSeifertCircle m hm none (h.domChart.symm u)∈κ.source := by
    rw [normalizedBoundaryTargetChart_source]
    exact h.source_subset_preimage_source hw
  have he : q=actualSeifertCircle m hm none (h.domChart.symm u) := by
    apply κ.injOn hq hγ
    rw [normalizedBoundaryTargetChart_source_normalform m hm z h u hu]
    exact boundary_normal_zero_reconstruct (κ q) hn
  exact ⟨h.domChart.symm u,hw,he.symm⟩

/-- Actual target-ball production: excludes every nonincident WHOLE-frontier arc and keeps
all tangent-axis inverses in the genuine Circle chart. The radius is constructed, not supplied. -/
theorem exists_normalizedBoundaryTargetChart_axis_ball (m : ℕ) (hm : 0<m) (z : Circle)
    (h : Manifold.IsImmersionAtOfComplement BoundaryAxis (𝓡 1) 𝓘(ℝ, Plane) ∞
      (actualSeifertCircle m hm none) z) :
    ∃δ : ℝ,0<δ ∧
      Metric.ball (normalizedBoundaryTargetChart m hm z h (actualSeifertCircle m hm none z)) δ
        ⊆(normalizedBoundaryTargetChart m hm z h).target ∧
      (∀u∈Metric.ball (normalizedBoundaryTargetChart m hm z h (actualSeifertCircle m hm none z)) δ,
        boundaryTangentCoordinate u∈h.domChart.target) ∧
      (∀q∈(normalizedBoundaryTargetChart m hm z h).source,
        normalizedBoundaryTargetChart m hm z h q∈
          Metric.ball (normalizedBoundaryTargetChart m hm z h (actualSeifertCircle m hm none z)) δ →
        (q∈frontier (outerPlanarCarrier m hm) ↔normalizedBoundaryTargetChart m hm z h q 0=0)) := by
  let γ:=actualSeifertCircle m hm none
  let κ:=normalizedBoundaryTargetChart m hm z h
  obtain ⟨V,hV,hzV,hVsingle⟩:=exists_boundary_single_arc_neighborhood m hm z h.domChart.source
    h.domChart.open_source h.mem_domChart_source
  let W:=(κ.target∩κ.symm ⁻¹' V)∩boundaryTangentCoordinate ⁻¹' h.domChart.target
  have hW : IsOpen W:=(κ.isOpen_inter_preimage_symm hV).inter
    (h.domChart.open_target.preimage boundaryTangentCoordinate.continuous)
  have hzsource : γ z∈κ.source := by
    rw [normalizedBoundaryTargetChart_source]
    exact h.mem_codChart_source
  have hzW : κ (γ z)∈W := by
    refine ⟨⟨κ.map_source hzsource,?_⟩,?_⟩
    · change κ.symm (κ (γ z))∈V
      rw [κ.left_inv hzsource]
      exact hzV
    · change boundaryTangentCoordinate (κ (γ z))∈h.domChart.target
      rw [normalizedBoundaryTargetChart_on_domSource m hm z h z h.mem_domChart_source,
        boundaryTangentCoordinate_axis]
      exact h.domChart.map_source h.mem_domChart_source
  obtain ⟨δ,hδ,hball⟩:=Metric.isOpen_iff.mp hW _ hzW
  refine ⟨δ,hδ,fun u hu=>(hball hu).1.1,fun u hu=>(hball hu).2,?_⟩
  intro q hq hqb
  constructor
  · intro hqfr
    have hqV : q∈V := by
      have hin : κ.symm (κ q)∈V:=(hball hqb).1.2
      simpa only [κ.left_inv hq] using hin
    obtain ⟨w,hw,he⟩:=hVsingle ⟨hqfr,hqV⟩
    rw [←he,normalizedBoundaryTargetChart_on_domSource m hm z h w hw]
    simp only [axisPairToEuclidean_normal,WithLp.ofLp_zero,Pi.zero_apply]
  · intro hn
    obtain ⟨w,hw,rfl⟩:=normalizedBoundaryTargetChart_axis_inverse m hm z h q hq hn ((hball hqb).2)
    exact actualCircle_mem_frontier m hm w

/-- Family-level axis ball from the actual frozen strong embedding, without a normal-form input. -/
theorem exists_actualBoundaryAmbientChart_axis_ball (m : ℕ) (hm : 0<m) (z : Circle) :
    ∃δ : ℝ,0<δ ∧
      Metric.ball (actualBoundaryAmbientChart m hm z (actualSeifertCircle m hm none z)) δ
        ⊆(actualBoundaryAmbientChart m hm z).target ∧
      (∀q∈(actualBoundaryAmbientChart m hm z).source,
        actualBoundaryAmbientChart m hm z q∈
          Metric.ball (actualBoundaryAmbientChart m hm z (actualSeifertCircle m hm none z)) δ →
        (q∈frontier (outerPlanarCarrier m hm) ↔actualBoundaryAmbientChart m hm z q 0=0)) := by
  obtain ⟨δ,hδ,hball,ht,he⟩:=exists_normalizedBoundaryTargetChart_axis_ball m hm z
    (actualCircle_isImmersionAt_axisComplement m hm z)
  exact ⟨δ,hδ,hball,he⟩



/-- Actual scalar normal projection, needed for convexity of the two literal half-balls. -/
def boundaryNormalCoordinate : EuclideanSpace ℝ (Fin 2)→L[ℝ] ℝ :=
  axisReal.toContinuousLinearMap.comp ((ContinuousLinearMap.snd ℝ BoundaryAxis BoundaryAxis).comp
    axisPairToEuclidean.symm.toContinuousLinearMap)

@[simp] theorem boundaryNormalCoordinate_apply (w : EuclideanSpace ℝ (Fin 2)) :
    boundaryNormalCoordinate w=w 0 := by
  obtain ⟨⟨u,v⟩,rfl⟩:=axisPairToEuclidean.surjective w
  simp [boundaryNormalCoordinate,ContinuousLinearMap.comp_apply]

/-- The two ACTUAL open half-balls, in genuine Euclidean L2 coordinates. -/
def positiveNormalHalfBall (c : EuclideanSpace ℝ (Fin 2)) (δ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.ball c δ∩{w | 0<w 0}

def negativeNormalHalfBall (c : EuclideanSpace ℝ (Fin 2)) (δ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.ball c δ∩{w | w 0<0}

theorem positiveNormalHalfBall_isPreconnected (c : EuclideanSpace ℝ (Fin 2)) (δ : ℝ) :
    IsPreconnected (positiveNormalHalfBall c δ) := by
  have hh : Convex ℝ {w : EuclideanSpace ℝ (Fin 2) | 0<w 0} := by
    have he : {w : EuclideanSpace ℝ (Fin 2) | 0<w 0}=boundaryNormalCoordinate ⁻¹' Ioi (0:ℝ) := by
      ext w
      simp only [Set.mem_ofPred_eq,Set.mem_preimage,Set.mem_Ioi,boundaryNormalCoordinate_apply]
    rw [he]
    exact (convex_Ioi (0:ℝ)).linear_preimage boundaryNormalCoordinate.toLinearMap
  exact ((convex_ball c δ).inter hh).isPreconnected

theorem negativeNormalHalfBall_isPreconnected (c : EuclideanSpace ℝ (Fin 2)) (δ : ℝ) :
    IsPreconnected (negativeNormalHalfBall c δ) := by
  have hh : Convex ℝ {w : EuclideanSpace ℝ (Fin 2) | w 0<0} := by
    have he : {w : EuclideanSpace ℝ (Fin 2) | w 0<0}=boundaryNormalCoordinate ⁻¹' Iio (0:ℝ) := by
      ext w
      simp only [Set.mem_ofPred_eq,Set.mem_preimage,Set.mem_Iio,boundaryNormalCoordinate_apply]
    rw [he]
    exact (convex_Iio (0:ℝ)).linear_preimage boundaryNormalCoordinate.toLinearMap
  exact ((convex_ball c δ).inter hh).isPreconnected

/-- Each true inverse half-ball is connected and avoids the WHOLE frontier.
The target and axis guards here are supplied by the radius producer above. -/
theorem normalizedBoundaryTargetChart_halfBall_constant (m : ℕ) (hm : 0<m) (z : Circle)
    (h : Manifold.IsImmersionAtOfComplement BoundaryAxis (𝓡 1) 𝓘(ℝ, Plane) ∞
      (actualSeifertCircle m hm none) z) (δ : ℝ)
    (hball : Metric.ball (normalizedBoundaryTargetChart m hm z h (actualSeifertCircle m hm none z)) δ
      ⊆(normalizedBoundaryTargetChart m hm z h).target)
    (haxis : ∀q∈(normalizedBoundaryTargetChart m hm z h).source,
      normalizedBoundaryTargetChart m hm z h q∈
        Metric.ball (normalizedBoundaryTargetChart m hm z h (actualSeifertCircle m hm none z)) δ →
      (q∈frontier (outerPlanarCarrier m hm) ↔normalizedBoundaryTargetChart m hm z h q 0=0)) :
    (((normalizedBoundaryTargetChart m hm z h).symm ''
        positiveNormalHalfBall (normalizedBoundaryTargetChart m hm z h (actualSeifertCircle m hm none z)) δ
        ⊆interior (outerPlanarCarrier m hm)) ∨
      ((normalizedBoundaryTargetChart m hm z h).symm ''
        positiveNormalHalfBall (normalizedBoundaryTargetChart m hm z h (actualSeifertCircle m hm none z)) δ
        ⊆(outerPlanarCarrier m hm)ᶜ)) ∧
    (((normalizedBoundaryTargetChart m hm z h).symm ''
        negativeNormalHalfBall (normalizedBoundaryTargetChart m hm z h (actualSeifertCircle m hm none z)) δ
        ⊆interior (outerPlanarCarrier m hm)) ∨
      ((normalizedBoundaryTargetChart m hm z h).symm ''
        negativeNormalHalfBall (normalizedBoundaryTargetChart m hm z h (actualSeifertCircle m hm none z)) δ
        ⊆(outerPlanarCarrier m hm)ᶜ)) := by
  let κ:=normalizedBoundaryTargetChart m hm z h
  let c:=κ (actualSeifertCircle m hm none z)
  constructor
  · apply preconnected_off_frontier_constant
    · apply (positiveNormalHalfBall_isPreconnected c δ).image κ.symm
      exact κ.symm.continuousOn.mono (fun _ hw=>hball hw.1)
    · rintro q ⟨w,hw,rfl⟩ hfr
      have hwt:=hball hw.1
      have hb : κ (κ.symm w)∈Metric.ball c δ := by
        rw [κ.right_inv hwt]
        exact hw.1
      have hzero:=(haxis (κ.symm w) (κ.map_target hwt) hb).mp hfr
      change κ (κ.symm w) 0=0 at hzero
      rw [κ.right_inv hwt] at hzero
      exact (ne_of_gt hw.2) hzero
  · apply preconnected_off_frontier_constant
    · apply (negativeNormalHalfBall_isPreconnected c δ).image κ.symm
      exact κ.symm.continuousOn.mono (fun _ hw=>hball hw.1)
    · rintro q ⟨w,hw,rfl⟩ hfr
      have hwt:=hball hw.1
      have hb : κ (κ.symm w)∈Metric.ball c δ := by
        rw [κ.right_inv hwt]
        exact hw.1
      have hzero:=(haxis (κ.symm w) (κ.map_target hwt) hb).mp hfr
      change κ (κ.symm w) 0=0 at hzero
      rw [κ.right_inv hwt] at hzero
      exact (ne_of_lt hw.2) hzero

/-- The actual two half-balls have OPPOSITE inside/outside membership. Actual regular-closedness
supplies an inside point; actual boundary supplies an outside point. No planar separation theorem
or desired inside certificate is assumed. -/
theorem normalizedBoundaryTargetChart_ball_side (m : ℕ) (hm : 0<m) (z : Circle)
    (h : Manifold.IsImmersionAtOfComplement BoundaryAxis (𝓡 1) 𝓘(ℝ, Plane) ∞
      (actualSeifertCircle m hm none) z) (δ : ℝ) (hδ : 0<δ)
    (hball : Metric.ball (normalizedBoundaryTargetChart m hm z h (actualSeifertCircle m hm none z)) δ
      ⊆(normalizedBoundaryTargetChart m hm z h).target)
    (haxis : ∀q∈(normalizedBoundaryTargetChart m hm z h).source,
      normalizedBoundaryTargetChart m hm z h q∈
        Metric.ball (normalizedBoundaryTargetChart m hm z h (actualSeifertCircle m hm none z)) δ →
      (q∈frontier (outerPlanarCarrier m hm) ↔normalizedBoundaryTargetChart m hm z h q 0=0)) :
    (∀q∈(normalizedBoundaryTargetChart m hm z h).source,
      normalizedBoundaryTargetChart m hm z h q∈
        Metric.ball (normalizedBoundaryTargetChart m hm z h (actualSeifertCircle m hm none z)) δ →
      (q∈outerPlanarCarrier m hm ↔0≤normalizedBoundaryTargetChart m hm z h q 0)) ∨
    (∀q∈(normalizedBoundaryTargetChart m hm z h).source,
      normalizedBoundaryTargetChart m hm z h q∈
        Metric.ball (normalizedBoundaryTargetChart m hm z h (actualSeifertCircle m hm none z)) δ →
      (q∈outerPlanarCarrier m hm ↔normalizedBoundaryTargetChart m hm z h q 0≤0)) := by
  let γ:=actualSeifertCircle m hm none
  let κ:=normalizedBoundaryTargetChart m hm z h
  let c:=κ (γ z)
  let Cplus:=κ.symm ''positiveNormalHalfBall c δ
  let Cminus:=κ.symm ''negativeNormalHalfBall c δ
  let O:=κ.source∩κ ⁻¹' Metric.ball c δ
  have hO : IsOpen O:=κ.isOpen_inter_preimage Metric.isOpen_ball
  have hzsource : γ z∈κ.source := by
    rw [normalizedBoundaryTargetChart_source]
    exact h.mem_codChart_source
  have hzO : γ z∈O:=⟨hzsource,Metric.mem_ball_self hδ⟩
  obtain ⟨⟨pin,hpinO,hpinI⟩,⟨pout,hpoutO,hpoutN⟩⟩:=
    actualBoundary_neighborhood_inside_outside m hm z O hO hzO
  obtain ⟨hplus,hminus⟩:=normalizedBoundaryTargetChart_halfBall_constant m hm z h δ hball haxis
  have hpos (q : Plane) (hq : q∈O) (hn : 0<κ q 0) : q∈Cplus :=
    ⟨κ q,⟨hq.2,hn⟩,κ.left_inv hq.1⟩
  have hneg (q : Plane) (hq : q∈O) (hn : κ q 0<0) : q∈Cminus :=
    ⟨κ q,⟨hq.2,hn⟩,κ.left_inv hq.1⟩
  have hzero (q : Plane) (hq : q∈O) (hn : κ q 0=0) : q∈outerPlanarCarrier m hm := by
    have hfr:=(haxis q hq.1 hq.2).mpr hn
    rw [frontier,(outerPlanarCarrier_isCompact m hm).isClosed.closure_eq] at hfr
    exact hfr.1
  rcases hplus with hpI|hpN
  · have houtneg : κ pout 0<0 := by
      rcases lt_trichotomy (κ pout 0) 0 with hn|hn|hn
      · exact hn
      · exact False.elim (hpoutN (hzero pout hpoutO hn))
      · exact False.elim (hpoutN (interior_subset (hpI (hpos pout hpoutO hn))))
    have hmN : Cminus⊆(outerPlanarCarrier m hm)ᶜ := by
      rcases hminus with hmI|hmN
      · exact False.elim (hpoutN (interior_subset (hmI (hneg pout hpoutO houtneg))))
      · exact hmN
    left
    intro q hq hqb
    have hqO : q∈O:=⟨hq,hqb⟩
    constructor
    · intro hqm
      by_contra hn
      exact hmN (hneg q hqO (lt_of_not_ge hn)) hqm
    · intro hn
      rcases lt_or_eq_of_le hn with hn|hn
      · exact interior_subset (hpI (hpos q hqO hn))
      · exact hzero q hqO hn.symm
  · have hinneg : κ pin 0<0 := by
      rcases lt_trichotomy (κ pin 0) 0 with hn|hn|hn
      · exact hn
      · have hfr:=(haxis pin hpinO.1 hpinO.2).mpr hn
        exact False.elim (hfr.2 hpinI)
      · exact False.elim (hpN (hpos pin hpinO hn) (interior_subset hpinI))
    have hmI : Cminus⊆interior (outerPlanarCarrier m hm) := by
      rcases hminus with hmI|hmN
      · exact hmI
      · exact False.elim (hmN (hneg pin hpinO hinneg) (interior_subset hpinI))
    right
    intro q hq hqb
    have hqO : q∈O:=⟨hq,hqb⟩
    constructor
    · intro hqm
      by_contra hn
      exact hpN (hpos q hqO (lt_of_not_ge hn)) hqm
    · intro hn
      rcases lt_or_eq_of_le hn with hn|hn
      · exact interior_subset (hmI (hneg q hqO hn))
      · exact hzero q hqO hn



/-- Restriction to a TRUE target ball; map and inverse remain the actual smooth ambient maps. -/
def targetBallRestriction (κ : OpenPartialHomeomorph Plane (EuclideanSpace ℝ (Fin 2)))
    (c : EuclideanSpace ℝ (Fin 2)) (δ : ℝ) : OpenPartialHomeomorph Plane (EuclideanSpace ℝ (Fin 2)) :=
  κ.trans (OpenPartialHomeomorph.ofSet (Metric.ball c δ) Metric.isOpen_ball)

@[simp] theorem targetBallRestriction_apply (κ : OpenPartialHomeomorph Plane (EuclideanSpace ℝ (Fin 2)))
    (c : EuclideanSpace ℝ (Fin 2)) (δ : ℝ) (q : Plane) : targetBallRestriction κ c δ q=κ q := rfl

@[simp] theorem targetBallRestriction_symm_apply (κ : OpenPartialHomeomorph Plane (EuclideanSpace ℝ (Fin 2)))
    (c : EuclideanSpace ℝ (Fin 2)) (δ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    (targetBallRestriction κ c δ).symm u=κ.symm u := rfl

@[simp] theorem targetBallRestriction_source (κ : OpenPartialHomeomorph Plane (EuclideanSpace ℝ (Fin 2)))
    (c : EuclideanSpace ℝ (Fin 2)) (δ : ℝ) :
    (targetBallRestriction κ c δ).source=κ.source∩κ ⁻¹' Metric.ball c δ := rfl

@[simp] theorem targetBallRestriction_target (κ : OpenPartialHomeomorph Plane (EuclideanSpace ℝ (Fin 2)))
    (c : EuclideanSpace ℝ (Fin 2)) (δ : ℝ) :
    (targetBallRestriction κ c δ).target=Metric.ball c δ∩(OpenPartialHomeomorph.ofSet (Metric.ball c δ)
      Metric.isOpen_ball).symm ⁻¹' κ.target := rfl

/-- Genuine linear sign change, preserving open chart smoothness in both directions. -/
def ambientChartPostLinear (κ : OpenPartialHomeomorph Plane (EuclideanSpace ℝ (Fin 2)))
    (L : EuclideanSpace ℝ (Fin 2)≃L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    OpenPartialHomeomorph Plane (EuclideanSpace ℝ (Fin 2)) :=
  κ.trans L.toHomeomorph.toOpenPartialHomeomorph

@[simp] theorem ambientChartPostLinear_apply (κ : OpenPartialHomeomorph Plane (EuclideanSpace ℝ (Fin 2)))
    (L : EuclideanSpace ℝ (Fin 2)≃L[ℝ] EuclideanSpace ℝ (Fin 2)) (q : Plane) :
    ambientChartPostLinear κ L q=L (κ q) := rfl

@[simp] theorem ambientChartPostLinear_symm_apply (κ : OpenPartialHomeomorph Plane (EuclideanSpace ℝ (Fin 2)))
    (L : EuclideanSpace ℝ (Fin 2)≃L[ℝ] EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 2)) :
    (ambientChartPostLinear κ L).symm u=κ.symm (L.symm u) := rfl

@[simp] theorem ambientChartPostLinear_source (κ : OpenPartialHomeomorph Plane (EuclideanSpace ℝ (Fin 2)))
    (L : EuclideanSpace ℝ (Fin 2)≃L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    (ambientChartPostLinear κ L).source=κ.source := by simp [ambientChartPostLinear]

@[simp] theorem ambientChartPostLinear_target (κ : OpenPartialHomeomorph Plane (EuclideanSpace ℝ (Fin 2)))
    (L : EuclideanSpace ℝ (Fin 2)≃L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    (ambientChartPostLinear κ L).target=L ''κ.target := by
  rw [←(ambientChartPostLinear κ L).image_source_eq_target,ambientChartPostLinear_source]
  calc ambientChartPostLinear κ L ''κ.source=L ''(κ ''κ.source) := by
        change (fun q=>L (κ q)) ''κ.source=L ''(κ ''κ.source)
        exact (Set.image_image L κ κ.source).symm
       _ =_ := by rw [κ.image_source_eq_target]

theorem ambientChartPostLinear_contDiffOn (κ : OpenPartialHomeomorph Plane (EuclideanSpace ℝ (Fin 2)))
    (L : EuclideanSpace ℝ (Fin 2)≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hκ : ContDiffOn ℝ ∞ κ κ.source) :
    ContDiffOn ℝ ∞ (ambientChartPostLinear κ L) (ambientChartPostLinear κ L).source := by
  rw [ambientChartPostLinear_source]
  exact L.contDiff.comp_contDiffOn hκ

theorem ambientChartPostLinear_symm_contDiffOn (κ : OpenPartialHomeomorph Plane (EuclideanSpace ℝ (Fin 2)))
    (L : EuclideanSpace ℝ (Fin 2)≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hκ : ContDiffOn ℝ ∞ κ.symm κ.target) :
    ContDiffOn ℝ ∞ (ambientChartPostLinear κ L).symm (ambientChartPostLinear κ L).target := by
  rw [ambientChartPostLinear_target]
  apply hκ.comp L.symm.contDiff.contDiffOn
  rintro u ⟨v,hv,rfl⟩
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using hv

/-- Actual inward ambient chart: whole actual membership becomes the literal native halfspace.
The chart, its inverse, neighborhood and side are all constructed from the genuine family. -/
theorem exists_inwardBoundaryAmbientChart (m : ℕ) (hm : 0<m) (z : Circle) :
    ∃κ : OpenPartialHomeomorph Plane (EuclideanSpace ℝ (Fin 2)),
      actualSeifertCircle m hm none z∈κ.source ∧κ (actualSeifertCircle m hm none z) 0=0 ∧
      ContDiffOn ℝ ∞ κ κ.source ∧ContDiffOn ℝ ∞ κ.symm κ.target ∧
      (∀q∈κ.source,q∈outerPlanarCarrier m hm ↔0≤κ q 0) := by
  let h:=actualCircle_isImmersionAt_axisComplement m hm z
  let κ:=normalizedBoundaryTargetChart m hm z h
  let c:=κ (actualSeifertCircle m hm none z)
  obtain ⟨δ,hδ,hball,ht,haxis⟩:=exists_normalizedBoundaryTargetChart_axis_ball m hm z h
  let e:=targetBallRestriction κ c δ
  have hcenter : actualSeifertCircle m hm none z∈e.source := by
    refine ⟨?_,Metric.mem_ball_self hδ⟩
    change actualSeifertCircle m hm none z∈κ.source
    rw [normalizedBoundaryTargetChart_source]
    exact h.mem_codChart_source
  have hnormal : e (actualSeifertCircle m hm none z) 0=0:=
    normalizedBoundaryTargetChart_center_normal m hm z h
  have hforward : ContDiffOn ℝ ∞ e e.source :=
    (normalizedBoundaryTargetChart_contDiffOn m hm z h).mono (fun _ hq=>hq.1)
  have hinverse : ContDiffOn ℝ ∞ e.symm e.target :=
    (normalizedBoundaryTargetChart_symm_contDiffOn m hm z h).mono (fun _ hq=>hq.2)
  rcases normalizedBoundaryTargetChart_ball_side m hm z h δ hδ hball haxis with hplus|hminus
  · refine ⟨e,hcenter,hnormal,hforward,hinverse,?_⟩
    intro q hq
    exact hplus q hq.1 hq.2
  · let L : EuclideanSpace ℝ (Fin 2)≃L[ℝ] EuclideanSpace ℝ (Fin 2):=ContinuousLinearEquiv.neg ℝ
    let e':=ambientChartPostLinear e L
    refine ⟨e',?_,?_,ambientChartPostLinear_contDiffOn e L hforward,
      ambientChartPostLinear_symm_contDiffOn e L hinverse,?_⟩
    · rw [ambientChartPostLinear_source]
      exact hcenter
    · change (-e (actualSeifertCircle m hm none z)) 0=0
      simp only [PiLp.neg_apply,hnormal,neg_zero]
    · intro q hq
      have hqs : q∈e.source := by
        change q∈(ambientChartPostLinear e L).source at hq
        rwa [ambientChartPostLinear_source] at hq
      have he:=hminus q hqs.1 hqs.2
      change q∈outerPlanarCarrier m hm ↔e q 0≤0 at he
      change q∈outerPlanarCarrier m hm ↔0≤(-e q) 0
      simpa only [PiLp.neg_apply,neg_nonneg] using he

/-- Actual chosen inward ambient chart. Its verified properties are theorem outputs, not record fields. -/
def inwardBoundaryAmbientChart (m : ℕ) (hm : 0<m) (z : Circle) :
    OpenPartialHomeomorph Plane (EuclideanSpace ℝ (Fin 2)) :=
  (exists_inwardBoundaryAmbientChart m hm z).choose

theorem inwardBoundaryAmbientChart_spec (m : ℕ) (hm : 0<m) (z : Circle) :
    actualSeifertCircle m hm none z∈(inwardBoundaryAmbientChart m hm z).source ∧
    inwardBoundaryAmbientChart m hm z (actualSeifertCircle m hm none z) 0=0 ∧
    ContDiffOn ℝ ∞ (inwardBoundaryAmbientChart m hm z) (inwardBoundaryAmbientChart m hm z).source ∧
    ContDiffOn ℝ ∞ (inwardBoundaryAmbientChart m hm z).symm (inwardBoundaryAmbientChart m hm z).target ∧
    (∀q∈(inwardBoundaryAmbientChart m hm z).source,
      q∈outerPlanarCarrier m hm ↔0≤ inwardBoundaryAmbientChart m hm z q 0) :=
  (exists_inwardBoundaryAmbientChart m hm z).choose_spec



abbrev Carrier (m : ℕ) (hm : 0<m) := ↥(outerPlanarCarrier m hm)
abbrev NativeHalfSpace := EuclideanHalfSpace 2

/-- One actual point, used only for junk values outside genuine chart targets. -/
def carrierBase (m : ℕ) (hm : 0<m) : Carrier m hm :=
  ⟨actualSeifertCircle m hm none 1,actualCircle_mem_carrier m hm 1⟩

def halfSpaceRestrictedInverse (m : ℕ) (hm : 0<m)
    (κ : OpenPartialHomeomorph Plane (EuclideanSpace ℝ (Fin 2))) (u : NativeHalfSpace) : Carrier m hm := by
  classical
  exact if h : κ.symm ((𝓡∂ 2) u)∈outerPlanarCarrier m hm then ⟨κ.symm ((𝓡∂ 2) u),h⟩ else carrierBase m hm

/-- On the TRUE target this inverse is the actual ambient inverse, with no clamping extension claim. -/
theorem halfSpaceRestrictedInverse_ambient (m : ℕ) (hm : 0<m)
    (κ : OpenPartialHomeomorph Plane (EuclideanSpace ℝ (Fin 2)))
    (hside : ∀q∈κ.source,q∈outerPlanarCarrier m hm ↔0≤κ q 0)
    (u : NativeHalfSpace) (hu : (𝓡∂ 2) u∈κ.target) :
    (halfSpaceRestrictedInverse m hm κ u : Plane)=κ.symm ((𝓡∂ 2) u) := by
  have hmemb : κ.symm ((𝓡∂ 2) u)∈outerPlanarCarrier m hm :=
    (hside _ (κ.map_target hu)).mpr (by rw [κ.right_inv hu];exact u.property)
  simp only [halfSpaceRestrictedInverse,dite_eq_left hmemb]

/-- The native model inverse is used only on its actual halfspace range. -/
theorem halfSpaceForward_ambient (m : ℕ) (hm : 0<m)
    (κ : OpenPartialHomeomorph Plane (EuclideanSpace ℝ (Fin 2)))
    (hside : ∀q∈κ.source,q∈outerPlanarCarrier m hm ↔0≤κ q 0)
    (p : Carrier m hm) (hp : (p : Plane)∈κ.source) :
    (𝓡∂ 2) ((𝓡∂ 2).symm (κ (p : Plane)))=κ (p : Plane) := by
  apply (𝓡∂ 2).right_inv
  rw [range_modelWithCornersEuclideanHalfSpace]
  exact (hside _ hp).mp p.property

/-- Generic actual restriction helper. Its side premise is a proved output of the family producer;
it is not an input field of the actual family or a substitute for proving inside/outside. -/
def halfSpaceRestrictedChart (m : ℕ) (hm : 0<m)
    (κ : OpenPartialHomeomorph Plane (EuclideanSpace ℝ (Fin 2)))
    (hside : ∀q∈κ.source,q∈outerPlanarCarrier m hm ↔0≤κ q 0) :
    OpenPartialHomeomorph (Carrier m hm) NativeHalfSpace where
  toFun p:=(𝓡∂ 2).symm (κ (p : Plane))
  invFun:=halfSpaceRestrictedInverse m hm κ
  source:={p : Carrier m hm | (p : Plane)∈κ.source}
  target:={u : NativeHalfSpace | (𝓡∂ 2) u∈κ.target}
  map_source' := by
    intro p hp
    change (𝓡∂ 2) ((𝓡∂ 2).symm (κ (p : Plane)))∈κ.target
    rw [halfSpaceForward_ambient m hm κ hside p hp]
    exact κ.map_source hp
  map_target' := by
    intro u hu
    change (halfSpaceRestrictedInverse m hm κ u : Plane)∈κ.source
    rw [halfSpaceRestrictedInverse_ambient m hm κ hside u hu]
    exact κ.map_target hu
  left_inv' := by
    intro p hp
    apply Subtype.ext
    have ht : (𝓡∂ 2) ((𝓡∂ 2).symm (κ (p : Plane)))∈κ.target := by
      rw [halfSpaceForward_ambient m hm κ hside p hp]
      exact κ.map_source hp
    rw [halfSpaceRestrictedInverse_ambient m hm κ hside _ ht,
      halfSpaceForward_ambient m hm κ hside p hp,κ.left_inv hp]
  right_inv' := by
    intro u hu
    rw [halfSpaceRestrictedInverse_ambient m hm κ hside u hu,κ.right_inv hu]
    exact (𝓡∂ 2).left_inv u
  open_source:=κ.open_source.preimage continuous_subtype_val
  open_target:=κ.open_target.preimage (𝓡∂ 2).continuous_toFun
  continuousOn_toFun := by
    have hI : Continuous (𝓡∂ 2).symm:=by fun_prop
    exact hI.comp_continuousOn (κ.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hp=>hp))
  continuousOn_invFun := by
    have hc : ContinuousOn (fun u : NativeHalfSpace=>κ.symm ((𝓡∂ 2) u))
        {u : NativeHalfSpace | (𝓡∂ 2) u∈κ.target} :=
      κ.symm.continuousOn.comp (𝓡∂ 2).continuous_toFun.continuousOn (fun _ hu=>hu)
    have hv : ContinuousOn (fun u : NativeHalfSpace=>(halfSpaceRestrictedInverse m hm κ u : Plane))
        {u : NativeHalfSpace | (𝓡∂ 2) u∈κ.target} :=
      hc.congr (fun u hu=>halfSpaceRestrictedInverse_ambient m hm κ hside u hu)
    exact Topology.IsInducing.subtypeVal.continuousOn_iff.mpr hv

@[simp] theorem halfSpaceRestrictedChart_source (m : ℕ) (hm : 0<m)
    (κ : OpenPartialHomeomorph Plane (EuclideanSpace ℝ (Fin 2)))
    (hside : ∀q∈κ.source,q∈outerPlanarCarrier m hm ↔0≤κ q 0) :
    (halfSpaceRestrictedChart m hm κ hside).source={p : Carrier m hm | (p : Plane)∈κ.source} := rfl

@[simp] theorem halfSpaceRestrictedChart_target (m : ℕ) (hm : 0<m)
    (κ : OpenPartialHomeomorph Plane (EuclideanSpace ℝ (Fin 2)))
    (hside : ∀q∈κ.source,q∈outerPlanarCarrier m hm ↔0≤κ q 0) :
    (halfSpaceRestrictedChart m hm κ hside).target={u | (𝓡∂ 2) u∈κ.target} := rfl

@[simp] theorem halfSpaceRestrictedChart_apply (m : ℕ) (hm : 0<m)
    (κ : OpenPartialHomeomorph Plane (EuclideanSpace ℝ (Fin 2)))
    (hside : ∀q∈κ.source,q∈outerPlanarCarrier m hm ↔0≤κ q 0) (p : Carrier m hm) :
    halfSpaceRestrictedChart m hm κ hside p=(𝓡∂ 2).symm (κ (p : Plane)) := rfl

theorem halfSpaceRestrictedChart_symm_ambient (m : ℕ) (hm : 0<m)
    (κ : OpenPartialHomeomorph Plane (EuclideanSpace ℝ (Fin 2)))
    (hside : ∀q∈κ.source,q∈outerPlanarCarrier m hm ↔0≤κ q 0)
    (u : NativeHalfSpace) (hu : u∈(halfSpaceRestrictedChart m hm κ hside).target) :
    ((halfSpaceRestrictedChart m hm κ hside).symm u : Plane)=κ.symm ((𝓡∂ 2) u) :=
  halfSpaceRestrictedInverse_ambient m hm κ hside u hu

/-- Actual written ambient forward C∞ WITHIN the true carrier domain. This uses only
ModelWithCorners.contMDiffOn_symm on its genuine range, not open-neighborhood clamp regularity. -/
theorem halfSpaceRestrictedChart_ambient_contMDiffOn (m : ℕ) (hm : 0<m)
    (κ : OpenPartialHomeomorph Plane (EuclideanSpace ℝ (Fin 2)))
    (hside : ∀q∈κ.source,q∈outerPlanarCarrier m hm ↔0≤κ q 0)
    (hκ : ContDiffOn ℝ ∞ κ κ.source) :
    ContMDiffOn 𝓘(ℝ, Plane) (𝓡∂ 2) ∞ (fun q : Plane=>(𝓡∂ 2).symm (κ q))
      (outerPlanarCarrier m hm∩κ.source) := by
  apply (𝓡∂ 2).contMDiffOn_symm.comp (hκ.contMDiffOn.mono (fun _ hq=>hq.2))
  intro q hq
  rw [range_modelWithCornersEuclideanHalfSpace]
  exact (hside q hq.2).mp hq.1

/-- Genuine smooth native inverse on the actual relative-open target. -/
theorem halfSpaceRestrictedChart_symm_contMDiffOn (m : ℕ) (hm : 0<m)
    (κ : OpenPartialHomeomorph Plane (EuclideanSpace ℝ (Fin 2)))
    (hside : ∀q∈κ.source,q∈outerPlanarCarrier m hm ↔0≤κ q 0)
    (hκ : ContDiffOn ℝ ∞ κ.symm κ.target) :
    ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, Plane) ∞
      (fun u : NativeHalfSpace=>((halfSpaceRestrictedChart m hm κ hside).symm u : Plane))
      (halfSpaceRestrictedChart m hm κ hside).target := by
  have hc : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, Plane) ∞
      (fun u : NativeHalfSpace=>κ.symm ((𝓡∂ 2) u)) (halfSpaceRestrictedChart m hm κ hside).target :=
    hκ.contMDiffOn.comp (𝓡∂ 2).contMDiff.contMDiffOn (fun _ hu=>hu)
  exact hc.congr (fun u hu=>halfSpaceRestrictedChart_symm_ambient m hm κ hside u hu)




/-- Actual Euclidean2 positive normal unit, unrelated to raw Pi max norm. -/
def carrierPositiveUnit : EuclideanSpace ℝ (Fin 2):=WithLp.toLp 2 ![(1:ℝ),0]

/-- Actual affine Euclidean coordinates for every genuine interior point. -/
def carrierInteriorHomeomorph (p : Plane) : Plane≃ₜ EuclideanSpace ℝ (Fin 2) :=
  rawToEuclidean.toHomeomorph.trans (Homeomorph.addRight (carrierPositiveUnit-rawToEuclidean p))

@[simp] theorem carrierInteriorHomeomorph_apply (p q : Plane) :
    carrierInteriorHomeomorph p q=rawToEuclidean q+(carrierPositiveUnit-rawToEuclidean p) := rfl

@[simp] theorem carrierInteriorHomeomorph_symm_apply (p : Plane) (u : EuclideanSpace ℝ (Fin 2)) :
    (carrierInteriorHomeomorph p).symm u=rawToEuclidean.symm (u-(carrierPositiveUnit-rawToEuclidean p)) := rfl

@[simp] theorem carrierInteriorHomeomorph_center (p : Plane) :
    carrierInteriorHomeomorph p p=carrierPositiveUnit := by
  rw [carrierInteriorHomeomorph_apply]
  abel

abbrev CarrierInterior (m : ℕ) (hm : 0<m):=↥(interior (outerPlanarCarrier m hm))

/-- True source for an interior chart, inside actual Ω and with STRICT positive normal coordinate. -/
def carrierInteriorAmbientChart (m : ℕ) (hm : 0<m) (p : CarrierInterior m hm) :
    OpenPartialHomeomorph Plane (EuclideanSpace ℝ (Fin 2)) :=
  (carrierInteriorHomeomorph (p : Plane)).toOpenPartialHomeomorph.restrOpen
    (interior (outerPlanarCarrier m hm)∩{q | 0<carrierInteriorHomeomorph (p : Plane) q 0})
    (isOpen_interior.inter (by
      have hc : Continuous (fun q : Plane=>boundaryNormalCoordinate (carrierInteriorHomeomorph (p : Plane) q)) :=
        boundaryNormalCoordinate.continuous.comp (carrierInteriorHomeomorph (p : Plane)).continuous
      have hcoord : Continuous (fun q : Plane=>carrierInteriorHomeomorph (p : Plane) q 0) := by
        simpa only [boundaryNormalCoordinate_apply] using hc
      exact isOpen_Ioi.preimage hcoord))

@[simp] theorem carrierInteriorAmbientChart_apply (m : ℕ) (hm : 0<m) (p : CarrierInterior m hm) (q : Plane) :
    carrierInteriorAmbientChart m hm p q=carrierInteriorHomeomorph (p : Plane) q := rfl

@[simp] theorem carrierInteriorAmbientChart_symm_apply (m : ℕ) (hm : 0<m) (p : CarrierInterior m hm)
    (u : EuclideanSpace ℝ (Fin 2)) :
    (carrierInteriorAmbientChart m hm p).symm u=(carrierInteriorHomeomorph (p : Plane)).symm u := rfl

theorem carrierInteriorAmbientChart_mem_source (m : ℕ) (hm : 0<m) (p : CarrierInterior m hm) :
    (p : Plane)∈(carrierInteriorAmbientChart m hm p).source := by
  refine ⟨trivial,p.property,?_⟩
  change 0<carrierInteriorHomeomorph (p : Plane) (p : Plane) 0
  rw [carrierInteriorHomeomorph_center]
  norm_num [carrierPositiveUnit]

theorem carrierInteriorAmbientChart_contDiffOn (m : ℕ) (hm : 0<m) (p : CarrierInterior m hm) :
    ContDiffOn ℝ ∞ (carrierInteriorAmbientChart m hm p) (carrierInteriorAmbientChart m hm p).source := by
  have hc : ContDiff ℝ ∞ (carrierInteriorHomeomorph (p : Plane)) := by
    change ContDiff ℝ ∞ (fun q : Plane=>rawToEuclidean q+(carrierPositiveUnit-rawToEuclidean (p : Plane)))
    fun_prop
  exact hc.contDiffOn

theorem carrierInteriorAmbientChart_symm_contDiffOn (m : ℕ) (hm : 0<m) (p : CarrierInterior m hm) :
    ContDiffOn ℝ ∞ (carrierInteriorAmbientChart m hm p).symm (carrierInteriorAmbientChart m hm p).target := by
  have hc : ContDiff ℝ ∞ (carrierInteriorHomeomorph (p : Plane)).symm := by
    change ContDiff ℝ ∞ (fun u : EuclideanSpace ℝ (Fin 2)=>
      rawToEuclidean.symm (u-(carrierPositiveUnit-rawToEuclidean (p : Plane))))
    fun_prop
  exact hc.contDiffOn

theorem carrierInteriorAmbientChart_side (m : ℕ) (hm : 0<m) (p : CarrierInterior m hm) :
    ∀q∈(carrierInteriorAmbientChart m hm p).source,
      q∈outerPlanarCarrier m hm ↔0≤carrierInteriorAmbientChart m hm p q 0 := by
  intro q hq
  exact ⟨fun _=>hq.2.2.le,fun _=>interior_subset hq.2.1⟩

abbrev CarrierAtlasIndex (m : ℕ) (hm : 0<m):=Circle⊕CarrierInterior m hm

def carrierAmbientChart (m : ℕ) (hm : 0<m) : CarrierAtlasIndex m hm→
    OpenPartialHomeomorph Plane (EuclideanSpace ℝ (Fin 2)) :=
  Sum.elim (inwardBoundaryAmbientChart m hm) (carrierInteriorAmbientChart m hm)

theorem carrierAmbientChart_contDiffOn (m : ℕ) (hm : 0<m) (a : CarrierAtlasIndex m hm) :
    ContDiffOn ℝ ∞ (carrierAmbientChart m hm a) (carrierAmbientChart m hm a).source := by
  cases a with
  | inl z=>exact (inwardBoundaryAmbientChart_spec m hm z).2.2.1
  | inr p=>exact carrierInteriorAmbientChart_contDiffOn m hm p

theorem carrierAmbientChart_symm_contDiffOn (m : ℕ) (hm : 0<m) (a : CarrierAtlasIndex m hm) :
    ContDiffOn ℝ ∞ (carrierAmbientChart m hm a).symm (carrierAmbientChart m hm a).target := by
  cases a with
  | inl z=>exact (inwardBoundaryAmbientChart_spec m hm z).2.2.2.1
  | inr p=>exact carrierInteriorAmbientChart_symm_contDiffOn m hm p

theorem carrierAmbientChart_side (m : ℕ) (hm : 0<m) (a : CarrierAtlasIndex m hm) :
    ∀q∈(carrierAmbientChart m hm a).source,q∈outerPlanarCarrier m hm ↔0≤carrierAmbientChart m hm a q 0 := by
  cases a with
  | inl z=>exact (inwardBoundaryAmbientChart_spec m hm z).2.2.2.2
  | inr p=>exact carrierInteriorAmbientChart_side m hm p

/-- Every native chart uses the literal same Ω subtype and the same common halfspace2 model. -/
def carrierNativeChart (m : ℕ) (hm : 0<m) (a : CarrierAtlasIndex m hm) :
    OpenPartialHomeomorph (Carrier m hm) NativeHalfSpace :=
  halfSpaceRestrictedChart m hm (carrierAmbientChart m hm a) (carrierAmbientChart_side m hm a)

def carrierNativeAmbientForward (m : ℕ) (hm : 0<m) (a : CarrierAtlasIndex m hm) : Plane→NativeHalfSpace :=
  fun q=>(𝓡∂ 2).symm (carrierAmbientChart m hm a q)

def carrierNativeAmbientDomain (m : ℕ) (hm : 0<m) (a : CarrierAtlasIndex m hm) : Set Plane :=
  outerPlanarCarrier m hm∩(carrierAmbientChart m hm a).source

theorem carrierNativeChart_source_ambient (m : ℕ) (hm : 0<m) (a : CarrierAtlasIndex m hm)
    (p : Carrier m hm) (hp : p∈(carrierNativeChart m hm a).source) :
    (p : Plane)∈carrierNativeAmbientDomain m hm a :=⟨p.property,hp⟩

theorem carrierNativeChart_ambient_formula (m : ℕ) (hm : 0<m) (a : CarrierAtlasIndex m hm) (p : Carrier m hm) :
    carrierNativeChart m hm a p=carrierNativeAmbientForward m hm a (p : Plane) := rfl

theorem carrierNativeAmbientForward_contMDiffOn (m : ℕ) (hm : 0<m) (a : CarrierAtlasIndex m hm) :
    ContMDiffOn 𝓘(ℝ, Plane) (𝓡∂ 2) ∞ (carrierNativeAmbientForward m hm a) (carrierNativeAmbientDomain m hm a) :=
  halfSpaceRestrictedChart_ambient_contMDiffOn m hm (carrierAmbientChart m hm a)
    (carrierAmbientChart_side m hm a) (carrierAmbientChart_contDiffOn m hm a)

theorem carrierNativeChart_symm_contMDiffOn (m : ℕ) (hm : 0<m) (a : CarrierAtlasIndex m hm) :
    ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, Plane) ∞ (fun u=>((carrierNativeChart m hm a).symm u : Plane))
      (carrierNativeChart m hm a).target :=
  halfSpaceRestrictedChart_symm_contMDiffOn m hm (carrierAmbientChart m hm a)
    (carrierAmbientChart_side m hm a) (carrierAmbientChart_symm_contDiffOn m hm a)

/-- Actual ALL chart transitions: boundary-boundary, interior-interior and BOTH mixed orders. -/
theorem carrierNativeChart_transition_contMDiffOn (m : ℕ) (hm : 0<m) (a b : CarrierAtlasIndex m hm) :
    ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ((carrierNativeChart m hm a).symm.trans (carrierNativeChart m hm b))
      ((carrierNativeChart m hm a).symm.trans (carrierNativeChart m hm b)).source := by
  apply ((carrierNativeAmbientForward_contMDiffOn m hm b).comp
    ((carrierNativeChart_symm_contMDiffOn m hm a).mono (fun _ hu=>hu.1))
    (fun u hu=>carrierNativeChart_source_ambient m hm b _ hu.2)).congr
  intro u hu
  exact carrierNativeChart_ambient_formula m hm b _

theorem carrierNativeChart_compatible (m : ℕ) (hm : 0<m) (a b : CarrierAtlasIndex m hm) :
    (carrierNativeChart m hm a).symm.trans (carrierNativeChart m hm b)∈contDiffGroupoid ∞ (𝓡∂ 2) := by
  have hf:=carrierNativeChart_transition_contMDiffOn m hm a b
  have hg : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ((carrierNativeChart m hm a).symm.trans (carrierNativeChart m hm b)).symm
      ((carrierNativeChart m hm a).symm.trans (carrierNativeChart m hm b)).target := by
    rw [←OpenPartialHomeomorph.symm_source,OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm]
    exact carrierNativeChart_transition_contMDiffOn m hm b a
  have hmem : (carrierNativeChart m hm a).symm.trans (carrierNativeChart m hm b)∈
      IsManifold.maximalAtlas (𝓡∂ 2) ∞ NativeHalfSpace :=
    (IsManifold.mem_maximalAtlas_iff_contMDiffOn _).mpr ⟨hf,hg⟩
  have he:=(hmem (OpenPartialHomeomorph.refl NativeHalfSpace) (by simp)).2
  simpa only [OpenPartialHomeomorph.refl_symm,OpenPartialHomeomorph.refl_trans] using he


/-- Exact whole true boundary coverage for source selection. -/
theorem carrier_notInterior_mem_circle (m : ℕ) (hm : 0<m) (p : Carrier m hm)
    (hp : (p : Plane)∉interior (outerPlanarCarrier m hm)) :
    ∃z : Circle,actualSeifertCircle m hm none z=(p : Plane) := by
  apply Set.mem_range.mp
  rw [←outerPlanarCarrier_frontier,frontier,(outerPlanarCarrier_isCompact m hm).isClosed.closure_eq]
  exact ⟨p.property,hp⟩

def carrierBoundaryParameter (m : ℕ) (hm : 0<m) (p : Carrier m hm)
    (hp : (p : Plane)∉interior (outerPlanarCarrier m hm)) : Circle :=
  (carrier_notInterior_mem_circle m hm p hp).choose

theorem carrierBoundaryParameter_value (m : ℕ) (hm : 0<m) (p : Carrier m hm)
    (hp : (p : Plane)∉interior (outerPlanarCarrier m hm)) :
    actualSeifertCircle m hm none (carrierBoundaryParameter m hm p hp)=(p : Plane) :=
  (carrier_notInterior_mem_circle m hm p hp).choose_spec

/-- Interior points use actual affine charts; every other actual Ω point uses its SAME Circle source. -/
def carrierSelectedIndex (m : ℕ) (hm : 0<m) (p : Carrier m hm) : CarrierAtlasIndex m hm := by
  classical
  exact if hp : (p : Plane)∈interior (outerPlanarCarrier m hm) then Sum.inr ⟨p,hp⟩ else
    Sum.inl (carrierBoundaryParameter m hm p hp)

theorem carrierSelectedIndex_mem_source (m : ℕ) (hm : 0<m) (p : Carrier m hm) :
    p∈(carrierNativeChart m hm (carrierSelectedIndex m hm p)).source := by
  unfold carrierSelectedIndex
  split
  · exact carrierInteriorAmbientChart_mem_source m hm ⟨p,‹_›⟩
  · let z:=carrierBoundaryParameter m hm p ‹_›
    have he : actualSeifertCircle m hm none z=(p : Plane):=carrierBoundaryParameter_value m hm p ‹_›
    have hs:= (inwardBoundaryAmbientChart_spec m hm z).1
    change (p : Plane)∈(inwardBoundaryAmbientChart m hm z).source
    exact he ▸ hs

/-- Named actual atlas on the literal compact planar carrier; no shared global instance is changed. -/
@[instance_reducible] def carrierChartedSpace (m : ℕ) (hm : 0<m) : ChartedSpace NativeHalfSpace (Carrier m hm) where
  atlas:=range (carrierNativeChart m hm)
  chartAt p:=carrierNativeChart m hm (carrierSelectedIndex m hm p)
  mem_chart_source:=carrierSelectedIndex_mem_source m hm
  chart_mem_atlas p:=⟨carrierSelectedIndex m hm p,rfl⟩
attribute [local instance] carrierChartedSpace

/-- Genuine smooth 2-manifold WITH boundary, with every transition actually proved above. -/
theorem carrier_isManifold (m : ℕ) (hm : 0<m) : IsManifold (𝓡∂ 2) ∞ (Carrier m hm) where
  compatible := by
    intro e e' he he'
    obtain ⟨a,rfl⟩:=he
    obtain ⟨b,rfl⟩:=he'
    exact carrierNativeChart_compatible m hm a b
attribute [local instance] carrier_isManifold



/-- Native intrinsic boundary of the ACTUAL smooth carrier is exactly its actual ambient frontier. -/
theorem carrier_intrinsic_boundary_iff (m : ℕ) (hm : 0<m) (p : Carrier m hm) :
    (𝓡∂ 2).IsBoundaryPoint p ↔(p : Plane)∈frontier (outerPlanarCarrier m hm) := by
  classical
  change (𝓡∂ 2) (carrierNativeChart m hm (carrierSelectedIndex m hm p) p)∈frontier (range (𝓡∂ 2)) ↔_
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  change 0=(𝓡∂ 2) (carrierNativeChart m hm (carrierSelectedIndex m hm p) p) 0 ↔_
  have hpS:=carrierSelectedIndex_mem_source m hm p
  have he : (𝓡∂ 2) (carrierNativeChart m hm (carrierSelectedIndex m hm p) p)=
      carrierAmbientChart m hm (carrierSelectedIndex m hm p) (p : Plane) :=
    halfSpaceForward_ambient m hm _ (carrierAmbientChart_side m hm _) p hpS
  rw [he]
  by_cases hp : (p : Plane)∈interior (outerPlanarCarrier m hm)
  · have hi : carrierSelectedIndex m hm p=Sum.inr (⟨p,hp⟩ : CarrierInterior m hm):=by
      simp only [carrierSelectedIndex,dite_eq_left hp]
    rw [hi]
    change 0=carrierInteriorHomeomorph (p : Plane) (p : Plane) 0 ↔_
    rw [carrierInteriorHomeomorph_center]
    have hnf : (p : Plane)∉frontier (outerPlanarCarrier m hm):=fun hfr=>hfr.2 hp
    constructor
    · intro hz
      norm_num [carrierPositiveUnit] at hz
    · intro hfr
      exact False.elim (hnf hfr)
  · have hi : carrierSelectedIndex m hm p=Sum.inl (carrierBoundaryParameter m hm p hp):=by
      simp only [carrierSelectedIndex,dite_eq_right hp]
    rw [hi]
    let z:=carrierBoundaryParameter m hm p hp
    have hz:=carrierBoundaryParameter_value m hm p hp
    have hn : inwardBoundaryAmbientChart m hm z (p : Plane) 0=0 := by
      have hb:=(inwardBoundaryAmbientChart_spec m hm z).2.1
      rw [hz] at hb
      exact hb
    have hfr : (p : Plane)∈frontier (outerPlanarCarrier m hm) := by
      rw [frontier,(outerPlanarCarrier_isCompact m hm).isClosed.closure_eq]
      exact ⟨p.property,hp⟩
    exact ⟨fun _=>hfr,fun _=>hn.symm⟩

def carrierBoundaryCircle (m : ℕ) (hm : 0<m) (z : Circle) : Carrier m hm:=
  ⟨actualSeifertCircle m hm none z,actualCircle_mem_carrier m hm z⟩

theorem carrier_intrinsic_boundary_eq_frontier (m : ℕ) (hm : 0<m) :
    (𝓡∂ 2).boundary (Carrier m hm)={p : Carrier m hm | (p : Plane)∈frontier (outerPlanarCarrier m hm)} := by
  ext p
  exact carrier_intrinsic_boundary_iff m hm p

/-- The literal SAME parametrized boundary; no alternative Jordan curve is substituted. -/
theorem carrier_intrinsic_boundary_eq_circle (m : ℕ) (hm : 0<m) :
    (𝓡∂ 2).boundary (Carrier m hm)=range (carrierBoundaryCircle m hm) := by
  rw [carrier_intrinsic_boundary_eq_frontier,outerPlanarCarrier_frontier]
  ext p
  exact ⟨by rintro ⟨z,hz⟩;exact ⟨z,Subtype.ext hz⟩,
    by rintro ⟨z,rfl⟩;exact ⟨z,rfl⟩⟩


end KnotHolonomy.Family.DoubleTwistSeifertOuterPlanarCarrier
