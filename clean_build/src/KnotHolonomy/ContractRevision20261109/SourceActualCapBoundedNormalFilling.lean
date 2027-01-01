import KnotHolonomy.ContractRevision20261109.SourceActualCapPositiveMeridian

/-!
A bounded filling of the SAME positive cap meridian, defined on the full
complex plane. The actual common positive normal-tube radius supplies
admission into G; T=F o P is unchanged. No cap connectedness, homology
generator, Thom isomorphism or character is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapBoundedNormalFilling
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry KnotHolonomy.Family
open SurfaceLocalGeometry
open SeifertRadialPushIn (ClosedBall4)
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapNormalTubePair SourceActualCapOpenNormalTube SourceActualCapPositiveMeridian

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem capMeridianRadius_twice_le :
    2*capMeridianRadius x d≤capPositiveTubeRadius x d := by
  have h := min_le_left (capPositiveTubeRadius x d)
    (KnotTubularNeighborhood.tubeRadius d.representative)
  dsimp [capMeridianRadius]
  linarith

def capNormalFillingScale (z : ℂ) : ℝ := 2*capMeridianRadius x d/(1+‖z‖)

theorem capNormalFillingScale_pos (z : ℂ) : 0<capNormalFillingScale x d z :=
  div_pos (mul_pos zero_lt_two (capMeridianRadius_pos x d)) (by positivity)

theorem capNormalFillingScale_continuous : Continuous (capNormalFillingScale x d) := by
  apply continuous_const.div (continuous_const.add continuous_norm)
  intro z
  exact (show (0 : ℝ)<1+‖z‖ by positivity).ne'

def capBoundedNormalCoordinates (z : ℂ) : ℝ × ℝ :=
  (capNormalFillingScale x d z*z.re,capNormalFillingScale x d z*z.im)

theorem capBoundedNormalCoordinates_continuous : Continuous (capBoundedNormalCoordinates x d) :=
  ((capNormalFillingScale_continuous x d).mul Complex.continuous_re).prodMk
    ((capNormalFillingScale_continuous x d).mul Complex.continuous_im)

theorem capBoundedNormalCoordinates_complex (z : ℂ) :
    ((capBoundedNormalCoordinates x d z).1 : ℂ)+
      ((capBoundedNormalCoordinates x d z).2 : ℂ)*Complex.I=
      (capNormalFillingScale x d z : ℂ)*z := by
  apply Complex.ext <;> simp [capBoundedNormalCoordinates]

theorem capBoundedNormalCoordinates_norm_le (z : ℂ) :
    ‖capBoundedNormalCoordinates x d z‖≤capNormalFillingScale x d z*‖z‖ := by
  change max ‖capNormalFillingScale x d z*z.re‖ ‖capNormalFillingScale x d z*z.im‖≤_
  rw [max_le_iff]
  constructor <;> rw [Real.norm_eq_abs,abs_mul,abs_of_pos (capNormalFillingScale_pos x d z)]
  · exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm z) (capNormalFillingScale_pos x d z).le
  · exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z) (capNormalFillingScale_pos x d z).le

theorem capBoundedNormalCoordinates_norm_lt_twice (z : ℂ) :
    ‖capBoundedNormalCoordinates x d z‖<2*capMeridianRadius x d := by
  apply (capBoundedNormalCoordinates_norm_le x d z).trans_lt
  have hden : 0<1+‖z‖ := by positivity
  dsimp [capNormalFillingScale]
  rw [div_mul_eq_mul_div]
  apply (div_lt_iff₀ hden).mpr
  have hr := capMeridianRadius_pos x d
  nlinarith

theorem capBoundedNormalCoordinates_norm_lt (z : ℂ) :
    ‖capBoundedNormalCoordinates x d z‖<capPositiveTubeRadius x d :=
  (capBoundedNormalCoordinates_norm_lt_twice x d z).trans_le (capMeridianRadius_twice_le x d)

@[simp] theorem capBoundedNormalCoordinates_zero : capBoundedNormalCoordinates x d 0=0 := by
  simp [capBoundedNormalCoordinates]

theorem capBoundedNormalCoordinates_eq_zero_iff (z : ℂ) :
    capBoundedNormalCoordinates x d z=0 ↔ z=0 := by
  constructor
  · intro hz
    have h := capBoundedNormalCoordinates_complex x d z
    rw [hz] at h
    have hs : (capNormalFillingScale x d z : ℂ)≠0 :=
      Complex.ofReal_ne_zero.mpr (capNormalFillingScale_pos x d z).ne'
    apply (mul_eq_zero.mp ?_).resolve_left hs
    simpa using h.symm
  · rintro rfl
    exact capBoundedNormalCoordinates_zero x d

theorem capNormalFillingScale_unit (c : Circle) :
    capNormalFillingScale x d (c : ℂ)=capMeridianRadius x d := by
  dsimp [capNormalFillingScale]
  rw [Circle.norm_coe]
  ring

theorem capBoundedNormalCoordinates_unit (c : Circle) :
    capBoundedNormalCoordinates x d (c : ℂ)=capMeridianCoordinates x d c := by
  unfold capBoundedNormalCoordinates
  rw [capNormalFillingScale_unit]
  rfl

def capNormalFillingParameter (k : Circle) : C(ℂ,capPositiveOpenNormalDomain x d) where
  toFun z := ⟨(capNativeBoundaryBase x d k,capBoundedNormalCoordinates x d z),
    capPositiveTubeRadius_mem x d _ _ (capBoundedNormalCoordinates_norm_lt x d z).le⟩
  continuous_toFun :=
    (continuous_const.prodMk (capBoundedNormalCoordinates_continuous x d)).subtype_mk _

theorem capNormalFillingParameter_unit (k c : Circle) :
    capNormalFillingParameter x d k (c : ℂ)=capMeridianTubeParameter x d k c := by
  apply Subtype.ext
  exact Prod.ext rfl (capBoundedNormalCoordinates_unit x d c)

def capNormalFilling (k : Circle) : C(ℂ,ClosedBall4) where
  toFun z := capPositiveOpenNormalTube x d (capNormalFillingParameter x d k z)
  continuous_toFun := continuous_subtype_val.comp
    ((capPositiveOpenNormalHomeomorph x d).continuous.comp (capNormalFillingParameter x d k).continuous)

theorem capNormalFilling_zero (k : Circle) :
    (capNormalFilling x d k 0).val=(sourceCap x d).map (capNativeBoundaryBase x d k) := by
  change (capPositiveOpenNormalTube x d (capNormalFillingParameter x d k 0)).val=_
  have he : capNormalFillingParameter x d k 0=
      ⟨(capNativeBoundaryBase x d k,0),capPositiveOpenNormalDomain_zero x d _⟩ := by
    apply Subtype.ext
    exact Prod.ext rfl (capBoundedNormalCoordinates_zero x d)
  rw [he,capPositiveOpenNormalTube_axis]

theorem capNormalFilling_divisor_iff (k : Circle) (z : ℂ) :
    (capNormalFilling x d k z).val∈sourceCapDivisor x d ↔ z=0 := by
  change (capPositiveOpenNormalTube x d (capNormalFillingParameter x d k z)).val∈_ ↔ _
  rw [capPositiveOpenNormalTube_divisor_iff]
  exact capBoundedNormalCoordinates_eq_zero_iff x d z

theorem capNormalFilling_unit (k c : Circle) :
    capNormalFilling x d k (c : ℂ)=(capPositiveMeridian x d k c).val := by
  change capPositiveOpenNormalTube x d (capNormalFillingParameter x d k (c : ℂ))=_
  rw [capNormalFillingParameter_unit]
  rfl

/-- The relative pair map really lands in the same original cap complement
away from the origin, with the exact old positive circle as its boundary. -/
def capNormalPuncturedFilling (k : Circle) : C({z : ℂ // z≠0},SourceCapComplement x d) where
  toFun z := ⟨capNormalFilling x d k z.val,
    fun h => z.property ((capNormalFilling_divisor_iff x d k z.val).mp h)⟩
  continuous_toFun :=
    ((capNormalFilling x d k).continuous.comp continuous_subtype_val).subtype_mk _

theorem capNormalPuncturedFilling_unit (k c : Circle) (hc : (c : ℂ)≠0) :
    capNormalPuncturedFilling x d k ⟨(c : ℂ),hc⟩=capPositiveMeridian x d k c := by
  apply Subtype.ext
  exact capNormalFilling_unit x d k c

#print axioms capNormalFillingParameter
#print axioms capNormalFilling_divisor_iff
#print axioms capNormalFilling_unit
#print axioms capNormalPuncturedFilling_unit
end KnotHolonomy.ContractRevision20261109.SourceActualCapBoundedNormalFilling
