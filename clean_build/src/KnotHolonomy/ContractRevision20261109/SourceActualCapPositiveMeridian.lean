import KnotHolonomy.ContractRevision20261109.SourceActualCapNormalTubePair

/-!
The positive normal meridian and its basepoint are actual maps in the SAME
cap complement, internally constructed from the generated normal tube.
They are also the literal original boundary knot tube at one positive
radius, with a unitary phase. No character or generator hypothesis is input.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapPositiveMeridian
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry KnotHolonomy.Family
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapNormalTubePair SourceActualCapOpenNormalTube SourceActualCapBoundaryTube

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capMeridianRadius : ℝ :=
  min (capPositiveTubeRadius x d) (KnotTubularNeighborhood.tubeRadius d.representative)/2

theorem capMeridianRadius_pos : 0<capMeridianRadius x d :=
  half_pos (lt_min (capPositiveTubeRadius_pos x d) (KnotTubularNeighborhood.tubeRadius_pos d.representative))

theorem capMeridianRadius_le : capMeridianRadius x d≤capPositiveTubeRadius x d :=
  (half_le_self (lt_min (capPositiveTubeRadius_pos x d)
    (KnotTubularNeighborhood.tubeRadius_pos d.representative)).le).trans (min_le_left _ _)

theorem capMeridianRadius_lt_native :
    capMeridianRadius x d<KnotTubularNeighborhood.tubeRadius d.representative :=
  (half_lt_self (lt_min (capPositiveTubeRadius_pos x d)
    (KnotTubularNeighborhood.tubeRadius_pos d.representative))).trans_le (min_le_right _ _)

def capMeridianCoordinates (c : Circle) : ℝ × ℝ :=
  (capMeridianRadius x d*(c : ℂ).re,capMeridianRadius x d*(c : ℂ).im)

theorem capMeridianCoordinates_continuous : Continuous (capMeridianCoordinates x d) :=
  (continuous_const.mul (Complex.continuous_re.comp continuous_subtype_val)).prodMk
    (continuous_const.mul (Complex.continuous_im.comp continuous_subtype_val))

theorem capMeridianCoordinates_norm_le (c : Circle) :
    ‖capMeridianCoordinates x d c‖≤capMeridianRadius x d := by
  have hr : |(c : ℂ).re|≤1 := by simpa only [Circle.norm_coe] using Complex.abs_re_le_norm (c : ℂ)
  have hi : |(c : ℂ).im|≤1 := by simpa only [Circle.norm_coe] using Complex.abs_im_le_norm (c : ℂ)
  change max ‖capMeridianRadius x d*(c : ℂ).re‖ ‖capMeridianRadius x d*(c : ℂ).im‖≤_
  rw [max_le_iff]
  constructor <;> rw [Real.norm_eq_abs,abs_mul,abs_of_pos (capMeridianRadius_pos x d)]
  · exact (mul_le_mul_of_nonneg_left hr (capMeridianRadius_pos x d).le).trans_eq (mul_one _)
  · exact (mul_le_mul_of_nonneg_left hi (capMeridianRadius_pos x d).le).trans_eq (mul_one _)

theorem capMeridianCoordinates_complex (c : Circle) :
    ((capMeridianCoordinates x d c).1 : ℂ)+((capMeridianCoordinates x d c).2 : ℂ)*Complex.I=
      (capMeridianRadius x d : ℂ)*(c : ℂ) := by
  apply Complex.ext <;> simp [capMeridianCoordinates]

theorem capMeridianCoordinates_ne_zero (c : Circle) : capMeridianCoordinates x d c≠0 := by
  intro hc
  have h := capMeridianCoordinates_complex x d c
  rw [hc] at h
  have hc0 : (c : ℂ)≠0 := by
    intro h0
    have hn := Circle.norm_coe c
    rw [h0,norm_zero] at hn
    norm_num at hn
  have hr0 : (capMeridianRadius x d : ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (capMeridianRadius_pos x d).ne'
  exact mul_ne_zero hr0 hc0 (by simpa using h.symm)

def capMeridianTubeParameter (k : Circle) : C(Circle,capPositiveOpenNormalDomain x d) where
  toFun c := ⟨(capNativeBoundaryBase x d k,capMeridianCoordinates x d c),
    capPositiveTubeRadius_mem x d _ _ ((capMeridianCoordinates_norm_le x d c).trans (capMeridianRadius_le x d))⟩
  continuous_toFun := (continuous_const.prodMk (capMeridianCoordinates_continuous x d)).subtype_mk _

theorem capMeridianTubeParameter_avoids (k c : Circle) :
    (capPositiveOpenNormalTube x d (capMeridianTubeParameter x d k c)).val∉sourceCapDivisor x d := by
  exact (not_congr (capPositiveOpenNormalTube_divisor_iff x d
    (capMeridianTubeParameter x d k c))).mpr (capMeridianCoordinates_ne_zero x d c)

def capPositiveMeridian (k : Circle) : C(Circle,SourceCapComplement x d) where
  toFun c := ⟨capPositiveOpenNormalTube x d (capMeridianTubeParameter x d k c),
    capMeridianTubeParameter_avoids x d k c⟩
  continuous_toFun :=
    (continuous_subtype_val.comp ((capPositiveOpenNormalHomeomorph x d).continuous.comp
      (capMeridianTubeParameter x d k).continuous)).subtype_mk _

def capMeridianBasepoint : SourceCapComplement x d := capPositiveMeridian x d 1 1

theorem capPositiveMeridian_basepoint : capPositiveMeridian x d 1 1=capMeridianBasepoint x d := rfl

theorem capPositiveMeridian_native_value (k c : Circle) :
    ((capPositiveMeridian x d k c).val : E4)=
      (KnotTubeMap.tubeMap d.representative
        (k,capPositiveBoundaryNormal x d k (capMeridianCoordinates x d c)) : E4) :=
  capPositiveOpenNormalTube_boundary x d k (capMeridianCoordinates x d c)
    (capMeridianTubeParameter x d k c).property

/-- The normal circle rotates positively once; alpha changes only its phase. -/
theorem capPositiveMeridian_normal_complex (k c : Circle) :
    normalComplexCLM (capPositiveBoundaryNormal x d k (capMeridianCoordinates x d c))=
      (capMeridianRadius x d : ℂ)*(capBoundaryUnitaryScalar x d k*(c : ℂ)) := by
  rw [capPositiveBoundaryNormal_complex,capMeridianCoordinates_complex]
  ring

theorem capPositiveMeridian_native_radius (k c : Circle) :
    ‖capPositiveBoundaryNormal x d k (capMeridianCoordinates x d c)‖=capMeridianRadius x d := by
  have hnorm : ‖normalComplexCLM (capPositiveBoundaryNormal x d k (capMeridianCoordinates x d c))‖=
      ‖capPositiveBoundaryNormal x d k (capMeridianCoordinates x d c)‖ :=
    Complex.orthonormalBasisOneI.repr.symm.norm_map _
  rw [←hnorm,capPositiveMeridian_normal_complex,norm_mul,norm_mul,
    capBoundaryUnitaryScalar_norm,Circle.norm_coe,mul_one,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (capMeridianRadius_pos x d)]

theorem capPositiveMeridian_normal_circle (k c : Circle) :
    capPositiveBoundaryNormal x d k (capMeridianCoordinates x d c)=
      capMeridianRadius x d • Complex.orthonormalBasisOneI.repr
        (capBoundaryUnitaryScalar x d k*(c : ℂ)) := by
  apply Complex.orthonormalBasisOneI.repr.symm.injective
  change normalComplexCLM (capPositiveBoundaryNormal x d k (capMeridianCoordinates x d c))=
    normalComplexCLM (capMeridianRadius x d • Complex.orthonormalBasisOneI.repr
      (capBoundaryUnitaryScalar x d k*(c : ℂ)))
  rw [capPositiveMeridian_normal_complex,map_smul]
  change _=(capMeridianRadius x d : ℂ)*
    Complex.orthonormalBasisOneI.repr.symm (Complex.orthonormalBasisOneI.repr _)
  rw [Complex.orthonormalBasisOneI.repr.symm_apply_apply]

theorem capNativeMeridian_avoids (k c : Circle) :
    KnotTubeMap.tubeMap d.representative
      (k,capPositiveBoundaryNormal x d k (capMeridianCoordinates x d c))∉range d.representative := by
    rw [tubeMap_mem_knot_iff d.representative _ (by
      rw [capPositiveMeridian_native_radius]
      exact capMeridianRadius_lt_native x d)]
    intro hz
    change capPositiveBoundaryNormal x d k (capMeridianCoordinates x d c)=0 at hz
    have hn := capPositiveMeridian_native_radius x d k c
    rw [hz,norm_zero] at hn
    exact (capMeridianRadius_pos x d).ne' hn.symm

def capNativeMeridian (k : Circle) : C(Circle,KnotComplement.Complement d.representative) where
  toFun c := ⟨KnotTubeMap.tubeMap d.representative
      (k,capPositiveBoundaryNormal x d k (capMeridianCoordinates x d c)),
    capNativeMeridian_avoids x d k c⟩
  continuous_toFun := ((KnotTubeMap.tubeMap_contMDiff d.representative).continuous.comp
    (continuous_const.prodMk ((capPositiveBoundaryNormal x d k).continuous.comp
      (capMeridianCoordinates_continuous x d)))).subtype_mk _

theorem capPositiveMeridian_from_boundary (k : Circle) :
    (sourceCapBoundaryInclusion x d).comp (capNativeMeridian x d k)=capPositiveMeridian x d k := by
  apply ContinuousMap.ext
  intro c
  apply Subtype.ext
  apply Subtype.ext
  exact (capPositiveMeridian_native_value x d k c).symm

#print axioms capPositiveMeridian
#print axioms capPositiveMeridian_native_radius
#print axioms capPositiveMeridian_from_boundary
#print axioms capPositiveMeridian_normal_circle
end KnotHolonomy.ContractRevision20261109.SourceActualCapPositiveMeridian
