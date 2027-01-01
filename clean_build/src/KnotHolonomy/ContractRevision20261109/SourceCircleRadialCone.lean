import KnotHolonomy.ContractRevision20261109.SourcePuncturedComplexRadial
import KnotHolonomy.ContractRevision20261109.SourceCapOriginBall

/-! Literal radial cones on actual circle maps into the unit three-sphere.
No disk embedding or smoothness at the cone centre is assumed. The
continuous B-minus-A difference has just its actual product centre as a
zero when the two boundary images are disjoint. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Topology Filter Metric
namespace KnotHolonomy.ContractRevision20261109.SourceCircleRadialCone
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open SourceContractiblePairBoundary SourcePuncturedComplexRadial

def circleRadialCone (f : C(Circle,S3)) (z : ℂ) : E4 := by
  classical
  exact if h:z=0 then 0 else ‖z‖•(f (puncturedRadial ⟨z,h⟩):E4)

theorem circleRadialCone_zero (f : C(Circle,S3)) : circleRadialCone f 0=0 := dif_pos rfl

theorem circleRadialCone_nonzero (f : C(Circle,S3)) (z : ℂ) (hz : z≠0) :
    circleRadialCone f z=‖z‖•(f (puncturedRadial ⟨z,hz⟩):E4) := dif_neg hz

theorem circleRadialCone_norm (f : C(Circle,S3)) (z : ℂ) :
    ‖circleRadialCone f z‖=‖z‖ := by
  by_cases hz:z=0
  · subst z
    simp only [circleRadialCone_zero,norm_zero]
  · rw [circleRadialCone_nonzero f z hz,norm_smul,Real.norm_of_nonneg (norm_nonneg z),
      mem_sphere_zero_iff_norm.mp (f (puncturedRadial ⟨z,hz⟩)).property,mul_one]

theorem circleRadialCone_continuousOn (f : C(Circle,S3)) :
    ContinuousOn (circleRadialCone f) ({0}ᶜ : Set ℂ) := by
  rw [continuousOn_iff_continuous_restrict]
  have he:(fun z:({0}ᶜ : Set ℂ)=>circleRadialCone f z.val)=
      fun z=>‖z.val‖•(f (puncturedRadial z):E4) := by
    funext z
    exact circleRadialCone_nonzero f z.val z.property
  change Continuous (fun z:({0}ᶜ : Set ℂ)=>circleRadialCone f z.val)
  rw [he]
  exact (continuous_norm.comp continuous_subtype_val).smul
    (continuous_subtype_val.comp (f.continuous.comp puncturedRadial.continuous))

theorem circleRadialCone_continuousAt_zero (f : C(Circle,S3)) :
    ContinuousAt (circleRadialCone f) 0 := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε,hε,?_⟩
  intro z hz
  simpa only [circleRadialCone_zero,dist_zero_right,circleRadialCone_norm] using hz

theorem circleRadialCone_continuous (f : C(Circle,S3)) : Continuous (circleRadialCone f) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz:z=0
  · subst z
    exact circleRadialCone_continuousAt_zero f
  · exact (circleRadialCone_continuousOn f).continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hz)

def circleRadialConeMap (f : C(Circle,S3)) : C(ℂ,E4) :=
  ⟨circleRadialCone f,circleRadialCone_continuous f⟩

theorem circleRadialCone_scaled (f : C(Circle,S3)) (r : ℝ) (hr : 0≤r) (c : Circle) :
    circleRadialCone f ((r:ℂ)*(c:ℂ))=r•(f c:E4) := by
  by_cases he:r=0
  · subst r
    simp only [Complex.ofReal_zero,zero_mul,circleRadialCone_zero,zero_smul]
  · have hp:0<r:=lt_of_le_of_ne hr (Ne.symm he)
    have hz:(r:ℂ)*(c:ℂ)≠0:=mul_ne_zero (Complex.ofReal_ne_zero.mpr he) (circle_ne_zero c)
    rw [circleRadialCone_nonzero f _ hz,
      puncturedRadial_scaled_unit r hp c ⟨_,hz⟩ rfl,
      norm_mul,Complex.norm_real,Real.norm_of_nonneg hr,Circle.norm_coe,mul_one]

theorem circleRadialCone_boundary (f : C(Circle,S3)) (c : Circle) :
    circleRadialCone f (c:ℂ)=(f c:E4) := by
  simpa only [Complex.ofReal_one,one_mul,one_smul] using
    circleRadialCone_scaled f 1 zero_le_one c

theorem circleRadialCones_equal_iff (f g : C(Circle,S3))
    (hdisj : ∀ c e,f c≠g e) (z w : ℂ) :
    circleRadialCone f z=circleRadialCone g w ↔ z=0 ∧ w=0 := by
  constructor
  · intro he
    have hn:‖z‖=‖w‖:=by
      simpa only [circleRadialCone_norm] using congrArg norm he
    have hz:z=0:=by
      by_contra hz
      have hw:w≠0:=by
        intro hw
        rw [hw,norm_zero] at hn
        exact hz (norm_eq_zero.mp hn)
      rw [circleRadialCone_nonzero f z hz,circleRadialCone_nonzero g w hw] at he
      have hu:=(congrArg (fun v:E4=>‖z‖⁻¹•v) he)
      rw [←hn,smul_smul,smul_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz),one_smul,one_smul] at hu
      exact hdisj _ _ (Subtype.ext hu)
    refine ⟨hz,?_⟩
    rw [hz,norm_zero] at hn
    exact norm_eq_zero.mp hn.symm
  · rintro ⟨rfl,rfl⟩
    rw [circleRadialCone_zero,circleRadialCone_zero]

def circleConeDifference (f g : C(Circle,S3)) : C(ℂ × ℂ,E4) where
  toFun q:=circleRadialCone g q.2-circleRadialCone f q.1
  continuous_toFun:=((circleRadialCone_continuous g).comp continuous_snd).sub
    ((circleRadialCone_continuous f).comp continuous_fst)

theorem circleConeDifference_zero_iff (f g : C(Circle,S3))
    (hdisj : ∀ c e,f c≠g e) (q : ℂ × ℂ) :
    circleConeDifference f g q=0 ↔ q=0 := by
  change circleRadialCone g q.2-circleRadialCone f q.1=0 ↔ q=0
  rw [sub_eq_zero,eq_comm,circleRadialCones_equal_iff f g hdisj]
  exact ⟨fun h=>Prod.ext h.1 h.2,fun h=>⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩

#print axioms circleRadialCone_continuous
#print axioms circleRadialCone_scaled
#print axioms circleConeDifference_zero_iff
end KnotHolonomy.ContractRevision20261109.SourceCircleRadialCone
