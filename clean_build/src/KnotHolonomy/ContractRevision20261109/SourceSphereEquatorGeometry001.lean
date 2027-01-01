import KnotHolonomy.ContractRevision20261109.SourceSphereHemisphereCover001
import Mathlib.Analysis.Normed.Module.Normalize

/-! Explicit geometric deformation of the actual double-punctured S2
onto its literal equatorial circle. The untouched y,z coordinates prevent
the interpolation from reaching either pole. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory Topology Metric NormedSpace
namespace KnotHolonomy.ContractRevision20261109.SourceSphereEquatorGeometry001
open SourceSphereMembraneCycle001 SourceSphereHemisphereCover001
abbrev SphereVector := EuclideanSpace ℝ (Fin 3)
abbrev equatorVector (p:sphereEquatorOpen) : SphereVector := p.val.val

def complexPart (v:SphereVector) : ℂ := ⟨v 1,v 2⟩
theorem complexPart_continuous : Continuous complexPart := by
  have he:complexPart=(fun v:SphereVector=>(v 1:ℂ)+(v 2:ℂ)*Complex.I) := by
    funext v
    exact (Complex.re_add_im (complexPart v)).symm
  rw [he]
  fun_prop
theorem complexPart_zero : complexPart (0:SphereVector)=0 := rfl
theorem complexPart_norm_of_first_zero (v:SphereVector) (h0:v 0=0) :
    ‖complexPart v‖=‖v‖ := by
  rw [EuclideanSpace.norm_eq,Complex.norm_def]
  simp [complexPart,Complex.normSq_apply,Fin.sum_univ_three,h0,Real.norm_eq_abs,pow_two]
theorem complexPart_ne_implies_ne_zero (v:SphereVector) (h:complexPart v≠0) : v≠0 := by
  intro hv
  exact h (hv ▸ complexPart_zero)
theorem complexPart_normalize (v:SphereVector) :
    complexPart (normalize v)=‖v‖⁻¹ • complexPart v := by
  apply Complex.ext <;> simp [complexPart,NormedSpace.normalize]
theorem complexPart_normalize_ne (v:SphereVector) (h:complexPart v≠0) :
    complexPart (normalize v)≠0 := by
  rw [complexPart_normalize]
  exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (complexPart_ne_implies_ne_zero v h))) h

theorem equatorVector_complexPart_ne (p:sphereEquatorOpen) : complexPart (equatorVector p)≠0 := by
  intro hz
  have h1:equatorVector p 1=0:=congrArg Complex.re hz
  have h2:equatorVector p 2=0:=congrArg Complex.im hz
  have hn:‖equatorVector p‖=1:=mem_sphere_zero_iff_norm.mp p.val.property
  rw [EuclideanSpace.norm_eq,Real.sqrt_eq_one] at hn
  have hx:(equatorVector p 0-1)*(equatorVector p 0+1)=0 := by
    simp [Fin.sum_univ_three,h1,h2,Real.norm_eq_abs] at hn
    rcases hn with hn|hn <;> nlinarith
  rcases mul_eq_zero.mp hx with hp|hp
  · apply p.property.2
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [TauCeti.Sphere2.north,h1,h2,sub_eq_zero.mp hp]
  · apply p.property.1
    apply Subtype.ext
    have hp0:equatorVector p 0= -1:=by linarith
    ext i
    fin_cases i <;> simp [TauCeti.Sphere2.south,h1,h2,hp0]

def vectorToEquator (v:SphereVector) (h:complexPart v≠0) : sphereEquatorOpen := by
  let w:TauCeti.Sphere2:=⟨normalize v,
    mem_sphere_zero_iff_norm.mpr (norm_normalize (complexPart_ne_implies_ne_zero v h))⟩
  refine ⟨w,?_,?_⟩
  · intro hs
    apply complexPart_normalize_ne v h
    have he:=congrArg (fun q:TauCeti.Sphere2=>complexPart (q:SphereVector)) hs
    exact he
  · intro hn
    apply complexPart_normalize_ne v h
    have he:=congrArg (fun q:TauCeti.Sphere2=>complexPart (q:SphereVector)) hn
    exact he

def equatorRaw (t:unitInterval) (p:sphereEquatorOpen) : SphereVector :=
  !₂[(1-(t:ℝ))*equatorVector p 0,equatorVector p 1,equatorVector p 2]
theorem equatorRaw_complexPart (t:unitInterval) (p:sphereEquatorOpen) :
    complexPart (equatorRaw t p)=complexPart (equatorVector p) := rfl
theorem equatorRaw_ne_zero (t:unitInterval) (p:sphereEquatorOpen) : equatorRaw t p≠0 :=
  complexPart_ne_implies_ne_zero _ (equatorVector_complexPart_ne p)
theorem equatorRaw_continuous : Continuous (fun q:unitInterval×sphereEquatorOpen=>equatorRaw q.1 q.2) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp only [equatorRaw] <;> fun_prop
theorem equatorRaw_zero (p:sphereEquatorOpen) : equatorRaw 0 p=equatorVector p := by
  ext i
  fin_cases i <;> simp [equatorRaw]
theorem equatorRaw_one_first (p:sphereEquatorOpen) : equatorRaw 1 p 0=0 := by
  simp [equatorRaw]

def equatorDeform : C(unitInterval×sphereEquatorOpen,sphereEquatorOpen) where
  toFun q:=vectorToEquator (equatorRaw q.1 q.2) (equatorVector_complexPart_ne q.2)
  continuous_toFun:=by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    change Continuous (fun q:unitInterval×sphereEquatorOpen=>‖equatorRaw q.1 q.2‖⁻¹ • equatorRaw q.1 q.2)
    exact (equatorRaw_continuous.norm.inv₀ (fun q=>norm_ne_zero_iff.mpr
      (equatorRaw_ne_zero q.1 q.2))).smul equatorRaw_continuous

theorem equatorDeform_zero (p:sphereEquatorOpen) : equatorDeform (0,p)=p := by
  apply Subtype.ext
  apply Subtype.ext
  change normalize (equatorRaw 0 p)=equatorVector p
  rw [equatorRaw_zero,normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp p.val.property)]

def circleVector (z:Circle) : SphereVector := !₂[0,(z:ℂ).re,(z:ℂ).im]
theorem circleVector_complexPart (z:Circle) : complexPart (circleVector z)=(z:ℂ) := rfl
theorem circleVector_norm (z:Circle) : ‖circleVector z‖=1 := by
  rw [←complexPart_norm_of_first_zero (circleVector z) rfl,circleVector_complexPart]
  exact Circle.norm_coe z
theorem circleVector_continuous : Continuous circleVector := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp only [circleVector] <;> fun_prop

def equatorCircleInclusion : C(Circle,sphereEquatorOpen) where
  toFun z:=⟨⟨circleVector z,mem_sphere_zero_iff_norm.mpr (circleVector_norm z)⟩,by
    constructor
    · intro h
      have he:=congrArg (fun q:TauCeti.Sphere2=>(q:SphereVector) 0) h
      norm_num [circleVector,TauCeti.Sphere2.south] at he
    · intro h
      have he:=congrArg (fun q:TauCeti.Sphere2=>(q:SphereVector) 0) h
      norm_num [circleVector,TauCeti.Sphere2.north] at he⟩
  continuous_toFun:=by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact circleVector_continuous

theorem equatorDeform_one_first (p:sphereEquatorOpen) :
    equatorVector (equatorDeform (1,p)) 0=0 := by
  change (‖equatorRaw 1 p‖⁻¹ • equatorRaw 1 p) 0=0
  simp [equatorRaw_one_first]

def equatorCircleRetraction : C(sphereEquatorOpen,Circle) where
  toFun p:=⟨complexPart (equatorVector (equatorDeform (1,p))),
    mem_sphere_zero_iff_norm.mpr ((complexPart_norm_of_first_zero _ (equatorDeform_one_first p)).trans
      (mem_sphere_zero_iff_norm.mp (equatorDeform (1,p)).val.property))⟩
  continuous_toFun:=by
    apply Continuous.subtype_mk
    exact complexPart_continuous.comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp (equatorDeform.continuous.comp
        (continuous_const.prodMk continuous_id))))

theorem equatorDeform_one (p:sphereEquatorOpen) :
    equatorDeform (1,p)=equatorCircleInclusion (equatorCircleRetraction p) := by
  apply Subtype.ext
  apply Subtype.ext
  ext i
  fin_cases i
  · exact equatorDeform_one_first p
  · rfl
  · rfl

theorem equatorRaw_circle (z:Circle) :
    equatorRaw 1 (equatorCircleInclusion z)=circleVector z := by
  ext i
  fin_cases i <;> simp [equatorRaw,equatorCircleInclusion,circleVector]

theorem equatorCircleRetraction_inclusion (z:Circle) :
    equatorCircleRetraction (equatorCircleInclusion z)=z := by
  apply Subtype.ext
  change complexPart (normalize (equatorRaw 1 (equatorCircleInclusion z)))=(z:ℂ)
  rw [equatorRaw_circle,normalize_eq_self_of_norm_eq_one (circleVector_norm z),circleVector_complexPart]

def equatorRetractionHomotopy :
    ContinuousMap.Homotopy (ContinuousMap.id sphereEquatorOpen)
      (equatorCircleInclusion.comp equatorCircleRetraction) where
  toFun:=equatorDeform
  continuous_toFun:=equatorDeform.continuous
  map_zero_left:=equatorDeform_zero
  map_one_left:=equatorDeform_one

def actualEquatorCircleHomotopyEquiv : ContinuousMap.HomotopyEquiv sphereEquatorOpen Circle where
  toFun:=equatorCircleRetraction
  invFun:=equatorCircleInclusion
  left_inv:=⟨equatorRetractionHomotopy.symm⟩
  right_inv:=by
    have he:equatorCircleRetraction.comp equatorCircleInclusion=ContinuousMap.id Circle:=
      ContinuousMap.ext equatorCircleRetraction_inclusion
    rw [he]

#print axioms actualEquatorCircleHomotopyEquiv
end KnotHolonomy.ContractRevision20261109.SourceSphereEquatorGeometry001
