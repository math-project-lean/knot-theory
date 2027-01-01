import KnotHolonomy.ContractRevision20261109.SourceSpherePositiveLocalClass001

/-! An explicit positive cyclic coordinate rotation on the SAME sphere.
The normalized straight interpolation never vanishes; it gives an actual
homotopy from identity to the rotation e0 -> e2, e1 -> e0, e2 -> e1. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric NormedSpace CategoryTheory
namespace KnotHolonomy.ContractRevision20261109.SourceSphereCyclicRotation001
open SourceSphereEquatorGeometry001

def cyclicVector (x : SphereVector) : SphereVector := !₂[x 1,x 2,x 0]

theorem cyclicVector_norm (x : SphereVector) : ‖cyclicVector x‖=‖x‖ := by
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  congr 1
  simp [Fin.sum_univ_three,cyclicVector,add_comm,add_left_comm,add_assoc]

theorem cyclicVector_continuous : Continuous cyclicVector := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp only [cyclicVector] <;> fun_prop

def cyclicSphereMap : C(TauCeti.Sphere2,TauCeti.Sphere2) where
  toFun x:=⟨cyclicVector x.val,mem_sphere_zero_iff_norm.mpr
    ((cyclicVector_norm x.val).trans (mem_sphere_zero_iff_norm.mp x.property))⟩
  continuous_toFun:=(cyclicVector_continuous.comp continuous_subtype_val).subtype_mk _

def cyclicRaw (t : unitInterval) (x : TauCeti.Sphere2) : SphereVector :=
  (1-(t:ℝ)) • x.val + (t:ℝ) • cyclicVector x.val

theorem cyclicRaw_ne_zero (t : unitInterval) (x : TauCeti.Sphere2) : cyclicRaw t x≠0 := by
  intro hz
  have he : (1-(t:ℝ)) • x.val = -((t:ℝ) • cyclicVector x.val) :=
    eq_neg_of_add_eq_zero_left hz
  have hn:=congrArg norm he
  rw [norm_smul,norm_neg,norm_smul,cyclicVector_norm,
    mem_sphere_zero_iff_norm.mp x.property,
    Real.norm_of_nonneg (sub_nonneg.mpr t.property.2),
    Real.norm_of_nonneg t.property.1,mul_one,mul_one] at hn
  have ht : (t:ℝ)=1/2 := by linarith
  change (1-(t:ℝ)) • x.val + (t:ℝ) • cyclicVector x.val=0 at hz
  rw [ht] at hz
  have h0:=congrArg (fun v:SphereVector=>v 0) hz
  have h1:=congrArg (fun v:SphereVector=>v 1) hz
  have h2:=congrArg (fun v:SphereVector=>v 2) hz
  norm_num [cyclicVector] at h0 h1 h2
  have hx : x.val=0 := by
    ext i
    fin_cases i
    · change x.val 0=0
      linarith
    · change x.val 1=0
      linarith
    · change x.val 2=0
      linarith
  have hnorm:=mem_sphere_zero_iff_norm.mp x.property
  rw [hx,norm_zero] at hnorm
  norm_num at hnorm

theorem cyclicRaw_continuous :
    Continuous (fun q:unitInterval × TauCeti.Sphere2=>cyclicRaw q.1 q.2) := by
  unfold cyclicRaw
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
    (continuous_subtype_val.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (cyclicVector_continuous.comp (continuous_subtype_val.comp continuous_snd)))

def cyclicSphereHomotopy : ContinuousMap.Homotopy (ContinuousMap.id TauCeti.Sphere2) cyclicSphereMap where
  toFun q:=⟨normalize (cyclicRaw q.1 q.2),
    mem_sphere_zero_iff_norm.mpr (norm_normalize (cyclicRaw_ne_zero q.1 q.2))⟩
  continuous_toFun:=by
    apply Continuous.subtype_mk
    exact (cyclicRaw_continuous.norm.inv₀
      (fun q=>norm_ne_zero_iff.mpr (cyclicRaw_ne_zero q.1 q.2))).smul cyclicRaw_continuous
  map_zero_left x:=by
    apply Subtype.ext
    change normalize (cyclicRaw 0 x)=x.val
    simpa [cyclicRaw] using
      normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp x.property)
  map_one_left x:=by
    apply Subtype.ext
    change normalize (cyclicRaw 1 x)=cyclicVector x.val
    simpa [cyclicRaw] using normalize_eq_self_of_norm_eq_one
      ((cyclicVector_norm x.val).trans (mem_sphere_zero_iff_norm.mp x.property))

theorem cyclicSphereMap_homotopic_id :
    cyclicSphereMap.Homotopic (ContinuousMap.id TauCeti.Sphere2) :=
  ⟨cyclicSphereHomotopy.symm⟩

#print axioms cyclicSphereHomotopy
end KnotHolonomy.ContractRevision20261109.SourceSphereCyclicRotation001
