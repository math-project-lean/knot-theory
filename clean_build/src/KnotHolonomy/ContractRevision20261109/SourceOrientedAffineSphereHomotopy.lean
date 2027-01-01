import KnotHolonomy.ContractRevision20261109.SourceCapRawChartPair

/-! An explicit injective family on the WHOLE original R3 chart:
normalize (-1+a|x|²,x0,x1,-x2), a=(1-s)/4. It starts at the literal
oriented stereographic chart and ends at the normalized affine chart.
No compact radius, altered orientation or new geometric premise is used. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Topology Metric
open scoped unitInterval InnerProductSpace
namespace KnotHolonomy.ContractRevision20261109.SourceOrientedAffineSphereHomotopy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Geometry
open OrientedSphereChart (squaredRadius squaredRadius_nonneg)

abbrev RawSpace := OrientedSphereChart.R3

def affineSphereVector (a : ℝ) (x : RawSpace) : E4 :=
  WithLp.toLp 2 ![-1+a*squaredRadius x,x 0,x 1,-x 2]

theorem affineSphereVector_ne_zero (a : ℝ) (x : RawSpace) : affineSphereVector a x≠0 := by
  intro he
  have h₁:=congrArg (fun v:E4=>v 1) he
  have h₂:=congrArg (fun v:E4=>v 2) he
  have h₃:=congrArg (fun v:E4=>v 3) he
  have hx₀:x 0=0:=by simpa [affineSphereVector] using h₁
  have hx₁:x 1=0:=by simpa [affineSphereVector] using h₂
  have hx₂:x 2=0:=by simpa [affineSphereVector] using h₃
  have h₀:=congrArg (fun v:E4=>v 0) he
  norm_num [affineSphereVector,squaredRadius,hx₀,hx₁,hx₂] at h₀

def affineSpherePoint (a : ℝ) (x : RawSpace) : S3 :=
  ⟨‖affineSphereVector a x‖⁻¹•affineSphereVector a x,by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (affineSphereVector_ne_zero a x))⟩

theorem affineSphereVector_positive_collinear (a : ℝ) (ha : 0≤a)
    (x y : RawSpace) (c : ℝ) (hc : 0<c)
    (he : affineSphereVector a x=c•affineSphereVector a y) : x=y := by
  have h₁:=congrArg (fun v:E4=>v 1) he
  have h₂:=congrArg (fun v:E4=>v 2) he
  have h₃:=congrArg (fun v:E4=>v 3) he
  have hx₀:x 0=c*y 0:=by simpa [affineSphereVector] using h₁
  have hx₁:x 1=c*y 1:=by simpa [affineSphereVector] using h₂
  have hx₂:x 2=c*y 2:=by simpa [affineSphereVector] using h₃
  have hr:squaredRadius x=c^2*squaredRadius y:=by
    simp only [squaredRadius,hx₀,hx₁,hx₂]
    ring
  have h₀:=congrArg (fun v:E4=>v 0) he
  have he₀:-1+a*squaredRadius x=c*(-1+a*squaredRadius y):=by
    simpa [affineSphereVector] using h₀
  rw [hr] at he₀
  have heq:(c-1)*(1+a*c*squaredRadius y)=0:=by
    calc
      _=(-1+a*(c^2*squaredRadius y))-c*(-1+a*squaredRadius y):=by ring
      _=0:=sub_eq_zero.mpr he₀
  have hp:0<1+a*c*squaredRadius y:=by
    have hnon:=mul_nonneg (mul_nonneg ha hc.le) (squaredRadius_nonneg y)
    linarith
  have hc1:c=1:=sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right hp.ne')
  funext i
  fin_cases i
  · simpa [hc1] using hx₀
  · simpa [hc1] using hx₁
  · simpa [hc1] using hx₂

theorem affineSpherePoint_injective (a : ℝ) (ha : 0≤a) : Injective (affineSpherePoint a) := by
  intro x y he
  have hx:=norm_pos_iff.mpr (affineSphereVector_ne_zero a x)
  have hy:=norm_pos_iff.mpr (affineSphereVector_ne_zero a y)
  let c:=‖affineSphereVector a x‖*‖affineSphereVector a y‖⁻¹
  have hc:0<c:=mul_pos hx (inv_pos.mpr hy)
  have hh:=congrArg Subtype.val he
  have hv:affineSphereVector a x=c•affineSphereVector a y:=by
    calc
      _=‖affineSphereVector a x‖•
          (‖affineSphereVector a x‖⁻¹•affineSphereVector a x):=by
        rw [smul_smul,mul_inv_cancel₀ hx.ne',one_smul]
      _=‖affineSphereVector a x‖•
          (‖affineSphereVector a y‖⁻¹•affineSphereVector a y):=congrArg (fun v:E4=>‖affineSphereVector a x‖•v) hh
      _=_:=by rw [smul_smul]
  exact affineSphereVector_positive_collinear a ha x y c hc hv

theorem affineSphereVector_joint_continuous : Continuous (fun q:ℝ×RawSpace=>affineSphereVector q.1 q.2) := by
  apply (PiLp.continuous_toLp 2 (fun _:Fin 4=>ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;> dsimp [affineSphereVector,squaredRadius] <;> fun_prop

theorem affineSpherePoint_joint_continuous : Continuous (fun q:ℝ×RawSpace=>affineSpherePoint q.1 q.2) := by
  apply Continuous.subtype_mk
  exact (affineSphereVector_joint_continuous.norm.inv₀
    (fun q=>norm_ne_zero_iff.mpr (affineSphereVector_ne_zero q.1 q.2))).smul
    affineSphereVector_joint_continuous

theorem affineSphereVector_quarter (x : RawSpace) :
    affineSphereVector (1/4) x=((squaredRadius x+4)/4)•OrientedSphereChart.ambientMap x := by
  rw [OrientedSphereChart.ambientMap_formula]
  have hd:(squaredRadius x+4)≠0:=(OrientedSphereChart.denominator_pos x).ne'
  ext i
  fin_cases i <;> simp [affineSphereVector,PiLp.smul_apply] <;> field_simp [hd] <;> ring

theorem affineSpherePoint_quarter (x : RawSpace) :
    affineSpherePoint (1/4) x=OrientedSphereChart.embedding x := by
  apply Subtype.ext
  change ‖affineSphereVector (1/4) x‖⁻¹•affineSphereVector (1/4) x=OrientedSphereChart.ambientMap x
  rw [affineSphereVector_quarter,norm_smul]
  have hp:0<(squaredRadius x+4)/4:=div_pos (OrientedSphereChart.denominator_pos x) (by norm_num)
  have hn:‖OrientedSphereChart.ambientMap x‖=1:=
    mem_sphere_zero_iff_norm.mp (OrientedSphereChart.embedding x).property
  rw [Real.norm_of_nonneg hp.le,hn,mul_one,smul_smul,inv_mul_cancel₀ hp.ne',one_smul]

def rawAffineSphereHomotopy : C(I×RawSpace,S3) where
  toFun q:=affineSpherePoint ((1-(q.1:ℝ))/4) q.2
  continuous_toFun:=by
    have ht:Continuous (fun q:I×RawSpace=>(q.1:ℝ)):=
      continuous_subtype_val.comp continuous_fst
    have ha:Continuous (fun q:I×RawSpace=>(1-(q.1:ℝ))/4):=
      (continuous_const.sub ht).div_const 4
    have hj:Continuous (fun q:I×RawSpace=>((1-(q.1:ℝ))/4,q.2)):=ha.prodMk continuous_snd
    exact affineSpherePoint_joint_continuous.comp
      (f:=fun q:I×RawSpace=>((1-(q.1:ℝ))/4,q.2)) hj

theorem rawAffineSphereHomotopy_zero (x : RawSpace) :
    rawAffineSphereHomotopy (0,x)=OrientedSphereChart.embedding x := by
  change affineSpherePoint ((1-(0:I).val)/4) x=_
  have h0:((0:I):ℝ)=0:=rfl
  rw [h0,sub_zero]
  exact affineSpherePoint_quarter x

theorem rawAffineSphereHomotopy_one (x : RawSpace) :
    rawAffineSphereHomotopy (1,x)=affineSpherePoint 0 x := by
  simp [rawAffineSphereHomotopy]

theorem rawAffineSphereHomotopy_value (s : I) (x : RawSpace) :
    rawAffineSphereHomotopy (s,x)=affineSpherePoint ((1-(s:ℝ))/4) x := rfl

theorem rawAffineSphereHomotopy_injective (s : I) :
    Injective (fun x:RawSpace=>rawAffineSphereHomotopy (s,x)) := by
  intro x y h
  have ha:0≤(1-(s:ℝ))/4:=div_nonneg (sub_nonneg.mpr s.property.2) (by norm_num)
  apply affineSpherePoint_injective ((1-(s:ℝ))/4) ha
  exact (rawAffineSphereHomotopy_value s x).symm.trans
    (h.trans (rawAffineSphereHomotopy_value s y))

#print axioms rawAffineSphereHomotopy_injective
#print axioms rawAffineSphereHomotopy_zero
end KnotHolonomy.ContractRevision20261109.SourceOrientedAffineSphereHomotopy
