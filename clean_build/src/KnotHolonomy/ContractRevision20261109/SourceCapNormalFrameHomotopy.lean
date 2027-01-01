import KnotHolonomy.ContractRevision20261109.SourceCapSourceNormalSign

/-! An actual nonvanishing homotopy from the native normal quotient map to
the identity/reflection selected by its internally supplied sign. The positive
real ray stays positive throughout. This is a homotopy of the SAME normal
quotient coordinates, not a replacement cap framing or ambient orientation. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Topology Manifold
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261109.SourceCapNormalFrameHomotopy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry.SurfaceLocalGeometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapNormalOrthonormalFrame SourceActualCapNativeNormalOrientation
open SourceActualCapPositiveNormalCoordinates SourceCapSourceNormalSign

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def normalFirstScale (p : CapSurface x) : ℝ := (Real.sqrt (capNormalGramFirst x d p))⁻¹
def normalSecondScale (p : CapSurface x) : ℝ := (Real.sqrt (capNormalGramResidualSq x d p))⁻¹
def normalShear (p : CapSurface x) : ℝ := (capPositiveNormalFrame x d p normalSecond).1

theorem normalFirstScale_pos (p : CapSurface x) : 0<normalFirstScale x d p :=
  inv_pos.mpr (Real.sqrt_pos.mpr (capNormalGramFirst_pos x d p))
theorem normalSecondScale_pos (p : CapSurface x) : 0<normalSecondScale x d p :=
  inv_pos.mpr (Real.sqrt_pos.mpr (capNormalGramResidualSq_pos x d p))

theorem normalFirstScale_continuous : Continuous (normalFirstScale x d) := by
  change Continuous (fun p:CapSurface x=>(Real.sqrt (capNormalGramFirst x d p))⁻¹)
  have h : Continuous (fun p:CapSurface x=>(capPositiveNormalFrame x d p normalFirst).1) :=
    continuous_fst.comp ((capPositiveNormalFrame_smooth x d).continuous.clm_apply continuous_const)
  simpa only [positiveNormalFirst_source,normalFirstScale] using h

theorem normalSecondScale_continuous : Continuous (normalSecondScale x d) := by
  change Continuous (fun p:CapSurface x=>(Real.sqrt (capNormalGramResidualSq x d p))⁻¹)
  have h:=continuous_snd.comp (capNormalUnitSecond_smooth x d).continuous
  simpa only [Function.comp_def,capNormalUnitSecond,Prod.smul_snd,smul_eq_mul,
    capNormalGramResidual_second,mul_one,normalSecondScale] using h

theorem normalShear_continuous : Continuous (normalShear x d) :=
  continuous_fst.comp ((capPositiveNormalFrame_smooth x d).continuous.clm_apply continuous_const)

theorem positiveNormalFrame_coordinates (p : CapSurface x) (v : ℝ×ℝ) :
    capPositiveNormalFrame x d p v=
      (normalFirstScale x d p*v.1+normalShear x d p*v.2,
        sourceNormalSign x d*normalSecondScale x d p*v.2) := by
  have hv : v=v.1•normalFirst+v.2•normalSecond := by
    ext <;> simp [normalFirst,normalSecond]
  conv_lhs=>rw [hv,map_add,map_smul,map_smul,positiveNormalFirst_source]
  ext
  · change v.1*(Real.sqrt (capNormalGramFirst x d p))⁻¹+
      v.2*(capPositiveNormalFrame x d p normalSecond).1=
        normalFirstScale x d p*v.1+normalShear x d p*v.2
    unfold normalFirstScale normalShear
    ring
  · change v.1*0+v.2*(capPositiveNormalFrame x d p normalSecond).2=
      sourceNormalSign x d*normalSecondScale x d p*v.2
    rw [positiveNormalSecond_source_second]
    unfold normalSecondScale
    ring

def positiveInterpolation (a : ℝ) (s : I) : ℝ := (1-(s:ℝ))*a+(s:ℝ)

theorem positiveInterpolation_pos {a : ℝ} (ha : 0<a) (s : I) :
    0<positiveInterpolation a s := by
  have hs:=s.property
  by_cases he:(s:ℝ)=1
  · simp [positiveInterpolation,he]
  · have hp:0<1-(s:ℝ):=sub_pos.mpr (lt_of_le_of_ne hs.2 he)
    have hm:=mul_pos hp ha
    exact add_pos_of_pos_of_nonneg hm s.property.1

def nativeSourceFrameHomotopy (p : CapSurface x) (s : I) (v : ℝ×ℝ) : ℝ×ℝ :=
  (positiveInterpolation (normalFirstScale x d p) s*v.1+
      (1-(s:ℝ))*normalShear x d p*v.2,
    sourceNormalSign x d*positiveInterpolation (normalSecondScale x d p) s*v.2)

theorem nativeSourceFrameHomotopy_zero (p : CapSurface x) (v : ℝ×ℝ) :
    nativeSourceFrameHomotopy x d p 0 v=capPositiveNormalFrame x d p v := by
  rw [positiveNormalFrame_coordinates]
  simp [nativeSourceFrameHomotopy,positiveInterpolation]

theorem nativeSourceFrameHomotopy_one (p : CapSurface x) (v : ℝ×ℝ) :
    nativeSourceFrameHomotopy x d p 1 v=(v.1,sourceNormalSign x d*v.2) := by
  simp [nativeSourceFrameHomotopy,positiveInterpolation]

theorem nativeSourceFrameHomotopy_joint_continuous :
    Continuous (fun q:(CapSurface x×I)×(ℝ×ℝ)=>nativeSourceFrameHomotopy x d q.1.1 q.1.2 q.2) := by
  let Z:=(CapSurface x×I)×(ℝ×ℝ)
  have hp:Continuous (fun q:Z=>q.1.1):=continuous_fst.comp continuous_fst
  have ha:Continuous (fun q:Z=>normalFirstScale x d q.1.1):=
    (normalFirstScale_continuous x d).comp hp
  have hd:Continuous (fun q:Z=>normalSecondScale x d q.1.1):=
    (normalSecondScale_continuous x d).comp hp
  have hb:Continuous (fun q:Z=>normalShear x d q.1.1):=
    (normalShear_continuous x d).comp hp
  have hs:Continuous (fun q:Z=>(q.1.2:ℝ)):=
    continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  have hv1:Continuous (fun q:Z=>q.2.1):=continuous_fst.comp continuous_snd
  have hv2:Continuous (fun q:Z=>q.2.2):=continuous_snd.comp continuous_snd
  have h1:Continuous (fun q:Z=>(1-(q.1.2:ℝ))*normalFirstScale x d q.1.1+(q.1.2:ℝ)):=
    ((continuous_const.sub hs).mul ha).add hs
  have h2:Continuous (fun q:Z=>(1-(q.1.2:ℝ))*normalSecondScale x d q.1.1+(q.1.2:ℝ)):=
    ((continuous_const.sub hs).mul hd).add hs
  exact ((h1.mul hv1).add (((continuous_const.sub hs).mul hb).mul hv2)).prodMk
    ((continuous_const.mul h2).mul hv2)

theorem nativeSourceFrameHomotopy_nonzero (p : CapSurface x) (s : I) (v : ℝ×ℝ)
    (hv : v≠0) : nativeSourceFrameHomotopy x d p s v≠0 := by
  intro he
  have h2:=congrArg Prod.snd he
  change sourceNormalSign x d*positiveInterpolation (normalSecondScale x d p) s*v.2=0 at h2
  have hk:sourceNormalSign x d≠0:=capNormalOrientationSign_ne_zero x d
  have hd:positiveInterpolation (normalSecondScale x d p) s≠0:=
    (positiveInterpolation_pos (normalSecondScale_pos x d p) s).ne'
  have hv2:v.2=0:=(mul_eq_zero.mp h2).resolve_left (mul_ne_zero hk hd)
  have h1:=congrArg Prod.fst he
  change positiveInterpolation (normalFirstScale x d p) s*v.1+
      (1-(s:ℝ))*normalShear x d p*v.2=0 at h1
  rw [hv2,mul_zero,add_zero] at h1
  have hv1:v.1=0:=(mul_eq_zero.mp h1).resolve_left
    (positiveInterpolation_pos (normalFirstScale_pos x d p) s).ne'
  exact hv (Prod.ext hv1 hv2)

theorem nativeSourceFrameHomotopy_positive_ray (p : CapSurface x) (s : I) :
    0<(nativeSourceFrameHomotopy x d p s normalFirst).1 ∧
      (nativeSourceFrameHomotopy x d p s normalFirst).2=0 := by
  simp only [nativeSourceFrameHomotopy,normalFirst,mul_one,mul_zero,add_zero]
  exact ⟨positiveInterpolation_pos (normalFirstScale_pos x d p) s,True.intro⟩

#print axioms positiveNormalFrame_coordinates
#print axioms nativeSourceFrameHomotopy_joint_continuous
#print axioms nativeSourceFrameHomotopy_nonzero
end KnotHolonomy.ContractRevision20261109.SourceCapNormalFrameHomotopy
