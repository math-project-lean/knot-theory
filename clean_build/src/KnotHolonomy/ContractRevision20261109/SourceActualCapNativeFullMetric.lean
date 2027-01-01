import KnotHolonomy.ContractRevision20261109.SourceActualCapCoveredCollar

/-! The full native boundary-cover tensor, including its normal axis.
The actual knot speed and circle tangent are retained.  This is the smooth
extension of the radius-preserving covered cap collar metric, not an
assertion about a global cap metric or its volume. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric Bundle
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapNativeFullMetric
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Family.KnotTubeMap
open SourceActualCapCoveredCollar

abbrev NativeFullCollarSource := Source × ℝ

def nativeFullLongitude (q : NativeFullCollarSource) :
    TangentSpace CoveredCollarModel q →L[ℝ] ℝ :=
  (tubeSourceLongitudeForm q.1).comp (ContinuousLinearMap.fst ℝ _ _)

def nativeFullNormalVelocity (q : NativeFullCollarSource) :
    TangentSpace CoveredCollarModel q →L[ℝ] E2 :=
  (tubeSourceNormalVelocity q.1).comp (ContinuousLinearMap.fst ℝ _ _)

def nativeFullTimeVelocity (q : NativeFullCollarSource) :
    TangentSpace CoveredCollarModel q →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ _ _

def nativeRealInnerBilinear : E2 →L[ℝ] E2 →L[ℝ] ℝ where
  toFun := innerSL ℝ
  map_add' := fun u v => (innerSL ℝ).map_add u v
  map_smul' := by
    intro c u
    ext v
    exact real_inner_smul_left u v c
  cont := (innerSL ℝ).continuous

def nativeFullCollarTensor (K : Representative) (q : NativeFullCollarSource) :
    TangentSpace CoveredCollarModel q →L[ℝ]
      TangentSpace CoveredCollarModel q →L[ℝ] ℝ :=
  (nativeFullTimeVelocity q).smulRight (nativeFullTimeVelocity q) +
    (tubeLongitudinalSpeed K q.1.1 ^ 2) •
      (nativeFullLongitude q).smulRight (nativeFullLongitude q) +
    ((nativeFullNormalVelocity q).precomp ℝ).comp
      (nativeRealInnerBilinear.comp (nativeFullNormalVelocity q))

theorem nativeFullCollarTensor_apply (K : Representative) (q : NativeFullCollarSource)
    (u v : TangentSpace CoveredCollarModel q) :
    nativeFullCollarTensor K q u v = u.2*v.2+
      tubeLongitudinalSpeed K q.1.1 ^ 2 *
        tubeLongitudeForm q.1.1 u.1.1 * tubeLongitudeForm q.1.1 v.1.1 +
      ⟪u.1.2,v.1.2⟫_ℝ := by
  change u.2*v.2+_*(tubeLongitudeForm q.1.1 u.1.1*tubeLongitudeForm q.1.1 v.1.1)+
    ⟪u.1.2,v.1.2⟫_ℝ=_
  ring

theorem nativeFullCollarTensor_symmetric (K : Representative) (q : NativeFullCollarSource)
    (u v : TangentSpace CoveredCollarModel q) :
    nativeFullCollarTensor K q u v=nativeFullCollarTensor K q v u := by
  rw [nativeFullCollarTensor_apply,nativeFullCollarTensor_apply,real_inner_comm u.1.2 v.1.2]
  ring

theorem nativeFullCollarTensor_positive (K : Representative) (q : NativeFullCollarSource)
    (u : TangentSpace CoveredCollarModel q) (hu : u≠0) :
    0<nativeFullCollarTensor K q u u := by
  rw [nativeFullCollarTensor_apply,real_inner_self_eq_norm_sq]
  have hs := tubeLongitudinalSpeed_pos K q.1.1
  have hl := sq_nonneg (tubeLongitudinalSpeed K q.1.1*tubeLongitudeForm q.1.1 u.1.1)
  have ht := sq_nonneg u.2
  have hn := sq_nonneg ‖u.1.2‖
  have hnon : 0≤u.2*u.2+tubeLongitudinalSpeed K q.1.1 ^ 2 * tubeLongitudeForm q.1.1 u.1.1*
      tubeLongitudeForm q.1.1 u.1.1+‖u.1.2‖^2 := by nlinarith
  apply lt_of_le_of_ne hnon
  intro he
  have ht0 : u.2=0 := by nlinarith
  have hn0 : ‖u.1.2‖=0 := by nlinarith [norm_nonneg u.1.2]
  have hl0 : tubeLongitudeForm q.1.1 u.1.1=0 := by
    have hz : (tubeLongitudinalSpeed K q.1.1*tubeLongitudeForm q.1.1 u.1.1)^2=0 := by
      nlinarith
    exact (mul_eq_zero.mp ((sq_eq_zero_iff).mp hz)).resolve_left hs.ne'
  apply hu
  exact Prod.ext (Prod.ext ((tubeLongitudeForm_eq_zero_iff q.1.1 u.1.1).mp hl0)
    (norm_eq_zero.mp hn0)) ht0

theorem nativeFullLongitude_smooth :
    ContMDiff CoveredCollarModel.tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle CoveredCollarModel NativeFullCollarSource =>
        nativeFullLongitude z.proj z.2) := by
  have hf : ContMDiff CoveredCollarModel sourceModel ∞
      (Prod.fst : NativeFullCollarSource → Source) := contMDiff_fst
  have h := tubeLongitudeVelocity_contMDiff.comp
    (hf.contMDiff_tangentMap (m := ∞) (by simp))
  convert h using 1
  funext z
  simp only [Function.comp_def,tangentMap,mfderiv_fst]
  rfl

theorem nativeFullNormalVelocity_smooth :
    ContMDiff CoveredCollarModel.tangent 𝓘(ℝ,E2) ∞
      (fun z : TangentBundle CoveredCollarModel NativeFullCollarSource =>
        nativeFullNormalVelocity z.proj z.2) := by
  have hf : ContMDiff CoveredCollarModel sourceModel ∞
      (Prod.fst : NativeFullCollarSource → Source) := contMDiff_fst
  have h := tubeNormalVelocity_contMDiff.comp
    (hf.contMDiff_tangentMap (m := ∞) (by simp))
  convert h using 1
  funext z
  simp only [Function.comp_def,tangentMap,mfderiv_fst]
  rfl

theorem nativeFullTimeVelocity_smooth :
    ContMDiff CoveredCollarModel.tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle CoveredCollarModel NativeFullCollarSource =>
        nativeFullTimeVelocity z.proj z.2) := by
  have hf : ContMDiff CoveredCollarModel 𝓘(ℝ,ℝ) ∞
      (Prod.snd : NativeFullCollarSource → ℝ) := contMDiff_snd
  have h := (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ,ℝ) (n := ∞)).comp
    (hf.contMDiff_tangentMap (m := ∞) (by simp))
  convert h using 1
  funext z
  simp only [Function.comp_def,tangentMap,mfderiv_snd]
  rfl

/-- Smooth at the entire normal axis; no puncture hypothesis is used. -/
theorem nativeFullCollarTensor_quadratic_smooth (K : Representative) :
    ContMDiff CoveredCollarModel.tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle CoveredCollarModel NativeFullCollarSource =>
        nativeFullCollarTensor K z.proj z.2 z.2) := by
  have hb : ContMDiff CoveredCollarModel.tangent CoveredCollarModel ∞
      (fun z : TangentBundle CoveredCollarModel NativeFullCollarSource => z.proj) :=
    contMDiff_proj _
  have hs := (tubeSpeedSquared_contMDiff K).comp
    (contMDiff_fst.comp (contMDiff_fst.comp hb))
  have hl := (hs.mul nativeFullLongitude_smooth).mul nativeFullLongitude_smooth
  have hn := (contDiff_inner (𝕜 := ℝ) (E := E2)).comp_contMDiff
    (nativeFullNormalVelocity_smooth.prodMk_space nativeFullNormalVelocity_smooth)
  have ht := nativeFullTimeVelocity_smooth.mul nativeFullTimeVelocity_smooth
  apply ((ht.add hl).add hn).congr
  intro z
  exact nativeFullCollarTensor_apply K z.proj z.2 z.2

#print axioms nativeFullCollarTensor_positive
#print axioms nativeFullCollarTensor_quadratic_smooth
end KnotHolonomy.ContractRevision20261109.SourceActualCapNativeFullMetric
