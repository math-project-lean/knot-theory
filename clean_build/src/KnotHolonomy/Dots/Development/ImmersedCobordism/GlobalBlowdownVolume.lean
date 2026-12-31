import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalVolumeCorrection
import KnotHolonomy.Dots.Development.ImmersedCobordism.CanonicalAttachmentOrientation

/-! # Actual physical blowdown volume and its native coefficients -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

def physicalFourVolume : E4 [⋀^Fin 4]→L[ℝ] ℝ :=
  complexPairVolume.compContinuousLinearMap complexCoordinates.toContinuousLinearMap

theorem physicalFourVolume_apply (v : Fin 4 → E4) :
    physicalFourVolume v = Matrix.det (fun i j => v j i) := by
  rw [physicalFourVolume, ContinuousAlternatingMap.compContinuousLinearMap_apply, complexPairVolume_apply]
  congr 1
  ext i j
  exact congrArg (fun z : E4 => z i) (complexFour_complexCoordinates (v j))

theorem physicalFourVolume_map (L : E4 →L[ℝ] E4) (v : Fin 4 → E4) :
    physicalFourVolume (L ∘ v) = LinearMap.det L.toLinearMap * physicalFourVolume v := by
  have he : ∀ w : Fin 4 → E4, physicalFourVolume w = (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det w := by
    intro w
    rw [physicalFourVolume_apply, Module.Basis.det_apply]
    rfl
  rw [he, he]
  exact (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det_comp L.toLinearMap v

theorem physicalFourVolume_complexFour (v : Fin 4 → ℂ × ℂ) :
    physicalFourVolume (complexFour ∘ v) = complexPairVolume v := by
  rw [physicalFourVolume_apply, complexPairVolume_apply]
  rfl

def globalBlowdownVolume (d : ImmersedDisk K) (q : GlobalBlowup d) :
    (TangentSpace (𝓡∂ 4) q) [⋀^Fin 4]→L[ℝ] ℝ :=
  physicalFourVolume.compContinuousLinearMap (mvfderiv (𝓡∂ 4) (globalBlowdown d) q)

def siteNativePhysicalBlowdown {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) : E4 → E4 :=
  if b then southNormalizedCanonicalBlowdown s else northNormalizedCanonicalBlowdown s

theorem siteNativePhysicalBlowdown_smooth {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) : ContDiff ℝ ∞ (siteNativePhysicalBlowdown s b) := by
  cases b
  · exact northNormalizedCanonicalBlowdown_smooth s
  · exact southNormalizedCanonicalBlowdown_smooth s

theorem siteNativePhysicalBlowdown_complexFour {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) (v : ℂ × ℂ) :
    siteNativePhysicalBlowdown s b (complexFour v) =
      normalizedSiteChart s (realBlowdown ((compactFormLocalChart b).symm v)) := by
  cases b <;> simp only [siteNativePhysicalBlowdown, compactFormLocalChart, Bool.false_eq_true,
    ite_false, ite_true, northNormalizedCanonicalBlowdown, southNormalizedCanonicalBlowdown,
    Function.comp_apply, northPhysicalBlowdown, southPhysicalBlowdown, complexCoordinates_complexFour]
  <;> rfl

theorem siteNativePhysicalBlowdown_jacobian {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) (v : ℂ × ℂ) :
    LinearMap.det (fderiv ℝ (siteNativePhysicalBlowdown s b) (complexFour v)).toLinearMap =
      LinearMap.det (fderiv ℝ (normalizedSiteChart s) (realBlowdown ((compactFormLocalChart b).symm v))).toLinearMap *
        Complex.normSq v.2 := by
  cases b
  · change LinearMap.det (fderiv ℝ (northNormalizedCanonicalBlowdown s) (complexFour v)).toLinearMap =
      LinearMap.det (fderiv ℝ (normalizedSiteChart s) (realBlowdown (northBlowupFrom v))).toLinearMap * Complex.normSq v.2
    simpa only [northPhysicalBlowdown, complexCoordinates_complexFour] using northNormalizedCanonicalBlowdown_jacobian s (complexFour v)
  · change LinearMap.det (fderiv ℝ (southNormalizedCanonicalBlowdown s) (complexFour v)).toLinearMap =
      LinearMap.det (fderiv ℝ (normalizedSiteChart s) (realBlowdown (southBlowupFrom v))).toLinearMap * Complex.normSq v.2
    simpa only [southPhysicalBlowdown, complexCoordinates_complexFour] using southNormalizedCanonicalBlowdown_jacobian s (complexFour v)

theorem globalBlowdown_native_chart_value (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (v : ℂ × ℂ) (hv : v ∈ (globalCompactFormNativeChart d y b).target) :
    globalBlowdown d ((globalCompactFormNativeChart d y b).symm v) =
      siteNativePhysicalBlowdown (disjointDoublePointSites d y) b (complexFour v) := by
  rw [siteNativePhysicalBlowdown_complexFour, globalCompactFormNativeChart_inverse]
  change normalizedSiteChart (disjointDoublePointSites d y)
    (realBlowdown ((globalCompactFormRestrictedChart d y b).symm v).val) = _
  have he : ((globalCompactFormRestrictedChart d y b).symm v).val = (compactFormLocalChart b).symm v :=
    OpenPartialHomeomorph.subtypeRestr_symm_apply _ _ hv
  rw [he]

def globalNativeAttachmentJacobian (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (v : ℂ × ℂ) : ℝ :=
  LinearMap.det (fderiv ℝ (normalizedSiteChart (disjointDoublePointSites d y))
    (realBlowdown ((compactFormLocalChart b).symm v))).toLinearMap

theorem globalNativeAttachmentJacobian_pos (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (v : ℂ × ℂ) (hv : v ∈ (globalCompactFormNativeChart d y b).target) :
    0 < globalNativeAttachmentJacobian d y b v := by
  apply normalizedSiteChart_jacobian_pos
  have h := globalLocal_real_mem_chart d y ((globalCompactFormRestrictedChart d y b).symm v)
  have he : ((globalCompactFormRestrictedChart d y b).symm v).val = (compactFormLocalChart b).symm v :=
    OpenPartialHomeomorph.subtypeRestr_symm_apply _ _ hv
  rwa [he] at h

theorem globalNativeBlowdown_derivative (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (v h : ℂ × ℂ) (hv : v ∈ (globalCompactFormNativeChart d y b).target) :
    mvfderiv (𝓡∂ 4) (globalBlowdown d) ((globalCompactFormNativeChart d y b).symm v)
      (globalFormChartTangent d (globalCompactFormNativeChart d y b).symm v h) =
    fderiv ℝ (siteNativePhysicalBlowdown (disjointDoublePointSites d y) b) (complexFour v) (complexFour h) := by
  have hφ := ((globalCompactFormNativeChart_inverse_smooth d y b).contMDiffAt
    ((globalCompactFormNativeChart d y b).open_target.mem_nhds hv)).mdifferentiableAt (by simp)
  have hf := (globalBlowdown_smooth d ((globalCompactFormNativeChart d y b).symm v)).mdifferentiableAt (by simp)
  have he : globalBlowdown d ∘ (globalCompactFormNativeChart d y b).symm =ᶠ[𝓝 v]
      siteNativePhysicalBlowdown (disjointDoublePointSites d y) b ∘ complexFour := by
    filter_upwards [(globalCompactFormNativeChart d y b).open_target.mem_nhds hv] with w hw
    exact globalBlowdown_native_chart_value d y b w hw
  let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) v
  have hc := congrArg (fun L => L (e.symm h)) (mvfderiv_comp v hf hφ)
  rw [mvfderiv_eq_fderiv] at hc
  have hid : e.toContinuousLinearMap (e.symm h) = h := e.apply_symm_apply h
  change (fderiv ℝ (globalBlowdown d ∘ (globalCompactFormNativeChart d y b).symm) v)
    (e.toContinuousLinearMap (e.symm h)) = _ at hc
  rw [hid, he.fderiv_eq, fderiv_comp v ((siteNativePhysicalBlowdown_smooth _ _).differentiable (by simp) _)
    complexFour.differentiableAt, complexFour.fderiv] at hc
  exact hc.symm

theorem globalBlowdownVolume_native_chart (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (v : ℂ × ℂ) (hv : v ∈ (globalCompactFormNativeChart d y b).target) :
    globalFourFormNativeChart d (globalBlowdownVolume d) (globalCompactFormNativeChart d y b) v =
      (globalNativeAttachmentJacobian d y b v * Complex.normSq v.2) • complexPairVolume := by
  apply ContinuousAlternatingMap.ext
  intro t
  simp only [globalFourFormNativeChart, globalBlowdownVolume, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have he : mvfderiv (𝓡∂ 4) (globalBlowdown d) ((globalCompactFormNativeChart d y b).symm v) ∘
      globalFormChartTangent d (globalCompactFormNativeChart d y b).symm v ∘ t =
      (fderiv ℝ (siteNativePhysicalBlowdown (disjointDoublePointSites d y) b) (complexFour v)) ∘
        (complexFour ∘ t) := by
    funext i
    exact globalNativeBlowdown_derivative d y b v (t i) hv
  rw [he, physicalFourVolume_map, physicalFourVolume_complexFour, siteNativePhysicalBlowdown_jacobian]
  rfl

end KnotHolonomy.Dots.Development.ImmersedCobordism
