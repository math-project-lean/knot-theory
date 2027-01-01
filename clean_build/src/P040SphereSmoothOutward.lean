import P040SphereCoefficientBridge
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 6000
open Set CategoryTheory Manifold
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Sphere
open KnotHolonomy.Handoff20261011 TargetLinkingGaussMap
open IntegralHurewiczSphereChartCoherence IntegralHurewiczSphereSouthChart
open IntegralHurewiczSphereEquator IntegralHurewiczSphereHalfTurn IntegralHurewiczSphereOutwardAtlas
local instance : Fact (Module.finrank ℝ E3 = 2+1) := ⟨by simp [E3]⟩

theorem stereographic_smooth (v : E3) (hv : ‖v‖ = 1) :
 ContMDiffOn (𝓡 2) 𝓘(ℝ,(ℝ ∙ v)ᗮ) ∞ (stereographic hv) (stereographic hv).source := by
 change ContMDiffOn (𝓡 2) 𝓘(ℝ,(ℝ ∙ v)ᗮ) ∞ (stereoToFun v ∘ Subtype.val) _
 apply (contDiffOn_stereoToFun (n:=∞) (v:=v)).contMDiffOn.comp
   (contMDiff_coe_sphere (m:=∞) (n:=2)).contMDiffOn
 intro w h
 exact h ∘ Subtype.ext ∘ Eq.symm ∘ (inner_eq_one_iff_of_norm_eq_one hv (by simp)).mp

theorem stereographic_inverse_smooth (v : E3) (hv : ‖v‖ = 1) :
 ContMDiff 𝓘(ℝ,(ℝ ∙ v)ᗮ) (𝓡 2) ∞ (stereographic hv).symm := by
 change ContMDiff 𝓘(ℝ,(ℝ ∙ v)ᗮ) (𝓡 2) ∞ (stereoInvFun hv)
 exact ((contDiff_stereoInvFunAux (m:=∞) (v:=v)).comp
   (ℝ ∙ v)ᗮ.subtypeL.contDiff).contMDiff.codRestrict_sphere
   (fun w => stereoInvFunAux_mem hv w.property)

theorem halfTurn_smooth : ContMDiff (𝓡 2) (𝓡 2) ∞ sphereHalfTurnZ := by
 exact (halfTurnE3Z.contDiff.contMDiff.comp (contMDiff_coe_sphere (m:=∞) (n:=2))).codRestrict_sphere
  (fun p => (sphereHalfTurnZ p).property)

theorem halfTurn_inverse_smooth : ContMDiff (𝓡 2) (𝓡 2) ∞ sphereHalfTurnZ.symm := by
 exact (halfTurnE3Z.symm.contDiff.contMDiff.comp (contMDiff_coe_sphere (m:=∞) (n:=2))).codRestrict_sphere
  (fun p => (sphereHalfTurnZ.symm p).property)

theorem nativeOutward_smooth (b : Bool) :
 ContMDiffOn (𝓡 2) 𝓘(ℝ,NorthEquatorPlaneZ) ∞ (sphereOutwardAtlasZ b) (sphereOutwardAtlasZ b).source := by
 cases b with
 | false => exact stereographic_smooth (-standardNorthPoleZ).val (norm_eq_of_mem_sphere (-standardNorthPoleZ))
 | true =>
  change ContMDiffOn (𝓡 2) 𝓘(ℝ,NorthEquatorPlaneZ) ∞
   (fun p => northStereographicZ (sphereHalfTurnZ p)) _
  exact (stereographic_smooth (-standardNorthPoleZ).val (norm_eq_of_mem_sphere (-standardNorthPoleZ))).comp halfTurn_smooth.contMDiffOn (fun p hp => hp.2)

theorem nativeOutward_inverse_smooth (b : Bool) :
 ContMDiff 𝓘(ℝ,NorthEquatorPlaneZ) (𝓡 2) ∞ (sphereOutwardAtlasZ b).symm := by
 cases b with
 | false => exact stereographic_inverse_smooth (-standardNorthPoleZ).val (norm_eq_of_mem_sphere (-standardNorthPoleZ))
 | true => exact halfTurn_inverse_smooth.comp (stereographic_inverse_smooth (-standardNorthPoleZ).val (norm_eq_of_mem_sphere (-standardNorthPoleZ)))

#print axioms nativeOutward_smooth
#print axioms nativeOutward_inverse_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Sphere
