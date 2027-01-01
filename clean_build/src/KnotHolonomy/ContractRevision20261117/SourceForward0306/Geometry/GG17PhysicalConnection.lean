import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17PhysicalCurve
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17ConnectionDerivative
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17PhysicalConnection
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG13 Geometry.GG13CoverLift Geometry.GG13CoverNative Geometry.GG13CoverFirstOrder
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (p : Completion.Surface d)

def physicalCurve (γ : ℝ → Model 4)
    (hγ : ∀ t, γ t ∈ OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart)
    (t : ℝ) : Complement S.completion := coverPoint nu (S.atlas.charts p).chart ⟨γ t,hγ t⟩

theorem physicalCurve_tangent (γ : ℝ → Model 4)
    (hγ : ∀ t, γ t ∈ OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart)
    (t : ℝ) (v : Model 4) (hd : HasDerivAt γ v t) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    mfderiv 𝓘(ℝ,ℝ) (𝓡 4) (physicalCurve S p γ hγ) t
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1) =
    coverTangent nu (S.atlas.charts p).chart ⟨γ t,hγ t⟩ v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let q0 := physicalCurve S p γ hγ t
  have he : physicalCurve S p γ hγ = coverBaseExtension S p q0 ∘ γ := by
    funext s
    exact (coverBaseExtension_apply S p q0 ⟨γ s,hγ s⟩).symm
  rw [he,mfderiv_comp t
    ((coverBaseExtension_smoothAt S p q0 ⟨γ t,hγ t⟩).mdifferentiableAt (by simp))
    hd.differentiableAt.mdifferentiableAt]
  erw [ContinuousLinearMap.comp_apply,mfderiv_eq_fderiv]
  simp only [ContinuousLinearEquiv.coe_coe,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  rw [hd.hasFDerivAt.fderiv]
  simpa using coverBaseExtension_mfderiv_apply S p q0 ⟨γ t,hγ t⟩ v

theorem original_section_along_curve (γ : ℝ → Model 4)
    (hγ : ∀ t, γ t ∈ OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart)
    (t : ℝ) (v : Model 4) (hd : HasDerivAt γ v t)
    (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    (S.atlas.charts p).fiberIsometry ⟨γ t,hγ t⟩
      (S.nativeAdjoint.val T (physicalCurve S p γ hγ t)
        (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) (physicalCurve S p γ hγ) t
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1))) =
    deriv (fun s => localLift S.bundle (S.atlas.charts p) T (γ s)) t +
      actualReferenceCoverCoefficients S hS p (γ t) v
        (localLift S.bundle (S.atlas.charts p) T (γ t)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  rw [physicalCurve_tangent S p γ hγ t v hd]
  have hf := (actual_localLift_smoothAt S p T hT ⟨γ t,hγ t⟩).differentiableAt (by simp)
  have hder := (hf.hasFDerivAt.comp_hasDerivAt t hd).deriv
  erw [hder]
  have hn := actualCoverDirection_native S hS p T hT ⟨γ t,hγ t⟩ v
  simpa only [actualCoverDirection,actualPulledNativeDirection,dif_pos (hγ t),physicalCurve]
    using hn.symm
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17PhysicalConnection
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17PhysicalConnection.physicalCurve_tangent
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17PhysicalConnection.original_section_along_curve
