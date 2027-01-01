import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNativeBase
import KnotHolonomy.ContractRevision20261020.NativeGlobalChartFields
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNative
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

def coverCoordinates (p : Completion.Surface d) (q : ASDGeometry.Complement S.completion)
    (x : Model 4) : Model 4 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact extChartAt (𝓡 4) q (coverBaseExtension S p q x)

theorem coverCoordinates_smoothAt (p : Completion.Surface d)
    (q : ASDGeometry.Complement S.completion)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart)
    (hz : by
      letI := S.completion.ambientCharts
      letI := S.completion.ambientManifold
      exact coverPoint nu (S.atlas.charts p).chart z ∈ (extChartAt (𝓡 4) q).source) :
    ContDiffAt ℝ ∞ (coverCoordinates S p q) z.val := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hc : ContMDiffAt (𝓡 4) 𝓘(ℝ,Model 4) ∞ (extChartAt (𝓡 4) q)
      (coverBaseExtension S p q z.val) := by
    rw [coverBaseExtension_apply]
    exact contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hz)
  exact contMDiffAt_iff_contDiffAt.mp (hc.comp z.val (coverBaseExtension_smoothAt S p q z))


theorem coverCoordinates_fderiv (p : Completion.Surface d)
    (q : ASDGeometry.Complement S.completion)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart)
    (hz : by
      letI := S.completion.ambientCharts
      letI := S.completion.ambientManifold
      exact coverPoint nu (S.atlas.charts p).chart z ∈ (extChartAt (𝓡 4) q).source)
    (v : Model 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    fderiv ℝ (coverCoordinates S p q) z.val v =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (extChartAt (𝓡 4) q (coverPoint nu (S.atlas.charts p).chart z))
        (mfderiv (𝓡 4) 𝓘(ℝ,Model 4) (extChartAt (𝓡 4) q)
          (coverPoint nu (S.atlas.charts p).chart z) (coverTangent nu (S.atlas.charts p).chart z v)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hf := (coverBaseExtension_smoothAt S p q z).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt (𝓡 4) 𝓘(ℝ,Model 4) (extChartAt (𝓡 4) q)
      (coverBaseExtension S p q z.val) := by
    rw [coverBaseExtension_apply]
    exact (contMDiffAt_extChartAt' (n := ∞) (by simpa only [extChartAt_source] using hz)).mdifferentiableAt (by simp)
  have h := mfderiv_comp z.val hc hf
  have hv := congrArg (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)) h
  rw [mfderiv_eq_fderiv] at hv
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] at hv
  have hh := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ)
    (extChartAt (𝓡 4) q (coverBaseExtension S p q z.val))) hv
  try simp only [ContinuousLinearEquiv.apply_symm_apply] at hh
  change fderiv ℝ (coverCoordinates S p q) z.val v = _ at hh
  change fderiv ℝ (coverCoordinates S p q) z.val v =
    NormedSpace.fromTangentSpace (𝕜 := ℝ) (extChartAt (𝓡 4) q (coverBaseExtension S p q z.val))
      (mfderiv (𝓡 4) 𝓘(ℝ,Model 4) (extChartAt (𝓡 4) q) (coverBaseExtension S p q z.val)
        (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) (coverBaseExtension S p q) z.val
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v))) at hh
  rw [coverBaseExtension_mfderiv_apply,coverBaseExtension_apply] at hh
  exact hh

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNative
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNative.coverCoordinates_smoothAt

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNative.coverCoordinates_fderiv
