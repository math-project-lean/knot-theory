import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverLiftBase
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNative
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverLift
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

def coverBaseExtension (p : Completion.Surface d) (q₀ : ASDGeometry.Complement S.completion)
    (x : Model 4) : ASDGeometry.Complement S.completion := by
  classical
  exact if hx : x ∈ OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart
    then coverPoint nu (S.atlas.charts p).chart ⟨x,hx⟩ else q₀

theorem coverBaseExtension_apply (p : Completion.Surface d) (q₀ : ASDGeometry.Complement S.completion)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart) :
    coverBaseExtension S p q₀ z.val = coverPoint nu (S.atlas.charts p).chart z := by
  simp only [coverBaseExtension,dif_pos z.property]

theorem coverBaseExtension_smoothAt (p : Completion.Surface d) (q₀ : ASDGeometry.Complement S.completion)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ (coverBaseExtension S p q₀) z.val := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let C := S.atlas.charts p
  let U : TopologicalSpace.Opens (Model 4) := ⟨OffAxisSource (G := S.completion) nu C.chart,C.offAxis_open⟩
  have hsub : ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞
      (fun w : U => coverBaseExtension S p q₀ w.val) (z : U) := by
    apply (actual_coverPoint_smooth S p (z : U)).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (coverBaseExtension_apply S p q₀)
  exact contMDiffAt_subtype_iff.mp hsub

/-- The derivative is exactly the source-defined radius-preserving coverTangent. -/
theorem coverBaseExtension_mfderiv (p : Completion.Surface d) (q₀ : ASDGeometry.Complement S.completion)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    mfderiv 𝓘(ℝ,Model 4) (𝓡 4) (coverBaseExtension S p q₀) z.val =
      (ASDGeometry.inclusionDerivativeInverse S.completion (coverPoint nu (S.atlas.charts p).chart z)).comp
        (ASDGeometry.uniformizingDerivative S.completion nu (S.atlas.charts p).chart z.val) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let f := coverBaseExtension S p q₀
  let q := coverPoint nu (S.atlas.charts p).chart z
  have hf := (coverBaseExtension_smoothAt S p q₀ z).mdifferentiableAt (by simp)
  have hq : f z.val = q := coverBaseExtension_apply S p q₀ z
  have heq : (Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d) ∘ f
      =ᶠ[𝓝 z.val] ASDGeometry.uniformizingMap S.completion nu (S.atlas.charts p).chart := by
    filter_upwards [(S.atlas.charts p).offAxis_open.mem_nhds z.property] with w hw
    simp [f,coverBaseExtension,hw,coverPoint]
  have hd := heq.mfderiv_eq (I := 𝓘(ℝ,Model 4)) (I' := 𝓡 4)
  have hi := (actualComplement_inclusion_contMDiff S.completion (f z.val)).mdifferentiableAt (by simp)
  rw [mfderiv_comp z.val hi hf] at hd
  have hinv := actualComplement_inclusion_isInvertible S.completion q
  apply ContinuousLinearMap.ext
  intro v
  have hv := congrArg (fun L => L v) hd
  change (mfderiv (𝓡 4) (𝓡 4)
    (Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d) (f z.val))
      (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) f z.val v) =
        ASDGeometry.uniformizingDerivative S.completion nu (S.atlas.charts p).chart z.val v at hv
  rw [hq] at hv
  exact (hinv.inverse_apply_self _).symm.trans (congrArg
    (ASDGeometry.inclusionDerivativeInverse S.completion q) hv)

theorem coverBaseExtension_mfderiv_apply (p : Completion.Surface d)
    (q₀ : ASDGeometry.Complement S.completion)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart) (v : Model 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    mfderiv 𝓘(ℝ,Model 4) (𝓡 4) (coverBaseExtension S p q₀) z.val
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) =
        coverTangent nu (S.atlas.charts p).chart z v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  rw [coverBaseExtension_mfderiv S p q₀ z]
  rfl
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNative
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNative.coverBaseExtension_smoothAt
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNative.coverBaseExtension_mfderiv_apply
