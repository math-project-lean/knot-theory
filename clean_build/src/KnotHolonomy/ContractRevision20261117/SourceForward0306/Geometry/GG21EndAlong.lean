import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndAdjoint
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndAlong
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeEndFrameRegularity NativeEndReferenceCalculus NativeEndParameterGeometry
open NativeCovariantCalculus NativeCurvatureUniqueness PositiveWeightSupply
open GG13EndFrameTests GG13AdjointCartan GG21EndAdjoint
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

theorem originalEndColumn_smoothAt (side : Bool)
    (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T) (v : SU2Model)
    (q : ASDGeometry.Complement S.completion) (hq : q.val ∈ actualEndOpen S.completion side) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ContMDiffAt (𝓡 4) 𝓘(ℝ,SU2Model) ∞ (nativeEndAdjointColumn S.bundle side T v) q := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  obtain ⟨s,hs,hsv⟩ := actual_globalEndFrameConstant S side q hq v
  have hTs := actualAdjoint_action_smooth S T hT s hs
  exact (endCoefficient_contMDiffAt S.bundle side
    (fun x => AdjointFiber.toEnd _ (T x) (s x)) hTs q hq).congr_of_eventuallyEq
      (nativeEndAdjointColumn_eq_germ S.bundle side T v q hq s hsv)

/-- Actual original end adjoint column derivative along a genuine curve.
No hypothetical global extension of a parallel field is used: T is an
arbitrary original smooth test section. -/
theorem originalEndColumn_curve_deriv (side : Bool)
    (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T) (v : SU2Model)
    (gamma : ℝ → ASDGeometry.Complement S.completion) (t : ℝ)
    (hq : (gamma t).val ∈ actualEndOpen S.completion side) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) ∞ gamma t →
    deriv (fun s => nativeEndAdjointColumn S.bundle side T v (gamma s)) t =
      mvfderiv (𝓡 4) (nativeEndAdjointColumn S.bundle side T v) (gamma t)
        (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) gamma t 1) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  intro hg
  have hF := (originalEndColumn_smoothAt S side T hT v (gamma t) hq).mdifferentiableAt (by simp)
  have hgd := hg.mdifferentiableAt (by simp)
  have hc := mvfderiv_comp_apply t hF hgd (1 : TangentSpace 𝓘(ℝ,ℝ) t)
  have hn : mvfderiv 𝓘(ℝ,ℝ)
      (fun s => nativeEndAdjointColumn S.bundle side T v (gamma s)) t 1 =
      mvfderiv (𝓡 4) (nativeEndAdjointColumn S.bundle side T v) (gamma t)
        (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) gamma t 1) := by
    simpa only [Function.comp_def] using hc
  rw [mvfderiv_eq_fderiv,ContinuousLinearMap.comp_apply] at hn
  convert hn using 1 <;> rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndAlong
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndAlong.originalEndColumn_smoothAt
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndAlong.originalEndColumn_curve_deriv
