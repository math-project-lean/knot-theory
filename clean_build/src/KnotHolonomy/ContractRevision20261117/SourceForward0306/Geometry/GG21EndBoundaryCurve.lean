import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndPhysical
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21CurveTransport
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndBoundaryCurve
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.ContractRevision20261031.ActualNormalMeridianScalarLimit
open KnotHolonomy.ContractRevision20261031.ActualAbelianBoundaryScalarConnection
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/-- Projection of the SAME genuine physical end curve, not a substituted
knot meridian or an assumed scalar parametrization. -/
def originalBoundaryCurve (side : Bool) (anchor : physicalEndOpen S.completion side)
    (gamma : ℝ → ASDGeometry.Complement S.completion) :
    ℝ → KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side) :=
  endBoundary S.completion side anchor ∘ gamma

theorem originalBoundaryCurve_smooth (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (gamma : ℝ → ASDGeometry.Complement S.completion)
    (hdom : ∀t, (gamma t).val ∈ actualEndOpen S.completion side) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ gamma →
    ContMDiff 𝓘(ℝ,ℝ) (𝓡 3) ∞ (originalBoundaryCurve S side anchor gamma) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  intro hg t
  exact (endBoundary_contMDiffAt S.completion side anchor (gamma t) (hdom t)).comp t (hg t)

theorem originalBoundaryCurve_tangent (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (gamma : ℝ → ASDGeometry.Complement S.completion) (t : ℝ)
    (hdom : (gamma t).val ∈ actualEndOpen S.completion side) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) ∞ gamma t →
    mfderiv 𝓘(ℝ,ℝ) (𝓡 3) (originalBoundaryCurve S side anchor gamma) t 1 =
      mfderiv (𝓡 4) (𝓡 3) (endBoundary S.completion side anchor) (gamma t)
        (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) gamma t 1) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  intro hg
  have hb := endBoundary_contMDiffAt S.completion side anchor (gamma t) hdom
  unfold originalBoundaryCurve
  rw [mfderiv_comp t (hb.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))]
  rfl

theorem originalBoundaryCurve_scalar_readback (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (gamma : ℝ → ASDGeometry.Complement S.completion) (t : ℝ)
    (hdom : (gamma t).val ∈ actualEndOpen S.completion side) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) ∞ gamma t →
    actualBoundaryCurveScalarIntegrand S side (originalBoundaryCurve S side anchor gamma) t =
      matrixDiagonalImag ((S.boundary side).val
        (endBoundary S.completion side anchor (gamma t))
        (mfderiv (𝓡 4) (𝓡 3) (endBoundary S.completion side anchor) (gamma t)
          (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) gamma t 1))) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  intro hg
  unfold actualBoundaryCurveScalarIntegrand
  rw [originalBoundaryCurve_tangent S side anchor gamma t hdom hg]
  rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndBoundaryCurve
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndBoundaryCurve.originalBoundaryCurve_smooth
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndBoundaryCurve.originalBoundaryCurve_scalar_readback
