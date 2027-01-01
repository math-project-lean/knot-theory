import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndPhysical
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndColumnDerivative
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeEndFrameRegularity NativeEndReferenceCalculus NativeEndParameterGeometry
open NativeCovariantCalculus NativeCurvatureUniqueness PositiveWeightSupply
open GG21EndAdjoint GG21EndAlong
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

theorem originalEndColumn_hasDerivAt (side : Bool)
    (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T) (v : SU2Model)
    (gamma : ℝ → ASDGeometry.Complement S.completion) (t : ℝ)
    (hq : (gamma t).val ∈ actualEndOpen S.completion side) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) ∞ gamma t →
    HasDerivAt (fun s=>nativeEndAdjointColumn S.bundle side T v (gamma s))
      (mvfderiv (𝓡 4) (nativeEndAdjointColumn S.bundle side T v) (gamma t)
        (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) gamma t 1)) t := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  intro hg
  have hc := (originalEndColumn_smoothAt S side T hT v (gamma t) hq).comp t hg
  have hd := (hc.contDiffAt.differentiableAt (by simp)).hasDerivAt
  change HasDerivAt (fun s=>nativeEndAdjointColumn S.bundle side T v (gamma s))
    (deriv (fun s=>nativeEndAdjointColumn S.bundle side T v (gamma s)) t) t at hd
  rw [originalEndColumn_curve_deriv S side T hT v gamma t hq hg] at hd
  exact hd

theorem originalEndEntry_hasDerivAt (side : Bool)
    (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T) (v : SU2Model)
    (gamma : ℝ → ASDGeometry.Complement S.completion) (t : ℝ)
    (hq : (gamma t).val ∈ actualEndOpen S.completion side) (i : Fin 2) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) ∞ gamma t →
    HasDerivAt (fun s=>nativeEndAdjointColumn S.bundle side T v (gamma s) i)
      (mvfderiv (𝓡 4) (nativeEndAdjointColumn S.bundle side T v) (gamma t)
        (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) gamma t 1) i) t := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  intro hg
  exact ((EuclideanSpace.proj (𝕜:=ℂ) i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (originalEndColumn_hasDerivAt S side T hT v gamma t hq hg)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndColumnDerivative
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndColumnDerivative.originalEndColumn_hasDerivAt
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndColumnDerivative.originalEndEntry_hasDerivAt
