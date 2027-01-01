import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13NativeEndChart
import KnotHolonomy.ContractRevision20261020.NativeGlobalChartFields
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13FixedChartDifferential
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
universe u v

/-- Native fixed tangent fields differentiate the SAME scalar/vector chart
coefficient in its actual Euclidean coordinate direction. All tangent-space
casts are retained explicitly in the proof. -/
theorem fixedChart_mvfderiv
    {M : Type u} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    [IsManifold (𝓡 4) ∞ M]
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : M) (f : M → F) (z : Model 4)
    (hz : z ∈ (extChartAt (𝓡 4) a).target)
    (hf : ContMDiffAt (𝓡 4) 𝓘(ℝ,F) ∞ f ((extChartAt (𝓡 4) a).symm z))
    (i : Fin 4) :
    mvfderiv (𝓡 4) f ((extChartAt (𝓡 4) a).symm z)
        (nativeFixedChartField a i ((extChartAt (𝓡 4) a).symm z)) =
      fderiv ℝ (f ∘ (extChartAt (𝓡 4) a).symm) z
        ((EuclideanSpace.basisFun (Fin 4) ℝ) i) := by
  have hi := (contMDiffOn_extChartAt_symm (n := ∞) a z hz).contMDiffAt
    ((isOpen_extChartAt_target a).mem_nhds hz)
  have hc := mvfderiv_comp_apply z (hf.mdifferentiableAt (by simp))
    (hi.mdifferentiableAt (by simp))
    ((NormedSpace.fromTangentSpace z).symm ((EuclideanSpace.basisFun (Fin 4) ℝ) i))
  rw [mvfderiv_eq_fderiv] at hc
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.apply_symm_apply] at hc
  rw [nativeFixedChartField_on_chart a z hz i]
  exact hc.symm

open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261020
open NativeEndFrameRegularity NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13NativeEndChart
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

def nativeEndCoefficient (side : Bool) (q : ASDGeometry.Complement S.completion)
    (s : OriginalSection S.bundle) : Model 4 → SU2Model := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact fun z => ASDReference.endCoefficient S.bundle side
    ((extChartAt (𝓡 4) q).symm z) (s ((extChartAt (𝓡 4) q).symm z))

theorem nativeEndCoefficient_smooth (side : Bool)
    (q : ASDGeometry.Complement S.completion)
    (s : OriginalSection S.bundle) (hs : SmoothOriginalSection S.bundle s) :
    ContDiffOn ℝ ∞ (nativeEndCoefficient S side q s) (nativeEndChartDomain S side q) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  apply contMDiffOn_iff_contDiffOn.mp
  intro z hz
  have hi := (contMDiffOn_extChartAt_symm (n := ∞) q z hz.1).contMDiffAt
    ((isOpen_extChartAt_target q).mem_nhds hz.1)
  have hs' := endCoefficient_contMDiffAt S.bundle side s hs
    ((extChartAt (𝓡 4) q).symm z) hz.2
  exact (hs'.comp z hi).contMDiffWithinAt

theorem nativeEndCoefficient_direction (side : Bool)
    (q : ASDGeometry.Complement S.completion)
    (s : OriginalSection S.bundle) (hs : SmoothOriginalSection S.bundle s)
    (z : Model 4) (hz : z ∈ nativeEndChartDomain S side q) (i : Fin 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    mvfderiv (𝓡 4) (fun x => ASDReference.endCoefficient S.bundle side x (s x))
      ((extChartAt (𝓡 4) q).symm z)
      (nativeFixedChartField q i ((extChartAt (𝓡 4) q).symm z)) =
        fderiv ℝ (nativeEndCoefficient S side q s) z
          ((EuclideanSpace.basisFun (Fin 4) ℝ) i) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact fixedChart_mvfderiv q _ z hz.1
    (endCoefficient_contMDiffAt S.bundle side s hs _ hz.2) i

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13FixedChartDifferential
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13FixedChartDifferential.fixedChart_mvfderiv
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13FixedChartDifferential.nativeEndCoefficient_smooth
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13FixedChartDifferential.nativeEndCoefficient_direction
