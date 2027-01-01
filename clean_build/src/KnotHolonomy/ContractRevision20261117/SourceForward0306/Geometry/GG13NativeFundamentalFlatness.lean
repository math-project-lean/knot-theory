import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13FundamentalFlatness
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13FundamentalRegularity
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13NativeFundamentalFlatness
open KnotHolonomy.FullContracts20261013 ASDSectors
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261020
open NativeEndParameterGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13NativeEndChart
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13FundamentalCalculus
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13FundamentalFlatness
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13FundamentalRegularity
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13MatrixCurvature
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13MatrixAction
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

def originalNativeFundamentalCoefficient (side : Bool)
    (anchor : physicalEndOpen S.completion side) (q : ASDGeometry.Complement S.completion) :
    FundamentalCoefficients := representedForm
      (coordinatePullback (𝓡 3) (S.boundary side).val (nativeEndChartBoundary S side anchor q))

theorem original_native_fundamental_coefficient_smooth (side : Bool)
    (anchor : physicalEndOpen S.completion side) (q : ASDGeometry.Complement S.completion) :
    ContDiffOn ℝ ∞ (originalNativeFundamentalCoefficient S side anchor q)
      (nativeEndChartDomain S side q) := by
  have hA := original_native_end_coefficient_smooth S side anchor q
  have hc : ContDiffOn ℝ ∞ (fun _ : Model 4 => matrixActionReal)
      (nativeEndChartDomain S side q) := contDiffOn_const
  change ContDiffOn ℝ ∞ (fun x => matrixActionReal.comp
    (coordinatePullback (𝓡 3) (S.boundary side).val
      (nativeEndChartBoundary S side anchor q) x)) _
  exact hc.clm_comp hA

theorem original_native_fundamental_curvature_zero
    (hAb : EndpointIndexContracts.AbelianBoundary S) (side : Bool)
    (anchor : physicalEndOpen S.completion side) (q : ASDGeometry.Complement S.completion)
    (x : Model 4) (hx : x ∈ nativeEndChartDomain S side q) (v w : Model 4) :
    fundamentalOperatorCurvature (originalNativeFundamentalCoefficient S side anchor q) x v w = 0 := by
  have hA := original_native_end_coefficient_smooth S side anchor q
  have hd := (hA.contDiffAt ((nativeEndChartDomain_open S side q).mem_nhds hx)).differentiableAt (by simp)
  rw [originalNativeFundamentalCoefficient, representedForm_curvature _ x hd,
    original_native_end_matrix_curvature_zero S hAb side anchor q x hx v w, map_zero]

theorem original_native_fundamental_commutator_zero
    (hAb : EndpointIndexContracts.AbelianBoundary S) (side : Bool)
    (anchor : physicalEndOpen S.completion side) (q : ASDGeometry.Complement S.completion)
    (f : Model 4 → SU2Model)
    (hf : ContDiffOn ℝ ∞ f (nativeEndChartDomain S side q))
    (x : Model 4) (hx : x ∈ nativeEndChartDomain S side q) (v w : Model 4) :
    actualFundamentalDirection (originalNativeFundamentalCoefficient S side anchor q)
      (actualFundamentalDirection (originalNativeFundamentalCoefficient S side anchor q) f w) v x -
    actualFundamentalDirection (originalNativeFundamentalCoefficient S side anchor q)
      (actualFundamentalDirection (originalNativeFundamentalCoefficient S side anchor q) f v) w x = 0 := by
  rw [actualFundamentalDirection_commutator _ f _ (nativeEndChartDomain_open S side q)
    (original_native_fundamental_coefficient_smooth S side anchor q) hf x hx v w,
    original_native_fundamental_curvature_zero S hAb side anchor q x hx v w,
    ContinuousLinearMap.zero_apply]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13NativeFundamentalFlatness
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13NativeFundamentalFlatness.original_native_fundamental_coefficient_smooth
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13NativeFundamentalFlatness.original_native_fundamental_curvature_zero
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13NativeFundamentalFlatness.original_native_fundamental_commutator_zero
