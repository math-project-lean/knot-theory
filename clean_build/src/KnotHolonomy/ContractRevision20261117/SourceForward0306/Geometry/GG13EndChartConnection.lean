import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13FixedChartDifferential
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13FundamentalCalculus
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13EndChartConnection
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261020
open NativeEndParameterGeometry NativeEndReferenceCalculus NativeCurvatureUniqueness PositiveWeightSupply
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13EndReference
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13EndReferenceAction
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13MatrixAction
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13MatrixCurvature
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13NativeEndChart
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13FixedChartDifferential
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13FundamentalCalculus
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

def nativeEndForm (side : Bool) (anchor : physicalEndOpen S.completion side)
    (q : ASDGeometry.Complement S.completion) : Model 4 → Model 4 →L[ℝ] Matrix2 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact coordinatePullback (𝓡 3) (S.boundary side).val
    (nativeEndChartBoundary S side anchor q)

theorem nativeEndForm_fixedField (side : Bool)
    (anchor : physicalEndOpen S.completion side) (q : ASDGeometry.Complement S.completion)
    (z : Model 4) (hz : z ∈ nativeEndChartDomain S side q) (i : Fin 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    nativeEndForm S side anchor q z ((EuclideanSpace.basisFun (Fin 4) ℝ) i) =
      (actualEndBoundaryLie S side anchor ((extChartAt (𝓡 4) q).symm z)
        (nativeFixedChartField q i ((extChartAt (𝓡 4) q).symm z))).val := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hi := (contMDiffOn_extChartAt_symm (n := ∞) q z hz.1).contMDiffAt
    ((isOpen_extChartAt_target q).mem_nhds hz.1)
  have hb := endBoundary_contMDiffAt S.completion side anchor
    ((extChartAt (𝓡 4) q).symm z) hz.2
  have hc := mfderiv_comp z (hb.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))
  rw [nativeFixedChartField_on_chart q z hz.1 i]
  change (S.boundary side).val
      (endBoundary S.completion side anchor ((extChartAt (𝓡 4) q).symm z))
      ((mfderiv 𝓘(ℝ,Model 4) (𝓡 3)
        (endBoundary S.completion side anchor ∘ (extChartAt (𝓡 4) q).symm) z)
        ((NormedSpace.fromTangentSpace z).symm ((EuclideanSpace.basisFun (Fin 4) ℝ) i))) = _
  rw [hc]
  rfl

/-- The literal first-order bridge from the actual native connection to the
actual physical matrix coefficient in the SAME fixed native chart. -/
theorem original_native_end_fixed_action (hS : S.GeometryConditions) (side : Bool)
    (anchor : physicalEndOpen S.completion side) (q : ASDGeometry.Complement S.completion)
    (s : OriginalSection S.bundle) (hs : SmoothOriginalSection S.bundle s)
    (z : Model 4) (hz : z ∈ nativeEndChartDomain S side q) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (ht : 1 < actualAttachedTime d ((extChartAt (𝓡 4) q).symm z).val) (i : Fin 4),
    ASDReference.endCoefficient S.bundle side ((extChartAt (𝓡 4) q).symm z)
      (S.reference.val.val s ((extChartAt (𝓡 4) q).symm z)
        (nativeFixedChartField q i ((extChartAt (𝓡 4) q).symm z))) =
      actualFundamentalDirection (representedForm (nativeEndForm S side anchor q))
        (nativeEndCoefficient S side q s) ((EuclideanSpace.basisFun (Fin 4) ℝ) i) z := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro ht i
  have h := original_end_reference_action S hS side anchor s hs
    ((extChartAt (𝓡 4) q).symm z) hz.2 ht
    (nativeFixedChartField q i ((extChartAt (𝓡 4) q).symm z))
  rw [nativeEndCoefficient_direction S side q s hs z hz i,
    ← nativeEndForm_fixedField S side anchor q z hz i] at h
  exact h

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13EndChartConnection
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13EndChartConnection.nativeEndForm_fixedField
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13EndChartConnection.original_native_end_fixed_action
