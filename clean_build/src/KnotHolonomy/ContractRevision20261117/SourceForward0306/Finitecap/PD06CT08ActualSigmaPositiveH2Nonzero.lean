import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06ActualSigmaAbsoluteNormalization
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ActualThreePieceChains
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08PointPrimitiveNonzero
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualTwoCapGluing001
open Geometry.GP01 Geometry.GP02 PD06
attribute [local instance] quotientTopology
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

/-- The verified normalized class of the SAME original closed Σ is
nonzero, since an actual physical point detects its primitive. -/
theorem ct08_actual_Sigma_positive_absolute_H2_detected_at
    (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) (p : OriginalSigma x d S.completion) :
    ∃ z : PD06.AbsoluteH (OriginalSigma x d S.completion) 2,
      (absoluteRestriction (OriginalSigma x d S.completion) 2 {p}).hom z ≠ 0 := by
  let g := S.completion
  let Y := OriginalSigma x d g
  letI := originalSigmaHausdorff x d g
  letI := originalSigmaChartedSpace x d g
  letI := originalSigmaIsManifold x d g (actualGP01 x d n S)
  obtain ⟨O,_,z,positive,_⟩ := actualSigma_absoluteSignedClassUnique x d n S
  refine ⟨z,?_⟩
  intro hz
  exact ct08_true_two_point_orientation_ne_zero (surfacePointChart O) (surfacePointChart_source O) p
    ((positive p).symm.trans hz)

#print axioms ct08_actual_Sigma_positive_absolute_H2_detected_at
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
