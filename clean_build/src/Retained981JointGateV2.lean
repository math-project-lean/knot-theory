import Retained981Atlas
noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
open KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open GG06 GG13
open GG06.Reentry981
universe u
variable {K:Representative} {d:ImmersedDisk K} {G:Geometry d}
 {E:FramedSU2Bundle.{u} d G} {n:ℕ} {omega:ℝ} {C C':OrbifoldChart E n omega}

namespace Reentry981
/-- Original retained top-form transport forces invertible determinant even at the branch plane. -/
theorem retained_transition_det_ne_zero (F : OrbifoldTransition E C C')
    (z : Model 4) (hz : z ∈ F.change.source) : (fderiv ℝ F.change z).det ≠ 0 := by
  intro hzero
  have h := retained950_full_density F z hz
  rw [hzero, mul_zero] at h
  exact ((source910_cover_evaluated_density G n C.chart).2 z (F.source_subset hz)) h.symm
#print axioms retained_transition_det_ne_zero
end Reentry981
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
