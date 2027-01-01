import KnotHolonomy.ContractRevision20261020.PositiveWeightCandidateSmooth

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/-- The existing actual ordinary-smooth end profile, with rate one on
both original ends. It equals literal attached time for t > 1. -/
def originalTimeProfile (_S : ASDSetup.Raw.{u} d nu omega) : Completion.Ambient d → ℝ :=
  actualEndProfile d (fun _ => True) (fun _ => 1)

/-- Ambient cutoff of the fixed actual end profile. Large thresholds
put the complete transition region in the original exact product tails. -/
def originalTimeCutoff (R : ℝ) (p : Completion.Ambient d) : ℝ :=
  1 - Real.smoothTransition (originalTimeProfile S p - R)

/-- Literal restriction to the unchanged original complement. -/
def originalTimeCutoffScalar (R : ℝ) (q : ASDGeometry.Complement S.completion) : ℝ :=
  originalTimeCutoff S R q.val


theorem originalTimeProfile_smooth :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ContMDiff (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4)))
      (modelWithCornersSelf ℝ ℝ) ∞ (originalTimeProfile S) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact actualEndProfile_contMDiff S.completion (fun _ => True) (fun _ => 1)

theorem originalTimeCutoff_smooth (R : ℝ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ContMDiff (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4)))
      (modelWithCornersSelf ℝ ℝ) ∞ (originalTimeCutoff S R) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact contMDiff_const.sub ((Real.smoothTransition.contDiff (n := ⊤)).contMDiff.comp
    ((originalTimeProfile_smooth S).sub contMDiff_const))

theorem originalTimeCutoffScalar_smooth (R : ℝ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ContMDiff (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4)))
      (modelWithCornersSelf ℝ ℝ) ∞ (originalTimeCutoffScalar S R) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hp := actualEndProfile_complement_contMDiff S.completion (fun _ => True) (fun _ => 1)
  exact contMDiff_const.sub ((Real.smoothTransition.contDiff (n := ⊤)).contMDiff.comp
    (hp.sub contMDiff_const))

theorem originalTimeCutoff_bounds (R : ℝ) (p : Completion.Ambient d) :
    0 ≤ originalTimeCutoff S R p ∧ originalTimeCutoff S R p ≤ 1 := by
  unfold originalTimeCutoff
  constructor
  · linarith [Real.smoothTransition.le_one (originalTimeProfile S p-R)]
  · linarith [Real.smoothTransition.nonneg (originalTimeProfile S p-R)]

#print axioms originalTimeCutoffScalar
#print axioms originalTimeCutoffScalar_smooth
#print axioms originalTimeCutoff_bounds
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
