import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualProductCoverJacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
noncomputable section
set_option autoImplicit false
open Set Function Topology Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.ContractRevision20261117.SourceForward0306
theorem originalNormalCover_localInverse {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]
    (n : ℕ) (hn : 0<n) (u : V) (z : E2) (hz : z ≠ 0) :
    ∃ H : OpenPartialHomeomorph (V × E2) (V × E2),
      (H : V × E2 → V × E2)=(fun q => (q.1,coverMap n q.2)) ∧
      (u,z)∈H.source ∧ ContDiffAt ℝ ∞ H.symm (H (u,z)) := by
  let T : V × E2 → V × E2 := fun q => (q.1,coverMap n q.2)
  have cs : ContDiffAt ℝ ∞ T (u,z) :=
    contDiffAt_fst.prodMk ((coverMap_contDiffAt n hz).comp (f:=Prod.snd) (u,z) contDiffAt_snd)
  let L := fderiv ℝ T (u,z)
  have det : L.toLinearMap.det ≠ 0 := by
    rw [show L.toLinearMap.det=(n:ℝ) from GC01.originalProductCover_det n u z hz]
    exact_mod_cast hn.ne'
  let E := (L.toLinearMap.equivOfDetNeZero det).toContinuousLinearEquiv
  have strict : HasStrictFDerivAt T E.toContinuousLinearMap (u,z) := cs.hasStrictFDerivAt (by simp)
  let H := strict.toOpenPartialHomeomorph T
  have src : (u,z)∈H.source := strict.mem_toOpenPartialHomeomorph_source
  have ef : (H : V × E2 → V × E2)=T := strict.toOpenPartialHomeomorph_coe
  refine ⟨H,ef,src,H.contDiffAt_symm (f₀':=E) (H.map_source src) ?_ ?_⟩
  · rw [H.left_inv src,ef]; exact strict.hasFDerivAt
  · rw [H.left_inv src,ef]; exact cs
#print axioms originalNormalCover_localInverse
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06
