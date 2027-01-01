import P040DG11Kronecker

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open Coefficient DG01 DG01.RationalCap P040DG03

/-- Actual relative Kronecker evaluation depends only on the cohomology
class; the proof kills the literal coboundary on each actual cycle. -/
theorem rationalPairEvaluation_cohomologous (P : TopPair.{0})
    (a b : (dualQ P).X 4)
    (ha : ((dualQ P).d 4 5).hom a = 0) (hb : ((dualQ P).d 4 5).hom b = 0)
    (same : cohomologyClass4 P a ha = cohomologyClass4 P b hb) :
    rationalPairEvaluation P a ha = rationalPairEvaluation P b hb := by
  obtain ⟨β,hβ⟩ := (cohomologyClass4_eq_iff P a b ha hb).mp same
  ext z
  obtain ⟨c,hc,rfl⟩ := (relQ P).exists_homologyπ_moduleCatCyclesMk_eq 3 (by simp) z
  rw [rationalPairEvaluation_cycle,rationalPairEvaluation_cycle]
  apply congrArg ULift.down
  have h := congrArg (fun q : (relQ P).X 4 ⟶ coeff => q.hom c) hβ
  change a.hom c = b.hom c + β.hom (((relQ P).d 4 3).hom c) at h
  rwa [hc,map_zero,add_zero] at h

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
