import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalSiteLineSmoothBundle

/-! # The actual global Hermitian metric and unitary atlas coordinates -/
noncomputable section
open Set Function Bundle Manifold
open scoped ComplexConjugate ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

def globalSiteLineRawCoordinate (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) : GlobalSiteLineFiber d y q ≃L[ℂ] ℂ := ContinuousLinearEquiv.refl ℂ ℂ


def globalSiteLineHermitian (d : ImmersedDisk K) (y : ActualDoublePoint d) (q : GlobalBlowup d)
    (v w : GlobalSiteLineFiber d y q) : ℂ := star (globalSiteLineRawCoordinate d y q v) * (globalSiteLineRawCoordinate d y q w)

theorem globalSiteLineHermitian_self (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) (v : GlobalSiteLineFiber d y q) :
    globalSiteLineHermitian d y q v v = (Complex.normSq (globalSiteLineRawCoordinate d y q v) : ℝ) := by
  rw [Complex.normSq_eq_conj_mul_self]
  rfl

theorem globalSiteLineHermitian_self_pos (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) (v : GlobalSiteLineFiber d y q) (hv : v ≠ 0) :
    0 < (globalSiteLineHermitian d y q v v).re := by
  rw [globalSiteLineHermitian_self, Complex.ofReal_re]
  exact Complex.normSq_pos.mpr hv

theorem globalSiteLineTrivialization_hermitian (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (i : Option Bool) (q : GlobalBlowup d) (hq : q ∈ globalSiteLineBaseSet d y i)
    (v w : GlobalSiteLineFiber d y q) :
    star ((globalSiteLineTrivialization d y i) ⟨q,v⟩).2 *
      ((globalSiteLineTrivialization d y i) ⟨q,w⟩).2 = globalSiteLineHermitian d y q v w := by
  let c := globalSiteLineTransitionCoefficient d y ((globalSiteLineCore d y).indexAt q) i q
  have hc : Complex.normSq c = 1 := globalSiteLineTransitionCoefficient_normSq d y _ i q
    ((globalSiteLineCore d y).mem_baseSet_at q) hq
  have hunit : star c * c = 1 := by
    change (starRingEnd ℂ) c * c = 1
    rw [← Complex.normSq_eq_conj_mul_self, hc, Complex.ofReal_one]
  change star (c * (globalSiteLineRawCoordinate d y q v)) * (c * (globalSiteLineRawCoordinate d y q w)) = star (globalSiteLineRawCoordinate d y q v) * (globalSiteLineRawCoordinate d y q w)
  rw [star_mul]
  calc
    star (globalSiteLineRawCoordinate d y q v) * star c * (c * (globalSiteLineRawCoordinate d y q w)) = (star c * c) * (star (globalSiteLineRawCoordinate d y q v) * (globalSiteLineRawCoordinate d y q w)) := by ring
    _ = star (globalSiteLineRawCoordinate d y q v) * (globalSiteLineRawCoordinate d y q w) := by rw [hunit, one_mul]


/-- Pointwise comparison; its total-space smoothness is a separate obligation. -/
def globalSiteLineFiberToLocal (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) (hq : q ∈ globalLocalSiteImage d y) :
    GlobalSiteLineFiber d y q ≃L[ℂ] BlowupLineFiber (globalFormSiteInverse d y q) :=
  (globalSiteLineRawCoordinate d y q).trans
    (tautologicalUnitCoordinate (localBlowupSphere (globalFormSiteInverse d y q))
      (globalSiteLineFrame d y ((globalSiteLineCore d y).indexAt q) q)
      (globalSiteLineFrame_unit d y _ q hq ((globalSiteLineCore d y).mem_baseSet_at q))).symm

theorem globalSiteLineFiberToLocal_apply (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) (hq : q ∈ globalLocalSiteImage d y) (v : GlobalSiteLineFiber d y q) :
    globalSiteLineFiberToLocal d y q hq v =
      (globalSiteLineRawCoordinate d y q v) • globalSiteLineFrame d y ((globalSiteLineCore d y).indexAt q) q := rfl

end KnotHolonomy.Dots.Development.ImmersedCobordism
