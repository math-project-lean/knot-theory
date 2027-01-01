import ClosedCapSquare
import OrdinarySlots
import IncomingReadPair
import BallSign036
import PointSplit036
import TwoLinear036
import Period036
import TwoOrientation036

noncomputable section

set_option quotPrecheck false
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Topology CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial ContDiff

namespace Knot036.Pairing

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open SC20Actual AD01Reentry1013 AD01Reentry1014 AD02Reentry1015 AD03Reentry1023 P009Relative
open Knot036.Chains OX07 SC24 SC22R1 SC25
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261110.SourceOriginalRationalAWCap001
open DifferentialGeometry.Topology
open scoped Manifold
open P040DG11 P040OriginalX DG01.RationalCap

local instance (X : SSet.{0}) (i : ℕ) : AddCommGroup (SC20Actual.Cochain X i) :=
  inferInstanceAs (AddCommGroup (((X.chainComplex rationalCoeff).X i) ⟶ complexCoeff))

variable {S : SSet.{0}}

theorem period_exact {n : ℕ} (a : Cs S (n+1)) (ha : ClosedC a) (he : period a ha = 0) :
    ∃ b : Cs S n, (Cx S).d (n+1) n ≫ b = a := by
  let d : CC S (n+1) →ₗ[ℚ] CC S n := ((Cx S).d (n+1) n).hom
  have hNext : (ComplexShape.down ℕ).next (n+1) = n :=
    (ComplexShape.down ℕ).next_eq' (by simp [ComplexShape.down_Rel])
  have hKer : LinearMap.ker d ≤ LinearMap.ker a.hom := by
    intro v hv
    have hv₀ : ((Cx S).d (n+1) n).hom v = 0 := hv
    let z : Cycle S (n+1) := (Cx S).moduleCatCyclesMk v n hNext hv₀
    have hz : ((Cx S).iCycles (n+1)).hom z = v := by
      dsimp only [z]
      rw [HomologicalComplex.iCycles_moduleCatCyclesMk]
    have hRead := period_read a ha z
    rw [he, LinearMap.zero_apply, hz] at hRead
    exact hRead.symm
  let bR : LinearMap.range d →ₗ[ℚ] ℂ :=
    ((LinearMap.ker d).liftQ a.hom hKer).comp d.quotKerEquivRange.symm.toLinearMap
  obtain ⟨b, hb⟩ := LinearMap.exists_extend bR
  refine ⟨ModuleCat.ofHom b, ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change b (d x) = a.hom x
  let q : LinearMap.range d := ⟨d x, ⟨x, rfl⟩⟩
  have h := LinearMap.congr_fun hb q
  change b (d x) = bR q at h
  have hVal : bR q = a.hom x := by
    change ((LinearMap.ker d).liftQ a.hom hKer)
        (d.quotKerEquivRange.symm ⟨d x, ⟨x, rfl⟩⟩) = a.hom x
    rw [LinearMap.quotKerEquivRange_symm_apply_image] <;> rfl
  exact h.trans hVal

private theorem cochain_sub_apply {k : ℕ} (a b : Cs S k) (x : CC S k) :
    (a - b).hom x = a.hom x - b.hom x := rfl

private theorem period_pi_surjective (S : SSet.{0}) (k : ℕ) :
    Function.Surjective ((Cx S).homologyπ k).hom :=
  (ModuleCat.epi_iff_surjective ((Cx S).homologyπ k)).mp inferInstance

theorem cup_ext_left (a a' b : Cs S 2) (ha : ClosedC a) (ha' : ClosedC a') (hb : ClosedC b)
    (he : period a ha = period a' ha') :
    period (awCup S 2 2 a b) (aw_closed a b ha hb) =
      period (awCup S 2 2 a' b) (aw_closed a' b ha' hb) := by
  have hδ : ClosedC (a - a') := by
    change (Cx S).d 3 2 ≫ (a - a') = 0
    rw [Preadditive.comp_sub, ha, ha', sub_self]
  have hZero : period (a - a') hδ = 0 := by
    apply LinearMap.ext
    intro u
    obtain ⟨z, rfl⟩ := period_pi_surjective S 2 u
    rw [period_read, LinearMap.zero_apply, cochain_sub_apply]
    have hSame := LinearMap.congr_fun he (((Cx S).homologyπ 2).hom z)
    rw [period_read, period_read] at hSame
    exact sub_eq_zero.mpr hSame
  obtain ⟨c, hc⟩ := period_exact (n := 1) (a - a') hδ hZero
  have hCup : awCup S 2 2 (a - a') b = awCup S 2 2 a b - awCup S 2 2 a' b := by
    apply SC28ComplexPairing.cochain_ext_simplex S (2+2)
    intro s
    have hSub {k : ℕ} (u v : Cs S k) (r : S.obj (Opposite.op ⦋k⦌)) :
        simplexValue S k (u - v) r = simplexValue S k u r - simplexValue S k v r := by
      unfold simplexValue
      exact cochain_sub_apply u v _
    rw [hSub, awCup_simplex, awCup_simplex, awCup_simplex, hSub, sub_mul]
  have hBoundary : (Cx S).d 4 3 ≫ awCup S 1 2 c b =
      awCup S 2 2 a b - awCup S 2 2 a' b := by
    have hb' : (Cx S).d 3 2 ≫ b = 0 := hb
    rw [finiteCupLeibniz12, hc, hb', awCup_zero_right, sub_zero, hCup]
  apply LinearMap.ext
  intro u
  obtain ⟨z, rfl⟩ := period_pi_surjective S 4 u
  rw [period_read, period_read]
  apply sub_eq_zero.mp
  let x := ((Cx S).iCycles 4).hom z
  have hCycle : ((Cx S).d 4 3).hom x = 0 :=
    ConcreteCategory.congr_hom ((Cx S).iCycles_d 4 3) z
  have h := congrArg (fun A : Cs S 4 => A.hom x) hBoundary
  change (awCup S 1 2 c b).hom (((Cx S).d 4 3).hom x) =
      (awCup S 2 2 a b - awCup S 2 2 a' b).hom x at h
  rw [hCycle, map_zero, cochain_sub_apply] at h
  exact h.symm

#print axioms period_exact
#print axioms cup_ext_left

end Knot036.Pairing
end
