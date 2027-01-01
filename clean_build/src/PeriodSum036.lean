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
open scoped Topology Simplicial ContDiff BigOperators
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

variable {S : SSet.{0}} {ι : Type} [Fintype ι] {n : ℕ}

def mix (v : ι → ℂ) (a : ι → Cs S n) : Cs S n :=
  ModuleCat.ofHom (∑ i, v i • (show CC S n →ₗ[ℚ] ℂ from (a i).hom))

theorem mix_read (v : ι → ℂ) (a : ι → Cs S n) (x : CC S n) :
    (mix v a).hom x = ∑ i, v i * (show ℂ from (a i).hom x) := by
  change (∑ i, v i • (show CC S n →ₗ[ℚ] ℂ from (a i).hom)) x = _
  rw [LinearMap.sum_apply]
  rfl

theorem mix_closed (v : ι → ℂ) (a : ι → Cs S n) (ha : ∀ i, ClosedC (a i)) :
    ClosedC (mix v a) := by
  change (Cx S).d (n + 1) n ≫ mix v a = 0
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (mix v a).hom (((Cx S).d (n + 1) n).hom x) = 0
  rw [mix_read]
  apply Finset.sum_eq_zero
  intro i _
  have h := congrArg (fun f : (Cx S).X (n + 1) ⟶ complexCoeff => f.hom x) (ha i)
  change (a i).hom (((Cx S).d (n + 1) n).hom x) = 0 at h
  have h0 : (show ℂ from (a i).hom (((Cx S).d (n + 1) n).hom x)) = 0 := h
  exact (congrArg (fun c : ℂ => v i * c) h0).trans (mul_zero _)

theorem period_mix (v : ι → ℂ) (a : ι → Cs S n) (ha : ∀ i, ClosedC (a i)) (x : HC S n) :
    period (mix v a) (mix_closed v a ha) x = ∑ i, v i * period (a i) (ha i) x := by
  have hSurj : Surjective ((Cx S).homologyπ n).hom :=
    (ModuleCat.epi_iff_surjective ((Cx S).homologyπ n)).mp inferInstance
  obtain ⟨z, rfl⟩ := hSurj x
  simp only [period_read]
  exact mix_read v a (((Cx S).iCycles n).hom z)

private theorem simplex_mix (v : ι → ℂ) (a : ι → Cs S n)
    (s : S.obj (Opposite.op ⦋n⦌)) :
    simplexValue S n (mix v a) s = ∑ i, v i * simplexValue S n (a i) s :=
  mix_read v a _

theorem aw_mix (v : ι → ℂ) (a : ι → Cs S 2) (b : Cs S 2) :
    awCup S 2 2 (mix v a) b = mix v (fun i => awCup S 2 2 (a i) b) := by
  apply SC28ComplexPairing.cochain_ext_simplex S (2 + 2)
  intro s
  simp only [simplex_mix, awCup_simplex, Finset.sum_mul, mul_assoc]

#print axioms mix
#print axioms mix_read
#print axioms mix_closed
#print axioms period_mix
#print axioms aw_mix

end Knot036.Pairing
end
