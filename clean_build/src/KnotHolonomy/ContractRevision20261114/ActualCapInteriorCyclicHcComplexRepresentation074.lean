import KnotHolonomy.ContractRevision20261114.SourceCapInteriorPositiveDeckHomeomorphism074
import KnotHolonomy.ContractRevision20261114.ActualCapFilledPositiveDeckPeriod074
import KnotHolonomy.ContractRevision20261114.SmallBaseTargetCompactSupportHomeomorphismLaws074
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Module.LinearMap.End

/-!
SOURCE-FIRST / UNBUILT. Four finite NEWOWN heads on the SAME literal cap
interior and actual positive generator. Whole-cap period is restricted
by Subtype.ext; it is not inferred from finite cardinality or freeness.
The cyclic group is Multiplicative(ZMod n), exactly the original residue
clock convention. Its element ofAdd(+1) acts by the original positive
interior homeomorphism, including n=1 (where period proves P=id).

The finite action is a MonoidHom into ACTUAL interior homeomorphisms,
g -> P^(toAdd g).val. Its group laws are proved from P^n=1 and residue
arithmetic, not supplied as assumptions. No global action instance.

The last head induces a genuine complex-linear representation on SAME
literal046 compact-support cohomology with ONE existing target T.u and
its commuting complex action. The coefficient target/carrier/Qobject
are NOT replaced. The only Hc complex module is the already-produced
local Module value. This does not identify a variable flat/native local
system with that constant target; a physical flat-frame comparison is
separate. No finiteQrank/coprime/primitive/faithful/free assumption.

Order is explicit: Homeomorph a*b applies b then a. Actual066 Hc(e) is
COVARIANT inverse-pair pullback; hence Hc(b.trans a)=Hc(a) o Hc(b).
Module.End multiplication is that same function-composition order.
This proves map_mul, without silently swapping to contravariant action.
Native eta versus eta^-1 eigenlabel still needs its own comparison.
Allx/d/n>0, n=1, fixedaxis/nonprimitive characters, allcohomological
degrees including0 and arbitrary targetu remain. SOURCE+1/SAME/Raw/
metric/operators/allquantifiers unchanged. No sector/LS/PD/fullA8 claim.
Lean/import/guard/probe/PC/network/download/transfer/spawn0.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261114.ActualCapInteriorCyclicHcComplexRepresentation074

open Set Function Topology CategoryTheory
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceActualCapInteriorModel
open SourceCapInteriorPositiveDeckHomeomorphism074 ActualCapFilledPositiveDeckPeriod074
open SmallBaseTargetCompactSupportCohomology074 SmallBaseTargetCompactSupportFModule074
open SmallBaseTargetCompactSupportHomeomorphismFLinear074 SmallBaseTargetCompactSupportHomeomorphismLaws074

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

/-- Period on the actual literal interior homeomorphism, including all
axis points that lie in the interior. No exact-order assertion. -/
theorem capInteriorPositiveDeckHomeomorph_period (n : ℕ) (hn : 0 < n) :
    (capInteriorPositiveDeckHomeomorph x d n hn) ^ n = 1 := by
  let h := capInteriorPositiveDeckHomeomorph x d n hn
  have hval (k : ℕ) (z : capInteriorOpen x d n hn) :
      ((h ^ k) z).val = (capFilledPositiveDeck x d n)^[k] z.val := by
    induction k generalizing z with
    | zero => rfl
    | succ k ih =>
        rw [pow_succ, Homeomorph.mul_apply]
        change ((h ^ k) (h z)).val =
          (capFilledPositiveDeck x d n)^[k] (capFilledPositiveDeck x d n z.val)
        exact ih (h z)
  apply Homeomorph.ext
  intro z
  apply Subtype.ext
  change ((h ^ n) z).val = z.val
  exact (hval n z).trans (congrFun (capFilledPositiveDeck_iterate_period x d n) z.val)

/-- Genuine finite cyclic action by homeomorphisms on SAME literal
interior. Only local NeZero n, produced from original hn, is installed. -/
def capInteriorCyclicHomeomorphRepresentation (n : ℕ) (hn : 0 < n) :
    Multiplicative (ZMod n) →*
      (capInteriorOpen x d n hn ≃ₜ capInteriorOpen x d n hn) := by
  letI : NeZero n := ⟨hn.ne'⟩
  let h := capInteriorPositiveDeckHomeomorph x d n hn
  have hp : h ^ n = 1 := capInteriorPositiveDeckHomeomorph_period x d n hn
  have hmod (k : ℕ) : h ^ (k % n) = h ^ k := by
    calc
      _ = h ^ (k % n + n * (k / n)) := by
        rw [pow_add, pow_mul, hp, one_pow, mul_one]
      _ = _ := by rw [Nat.mod_add_div]
  exact
    { toFun := fun g => h ^ (Multiplicative.toAdd g).val
      map_one' := by
        change h ^ ((0 : ZMod n).val) = 1
        rw [ZMod.val_zero, pow_zero]
      map_mul' := by
        intro a b
        change h ^ ((Multiplicative.toAdd a + Multiplicative.toAdd b).val) =
          h ^ (Multiplicative.toAdd a).val * h ^ (Multiplicative.toAdd b).val
        rw [ZMod.val_add, hmod, pow_add] }

/-- The ORIGINAL positive clock is +1, not its inverse. n=1 is handled
using actual period, not an invalid claim that (1:ZMod1).val=1. -/
theorem capInteriorCyclicHomeomorphRepresentation_positive (n : ℕ) (hn : 0 < n) :
    capInteriorCyclicHomeomorphRepresentation x d n hn (Multiplicative.ofAdd (1 : ZMod n)) =
      capInteriorPositiveDeckHomeomorph x d n hn := by
  let h := capInteriorPositiveDeckHomeomorph x d n hn
  change h ^ ((1 : ZMod n).val) = h
  by_cases h1 : n = 1
  · have hp : h ^ n = 1 := capInteriorPositiveDeckHomeomorph_period x d n hn
    have hh : h = 1 := calc
      h = h ^ 1 := (pow_one h).symm
      _ = h ^ n := congrArg (fun k : ℕ => h ^ k) h1.symm
      _ = 1 := hp
    rw [hh, one_pow]
  · rw [ZMod.val_one'' h1, pow_one]

/-- The actual finite cyclic action induces a complex-linear
representation on SAME literal046 Hc. Only EXISTING target complex data;
the Hc module itself is CONSTRUCTED, not supplied. No global instance. -/
def capInteriorHcComplexRepresentation (n : ℕ) (hn : 0 < n)
    (T : ModuleCat.{u} ℚ) [Module ℂ T] [SMulCommClass ℚ ℂ T] (q : ℕ) :
    letI := targetCompactSupportFModule (F := ℂ) (capInteriorOpen x d n hn) T q
    Multiplicative (ZMod n) →*
      Module.End ℂ (targetCompactSupportCohomology (capInteriorOpen x d n hn) T q) := by
  let U := capInteriorOpen x d n hn
  letI := targetCompactSupportFModule (F := ℂ) U T q
  let ρ := capInteriorCyclicHomeomorphRepresentation x d n hn
  exact
    { toFun := fun g =>
        (targetCompactSupportHomeomorphFLinearEquiv (F := ℂ) (ρ g) T q).toLinearMap
      map_one' := by
        apply LinearMap.ext
        intro z
        change targetCompactSupportHomeomorphFLinearEquiv (F := ℂ) (ρ 1) T q z = z
        rw [ρ.map_one]
        exact congrArg
          (fun e : targetCompactSupportCohomology U T q ≃ₗ[ℂ]
              targetCompactSupportCohomology U T q => e z)
          (targetCompactSupportHomeomorphFLinearEquiv_refl (F := ℂ) U T q)
      map_mul' := by
        intro a b
        apply LinearMap.ext
        intro z
        change targetCompactSupportHomeomorphFLinearEquiv (F := ℂ) (ρ (a * b)) T q z =
          targetCompactSupportHomeomorphFLinearEquiv (F := ℂ) (ρ a) T q
            (targetCompactSupportHomeomorphFLinearEquiv (F := ℂ) (ρ b) T q z)
        rw [ρ.map_mul]
        change targetCompactSupportHomeomorphFLinearEquiv (F := ℂ) ((ρ b).trans (ρ a)) T q z =
          ((targetCompactSupportHomeomorphFLinearEquiv (F := ℂ) (ρ b) T q).trans
            (targetCompactSupportHomeomorphFLinearEquiv (F := ℂ) (ρ a) T q)) z
        exact congrArg
          (fun e : targetCompactSupportCohomology U T q ≃ₗ[ℂ]
              targetCompactSupportCohomology U T q => e z)
          (targetCompactSupportHomeomorphFLinearEquiv_trans (F := ℂ) (ρ b) (ρ a) T q) }

end KnotHolonomy.ContractRevision20261114.ActualCapInteriorCyclicHcComplexRepresentation074
