import DualSpan036
import K036CapDiagonalIncoming
import K036CapDiagonalOutgoing
import K036SourceExtensionality
import K036CompactDiagonal
import OutgoingMass
import LeftBackEnergy
import CoordinateSymbol
import AddedMove
import ClosedCoreDiagonal
import RealTopCup036
import PeriodExact036
import PeriodSum036
import PositiveChart036
import RationalAbs036
import TwoLog036
import MiddleSign036
import RationalReps036
import CastRead036
import RawTests036
import ThomSign036
import ChainSupport036
import ConeRegularSite036
import SurfaceMarks036
import TopAdditive036
import FinitePositive036
import CoherentSign036
import LiftIndependence036
import SmallPrism036
import PrismAffine036
import VolumeWitness036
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

variable {S : SSet.{0}} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem period_mul_left (v : ι → ℂ) (a : ι → Cs S 2) (ha : ∀ i, ClosedC (a i))
    (b : Cs S 2) (hb : ClosedC b) (z : HC S 4) :
    period (awCup S 2 2 (mix v a) b) (aw_closed _ b (mix_closed v a ha) hb) z =
      ∑ i, v i * period (awCup S 2 2 (a i) b) (aw_closed _ _ (ha i) hb) z := by
  have eqv (p q : Cs S 4) (hp : ClosedC p) (hq : ClosedC q) (he : p = q) :
      period p hp z = period q hq z := by subst q; rfl
  exact (eqv _ _ _ (mix_closed v _ (fun i => aw_closed _ _ (ha i) hb)) (aw_mix v a b)).trans
    (period_mix v _ (fun i => aw_closed _ _ (ha i) hb) z)

theorem exceptional_sum (w : Module.Basis ι ℚ (HC S 2)) (u : ι → HC S 2) (z : HC S 4)
    (dual : ∀ i, ∃ (a : Cs S 2) (ha : ClosedC a),
      (∀ j, period a ha (u j) = if i = j then (-1 : ℂ) else 0) ∧
      (∀ (b : Cs S 2) (hb : ClosedC b),
        period (awCup S 2 2 a b) (aw_closed _ _ ha hb) z = period b hb (u i)))
    (c : Cs S 2) (hc : ClosedC c) (b : Cs S 2) (hb : ClosedC b) :
    period (awCup S 2 2 c b) (aw_closed c b hc hb) z =
      -∑ i, period c hc (u i) * period b hb (u i) := by
  choose a ha hd using dual
  obtain ⟨basis,hbasis⟩ := dual_span w u (fun i => period (a i) (ha i)) (fun i => (hd i).1)
  let v (i : ι) := - period c hc (u i)
  have he : period c hc = period (mix v a) (mix_closed v a ha) := by
    apply basis.ext
    intro j
    rw [hbasis, period_mix v a ha (u j)]
    have hval (i : ι) : period (a i) (ha i) (u j) = if i = j then (-1 : ℂ) else 0 :=
      (hd i).1 j
    simp only [hval,mul_ite,mul_zero,Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp [v]
  rw [cup_ext_left _ _ _ _ _ hb he,period_mul_left v a ha b hb z,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [(hd i).2 b hb]
    exact neg_mul _ _

theorem exceptional_square (w : Module.Basis ι ℚ (HC S 2)) (u : ι → HC S 2) (z : HC S 4)
    (dual : ∀ i, ∃ (a : Cs S 2) (ha : ClosedC a),
      (∀ j, period a ha (u j) = if i = j then (-1 : ℂ) else 0) ∧
      (∀ (b : Cs S 2) (hb : ClosedC b),
        period (awCup S 2 2 a b) (aw_closed _ _ ha hb) z = period b hb (u i)))
    (c : Cs S 2) (hc : ClosedC c) :
    (period (awCup S 2 2 c (SC22.conjugateCochain S 2 c)) (aw_closed c _ hc (star_closed c hc)) z).re =
      -∑ i, Complex.normSq (period c hc (u i)) := by
  rw [exceptional_sum w u z dual c hc _ (star_closed c hc),Complex.neg_re,Complex.re_sum]
  apply congrArg Neg.neg
  exact Finset.sum_congr rfl fun i _ => by
    rw [period_star c hc (u i)]
    exact congrArg Complex.re (Complex.mul_conj _)

#print axioms period_mul_left
#print axioms exceptional_sum
#print axioms exceptional_square
end Knot036.Pairing
end
