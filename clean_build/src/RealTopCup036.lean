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

variable {S : SSet.{0}}

theorem star_closed (a : Cs S 2) (ha : ClosedC a) :
    ClosedC (SC22.conjugateCochain S 2 a) := by
  change (Cx S).d 3 2 ≫ (a ≫ SC22.complexConjugation) = 0
  rw [← Category.assoc, ha, zero_comp]

theorem period_star (a : Cs S 2) (ha : ClosedC a) (v : HC S 2) :
    period (SC22.conjugateCochain S 2 a) (star_closed a ha) v =
      star (period a ha v) := by
  have hsurj : Surjective ((Cx S).homologyπ 2).hom :=
    (ModuleCat.epi_iff_surjective ((Cx S).homologyπ 2)).mp inferInstance
  obtain ⟨z, hz⟩ := hsurj v
  rw [← hz, period_read, period_read] <;> rfl

private theorem pull_star {S T : SSet.{0}} (f : S ⟶ T) (a : Cs T 2) :
    cochainPullback f 2 (SC22.conjugateCochain T 2 a) =
      SC22.conjugateCochain S 2 (cochainPullback f 2 a) := by
  unfold cochainPullback SC22.conjugateCochain
  rw [Category.assoc]

theorem real_wedge_period {M : Type} [TopologicalSpace M] {N : NativeAtlasData M}
    (I : OX04Input N) (D : OX04DRInput N I) (a : InvariantForm N 2)
    (ha : OX07.Closed N a) (hr : OX07.IsReal N a) (z : Cycle (nativeSSet N) 4) :
    let u := ordinaryDRCochain N I D 2 a ha
    let hu := ordinaryDRCochain_closed N I D 2 a ha
    let t := ((Cx (ordinarySSet (M:=M))).homologyπ 4).hom (nativeCycleImage N 4 z)
    (integration N I 4 (topWedgeForm N 2 a a)).hom (((Cx (nativeSSet N)).iCycles 4).hom z) =
      period (awCup _ 2 2 u (SC22.conjugateCochain _ 2 u)) (aw_closed _ _ hu (star_closed u hu)) t := by
  dsimp only
  rw [period_read]
  let X := ordinarySSet (M:=M)
  let Y := nativeSSet N
  let u : Cs X 2 := ordinaryDRCochain N I D 2 a ha
  let uStar := SC22.conjugateCochain X 2 u
  let A := integration N I 2 a
  let W := topAbsoluteCup Y 2 A A
  let C := awCup X 2 2 u uStar
  let x := ((Cx Y).iCycles 4).hom z
  let Q := SSet.chainComplexMap (nativeInclusion N) rationalCoeff
  have hx : ((Cx Y).d 4 3).hom x = 0 :=
    ConcreteCategory.congr_hom ((Cx Y).iCycles_d 4 3) z
  have hu : cochainPullback (nativeInclusion N) 2 u = A :=
    ordinaryDRCochain_restrict N I D 2 a ha
  have huStar : cochainPullback (nativeInclusion N) 2 uStar = A := by
    change cochainPullback (nativeInclusion N) 2 (SC22.conjugateCochain X 2 u) = A
    rw [pull_star, hu]
    exact integration_isReal N I 2 a hr
  have hCup : cochainPullback (nativeInclusion N) 4 C = W := by
    change cochainPullback (nativeInclusion N) 4 (awCup X 2 2 u uStar) =
      topAbsoluteCup Y 2 A A
    rw [← aw_top u uStar, topCup_restrict]
    exact congrArg₂ (fun p q : Cs Y 2 => topAbsoluteCup Y 2 p q) hu huStar
  have hImage : ((Cx X).iCycles 4).hom (nativeCycleImage N 4 z) = (Q.f 4).hom x :=
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i Q 4) z
  change (integration N I 4 (topWedgeForm N 2 a a)).hom x =
    C.hom (((Cx X).iCycles 4).hom (nativeCycleImage N 4 z))
  calc
    _ = W.hom x := invariant_wedge_cup_on_cycle N I 2 a a ha ha x hx
    _ = (cochainPullback (nativeInclusion N) 4 C).hom x := by rw [hCup]
    _ = _ := by rw [hImage] <;> rfl

#print axioms star_closed
#print axioms period_star
#print axioms real_wedge_period

end Knot036.Pairing

end
