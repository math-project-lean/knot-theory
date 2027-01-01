import AddedBridge
import CapDiagonal
import CenteredRead036
import ExteriorZero036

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
namespace Knot036.Coh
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

open Knot036.Forms Knot036.Pairing
variable {M : Type} [TopologicalSpace M] {N : NativeAtlasData M}

private def negativePrimitive (a : InvariantForm N 1) : InvariantForm N 3 := by
  refine .mk (fun i z => (-1 : ℝ) • SC03.complexWedge₁ 2
    (a.coefficient i z) ((derivForm a).coefficient i z))
    (fun i =>
    (SC03.complexWedge₁_smooth (a.smooth i) ((derivForm a).smooth i)).const_smul (-1 : ℝ)) ?_ ?_
  · intro i g z hz
    let b := derivForm a
    have h := (SC03.complexWedge₁_comp 2 (a.coefficient i (N.deck i g z))
      (b.coefficient i (N.deck i g z)) (N.deckDerivative i g z).toContinuousLinearMap).trans
      (congrArg₂ (SC03.complexWedge₁ 2) (a.deck_invariant i g z hz) (b.deck_invariant i g z hz))
    apply ContinuousAlternatingMap.ext
    intro v
    simpa only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.smul_apply] using
      congrArg (fun t : N.Model [⋀^Fin 3]→L[ℝ] ℂ => (-1 : ℝ) • t v) h
  · intro a0 z hz
    let b := derivForm a
    have h := (SC03.complexWedge₁_comp 2 (a.coefficient (N.targetChart a0) (N.arrow a0 z))
      (b.coefficient (N.targetChart a0) (N.arrow a0 z)) (N.derivative a0 z).toContinuousLinearMap).trans
      (congrArg₂ (SC03.complexWedge₁ 2) (a.arrow_invariant a0 z hz) (b.arrow_invariant a0 z hz))
    apply ContinuousAlternatingMap.ext
    intro v
    simpa only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.smul_apply] using
      congrArg (fun t : N.Model [⋀^Fin 3]→L[ℝ] ℂ => (-1 : ℝ) • t v) h

def oppositeExact (a : InvariantForm N 1) : InvariantForm N 4 :=
  derivForm (negativePrimitive a)

theorem opposite_read (a : InvariantForm N 1) (i : N.Chart) (z : N.Model)
    (hz : z ∈ N.domain i) (v : Fin 4 → N.Model) :
    (oppositeExact a).coefficient i z v =
      -(topWedgeForm N 2 (derivForm a) (derivForm a)).coefficient i z v := by
  let b := derivForm a
  have hUnique : UniqueDiffWithinAt ℝ (N.domain i) z := (N.domain_open i).uniqueDiffOn z hz
  have hD := SC03.localWedgeLeibniz₁₂ (a.coefficient i) (b.coefficient i) (N.domain i) z
    (a.smooth i) (b.smooth i) hz hUnique
  have hb : extDerivWithin (b.coefficient i) (N.domain i) z = 0 := deriv_closed a i z hz
  rw [deriv_read a i z hz, hb] at hD
  have hzero : SC03.complexWedge₁ 3 (a.coefficient i z)
      (0 : N.Model [⋀^Fin 3]→L[ℝ] ℂ) = 0 := by
    apply ContinuousAlternatingMap.ext
    intro w
    simp [SC03.complexWedge₁_apply]
  rw [hzero, sub_zero] at hD
  have hRead : (oppositeExact a).coefficient i z =
      (-1 : ℝ) • SC03.complexWedge₂₂ (b.coefficient i z) (b.coefficient i z) := by
    change (derivForm (negativePrimitive a)).coefficient i z = _
    rw [← deriv_read (negativePrimitive a) i z hz]
    change extDerivWithin (fun y => (-1 : ℝ) •
      SC03.complexWedge₁ 2 (a.coefficient i y) (b.coefficient i y)) (N.domain i) z = _
    rw [extDerivWithin_fun_smul (-1 : ℝ) _ hUnique, hD]
  change (oppositeExact a).coefficient i z v =
    -(SC03.complexWedge₂₂ (b.coefficient i z) (b.coefficient i z)) v
  rw [hRead, ContinuousAlternatingMap.smul_apply, neg_one_smul]

theorem opposite_zero (I : OX04Input N) (a : InvariantForm N 1)
    (z : Knot036.Pairing.Cycle (nativeSSet N) 4) :
    ((integration N I 4 (oppositeExact a)).hom
      (((Cx (nativeSSet N)).iCycles 4).hom z)).re = 0 := by
  have h := stokes_zero I (negativePrimitive a) (oppositeExact a)
    (deriv_read (negativePrimitive a)) z
  simpa only [Complex.zero_re] using congrArg Complex.re h

#print axioms oppositeExact
#print axioms opposite_read
#print axioms opposite_zero
end Knot036.Coh
end
