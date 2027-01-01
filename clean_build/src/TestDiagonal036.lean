import SurfaceRep036
import UnitCup036
import CastRead036
import AbsRead036
import PlaneThom036
import DiagonalRaw036

universe uRaw36
noncomputable section
open Set Function Filter Bundle Manifold CategoryTheory
open scoped Topology ContDiff Manifold unitInterval
namespace Knot036.Two
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open DG01 DG01.RationalCap P040SigmaModel P040DG11 P040DG11.Coefficient
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open TE03.PureAW TE03.OriginalSurface TE05 TE06 TE08
open KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P040Sigma P040SigmaCup
open scoped TensorProduct
universe u
attribute [local implicit_reducible] OriginalRationalCocycle SigmaTop SurfaceProduct
local instance (X : TopCat.{0}) (r : ℕ) :
    CoeFun (RationalFunctional X r) (fun _ => (chainComplexQ X).X r → ℚ) :=
  ⟨fun a => (fun f : (chainComplexQ X).X r →ₗ[ℚ] ℚ => ⇑f) a⟩
local instance (D : SSet.{0}) (r : ℕ) : Zero (SC20Actual.Cochain D r) :=
  ⟨(0 : (D.chainComplex SC20Actual.rationalCoeff).X r ⟶ ModuleCat.of ℚ ℂ)⟩


variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "uu" => surfaceRepresentative x d n S
local notation "zz" => surfaceSquareChain x d n S
local notation "d₀" => diagonal_two x d n S

private abbrev diagonalOnTop (X : TopCat.{0}) := PD05.supportPair (diagonalSupport X)
private abbrev squareOfTop (X : TopCat.{0}) : TopCat.{0} := TopCat.of (X × X)

local notation "Y₀" => P040Sigma.sigmaTop x d n S
local notation "P₂" => squareOfTop (Y₀)
local notation "U₀" => diagonalSupport (Y₀)
local notation "a₀" => originalSigmaAmbientThomCochain x d n S (d₀)

local notation "DS" => rat_abs (P₂) (U₀) (a₀)

theorem eval_delta_20 (a : RationalFunctional (Y₀) 2) (b : RationalFunctional (Y₀) 0)
    (ha : OriginalRationalCocycle (Y₀) 2 a) (hb : OriginalRationalCocycle (Y₀) 0 b) :
    originalRawCupFunctional (P₂) 2 2 (DS)
      (originalRawCrossFunctional (Y₀) (Y₀) 2 0 a b) (by k036_done (zz)) =
    originalRawCupFunctional (Y₀) 2 0 a b (by k036_done (uu)) := by
  let X := (Y₀)
  let R := TopCat.toSSet.obj X
  let i : Fin 3 := ⟨2, by decide⟩
  let A := asC X 2 a
  let B := asC X 0 b
  have hA := asC_closed X 2 a ha
  have hB := asC_closed X 0 b hb
  have hF := original_TE12_canonical_call_all_degrees x d n S (d₀) 2 0 rfl A B hA hB
  let m := originalRawCrossFunctional X X 2 0 a b
  let v := originalRawCupFunctional X 2 0 a b
  let w := originalRawCupFunctional (P₂) 2 2 (DS) m
  have he : degreeTwoCup R i A B = asC X 2 v := by
    k036_done asC_cup X 2 0 a b
  have hc : degreeTwoCross X i A B = asC (P₂) 2 m := by
    k036_done asC_cross X 2 0 a b
  let P := diagonalOnTop (Y₀)
  have he' : SC20Actual.relativeForget (TopPair.toSSetPair.obj P) 4
      (originalSigmaAmbientThomCross x d n S (d₀) i A B) = asC (P₂) 4 w := by
    have e := congrArg (fun u => SC20Actual.relativeForget (TopPair.toSSetPair.obj P) 4
      (P040SigmaCup.relativeRationalCup P (a₀) u)) hc
    k036_done e.trans (asC_abs_cup (P₂) (U₀) (a₀) m)
  have hS := test_sigma x d n S v _ (degreeTwoCup_closed R i A B hA hB) he
  have hP := test_product x d n S w _
    (originalSigmaAmbientThomCross_forget_closed x d n S (d₀) i A B hA hB) he'
  apply (Rat.cast_injective (α:=ℂ))
  refine Eq.trans hP.symm (Eq.trans ?_ hS)
  k036_done hF

theorem eval_delta_11 (a : RationalFunctional (Y₀) 1) (b : RationalFunctional (Y₀) 1)
    (ha : OriginalRationalCocycle (Y₀) 1 a) (hb : OriginalRationalCocycle (Y₀) 1 b) :
    originalRawCupFunctional (P₂) 2 2 (DS)
      (originalRawCrossFunctional (Y₀) (Y₀) 1 1 a b) (by k036_done (zz)) =
    originalRawCupFunctional (Y₀) 1 1 a b (by k036_done (uu)) := by
  let X := (Y₀)
  let R := TopCat.toSSet.obj X
  let i : Fin 3 := ⟨1, by decide⟩
  let A := asC X 1 a
  let B := asC X 1 b
  have hA := asC_closed X 1 a ha
  have hB := asC_closed X 1 b hb
  have hF := original_TE12_canonical_call_all_degrees x d n S (d₀) 1 1 rfl A B hA hB
  let m := originalRawCrossFunctional X X 1 1 a b
  let v := originalRawCupFunctional X 1 1 a b
  let w := originalRawCupFunctional (P₂) 2 2 (DS) m
  have he : degreeTwoCup R i A B = asC X 2 v := by
    k036_done asC_cup X 1 1 a b
  have hc : degreeTwoCross X i A B = asC (P₂) 2 m := by
    k036_done asC_cross X 1 1 a b
  let P := diagonalOnTop (Y₀)
  have he' : SC20Actual.relativeForget (TopPair.toSSetPair.obj P) 4
      (originalSigmaAmbientThomCross x d n S (d₀) i A B) = asC (P₂) 4 w := by
    have e := congrArg (fun u => SC20Actual.relativeForget (TopPair.toSSetPair.obj P) 4
      (P040SigmaCup.relativeRationalCup P (a₀) u)) hc
    k036_done e.trans (asC_abs_cup (P₂) (U₀) (a₀) m)
  have hS := test_sigma x d n S v _ (degreeTwoCup_closed R i A B hA hB) he
  have hP := test_product x d n S w _
    (originalSigmaAmbientThomCross_forget_closed x d n S (d₀) i A B hA hB) he'
  apply (Rat.cast_injective (α:=ℂ))
  refine Eq.trans hP.symm (Eq.trans ?_ hS)
  k036_done hF

theorem eval_delta_02 (a : RationalFunctional (Y₀) 0) (b : RationalFunctional (Y₀) 2)
    (ha : OriginalRationalCocycle (Y₀) 0 a) (hb : OriginalRationalCocycle (Y₀) 2 b) :
    originalRawCupFunctional (P₂) 2 2 (DS)
      (originalRawCrossFunctional (Y₀) (Y₀) 0 2 a b) (by k036_done (zz)) =
    originalRawCupFunctional (Y₀) 0 2 a b (by k036_done (uu)) := by
  let X := (Y₀)
  let R := TopCat.toSSet.obj X
  let i : Fin 3 := ⟨0, by decide⟩
  let A := asC X 0 a
  let B := asC X 2 b
  have hA := asC_closed X 0 a ha
  have hB := asC_closed X 2 b hb
  have hF := original_TE12_canonical_call_all_degrees x d n S (d₀) 0 2 rfl A B hA hB
  let m := originalRawCrossFunctional X X 0 2 a b
  let v := originalRawCupFunctional X 0 2 a b
  let w := originalRawCupFunctional (P₂) 2 2 (DS) m
  have he : degreeTwoCup R i A B = asC X 2 v := by
    k036_done asC_cup X 0 2 a b
  have hc : degreeTwoCross X i A B = asC (P₂) 2 m := by
    k036_done asC_cross X 0 2 a b
  let P := diagonalOnTop (Y₀)
  have he' : SC20Actual.relativeForget (TopPair.toSSetPair.obj P) 4
      (originalSigmaAmbientThomCross x d n S (d₀) i A B) = asC (P₂) 4 w := by
    have e := congrArg (fun u => SC20Actual.relativeForget (TopPair.toSSetPair.obj P) 4
      (P040SigmaCup.relativeRationalCup P (a₀) u)) hc
    k036_done e.trans (asC_abs_cup (P₂) (U₀) (a₀) m)
  have hS := test_sigma x d n S v _ (degreeTwoCup_closed R i A B hA hB) he
  have hP := test_product x d n S w _
    (originalSigmaAmbientThomCross_forget_closed x d n S (d₀) i A B hA hB) he'
  apply (Rat.cast_injective (α:=ℂ))
  refine Eq.trans hP.symm (Eq.trans ?_ hS)
  k036_done hF
#print axioms eval_delta_20
#print axioms eval_delta_11
#print axioms eval_delta_02
end Knot036.Two
end
