import SurfaceRep036
import UnitCup036
import CastRead036
import AbsRead036
import PlaneThom036
import DiagonalNumber036
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import SurfaceJoin036
import SurfaceRays036
import ChartRay036
import ChangeMark036
import ChartProductDet036
import SurfaceMarks036
import SameSquare036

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



open PD05 PD06

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "Σ₀" => SigmaTop x d n S
local notation "P₀" => SurfaceProduct x d n S
local notation "uu" => surfaceRepresentative x d n S
local notation "zz" => surfaceSquareChain x d n S
local notation "cc" => actualSurfaceDualCycle x d n S
local notation "d₀" => diagonal_two x d n S

private abbrev squareOfTop (X : TopCat.{0}) : TopCat.{0} := TopCat.of (X × X)

local notation "Y₀" => P040Sigma.sigmaTop x d n S
local notation "P₂" => squareOfTop (Y₀)
local notation "U₀" => diagonalSupport (Y₀)
local notation "a₀" => originalSigmaAmbientThomCochain x d n S (d₀)
local notation "h₀" => originalSigmaAmbientThomCochain_closed x d n S (d₀)

def desc_delta : RationalFunctional (P₀) 2 := by
  k036_done rat_abs (squareOfTop (sigmaTop x d n S)) (U₀) (a₀)

theorem desc_delta_closed : OriginalRationalCocycle (P₀) 2 (desc_delta x d n S) := by
  k036_done rat_abs_closed (squareOfTop (sigmaTop x d n S)) (U₀) (a₀) (h₀)

theorem diagonal_read : diagonal_number x d n S =
    originalRationalPull (originalDiagonal (Σ₀)) 2 (desc_delta x d n S) (uu) := by
  let X := sigmaTop x d n S
  let W := squareOfTop X
  let z : (awQChains X).cycles 2 := by k036_done (cc).cycle
  have h := atTwo_cocycle X W (diagonalMap X) (diagonalSupport X) (a₀) (h₀) z
  have he : ((awQChains X).homologyπ 2).hom z = originalSigmaFundamentalClass x d n S := by
    refine Eq.trans ?_ (same_surface_class x d n S).symm
    k036_done (cc).class_eq
  have ht := originalSigmaAmbientThomCochain_class x d n S (d₀)
  rw [he] at h
  have hv := congrArg (fun a => atTwo (diagonalMap X) (diagonalSupport X) a
    (originalSigmaFundamentalClass x d n S)) ht
  k036_done hv.symm.trans h


theorem test_sigma (a : RationalFunctional (Y₀) 2)
    (w : SC20Actual.Cochain (TopCat.toSSet.obj (Y₀)) 2)
    (hw : (awQChains (Y₀)).d 3 2 ≫ w = 0)
    (he : w = asC (Y₀) 2 a) :
    (cocycleEvaluation (C:=awQChains (Y₀)) 2 w hw).hom
      (originalSigmaFundamentalClass x d n S) = (a (by k036_done (uu)) : ℂ) := by
  let z : (awQChains (Y₀)).cycles 2 := by k036_done (cc).cycle
  let t : (awQChains (Y₀)).X 2 := by k036_done (uu)
  have hz : originalSigmaFundamentalClass x d n S = ((awQChains (Y₀)).homologyπ 2).hom z := by
    refine (same_surface_class x d n S).trans ?_
    symm
    k036_done (cc).class_eq
  k036_done cast_read (Y₀) 2 (originalSigmaFundamentalClass x d n S) w hw a z t hz (by k036_done Eq.refl ((awQChains (Y₀)).iCycles 2 z)) he

theorem test_product (a : RationalFunctional (P₂) 4)
    (w : SC20Actual.Cochain (TopCat.toSSet.obj (P₂)) 4)
    (hw : (awQChains (P₂)).d 5 4 ≫ w = 0)
    (he : w = asC (P₂) 4 a) :
    (cocycleEvaluation (C:=awQChains (P₂)) 4 w hw).hom
      (originalTE06PositiveProduct x d n S).productClass = (a (by k036_done (zz)) : ℂ) := by
  let z : (awQChains (P₂)).cycles 4 := by k036_done surfaceSquareCycle x d n S
  let t : (awQChains (P₂)).X 4 := by k036_done (zz)
  have hz : (originalTE06PositiveProduct x d n S).productClass =
      ((awQChains (P₂)).homologyπ 4).hom z := by
    k036_done same_square_class x d n S
  have ht : ((awQChains (P₂)).iCycles 4).hom z = t := by k036_done square_cycle_read x d n S
  k036_done cast_read (P₂) 4 (originalTE06PositiveProduct x d n S).productClass w hw a z t hz ht he
#print axioms desc_delta
#print axioms desc_delta_closed
#print axioms diagonal_read
#print axioms test_sigma
#print axioms test_product
end Knot036.Two
end
