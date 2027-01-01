import CrossInduction036
import SurfaceRep036
import ClassEquivalence036
import UnitCup036
import TwoThom036
import TwoLog036
import TwoLinear036
import TwoGauge036
import TwoOrientation036
import PlaneThom036
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import PointSplit036
import SlidePoint036
import TwoLinearAction036
import ModelPairing036
import ThomSign036
import EvalT036
import PatchIndex036
import SectionPath036
import TangentEvaluation036
import PositiveChart036
import MapEvaluation036
import AbsolutePair036
import DiagonalRestrict036
import DiagonalNumber036
import CastTwo036
import RationalAbs036
import AbsRead036
import CastRead036
import SurfaceJoin036
import SurfaceRays036
import ChartRay036
import ChangeMark036
import ChartProductDet036
import SurfaceMarks036
import SameSquare036
import DiagonalRaw036
import TestDiagonal036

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



open TE02

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "Σ₀" => SigmaTop x d n S
local notation "P₀" => SurfaceProduct x d n S
local notation "uu" => surfaceRepresentative x d n S
local notation "zz" => surfaceSquareChain x d n S



theorem te_test_20 (a : RF (Σ₀) 2) (b : RF (Σ₀) 0)
    (ha : OriginalRationalCocycle (Σ₀) 2 a) (hb : OriginalRationalCocycle (Σ₀) 0 b) :
    originalRawCupFunctional (P₀) 2 2 (desc_delta x d n S)
      (originalRawCrossFunctional (Σ₀) (Σ₀) 2 0 a b) (zz) =
        originalRawCupFunctional (Σ₀) 2 0 a b (uu) := by
  k036_done eval_delta_20 x d n S (by k036_done a) (by k036_done b)
    (by k036_done ha) (by k036_done hb)

theorem te_test_11 (a : RF (Σ₀) 1) (b : RF (Σ₀) 1)
    (ha : OriginalRationalCocycle (Σ₀) 1 a) (hb : OriginalRationalCocycle (Σ₀) 1 b) :
    originalRawCupFunctional (P₀) 2 2 (desc_delta x d n S)
      (originalRawCrossFunctional (Σ₀) (Σ₀) 1 1 a b) (zz) =
        originalRawCupFunctional (Σ₀) 1 1 a b (uu) := by
  k036_done eval_delta_11 x d n S (by k036_done a) (by k036_done b)
    (by k036_done ha) (by k036_done hb)

theorem te_test_02 (a : RF (Σ₀) 0) (b : RF (Σ₀) 2)
    (ha : OriginalRationalCocycle (Σ₀) 0 a) (hb : OriginalRationalCocycle (Σ₀) 2 b) :
    originalRawCupFunctional (P₀) 2 2 (desc_delta x d n S)
      (originalRawCrossFunctional (Σ₀) (Σ₀) 0 2 a b) (zz) =
        originalRawCupFunctional (Σ₀) 0 2 a b (uu) := by
  k036_done eval_delta_02 x d n S (by k036_done a) (by k036_done b)
    (by k036_done ha) (by k036_done hb)
#print axioms te_test_20
#print axioms te_test_11
#print axioms te_test_02
end Knot036.Two
end
