import K036IncomingDeep
import K036OutgoingDeep
import K036OriginalDiagonal
import K036OutgoingMixed
import K036CapDiagonalIncoming
import K036CapDiagonalOutgoing
import K036SourceExtensionality
import K036CompactDiagonal
import EvalT036
import TwoGauge036
import AbsRead036
import MiddleTrace036
import TopLine036
import SquareLaws036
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
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local notation "Σ₀" => SigmaTop x d n S
local notation "uu" => surfaceRepresentative x d n S
local notation "zz" => surfaceSquareChain x d n S

local notation "T₄" => square_value x d n S
local notation "cr" => originalRawCrossFunctional (Σ₀) (Σ₀)

theorem grid_20_20 (a : RF (Σ₀) 2) (b : RF (Σ₀) 0) (v : RF (Σ₀) 2) (w : RF (Σ₀) 0)
    (ha : OriginalRationalCocycle (Σ₀) 2 a) (hb : OriginalRationalCocycle (Σ₀) 0 b)
    (hv : OriginalRationalCocycle (Σ₀) 2 v) (hw : OriginalRationalCocycle (Σ₀) 0 w) :
    (T₄) ((cr) 2 0 a b) ((cr) 2 0 v w) =
      0 := by
  have h := raw_test_20_20 (Σ₀) a b v w ha hb hv hw (zz)
    (surfaceSquareChain_closed x d n S)
  have he := raw_square_40 x d n S (originalRawCupFunctional (Σ₀) 2 2 a v)
    (originalRawCupFunctional (Σ₀) 0 0 b w) (abs_cross_closed (Σ₀) 2 2 a v ha hv)
    (abs_cross_closed (Σ₀) 0 0 b w hb hw)
  k036_done h.trans he

theorem grid_20_11 (a : RF (Σ₀) 2) (b : RF (Σ₀) 0) (v : RF (Σ₀) 1) (w : RF (Σ₀) 1)
    (ha : OriginalRationalCocycle (Σ₀) 2 a) (hb : OriginalRationalCocycle (Σ₀) 0 b)
    (hv : OriginalRationalCocycle (Σ₀) 1 v) (hw : OriginalRationalCocycle (Σ₀) 1 w) :
    (T₄) ((cr) 2 0 a b) ((cr) 1 1 v w) =
      0 := by
  have h := raw_test_20_11 (Σ₀) a b v w ha hb hv hw (zz)
    (surfaceSquareChain_closed x d n S)
  have he := raw_square_31 x d n S (originalRawCupFunctional (Σ₀) 2 1 a v)
    (originalRawCupFunctional (Σ₀) 0 1 b w) (abs_cross_closed (Σ₀) 2 1 a v ha hv)
    (abs_cross_closed (Σ₀) 0 1 b w hb hw)
  k036_done h.trans he

theorem grid_20_02 (a : RF (Σ₀) 2) (b : RF (Σ₀) 0) (v : RF (Σ₀) 0) (w : RF (Σ₀) 2)
    (ha : OriginalRationalCocycle (Σ₀) 2 a) (hb : OriginalRationalCocycle (Σ₀) 0 b)
    (hv : OriginalRationalCocycle (Σ₀) 0 v) (hw : OriginalRationalCocycle (Σ₀) 2 w) :
    (T₄) ((cr) 2 0 a b) ((cr) 0 2 v w) =
      (originalRawCupFunctional (Σ₀) 2 0 a v (uu) * originalRawCupFunctional (Σ₀) 0 2 b w (uu)) := by
  have h := raw_test_20_02 (Σ₀) a b v w ha hb hv hw (zz)
    (surfaceSquareChain_closed x d n S)
  have he := raw_square_22 x d n S (originalRawCupFunctional (Σ₀) 2 0 a v)
    (originalRawCupFunctional (Σ₀) 0 2 b w) (abs_cross_closed (Σ₀) 2 0 a v ha hv)
    (abs_cross_closed (Σ₀) 0 2 b w hb hw)
  k036_done h.trans he

theorem grid_11_20 (a : RF (Σ₀) 1) (b : RF (Σ₀) 1) (v : RF (Σ₀) 2) (w : RF (Σ₀) 0)
    (ha : OriginalRationalCocycle (Σ₀) 1 a) (hb : OriginalRationalCocycle (Σ₀) 1 b)
    (hv : OriginalRationalCocycle (Σ₀) 2 v) (hw : OriginalRationalCocycle (Σ₀) 0 w) :
    (T₄) ((cr) 1 1 a b) ((cr) 2 0 v w) =
      0 := by
  have h := raw_test_11_20 (Σ₀) a b v w ha hb hv hw (zz)
    (surfaceSquareChain_closed x d n S)
  have he := raw_square_31 x d n S (originalRawCupFunctional (Σ₀) 1 2 a v)
    (originalRawCupFunctional (Σ₀) 1 0 b w) (abs_cross_closed (Σ₀) 1 2 a v ha hv)
    (abs_cross_closed (Σ₀) 1 0 b w hb hw)
  k036_done h.trans he

theorem grid_11_11 (a : RF (Σ₀) 1) (b : RF (Σ₀) 1) (v : RF (Σ₀) 1) (w : RF (Σ₀) 1)
    (ha : OriginalRationalCocycle (Σ₀) 1 a) (hb : OriginalRationalCocycle (Σ₀) 1 b)
    (hv : OriginalRationalCocycle (Σ₀) 1 v) (hw : OriginalRationalCocycle (Σ₀) 1 w) :
    (T₄) ((cr) 1 1 a b) ((cr) 1 1 v w) =
      -(originalRawCupFunctional (Σ₀) 1 1 a v (uu) * originalRawCupFunctional (Σ₀) 1 1 b w (uu)) := by
  have h := raw_test_11_11 (Σ₀) a b v w ha hb hv hw (zz)
    (surfaceSquareChain_closed x d n S)
  have he := raw_square_22 x d n S (originalRawCupFunctional (Σ₀) 1 1 a v)
    (originalRawCupFunctional (Σ₀) 1 1 b w) (abs_cross_closed (Σ₀) 1 1 a v ha hv)
    (abs_cross_closed (Σ₀) 1 1 b w hb hw)
  k036_done h.trans (congrArg Neg.neg he)

theorem grid_11_02 (a : RF (Σ₀) 1) (b : RF (Σ₀) 1) (v : RF (Σ₀) 0) (w : RF (Σ₀) 2)
    (ha : OriginalRationalCocycle (Σ₀) 1 a) (hb : OriginalRationalCocycle (Σ₀) 1 b)
    (hv : OriginalRationalCocycle (Σ₀) 0 v) (hw : OriginalRationalCocycle (Σ₀) 2 w) :
    (T₄) ((cr) 1 1 a b) ((cr) 0 2 v w) =
      0 := by
  have h := raw_test_11_02 (Σ₀) a b v w ha hb hv hw (zz)
    (surfaceSquareChain_closed x d n S)
  have he := raw_square_13 x d n S (originalRawCupFunctional (Σ₀) 1 0 a v)
    (originalRawCupFunctional (Σ₀) 1 2 b w) (abs_cross_closed (Σ₀) 1 0 a v ha hv)
    (abs_cross_closed (Σ₀) 1 2 b w hb hw)
  k036_done h.trans he

theorem grid_02_20 (a : RF (Σ₀) 0) (b : RF (Σ₀) 2) (v : RF (Σ₀) 2) (w : RF (Σ₀) 0)
    (ha : OriginalRationalCocycle (Σ₀) 0 a) (hb : OriginalRationalCocycle (Σ₀) 2 b)
    (hv : OriginalRationalCocycle (Σ₀) 2 v) (hw : OriginalRationalCocycle (Σ₀) 0 w) :
    (T₄) ((cr) 0 2 a b) ((cr) 2 0 v w) =
      (originalRawCupFunctional (Σ₀) 0 2 a v (uu) * originalRawCupFunctional (Σ₀) 2 0 b w (uu)) := by
  have h := raw_test_02_20 (Σ₀) a b v w ha hb hv hw (zz)
    (surfaceSquareChain_closed x d n S)
  have he := raw_square_22 x d n S (originalRawCupFunctional (Σ₀) 0 2 a v)
    (originalRawCupFunctional (Σ₀) 2 0 b w) (abs_cross_closed (Σ₀) 0 2 a v ha hv)
    (abs_cross_closed (Σ₀) 2 0 b w hb hw)
  k036_done h.trans he

theorem grid_02_11 (a : RF (Σ₀) 0) (b : RF (Σ₀) 2) (v : RF (Σ₀) 1) (w : RF (Σ₀) 1)
    (ha : OriginalRationalCocycle (Σ₀) 0 a) (hb : OriginalRationalCocycle (Σ₀) 2 b)
    (hv : OriginalRationalCocycle (Σ₀) 1 v) (hw : OriginalRationalCocycle (Σ₀) 1 w) :
    (T₄) ((cr) 0 2 a b) ((cr) 1 1 v w) =
      0 := by
  have h := raw_test_02_11 (Σ₀) a b v w ha hb hv hw (zz)
    (surfaceSquareChain_closed x d n S)
  have he := raw_square_13 x d n S (originalRawCupFunctional (Σ₀) 0 1 a v)
    (originalRawCupFunctional (Σ₀) 2 1 b w) (abs_cross_closed (Σ₀) 0 1 a v ha hv)
    (abs_cross_closed (Σ₀) 2 1 b w hb hw)
  k036_done h.trans he

theorem grid_02_02 (a : RF (Σ₀) 0) (b : RF (Σ₀) 2) (v : RF (Σ₀) 0) (w : RF (Σ₀) 2)
    (ha : OriginalRationalCocycle (Σ₀) 0 a) (hb : OriginalRationalCocycle (Σ₀) 2 b)
    (hv : OriginalRationalCocycle (Σ₀) 0 v) (hw : OriginalRationalCocycle (Σ₀) 2 w) :
    (T₄) ((cr) 0 2 a b) ((cr) 0 2 v w) =
      0 := by
  have h := raw_test_02_02 (Σ₀) a b v w ha hb hv hw (zz)
    (surfaceSquareChain_closed x d n S)
  have he := raw_square_04 x d n S (originalRawCupFunctional (Σ₀) 0 0 a v)
    (originalRawCupFunctional (Σ₀) 2 2 b w) (abs_cross_closed (Σ₀) 0 0 a v ha hv)
    (abs_cross_closed (Σ₀) 2 2 b w hb hw)
  k036_done h.trans he
#print axioms grid_20_20
#print axioms grid_20_11
#print axioms grid_20_02
#print axioms grid_11_20
#print axioms grid_11_11
#print axioms grid_11_02
#print axioms grid_02_20
#print axioms grid_02_11
#print axioms grid_02_02
end Knot036.Two
end
