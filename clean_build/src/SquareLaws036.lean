import K036CapDiagonalIncoming
import K036CapDiagonalOutgoing
import K036SourceExtensionality
import K036CompactDiagonal
import OutgoingMass
import LeftBackEnergy
import CoordinateSymbol
import AddedMove
import RawTest036
import RawSquare036
import ClosedCoreDiagonal
import PositiveChart036
import RationalAbs036
import TwoLog036
import MiddleSign036
import RationalReps036
import CastRead036
import RawTests036
import ThomSign036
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
local notation "P₀" => SurfaceProduct x d n S
local notation "uu" => surfaceRepresentative x d n S
local notation "zz" => surfaceSquareChain x d n S

def square_value (F G : RF (P₀) 2) : ℚ := originalRawCupFunctional (P₀) 2 2 F G (zz)

def pull_value (F : RF (P₀) 2) : ℚ := originalRationalPull (originalDiagonal (Σ₀)) 2 F (uu)

local notation "T₄" => square_value x d n S
local notation "T₂" => pull_value x d n S

theorem square_plus (F G H : RF (P₀) 2) :
    (T₄) (F + G) H = (T₄) F H + (T₄) G H := raw_four_plus (P₀) F G H (zz)

theorem pull_plus (F G : RF (P₀) 2) :
    (T₂) (F + G) = (T₂) F + (T₂) G := by rfl

theorem square_same (F G H : RF (P₀) 2) (h : OriginalCohomologous (P₀) 2 F G)
    (hH : OriginalRationalCocycle (P₀) 2 H) :
    (T₄) F H = (T₄) G H :=
  raw_four_test (P₀) F G H h hH (zz) (surfaceSquareChain_closed x d n S)

theorem pull_same (F G : RF (P₀) 2) (h : OriginalCohomologous (P₀) 2 F G) :
    (T₂) F = (T₂) G := by
  k036_done raw_two_push (Σ₀) (P₀) (originalDiagonal (Σ₀)) F G h (uu)
    (surfaceRepresentative_closed x d n S)
#print axioms square_value
#print axioms pull_value
#print axioms square_plus
#print axioms pull_plus
#print axioms square_same
#print axioms pull_same
end Knot036.Two
end
