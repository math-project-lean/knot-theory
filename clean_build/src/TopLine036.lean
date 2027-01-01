import K036CapDiagonalIncoming
import K036CapDiagonalOutgoing
import K036SourceExtensionality
import K036CompactDiagonal
import OutgoingMass
import LeftBackEnergy
import CoordinateSymbol
import AddedMove
import ClosedCoreDiagonal
import PositiveChart036
import RationalAbs036
import TwoLog036
import RationalReps036
import CastRead036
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


theorem cy_scale (X : TopCat.{0}) (a : RF X 2) (ha : OriginalRationalCocycle X 2 a) (r : ℚ) :
    OriginalRationalCocycle X 2 (r • a) := by
  intro v
  change (r • a) _ = 0
  rw [LinearMap.smul_apply,ha v,smul_zero]

theorem repr_scale (X : TopCat.{0}) (a : RF X 2)
    (ha : OriginalRationalCocycle X 2 a) (r : ℚ) :
    repr_two X (r • a) (cy_scale X a ha r) = r • repr_two X a ha := by
  let D := (chainComplexQ X).linearYonedaObj ℚ coeff
  let f := ordinaryRationalCocycleCycle X 2 a ha
  let h := ordinaryRationalCocycleCycle X 2 (r • a) (cy_scale X a ha r)
  have he : h = r • f := by
    apply D.moduleCat_iCycles_injective 2
    rw [map_smul]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    apply (originalCoefficientEquiv.{0}).injective
    change (ordinaryCocycleFunctional X 2 h) v =
      originalCoefficientEquiv (r • (((D.iCycles 2).hom f).hom v))
    rw [map_smul]
    change ordinaryCocycleFunctional X 2 h v = r • ordinaryCocycleFunctional X 2 f v
    exact (congrArg (fun y : RationalFunctional X 2 => y v)
      (ordinaryRationalCocycleCycle_functional X 2 (r • a) (cy_scale X a ha r))).trans
      (congrArg (fun y : RationalFunctional X 2 => r • y v)
        (ordinaryRationalCocycleCycle_functional X 2 a ha)).symm
  change (D.homologyπ 2).hom h = r • (D.homologyπ 2).hom f
  rw [he,map_smul]

theorem span_top {V : Type} [AddCommGroup V] [Module ℚ V]
    (D : V ≃ₗ[ℚ] ℚ) (a b : V) (ha : a ≠ 0) :
    ∃ r : ℚ, b = r • a := by
  have hz : D a ≠ 0 := (map_ne_zero_iff D D.injective).mpr ha
  refine ⟨D b / D a,D.injective ?_⟩
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hz]

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local notation "Σ₀" => SigmaTop x d n S

def surface_top_line : (actualOrdinaryCohomology (Σ₀) 2 : Type) ≃ₗ[ℚ] ℚ :=
  by k036_done (actualSurfaceD2 x d n S).trans (actualSurfaceH0 x d n S)
#print axioms cy_scale
#print axioms repr_scale
#print axioms span_top
#print axioms surface_top_line
end Knot036.Two
end
