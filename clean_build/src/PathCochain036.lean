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
import ExceptionalMatrix036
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
import PairRepresentative036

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

variable {M : Type} [TopologicalSpace M] {N : NativeAtlasData M}

def potential (b : Cs (ordinarySSet (M:=M)) 0) (x : M) : ℂ :=
  simplexValue (ordinarySSet (M:=M)) 0 b
    ((TopCat.toSSetObj₀Equiv (X := TopCat.of M)).symm x)

private theorem face_potential (b : Cs (ordinarySSet (M:=M)) 0)
    (s : Simp M 1) (i : Fin 2) :
    simplexValue (ordinarySSet (M:=M)) 0 b
        (SC28ComplexPairing.select (ordinarySSet (M:=M)) (SimplexCategory.δ i) s) =
      potential b (spl s (Convexity.StdSimplex.single (i.succAbove 0))) := by
  let t : Simp M 0 := SC28ComplexPairing.select (ordinarySSet (M:=M)) (SimplexCategory.δ i) s
  have hPoint :
      TopCat.toSSetObj₀Equiv (X := TopCat.of M) t =
        spl s (Convexity.StdSimplex.single (i.succAbove 0)) := by
    change (TopCat.of M).toSSetObjEquiv (Opposite.op ⦋0⦌)
      ((TopCat.toSSet.obj (TopCat.of M)).δ i s)
      (default : Convexity.StdSimplex ℝ (Fin 1)) = _
    rw [TopCat.toSSetObjEquiv_δ_apply]
    rw [Subsingleton.elim (default : Convexity.StdSimplex ℝ (Fin 1))
      (Convexity.StdSimplex.single 0), Convexity.StdSimplex.map_single] <;> rfl
  change simplexValue (ordinarySSet (M:=M)) 0 b t = _
  rw [← hPoint]
  unfold potential
  rw [Equiv.symm_apply_apply]

theorem edge_value (I : OX04Input N) (a : InvariantForm N 1)
    (b : Cs (ordinarySSet (M:=M)) 0)
    (h : cochainPullback (nativeInclusion N) 1 (cochainD _ 0 b) = integration N I 1 a)
    (s : (nativeSSet N) _⦋1⦌) :
    potential b (spl s.val (Convexity.StdSimplex.single 1)) -
      potential b (spl s.val (Convexity.StdSimplex.single 0)) =
        OX07.simplexIntegral N I 1 s a := by
  have hEdge := OX07.integration_generator N I 1 a s
  rw [← h, simplexValue_pullback] at hEdge
  change simplexValue (ordinarySSet (M:=M)) 1
      ((Cx (ordinarySSet (M:=M))).d 1 0 ≫ b) s.val = _ at hEdge
  rw [SC28ComplexPairing.simplexValue_boundary, Fin.sum_univ_two] at hEdge
  have hv₀ : (0 : Fin 2).succAbove (0 : Fin 1) = 1 := by decide
  have hv₁ : (1 : Fin 2).succAbove (0 : Fin 1) = 0 := by decide
  rw [face_potential, face_potential, hv₀, hv₁] at hEdge
  simpa [sub_eq_add_neg] using hEdge

theorem exact_primitive (I : OX04Input N) (a : InvariantForm N 1) (ha : OX07.Closed N a)
    (h1 : Subsingleton (HC (ordinarySSet (M:=M)) 1)) (D : OX04DRInput N I) :
    ∃ b : Cs (ordinarySSet (M:=M)) 0,
      cochainPullback (nativeInclusion N) 1 (cochainD _ 0 b) = integration N I 1 a := by
  let c := ordinaryDRCochain N I D 1 a ha
  have hClosed : ClosedC c := ordinaryDRCochain_closed N I D 1 a ha
  have hZero : period c hClosed = 0 := by
    apply LinearMap.ext
    intro x
    rw [h1.elim x 0, map_zero, LinearMap.zero_apply]
  obtain ⟨b, hb⟩ := period_exact (n := 0) c hClosed hZero
  refine ⟨b, ?_⟩
  change cochainPullback (nativeInclusion N) 1 ((Cx (ordinarySSet (M:=M))).d 1 0 ≫ b) = _
  rw [hb]
  exact ordinaryDRCochain_restrict N I D 1 a ha

#print axioms potential
#print axioms edge_value
#print axioms exact_primitive

end Knot036.Pairing
end
