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
import MiddleSign036
import RationalReps036
import CastRead036
import RawTests036
import ThomSign036
import SurfaceMarks036
import LiftIndependence036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 3300000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology CategoryTheory Convexity
open scoped Topology Simplicial ContDiff
namespace Knot036.Forms
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open OX07 SC24 SC22R1

variable {M : Type} [TopologicalSpace M] {N : NativeAtlasData M}
  {k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem lift_exists (B : NativeAtlasLaws N) (m : ℕ) (s : (nativeSSet N) _⦋m⦌)
    (a : InvariantForm N k) :
    ∃ α, ContDiffOn ℝ ∞ α (IF01.coordinateSimplex m) ∧ NativeAffineReadback N m k s a α := by
  let K := IF01.coordinateSimplex m
  choose i U hU hIn f hf hm he using
    (fun z : K => actual_native_affine_lift N m s z z.property)
  let α := fun j => liftRead a (i j) (f j)
  have hα : ∀ j, ContDiffOn ℝ ∞ (α j) (K ∩ U j) :=
    fun j => (lift_smooth a _ (hU j) (hf j) (hm j)).mono inter_subset_right
  have hg (j l : K) (y : IF01.Coordinates m) (hy : y ∈ K) (hyj : y ∈ U j)
      (hyl : y ∈ U l) : α j y = α l y := by
    exact read_unique B a _ _ (affine_simplex_closure_interior m) (hU j) (hU l)
      (hf j) (hf l) (hm j) (hm l)
      (fun w hw hwj hwl => (he j w hw hwj).trans (he l w hw hwl).symm) y hy hyj hyl
  obtain ⟨β,hβ,hβ'⟩ := smooth_closed_descent m U hU hIn α hα hg
  refine ⟨β,hβ,?_⟩
  intro v V hv g hg hgm hge z hz hz'
  let j : K := ⟨z,hz⟩
  exact (hβ' j z hz (hIn j)).trans
    (read_unique B a _ _ (affine_simplex_closure_interior m) (hU j) hv
      (hf j) hg (hm j) hgm (fun w hw hwj hwv =>
        (he j w hw hwj).trans (hge w hw hwv).symm) z hz (hIn j) hz')

theorem descended_closed (m : ℕ) (s : (nativeSSet N) _⦋m⦌) (a : InvariantForm N k)
    (ha : OX07.Closed N a) {α} (h : NativeAffineReadback N m k s a α)
    (z) (hz : z ∈ interior (IF01.coordinateSimplex m)) :
    extDerivWithin α (interior (IF01.coordinateSimplex m)) z = 0 := by
  obtain ⟨i,U,hu,hu',f,hf,hm,he⟩ := actual_native_affine_lift N m s z (interior_subset hz)
  have hh : α =ᶠ[𝓝 z] liftRead a i f := by
    filter_upwards [isOpen_interior.mem_nhds hz,hu.mem_nhds hu'] with y h1 h2
    exact h i U hu f hf hm he y (interior_subset h1) h2
  rw [d_open isOpen_interior hz,hh.extDeriv_eq]
  exact lift_closed a ha i hu hf hm z hu'

def original_lift (B : NativeAtlasLaws N) : OX04Input N :=
  OX04Input.mk (fun m _ s a => (lift_exists B m s a).choose)
    (fun m _ s a => (lift_exists B m s a).choose_spec.1)
    (fun m _ s a => (lift_exists B m s a).choose_spec.2)
    (fun m _ s a ha => descended_closed m s a ha (lift_exists B m s a).choose_spec.2)

#print axioms lift_exists
#print axioms descended_closed
#print axioms original_lift
end Knot036.Forms
end
