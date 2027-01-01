import ProjectedHomotopy036
import SC25CenteredCubeGeometry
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
import ChainSupport036
import SurfaceMarks036
import LiftIndependence036
import SmallPrism036
import PrismAffine036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial ContDiff
namespace Knot036.Box
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open SC20Actual AD01Reentry1013 AD01Reentry1014 AD02Reentry1015 AD03Reentry1023 P009Relative
open Knot036.Chains OX07 SC24 SC22R1 SC25
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261110.SourceOriginalRationalAWCap001
open DifferentialGeometry.Topology
open scoped Manifold

variable {M : Type} [TopologicalSpace M] {N : NativeAtlasData M}

private theorem simplex_integral_off {n : ℕ} (I : OX04Input N) (a : InvariantForm N n)
    (U : Set M) (hz : ∀ i z, z ∈ N.domain i → N.projection i z ∈ U → a.coefficient i z = 0)
    (s : (nativeSSet N) _⦋n⦌) (hs : ∀ z, spl s.val z ∈ U) :
    OX07.simplexIntegral N I n s a = 0 := by
  unfold OX07.simplexIntegral
  calc
    _ = coefficientIntegral n 0 := by
      apply coefficientIntegral_congr
      intro z hzK
      obtain ⟨i, V, hV, hzV, f, hf, hfV, hRead⟩ := actual_native_affine_lift N n s z hzK
      have hProj : N.projection i (f z) ∈ U := by
        rw [hRead z hzK hzV]
        exact hs (affineSimplexPoint n z hzK)
      change I.coefficient n n s a z = 0
      rw [I.readback n n s a i V hV f hf hfV hRead z hzK hzV, hz i (f z) (hfV hzV) hProj] <;> rfl
    _ = _ := by simp [coefficientIntegral]

theorem off_evaluation {n : ℕ} (I : OX04Input N) (a : InvariantForm N n)
    (c : SC20Actual.Cochain (OX07.ordinarySSet (M := M)) n)
    (hc : cochainPullback (nativeInclusion N) n c = OX07.integration N I n a)
    (U : Set M) (hz : ∀ i z, z ∈ N.domain i → N.projection i z ∈ U → a.coefficient i z = 0)
    (b : Ch M n) (hb : b ∈ lifted N n) (hs : b ∈ onSet U n) : c.hom b = 0 := by
  have hNative := (fits_iff (nativeSingular N) b).mp hb
  have hOn := (onSet_iff U b).mp hs
  rw [← cell_decomposition b, map_sum]
  apply Finset.sum_eq_zero
  intro s hsS
  have hNonzero := Finsupp.mem_support_iff.mp hsS
  let t : (nativeSSet N) _⦋n⦌ := ⟨s, hNative s hNonzero⟩
  have hUnit : c.hom (cell s (ULift.up (1 : ℚ))) = 0 := by
    have hValue : simplexValue (nativeSSet N) n (cochainPullback (nativeInclusion N) n c) t = 0 := by
      rw [hc, OX07.integration_generator]
      exact simplex_integral_off I a U hz t (hOn s hNonzero)
    rw [simplexValue_pullback] at hValue
    exact hValue
  let q := weights M n b s
  have hq : q = q.down • (ULift.up (1 : ℚ) : ULift.{0} ℚ) := by
    apply ULift.ext
    change q.down = q.down * (1 : ℚ)
    rw [mul_one]
  calc
    c.hom (cell s q) = c.hom (cell s (q.down • ULift.up (1 : ℚ))) :=
      congrArg (fun r => c.hom (cell s r)) hq
    _ = q.down • c.hom (cell s (ULift.up (1 : ℚ))) := by
      simp only [cell, map_smul]
    _ = 0 := by rw [hUnit, smul_zero]

#print axioms off_evaluation

end Knot036.Box
end
