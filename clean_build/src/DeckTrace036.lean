import CurveTaylor036
import DiracData036
import TriangleTrace036
import TravelReading

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set
open Filter
open Topology
open MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


def ray036 (y u : Plane) (t : ℝ) : Plane := y + t • u

def deckParallel (W : Set Plane) (δ : Plane → Plane) (C : FibreConn) (H : ZeroMatrix) : Prop :=
  ∀ y ∈ W, ∀ v, fderiv ℝ H y v =
    H y * C (δ y) (fderiv ℝ δ y v) - C y v * H y

def deckTrace (H : ZeroMatrix) : Plane → ℝ := fun x => flatTr (H x)
def lineTrace (H : ZeroMatrix) (C : FibreConn) (s : Plane) : Plane → ℝ :=
  fun x => flatTr (H x * C x s)
def endTrace (H : ZeroMatrix) (C : FibreConn) (s : Plane) (y : Plane) : ℝ :=
  flatTr (H y * (C y s * C y s - fderiv ℝ C y s s))

def triangleLaw (H : ZeroMatrix) (C : FibreConn) (y n m : Plane) : Prop :=
  ∀ᶠ t in 𝓝 (0:ℝ), fderiv ℝ H (ray036 y n t) n =
    H (ray036 y n t) * C (ray036 y m t) m - C (ray036 y n t) n * H (ray036 y n t)

theorem triangle_of_linear {W : Set Plane} (hu : IsOpen W) (δ : TangentMat)
    (H : ZeroMatrix) (C : FibreConn) (y n : Plane) (hy : y ∈ W) (hd : δ y = y)
    (he : deckParallel W δ C H) : triangleLaw H C y n (δ n) := by
  have hnear : ∀ᶠ t in 𝓝 (0:ℝ), ray036 y n t ∈ W := by
    have hc : Continuous (ray036 y n) := continuous_const.add (continuous_id.smul continuous_const)
    exact (hc.tendsto 0).eventually (hu.eventually_mem (by simpa [ray036] using hy))
  filter_upwards [hnear] with t ht
  rw [he _ ht n,δ.hasFDerivAt.fderiv]
  simp only [ray036,map_add,map_smul,hd]

theorem deckTrace_smooth {W : Set Plane} {H : ZeroMatrix} (h : ContDiffOn ℝ ∞ H W) :
    ContDiffOn ℝ ∞ (deckTrace H) W := flatTr.contDiff.comp_contDiffOn h

theorem lineTrace_smooth {W : Set Plane} {H : ZeroMatrix} {C : FibreConn}
    (h : ContDiffOn ℝ ∞ H W) (hc : ContDiffOn ℝ ∞ C W) (s : Plane) :
    ContDiffOn ℝ ∞ (lineTrace H C s) W :=
  flatTr.contDiff.comp_contDiffOn (h.mul (hc.clm_apply contDiffOn_const))

theorem ray036_deriv (y n : Plane) (t : ℝ) : HasDerivAt (ray036 y n) n t := by
  simpa only [ray036,one_smul] using! ((hasDerivAt_id' t).smul_const n).const_add y
#print axioms ray036
#print axioms deckParallel
#print axioms deckTrace
#print axioms lineTrace
#print axioms endTrace
#print axioms triangleLaw
#print axioms triangle_of_linear
#print axioms deckTrace_smooth
#print axioms lineTrace_smooth
#print axioms ray036_deriv
end Knot036.Chart
end
