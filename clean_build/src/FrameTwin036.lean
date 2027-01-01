import DiracAdjoint036
import SumCurvature036
import TwinAlgebra
import MovingData036
import FrameFacts036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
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


variable {W : Set Plane} {r : Plane → TangentMat} {B Γ : TangentConn} {C D : FibreConn}
  {σ τ : Fin 4 → FlatOp}

def srcConn (R : Plane → Frame4) (Γ : TangentConn) (h : Plane → ℝ) (K : Connection RGB) :
    FibreConn := sumConn (frameConn Γ R) K (logHalf h)
def tgtConn (R : Plane → Frame4) (Γ : TangentConn) (h : Plane → ℝ) (K : Connection RGB) :
    FibreConn := sumConn (targetConn (frameConn Γ R)) K (logHalf h)

theorem opp_frame_symbol (r : Plane → TangentMat) :
    oppA (frameSymbol primary r) = frameSymbol secondary r := by
  let J : FlatOp ≃ₗᵢ[ℝ] FlatOp := ContinuousLinearMap.adjoint
  funext k x
  change -J (∑ j, r x (unit j) k • primary j) =
    ∑ j, r x (unit j) k • (- J (primary j))
  simp only [map_sum,map_smul,←Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => (smul_neg _ _).symm

variable {R : Plane → Frame4} {h : Plane → ℝ} {K : Connection RGB}

theorem FrameFacts.moving (d : FrameFacts W R Γ h) (hk : ContDiffOn ℝ ∞ K W) :
    MovingData (frameMap R) (frameConn Γ R) Γ (srcConn R Γ h K) (tgtConn R Γ h K)
      primary secondary W := by
  have hs := logHalf_smooth h W d.domain d.half d.pos
  exact ⟨d.domain,d.fr,d.conn,sumConn_smooth d.smooth hk hs,
    sumConn_smooth (targetConn_smooth _ W d.smooth) hk hs,d.skew,d.torsion,
    frame_parallel_read R Γ W,primary_compatible _ _ _ _ d.skew,secondary_compatible _ _ _ _ d.skew,
    secondary_clifford, primary_clifford⟩

theorem FrameFacts.opposite (d : FrameFacts W R Γ h)
    (hk : ContDiffOn ℝ ∞ K W) (hks : skewOn K W) :
    let a := frameSymbol primary (frameMap R)
    let b := diracTerm a (srcConn R Γ h K)
    EqOn (oppB a b) (diracTerm (frameSymbol secondary (frameMap R)) (tgtConn R Γ h K)) W := by
  have hs := (d.moving hk).swapped.parallel
  rw [← opp_frame_symbol] at hs
  dsimp only
  rw [← opp_frame_symbol]
  exact dirac_adjoint _ _ _ Γ (logHalf h) W d.torsion
    (sumConn_halfAdj _ _ _ _ d.skew hks) d.trace hs

theorem oppB_on {U : Set Plane} (hu : IsOpen U)
    {a a' : FirstMatrix} {b b' : ZeroMatrix} (ha : ∀ k, EqOn (a k) (a' k) U)
    (hb : EqOn b b' U) : EqOn (oppB a b) (oppB a' b') U := by
  intro x hx
  unfold oppB
  rw [hb hx]
  refine congrArg (fun Q => (b' x).adjoint - Q) (Finset.sum_congr rfl fun k _ => ?_)
  have he : (fun y => (a k y).adjoint) =ᶠ[𝓝 x] (fun y => (a' k y).adjoint) :=
    (hu.eventually_mem hx).mono fun y hy => congrArg (fun L : FlatOp => L.adjoint) (ha k hy)
  rw [he.fderiv_eq]

theorem FrameFacts.source_field (d : FrameFacts W R Γ h)
    (hk : ContDiffOn ℝ ∞ K W) (x : Plane) (hx : x ∈ W) (v u : Plane) :
    connectionField (srcConn R Γ h K) x v u =
      spinLift (connectionField (frameConn Γ R) x v u) + spread (connectionField K x v u) :=
  sumConn_curvature _ _ _ W d.domain d.smooth hk (logHalf_smooth _ _ d.domain d.half d.pos)
    (logHalf_flat _ _ d.domain d.half d.pos) x hx v u

theorem FrameFacts.target_field (d : FrameFacts W R Γ h)
    (hk : ContDiffOn ℝ ∞ K W) (x : Plane) (hx : x ∈ W) (v u : Plane) :
    connectionField (tgtConn R Γ h K) x v u =
      spinLift (spinRep (connectionField (frameConn Γ R) x v u)) + spread (connectionField K x v u) := by
  rw [tgtConn,sumConn_curvature _ _ _ W d.domain (targetConn_smooth _ _ d.smooth) hk
    (logHalf_smooth _ _ d.domain d.half d.pos) (logHalf_flat _ _ d.domain d.half d.pos) x hx,
    targetConn_curvature _ x ((d.smooth.contDiffAt (d.domain.mem_nhds hx)).differentiableAt (by simp))
      v u (d.skew _ hx v) (d.skew _ hx u)]
#print axioms srcConn
#print axioms tgtConn
#print axioms opp_frame_symbol
#print axioms FrameFacts.moving
#print axioms FrameFacts.opposite
#print axioms oppB_on
#print axioms FrameFacts.source_field
#print axioms FrameFacts.target_field
end Knot036.Chart
end
