import PullJet036
import DiracAdjoint036
import MovingData036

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

def squareJet (r : Plane → TangentMat) (C D : FibreConn)
    (σ τ : Fin 4 → FlatOp) : Jet Row :=
  blockJet (frameSymbol τ r) (diracTerm (frameSymbol τ r) D)
    (frameSymbol σ r) (diracTerm (frameSymbol σ r) C)

def centreValue (σ τ : Fin 4 → FlatOp) (C : FibreConn) : FlatOp :=
  ∑ p, τ (diracPairFirst p) * σ (diracPairSecond p) *
    connectionField C 0 (unit (diracPairFirst p)) (unit (diracPairSecond p))

def localTravel (α : ℝ) (C : FibreConn) (σ τ : Fin 4 → FlatOp)
    (p q : Poly) (P : ℕ → KernelMatrix Row) : Prop :=
  travelSolved α (connMatrix C) (connDerivative C) (fibreMatrix (centreValue σ τ C)) p q P

theorem MovingData.travel (h : MovingData r B Γ C D σ τ W) (h0 : (0:Plane) ∈ W)
    (hr : r 0 = 1) (α : ℝ) :
    ∃ p q : Poly, ∀ {C' D' : FibreConn} {σ' τ' : Fin 4 → FlatOp}
      {P : ℕ → KernelMatrix Row}, MovingData r B Γ C' D' σ' τ' W →
        matrixSolved (squareJet r C' D' σ' τ').correct α P →
        localTravel α C' σ' τ' p q P := by
  have hs := second_symmetric h.clifford
  obtain ⟨p,q,hpq⟩ := laplace_travel α (frameMetric r) (geometricDrift (frameMetric r) Γ)
    h.domain h0 (frame_metric_standard hr) hs
  refine ⟨p,q,?_⟩
  intro C' D' σ' τ' P d hP
  have ht := hpq _ _ _ _ _ _ P (d.laplace h0 hr) d.smooth hP
  simp only [symbolPotential,frame_symbol_standard hr] at ht
  exact ht

theorem pull_frame_identity (R : Plane → Frame4) (y : Plane) :
    pullFrame (frameMap R) (R y) y 0 = 1 := by
  unfold pullFrame
  rw [map_zero,add_zero]
  apply ContinuousLinearMap.ext
  exact (R y).symm_apply_apply

def pulledJet (R : Plane → Frame4) (C D : FibreConn) (σ τ : Fin 4 → FlatOp) (y : Plane) :
    Jet Row :=
  squareJet (pullFrame (frameMap R) (R y) y) (pullForm C (R y) y) (pullForm D (R y) y) σ τ

theorem pull_square {R : Plane → Frame4} {y : Plane} (a : FirstMatrix) (A : FirstMatrix)
    (b E : ZeroMatrix) (C D : FibreConn) (σ τ : Fin 4 → FlatOp)
    (ha : a = frameSymbol σ (frameMap R)) (hA : A = frameSymbol τ (frameMap R))
    (hb : b =ᶠ[𝓝 y] diracTerm a C) (he : E =ᶠ[𝓝 y] diracTerm A D) :
    (affineJet A E a b R y).rename pack = pulledJet R C D σ τ y := by
  rw [affine_to_dirac A a E b D C R y he hb,ha,hA,changeFrameSymbol,changeFrameSymbol]
  rfl

theorem travel_at {R : Plane → Frame4} (h : MovingData (frameMap R) B Γ C D σ τ W)
    (y : Plane) (hy : y ∈ W) (α : ℝ) :
    ∃ p q : Poly, ∀ {C' D' : FibreConn} {σ' τ' : Fin 4 → FlatOp}
      {P : ℕ → KernelMatrix Row}, MovingData (frameMap R) B Γ C' D' σ' τ' W →
        matrixSolved (pulledJet R C' D' σ' τ' y).correct α P →
        localTravel α (pullForm C' (R y) y) σ' τ' p q P := by
  have h0 : (0:Plane) ∈ shiftArea W (R y) y := by
    simpa only [shiftArea,mem_preimage,map_zero,add_zero] using hy
  obtain ⟨p,q,hpq⟩ := (h.pull (R y) y).travel h0 (pull_frame_identity R y) α
  exact ⟨p,q,fun h' hp => hpq (h'.pull (R y) y) hp⟩
#print axioms squareJet
#print axioms centreValue
#print axioms localTravel
#print axioms MovingData.travel
#print axioms pull_frame_identity
#print axioms pulledJet
#print axioms pull_square
#print axioms travel_at
end Knot036.Chart
end
