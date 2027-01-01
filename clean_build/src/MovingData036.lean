import PullFrame036
import DiracChange
import FrameParallel
import DiracLaplace036
import TwinConnection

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

structure MovingData (r : Plane → TangentMat) (B Γ : TangentConn)
    (C D : FibreConn) (σ τ : Fin 4 → FlatOp) (W : Set Plane) : Prop where
  domain : IsOpen W
  frame : ContDiffOn ℝ ∞ r W
  smoothΓ : ContDiffOn ℝ ∞ Γ W
  smoothC : ContDiffOn ℝ ∞ C W
  smoothD : ContDiffOn ℝ ∞ D W
  skew : skewOn B W
  torsion : symmetricConn Γ W
  comp : frameCompatible r B Γ W
  st : spinCompatible σ C D B W
  ts : spinCompatible τ D C B W
  neg : flatClifford τ σ
  pos : flatClifford σ τ

theorem MovingData.swapped (h : MovingData r B Γ C D σ τ W) :
    MovingData r B Γ D C τ σ W :=
  ⟨h.domain,h.frame,h.smoothΓ,h.smoothD,h.smoothC,h.skew,h.torsion,h.comp,h.ts,h.st,h.pos,h.neg⟩

def shiftArea (W : Set Plane) (R : Frame4) (y : Plane) :=
  (fun x => y + R x) ⁻¹' W

theorem MovingData.pull (h : MovingData r B Γ C D σ τ W) (R : Frame4) (y : Plane) :
    MovingData (pullFrame r R y) (pullForm B R y) (pullChrist Γ R y)
      (pullForm C R y) (pullForm D R y) σ τ (shiftArea W R y) := by
  have hm : ∀ x ∈ shiftArea W R y, y + R x ∈ W := fun _ hx => hx
  exact ⟨h.domain.preimage (continuous_const.add R.continuous),
    pullFrame_smooth r R y W _ h.frame hm,
    pullChrist_smooth Γ R y W _ h.smoothΓ hm,
    pullForm_smooth C R y W _ h.smoothC hm,
    pullForm_smooth D R y W _ h.smoothD hm,
    fun x hx v => h.skew _ (hm x hx) (R v),
    symmetricConn_pull Γ R y W _ h.torsion hm,
    frameCompatible_pull r B Γ R y W _ h.domain h.frame h.comp hm,
    spinCompatible_pull σ C D B R y W _ h.st hm,
    spinCompatible_pull τ D C B R y W _ h.ts hm,h.neg,h.pos⟩

theorem MovingData.parallel (h : MovingData r B Γ C D σ τ W) :
    parallelSymbol (frameSymbol σ r) C D Γ W :=
  frame_parallel σ r B Γ C D W h.frame h.domain h.skew h.comp h.st

theorem MovingData.clifford (h : MovingData r B Γ C D σ τ W) :
    scalarSecond (frameSymbol τ r) (frameSymbol σ r) (frameMetric r) W :=
  frame_clifford τ σ h.neg r W

theorem MovingData.smooth (h : MovingData r B Γ C D σ τ W) :
    smoothData (frameMetric r) (geometricDrift (frameMetric r) Γ) C W :=
  ⟨frame_metric_smooth h.frame,drift_smooth (frame_metric_smooth h.frame) h.smoothΓ,
    h.smoothC⟩

theorem MovingData.laplace (h : MovingData r B Γ C D σ τ W)
    (h0 : (0:Plane) ∈ W) (hr : r 0 = 1) :
    let A := frameSymbol τ r
    let a := frameSymbol σ r
    laplaceData A (diracTerm A D) a (diracTerm a C) (frameMetric r)
      (geometricDrift (frameMetric r) Γ) C (symbolPotential A a C) W :=
  dirac_laplace h.clifford h.torsion h.parallel h.domain h0
    (frame_symbol_smooth h.frame σ) h.smoothC (frame_metric_standard hr)
#print axioms MovingData
#print axioms MovingData.swapped
#print axioms shiftArea
#print axioms MovingData.pull
#print axioms MovingData.parallel
#print axioms MovingData.clifford
#print axioms MovingData.smooth
#print axioms MovingData.laplace
end Knot036.Chart
end
