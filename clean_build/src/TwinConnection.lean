import SpinRepresent
import SpinLift036
import DiracData036
import ASDProducts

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


variable {W : Set Plane} {A a : FirstMatrix} {G : MetricArray} {Γ : TangentConn}
  {C D : FibreConn}

def primary (k : Fin 4) : FlatOp := spinLift (asdSpin k)

def secondary (k : Fin 4) : FlatOp := -(primary k).adjoint

def scalarEmbed : ℝ →L[ℝ] FlatOp :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight 1

def sumConn (B : TangentConn) (K : Connection RGB) (d₀ : ScalarForm) : FibreConn :=
  fun x => (spinLift.comp (B x) + spread.comp (K x)) + scalarEmbed.comp (d₀ x)

theorem sumConn_apply (B : TangentConn) (K : Connection RGB) (d₀ : ScalarForm) (x v : Plane) :
    sumConn B K d₀ x v =
      spinLift (B x v) + spread (K x v) + d₀ x v • (1:FlatOp) := rfl

theorem sumConn_smooth {B : TangentConn} {K : Connection RGB} {d₀ : ScalarForm}
    (hb : ContDiffOn ℝ ∞ B W) (hk : ContDiffOn ℝ ∞ K W) (hl : ContDiffOn ℝ ∞ d₀ W) :
    ContDiffOn ℝ ∞ (sumConn B K d₀) W := by
  have h1 : ContDiffOn ℝ ∞ (fun x => spinLift.comp (B x)) W :=
    ContDiffOn.clm_comp (g := fun _ : Plane => spinLift) contDiffOn_const hb
  have h2 : ContDiffOn ℝ ∞ (fun x => spread.comp (K x)) W :=
    ContDiffOn.clm_comp (g := fun _ : Plane => spread) contDiffOn_const hk
  have h3 : ContDiffOn ℝ ∞ (fun x => scalarEmbed.comp (d₀ x)) W :=
    ContDiffOn.clm_comp (g := fun _ : Plane => scalarEmbed) contDiffOn_const hl
  exact (h1.add h2).add h3

def flatScalar (d₀ : ScalarForm) (W : Set Plane) : Prop :=
  ∀ x ∈ W, ∀ v w, fderiv ℝ d₀ x v w = fderiv ℝ d₀ x w v

def halfCorrection (Γ : TangentConn) (d₀ : ScalarForm) (W : Set Plane) : Prop :=
  ∀ x ∈ W, ∀ v, 2 * d₀ x v = -(planeMatrix (Γ x v)).trace

def skewOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (C : Connection E) (W : Set Plane) : Prop :=
  ∀ x ∈ W, ∀ v, (C x v).adjoint = -C x v

def halfAdj (C : FibreConn) (d₀ : ScalarForm) (W : Set Plane) : Prop :=
  ∀ x ∈ W, ∀ v, (C x v).adjoint = -C x v + (2 * d₀ x v) • (1:FlatOp)
#print axioms primary
#print axioms secondary
#print axioms scalarEmbed
#print axioms sumConn
#print axioms sumConn_apply
#print axioms sumConn_smooth
#print axioms flatScalar
#print axioms halfCorrection
#print axioms skewOn
#print axioms halfAdj
end Knot036.Chart
end
