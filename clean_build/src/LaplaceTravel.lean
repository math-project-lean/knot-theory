import ScalarJet036
import ConnLine036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2700000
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


variable {W : Set Plane} {A a : FirstMatrix} {B b : ZeroMatrix}
  {G : MetricArray} {β : DriftArray} {C : FibreConn} {V : FlatOp}

theorem laplace_jet (hW : IsOpen W) (h0 : (0:Plane) ∈ W)
    (h : laplaceData A B a b G β C V W) (hs : smoothData G β C W) (hg : standardMetric G) :
    connZero (blockJet A B a b) (metricJet G 1) (driftVal β) (connMatrix C) ∧
    connOne (blockJet A B a b) (metricJet G 1) (metricJet G 2) (driftVal β)
      (driftJet β) (connMatrix C) (connDerivative C) (fibreMatrix V) := by
  have he := fun k => jet_first_eq hW h0 h.2.1 hs k (connLine_smooth hW h0 hs k)
  refine ⟨⟨jet_second hW h0 h.1 B b 0,?_⟩,jet_second hW h0 h.1 B b 1,?_,jet_value a h.2.2⟩
  · intro i l k
    rw [he k,homogeneous_zero,map_zero,fieldJet_zero,connLine_zero G C hg k]
    rfl
  · intro i l k
    rw [he k,connLine_first hW h0 hs hg]
    rfl

theorem laplace_travel (α : ℝ) (G : MetricArray) (β : DriftArray)
    (hW : IsOpen W) (h0 : (0:Plane) ∈ W) (hg : standardMetric G)
    (hsym : ∀ x ∈ W, ∀ j k, G j k x = G k j x) :
    ∃ p q : Poly, ∀ (A : FirstMatrix) (B : ZeroMatrix) (a : FirstMatrix) (b : ZeroMatrix)
      (C : FibreConn) (V : FlatOp) (P : ℕ → KernelMatrix Row),
        laplaceData A B a b G β C V W → smoothData G β C W →
        matrixSolved (blockJet A B a b).correct α P →
        travelSolved α (connMatrix C) (connDerivative C) (fibreMatrix V) p q P := by
  obtain ⟨p,q,hpq⟩ := common_travel (I:=Row) α (metricJet G 1) (metricJet G 2)
    (driftVal β) (driftJet β) (metricJet_symm hW h0 hsym 1)
  refine ⟨p,q,fun A B a b C V P h hs hP => ?_⟩
  obtain ⟨h1,h2⟩ := laplace_jet hW h0 h hs hg
  exact hpq _ _ _ _ P h1 h2 hP
#print axioms laplace_jet
#print axioms laplace_travel
end Knot036.Chart
end
