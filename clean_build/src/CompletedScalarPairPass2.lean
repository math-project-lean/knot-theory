import ActualExtendedScalarBounds
import Mathlib.Topology.MetricSpace.Completion
open Set Filter Topology UniformSpace Function
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
universe u
variable {X:Type u} [PseudoEMetricSpace X]

theorem originalBinaryUniform {f:X→X→ℝ}
    (h:∀a b c d,edist (f a b) (f c d)≤edist a c+edist b d):UniformContinuous₂ f:=by
  have lip:LipschitzWith 2 (fun q:X×X=>f q.1 q.2):=by
    intro p q
    calc
      edist (f p.1 p.2) (f q.1 q.2) ≤ edist p.1 q.1+edist p.2 q.2:=h _ _ _ _
      _ ≤ edist p q+edist p q:=add_le_add (by rw [Prod.edist_eq];exact le_max_left _ _) (by rw [Prod.edist_eq];exact le_max_right _ _)
      _ = ↑(2:NNReal)*edist p q:=by simp [two_mul]
  exact lip.uniformContinuous

def completedDistanceReal (p q:Completion X):ℝ:=Completion.extension₂ (fun a b:X=>(edist a b).toReal) p q
def completedDistanceFlag (p q:Completion X):ℝ:=Completion.extension₂ (infiniteOriginalDistanceFlag (X:=X)) p q

theorem completedDistanceReal_coe (a b:X):completedDistanceReal (a:Completion X) b=(edist a b).toReal:=
  Completion.extension₂_coe_coe (originalBinaryUniform scalarOriginalDistanceBound) a b

theorem completedDistanceFlag_coe (a b:X):completedDistanceFlag (a:Completion X) b=infiniteOriginalDistanceFlag a b:=
  Completion.extension₂_coe_coe (originalBinaryUniform infiniteOriginalDistanceFlagBound) a b

theorem completedDistanceReal_continuous:Continuous (fun pq:Completion X×Completion X=>completedDistanceReal pq.1 pq.2):=
  (Completion.uniformContinuous_extension₂ (fun a b:X=>(edist a b).toReal)).continuous

theorem completedDistanceFlag_continuous:Continuous (fun pq:Completion X×Completion X=>completedDistanceFlag pq.1 pq.2):=
  (Completion.uniformContinuous_extension₂ (infiniteOriginalDistanceFlag (X:=X))).continuous

theorem completedDistanceFlag_values (p q:Completion X): completedDistanceFlag p q=0 ∨ completedDistanceFlag p q=1:=by
  refine Completion.induction_on₂ (p:=fun a b:Completion X=>completedDistanceFlag a b=0 ∨ completedDistanceFlag a b=1) p q ?_ ?_
  · exact (isClosed_eq completedDistanceFlag_continuous continuous_const).union (isClosed_eq completedDistanceFlag_continuous continuous_const)
  · intro a b
    rw [completedDistanceFlag_coe]
    by_cases ab:edist a b=⊤ <;> simp [infiniteOriginalDistanceFlag,ab]
#print axioms completedDistanceFlag_values
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
