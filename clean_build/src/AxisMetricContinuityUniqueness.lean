import OriginalOutgoingFullMetricQuotient
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {X : Type*} [T : TopologicalSpace X]
theorem axis721_compatibleEMetric_edist_continuous (D : EMetricSpace X)
    (same : D.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace=T) :
    Continuous (fun z : X×X=>D.edist z.1 z.2) := by
  have c := @continuous_edist X D.toPseudoEMetricSpace
  change @Continuous (X×X) ENNReal
    (@instTopologicalSpaceProd X X D.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace
      D.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace) _ (fun z=>D.edist z.1 z.2) at c
  rw [same] at c
  exact c

theorem axis721_denseCompatibleEMetric_unique (A : Set X) (dense : Dense A)
    (D E : EMetricSpace X)
    (dsame : D.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace=T)
    (esame : E.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace=T)
    (agree : ∀ a∈A,∀ b∈A,D.edist a b=E.edist a b) : D.edist=E.edist := by
  have closed : IsClosed {z : X×X | D.edist z.1 z.2=E.edist z.1 z.2} :=
    isClosed_eq (axis721_compatibleEMetric_edist_continuous D dsame) (axis721_compatibleEMetric_edist_continuous E esame)
  have sub : closure (A ×ˢ A) ⊆ {z : X×X | D.edist z.1 z.2=E.edist z.1 z.2} :=
    closed.closure_subset_iff.mpr (fun z hz=>agree z.1 hz.1 z.2 hz.2)
  rw [(dense.prod dense).closure_eq] at sub
  exact funext fun a=>funext fun b=>sub (mem_univ (a,b))

theorem axis721_denseCompatibleMetric_unique (A : Set X) (dense : Dense A)
    (D E : MetricSpace X)
    (dsame : D.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace=T)
    (esame : E.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace=T)
    (agree : ∀ a∈A,∀ b∈A,D.toEMetricSpace.edist a b=E.toEMetricSpace.edist a b) :
    D.toEMetricSpace.edist=E.toEMetricSpace.edist :=
  axis721_denseCompatibleEMetric_unique A dense D.toEMetricSpace E.toEMetricSpace dsame esame agree
#print axioms axis721_denseCompatibleEMetric_unique
#print axioms axis721_denseCompatibleMetric_unique
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
