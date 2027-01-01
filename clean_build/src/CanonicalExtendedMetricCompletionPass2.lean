import GlobalExtendedUniformityPass2
open Set Filter Topology UniformSpace Function
open scoped ENNReal Topology Uniformity
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
universe u
variable {X:Type u}
abbrev canonicalCompletedIntrinsicEMetric (A:EMetricSpace X):
    letI:=A;EMetricSpace (Completion X):=
  letI:=A
  { edist := completedIntrinsicExtendedDistance
    edist_self := completedIntrinsicExtendedDistance_self
    edist_comm := completedIntrinsicExtendedDistance_symm
    edist_triangle := completedIntrinsicExtendedDistance_triangle
    toUniformSpace := inferInstance
    uniformity_edist := (actualExtendedUniformityBasis A).eq_biInf
    eq_of_edist_eq_zero := fun {a b}=>(completedIntrinsicExtendedDistance_definite A a b).mp }

def GenuineIntrinsicEMetricCompletion (A:EMetricSpace X):Prop:=
  letI:=A
  ∃ C:EMetricSpace (Completion X),
    C.toPseudoEMetricSpace.toUniformSpace=(inferInstance:UniformSpace (Completion X)) ∧
    @CompleteSpace (Completion X) C.toPseudoEMetricSpace.toUniformSpace ∧
    (∀a b:X,C.edist (a:Completion X) b=A.edist a b) ∧
    (∀p q:Completion X,C.edist p q=originalDistanceGerm A p q ∧ FullCompletedDistanceReadback A p q (C.edist p q))

theorem globalIntrinsicCompleteEMetric (A:EMetricSpace X):GenuineIntrinsicEMetricCompletion A:=by
  letI:=A
  let C:=canonicalCompletedIntrinsicEMetric A
  refine ⟨C,rfl,?_,?_,?_⟩
  · exact (inferInstance:CompleteSpace (Completion X))
  · exact completedIntrinsicExtendedDistance_coe
  · intro p q
    have h:=globalCompletedDistanceReadback A p q
    exact ⟨(originalGermIsActualDistance A p q _ h).symm,h⟩
#print axioms globalIntrinsicCompleteEMetric
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
