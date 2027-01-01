import OriginalLegFamily
import Reparam710LengthEquality
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
theorem trueCompetitor_normalizedFiniteLegs
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2)) (U : Set M)
    {a b : M} {l : ℝ} (h : ambientPathLength I G U a b l) :
    ∃ L : List (ℝ→M),orderedOriginalLegs I U a b L ∧ (L.map (originalLegLen I G)).sum=l ∧
      ∀ c∈L,ContMDiff 𝓘(ℝ,ℝ) I 1 c ∧
       ∃ K : Set M, IsCompact K ∧ K⊆U ∧ range c⊆K := by
  induction h with
  | leg c sm ins =>
    let f := smoothReparam c
    obtain ⟨reg,all,e0,e1,_⟩ := smoothReparam_sameLeg I G cg U c sm ins
    have chain : orderedOriginalLegs I U (f 0) (f 1) [f] :=
      .single f (fun t _=>reg t) (fun t _ =>all (mem_univ t))
    have end0 : f 0=c 0 := e0
    have end1 : f 1=c 1 := e1
    rw [end0,end1] at chain
    refine ⟨[f],chain,?_,?_⟩
    · simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,originalLegLen] using
        smoothReparam_physicalLength_eq I G cg c sm
    · intro v hv
      have eq : v=f := List.mem_singleton.mp hv
      subst v
      refine ⟨reg,c '' Icc 0 1,isCompact_Icc.image_of_continuousOn (fun t ht=>(sm t ht).continuousAt.continuousWithinAt),?_,?_⟩
      · rintro _ ⟨t,ht,rfl⟩; exact ins ht
      · rintro _ ⟨t,rfl⟩
        exact ⟨Real.smoothTransition t,⟨Real.smoothTransition.nonneg t,Real.smoothTransition.le_one t⟩,rfl⟩
  | join _ _ ih jh =>
    obtain ⟨A,ca,la,ra⟩ := ih
    obtain ⟨B,cb,lb,rb⟩ := jh
    refine ⟨A++B,orderedOriginalLegs_append I U ca cb,by simp only [List.map_append,List.sum_append,la,lb],?_⟩
    intro c hc
    rcases List.mem_append.mp hc with ha | hb
    · exact ra c ha
    · exact rb c hb
#print axioms trueCompetitor_normalizedFiniteLegs
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
