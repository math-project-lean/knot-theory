import HistoricalActiveDefaultExtension
import HistoricalExistingRelationalTransport
import OriginalLengthInfimumCriterion
noncomputable section
set_option autoImplicit false
open Set Filter Function Bundle Manifold MeasureTheory Topology
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
theorem existing796_embedding_transport
    {E H M E' H' M' A : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H') [TopologicalSpace M'] [ChartedSpace H' M']
    [TopologicalSpace A]
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (G' : ∀ q : M',TangentSpace J q →L[ℝ] TangentSpace J q →L[ℝ] ℝ)
    (f : A → M) (h : A → M') (hf : IsOpenEmbedding f)
    (one : ∀ η : ℝ → A,(∀ t∈Icc (0:ℝ) 1,ContinuousAt η t) →
      (∀ t∈Icc (0:ℝ) 1,ContMDiffAt 𝓘(ℝ,ℝ) I 1 (f ∘ η) t) →
      ambientPathLength J G' (range h) (h (η 0)) (h (η 1))
        (∫ t in (0:ℝ)..1,ambientSpeed I G (f ∘ η) t))
    (a b : A) {l : ℝ} (path : ambientPathLength I G (range f) (f a) (f b) l) :
    ambientPathLength J G' (range h) (h a) (h b) l := by
  let R := fun z z' => ∃ q : A,f q=z ∧ h q=z'
  have unique : ∀ a b c,R a b → R a c → b=c := by
    rintro z v w ⟨q,eq,hq⟩ ⟨p,ep,hp⟩
    have qp := hf.injective (eq.trans ep.symm)
    subst p
    exact hq.symm.trans hp
  have liftLeg : ∀ α : ℝ → M,
      (∀ t∈Icc (0:ℝ) 1,ContMDiffAt 𝓘(ℝ,ℝ) I 1 α t) →
      MapsTo α (Icc (0:ℝ) 1) (range f) →
      ∃ a' b',R (α 0) a' ∧ R (α 1) b' ∧
        ambientPathLength J G' (range h) a' b' (∫ t in (0:ℝ)..1,ambientSpeed I G α t) := by
    intro α sm ins
    obtain ⟨η,_,ct,ev⟩ := active749_default_extension f hf univ isOpen_univ α
      (fun t ht=>(sm t ht).continuousAt) (by simpa only [image_univ] using ins)
    have sc : ∀ t∈Icc (0:ℝ) 1,ContMDiffAt 𝓘(ℝ,ℝ) I 1 (f ∘ η) t :=
      fun t ht=>(sm t ht).congr_of_eventuallyEq (ev t ht)
    have transported := one η ct sc
    have eqL : (∫ t in (0:ℝ)..1,ambientSpeed I G (f ∘ η) t)=
        ∫ t in (0:ℝ)..1,ambientSpeed I G α t := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t∈Icc (0:ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
      have ee := ev t ht'
      have hd := ee.mfderiv_eq (I:=𝓘(ℝ,ℝ)) (I':=I)
      let K := fun (q : M) (L : ℝ →L[ℝ] E) => G q (L 1) (L 1)
      exact congrArg Real.sqrt (congrArg₂ K ee.eq_of_nhds hd)
    rw [eqL] at transported
    exact ⟨h (η 0),h (η 1),⟨η 0,(ev 0 (by simp)).eq_of_nhds,rfl⟩,
      ⟨η 1,(ev 1 (by simp)).eq_of_nhds,rfl⟩,transported⟩
  obtain ⟨a',b',ra,rb,ph⟩ := ambient749_relational_transport I J G G' (range f) (range h) R unique liftLeg path
  obtain ⟨qa,eqa,hqa⟩ := ra
  obtain ⟨qb,eqb,hqb⟩ := rb
  have ea : qa=a := hf.injective eqa
  have eb : qb=b := hf.injective eqb
  subst qa
  subst qb
  rwa [←hqa,←hqb] at ph
#print axioms existing796_embedding_transport
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
