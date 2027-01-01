import Physical701HistoricalR013
noncomputable section
set_option autoImplicit false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
inductive orderedOriginalLegs (U : Set M) : M → M → List (ℝ→M) → Prop where
  | single (c : ℝ→M) (sm : ∀ t∈Icc (0:ℝ) 1,ContMDiffAt 𝓘(ℝ,ℝ) I 1 c t)
      (inside : MapsTo c (Icc (0:ℝ) 1) U) : orderedOriginalLegs U (c 0) (c 1) [c]
  | cons (c : ℝ→M) (sm : ∀ t∈Icc (0:ℝ) 1,ContMDiffAt 𝓘(ℝ,ℝ) I 1 c t)
      (inside : MapsTo c (Icc (0:ℝ) 1) U) {b L} (tail : orderedOriginalLegs U (c 1) b L) :
      orderedOriginalLegs U (c 0) b (c::L)
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem orderedOriginalLegs_append (U : Set M) {a b d : M} {L K : List (ℝ→M)}
    (h : orderedOriginalLegs I U a b L) (g : orderedOriginalLegs I U b d K) :
    orderedOriginalLegs I U a d (L++K) := by
  induction h with
  | single c sm ins => exact .cons c sm ins g
  | cons c sm ins _ ih => exact .cons c sm ins (ih g)
def originalLegLen (G : ∀ x : M,TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (c : ℝ→M) : ℝ := ∫ t in (0:ℝ)..1,ambientSpeed I G c t

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem trueCompetitor_hasFiniteOrderedLegs
    (G : ∀ x : M,TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (U : Set M)
    {a b l} (h : ambientPathLength I G U a b l) :
    ∃ L : List (ℝ→M),orderedOriginalLegs I U a b L ∧ (L.map (originalLegLen I G)).sum=l := by
  induction h with
  | leg c sm ins => exact ⟨[c],.single c sm ins,by simp [originalLegLen]⟩
  | join _ _ ih jh =>
    obtain ⟨A,ca,la⟩ := ih
    obtain ⟨B,cb,lb⟩ := jh
    exact ⟨A++B,orderedOriginalLegs_append I U ca cb,by simp only [List.map_append,List.sum_append,la,lb]⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem mappedLegs_reassemble
    (G : ∀ x : M,TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (U P : Set M)
    (f : M→M) {a b L} (w : orderedOriginalLegs I U a b L)
    (leg : ∀ c∈L, (∀ t∈Icc (0:ℝ) 1,ContMDiffAt 𝓘(ℝ,ℝ) I 1 (f∘c) t) ∧ MapsTo (f∘c) (Icc 0 1) P) :
    ambientPathLength I G P (f a) (f b) (L.map (fun c=>originalLegLen I G (f∘c))).sum := by
  induction w with
  | single c _ _ =>
    have h := leg c List.mem_cons_self
    simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,originalLegLen,Function.comp_apply] using
      (ambientPathLength.leg (I:=I) (G:=G) (U:=P) (f∘c) h.1 h.2)
  | cons c _ _ _ ih =>
    have h := leg c List.mem_cons_self
    have tail := ih (fun g hg=>leg g (List.mem_cons_of_mem _ hg))
    exact (ambientPathLength.leg (I:=I) (G:=G) (U:=P) (f∘c) h.1 h.2).join tail
#print axioms trueCompetitor_hasFiniteOrderedLegs
#print axioms mappedLegs_reassemble
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
