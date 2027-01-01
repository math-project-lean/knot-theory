import Incoming715LocalEscape
import Physical703IntrinsicNeighborhood
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
variable [LocallyCompactSpace M] [SigmaCompactSpace M] [T2Space M]
theorem locallyCompactPhysicalIntrinsic_separation
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (pos : ∀ q v,v≠0 → 0<G q v v)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2))
    (p : M) (U : Set M) (op : IsOpen U) (hp : p∈U) :
    ∃ V : Set M, IsOpen V ∧ p∈V ∧ V⊆U ∧ ∃ eps : ℝ,0<eps ∧
      ∀ a∈V,∀ b, b∉U → ENNReal.ofReal eps ≤ ambientIntrinsic I G univ a b := by
  obtain ⟨V,ov,pv,vu,eps,he,h⟩ := locallyCompactManifoldActualEscape I G pos cg p U op hp
  exact ⟨V,ov,pv,vu,eps,he,fun a ha b hb=>ambientIntrinsic_exit_lower_bound I (h a ha b) hb⟩

theorem locallyCompactPhysicalIntrinsic_pos
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (pos : ∀ q v,v≠0 → 0<G q v v)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2))
    {a b : M} (ne : a≠b) : 0 < ambientIntrinsic I G univ a b := by
  obtain ⟨V,ov,av,vu,eps,he,h⟩ := locallyCompactPhysicalIntrinsic_separation I G pos cg a {b}ᶜ
    isClosed_singleton.isOpen_compl (by simpa using ne)
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr he) (h a av b (by simp))

theorem locallyCompactPhysicalIntrinsic_eq_zero_iff
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (pos : ∀ q v,v≠0 → 0<G q v v)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2))
    (a b : M) : ambientIntrinsic I G univ a b=0 ↔ a=b := by
  constructor
  · intro h
    by_contra ne
    have hp := locallyCompactPhysicalIntrinsic_pos I G pos cg ne
    rw [h] at hp
    exact (lt_irrefl _ hp)
  · rintro rfl
    exact ambientIntrinsic_self I G univ a (mem_univ _)

theorem locallyCompactPhysicalIntrinsic_small_ball
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (pos : ∀ q v,v≠0 → 0<G q v v)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2))
    (p : M) (U : Set M) (op : IsOpen U) (hp : p∈U) :
    ∃ eps : ℝ, 0<eps ∧ ∀ b,ambientIntrinsic I G univ p b<ENNReal.ofReal eps → b∈U := by
  obtain ⟨V,ov,pv,vu,eps,he,h⟩ := locallyCompactPhysicalIntrinsic_separation I G pos cg p U op hp
  refine ⟨eps,he,?_⟩
  intro b small
  by_contra bad
  exact (not_lt_of_ge (h p pv b bad)) small


#print axioms locallyCompactPhysicalIntrinsic_pos
#print axioms locallyCompactPhysicalIntrinsic_eq_zero_iff
#print axioms locallyCompactPhysicalIntrinsic_small_ball
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
