import Curve710CompactTangentTube
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
theorem automatic_chord_length_bound
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2))
    (e : OpenPartialHomeomorph M E)
    (hi : ContMDiffOn 𝓘(ℝ,E) I ∞ e.symm e.target)
    (f v : ℝ → E) {A B ε : ℝ}
    (hd : ∀ t∈Icc A B,HasDerivAt f (v t) t)
    (cv : ContinuousOn v (Icc A B)) (hf : MapsTo f (Icc A B) e.target) (he : 0<ε) :
    ∃ δ : ℝ,0<δ ∧ ∀ a b : ℝ,A≤a → b≤B → a<b → b-a<δ →
      (∀ t∈Icc a b,timedChord f a b t∈e.target) ∧
      (∫ t in a..b,chartPhysicalSpeed I G e (timedChord f a b t,chordVelocity f a b)) ≤
        (∫ t in a..b,chartPhysicalSpeed I G e (f t,v t)) + ε*(b-a) := by
  have cf : ContinuousOn f (Icc A B) := fun t ht=>(hd t ht).continuousAt.continuousWithinAt
  obtain ⟨C,ρ,hc,hsub,hρ,hm,htube⟩ := curve_compact_tangent_tube f v e.open_target cf cv hf
  obtain ⟨σ,hσ,hcompare⟩ := chart_chord_length_comparison I G cg e hi C hc hsub he
  obtain ⟨δ,hδ,happrox⟩ := uniform_chord_tangent_approximation f v hd cv (lt_min hρ hσ)
  refine ⟨δ,hδ,?_⟩
  intro a b ha hb hab mesh
  have sub : Icc a b⊆Icc A B := fun t ht=>⟨ha.trans ht.1,ht.2.trans hb⟩
  have near := happrox a b ha hb hab mesh
  have mem : ∀ t∈Icc a b,(timedChord f a b t,chordVelocity f a b)∈C :=
    fun t ht=>htube t (sub ht) _ ((near t ht).trans_le (min_le_left _ _))
  exact ⟨fun t ht=>(hsub (mem t ht)).1,
    hcompare f v a b hab.le (cf.mono sub) (cv.mono sub) (fun t ht=>hm t (sub ht)) mem
      (fun t ht=>(near t ht).trans_le (min_le_right _ _))⟩
#print axioms automatic_chord_length_bound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
