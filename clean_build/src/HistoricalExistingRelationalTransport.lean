import HistoricalOpenIntervalC1
set_option maxHeartbeats 2500000
noncomputable section
set_option autoImplicit false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

theorem ambient749_relational_transport
    {E H M E' H' M' : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H') [TopologicalSpace M'] [ChartedSpace H' M']
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (G' : ∀ q : M',TangentSpace J q →L[ℝ] TangentSpace J q →L[ℝ] ℝ)
    (U : Set M) (V : Set M') (R : M → M' → Prop)
    (unique : ∀ a b c,R a b → R a c → b=c)
    (liftLeg : ∀ (α : ℝ → M),
      (∀ t∈Icc (0:ℝ) 1,ContMDiffAt 𝓘(ℝ,ℝ) I 1 α t) →
      MapsTo α (Icc (0:ℝ) 1) U →
      ∃ a' b',R (α 0) a' ∧ R (α 1) b' ∧
        ambientPathLength J G' V a' b' (∫ t in (0:ℝ)..1,ambientSpeed I G α t))
    {a b : M} {l : ℝ} (path : ambientPathLength I G U a b l) :
    ∃ a' b',R a a' ∧ R b b' ∧ ambientPathLength J G' V a' b' l := by
  induction path with
  | leg α sm inside => exact liftLeg α sm inside
  | @join a m b j k h1 h2 ih1 ih2 =>
    obtain ⟨a',m',ra,rm,p1⟩ := ih1
    obtain ⟨m'',b',rm',rb,p2⟩ := ih2
    have eq := unique m m' m'' rm rm'
    subst m''
    exact ⟨a',b',ra,rb,p1.join p2⟩
#print axioms ambient749_relational_transport
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
