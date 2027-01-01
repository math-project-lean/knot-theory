import GG02PhysicalDeckTransport
noncomputable section
set_option autoImplicit false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
theorem ambientIntrinsic_periodic_deck_iterate
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (D : M → M) (sm : ContMDiff I I ∞ D)
    (iso : ∀ q u v,G (D q) (mfderiv I I D q u) (mfderiv I I D q v)=G q u v)
    (n : ℕ) (hn : 0<n) (period : ∀ q,D^[n] q=q)
    (U : Set M) (stable : MapsTo D U U) (m : ℕ) (a b : M) :
    ambientIntrinsic I G U (D^[m] a) (D^[m] b)=ambientIntrinsic I G U a b := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ambientIntrinsic_periodic_deck I G D sm iso n hn period U stable]
    exact ih
#print axioms ambientIntrinsic_periodic_deck_iterate
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
