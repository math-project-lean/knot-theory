import KnotHolonomy.ContractRevision20261111.SourceMetricPullbackPointwise003
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261111.SourceTensorPullbackPointwise004
open KnotHolonomy.ContractRevision20261109.SourceSmoothTensorPullback
variable {E H M E' H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace N] [ChartedSpace H' N]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')

theorem tensorPullback_commuting_deck_apply
    (F : M → N) (D : M → M) (G : N → N)
    (g : ∀ z : N, TangentSpace J z →L[ℝ] TangentSpace J z →L[ℝ] ℝ)
    (y : M) (hpoint : F (D y) = G (F y))
    (hder : ∀ w : TangentSpace I y,
      @Eq E' (mfderiv I J F (D y) (mfderiv I I D y w))
        (mfderiv J J G (F y) (mfderiv I J F y w)))
    (hg : ∀ a b : TangentSpace J (F y),
      g (G (F y)) (mfderiv J J G (F y) a) (mfderiv J J G (F y) b) = g (F y) a b)
    (u v : TangentSpace I y) :
    smoothTensorPullback I J F g (D y) (mfderiv I I D y u) (mfderiv I I D y v) =
      smoothTensorPullback I J F g y u v := by
  change g (F (D y))
    (mfderiv I J F (D y) (mfderiv I I D y u))
    (mfderiv I J F (D y) (mfderiv I I D y v)) = _
  rw [hder u, hder v, hpoint]
  exact hg (mfderiv I J F y u) (mfderiv I J F y v)

#print axioms tensorPullback_commuting_deck_apply
end KnotHolonomy.ContractRevision20261111.SourceTensorPullbackPointwise004
