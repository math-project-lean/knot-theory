import KnotHolonomy.ContractRevision20261109.SourceSmoothTensorPullback
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261111.SourceMetricPullbackNaturality002
open KnotHolonomy.ContractRevision20261109.SourceSmoothTensorPullback
section AbstractNaturality
variable {E H M E' H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace N] [ChartedSpace H' N]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')

theorem mfderiv_comp_fixed (F : M → N) (D : M → M) (y : M)
    (hF : MDifferentiableAt I J F (D y)) (hD : MDifferentiableAt I I D y)
    (hFD : F ∘ D = F) :
    (mfderiv I J F (D y)).comp (mfderiv I I D y) = mfderiv I J F y :=
by
  rw [← mfderiv_comp y hF hD, hFD]

theorem mfderiv_commuting_square (F : M → N) (D : M → M) (G : N → N) (y : M)
    (hFD : MDifferentiableAt I J F (D y)) (hD : MDifferentiableAt I I D y)
    (hGF : MDifferentiableAt J J G (F y)) (hF : MDifferentiableAt I J F y)
    (hcomm : F ∘ D = G ∘ F) :
    (mfderiv I J F (D y)).comp (mfderiv I I D y) =
      (mfderiv J J G (F y)).comp (mfderiv I J F y) :=
by
  rw [← mfderiv_comp y hFD hD, hcomm, mfderiv_comp y hGF hF]

theorem tensorPullback_commuting_deck
    (F : M → N) (D : M → M) (G : N → N)
    (g : ∀ z : N, TangentSpace J z →L[ℝ] TangentSpace J z →L[ℝ] ℝ)
    (y : M) (hpoint : F (D y) = G (F y))
    (hder : (mfderiv I J F (D y)).comp (mfderiv I I D y) =
      (mfderiv J J G (F y)).comp (mfderiv I J F y))
    (hg : ∀ a b : TangentSpace J (F y),
      g (G (F y)) (mfderiv J J G (F y) a) (mfderiv J J G (F y) b) = g (F y) a b)
    (u v : TangentSpace I y) :
    smoothTensorPullback I J F g (D y) (mfderiv I I D y u) (mfderiv I I D y v) =
      smoothTensorPullback I J F g y u v := by
  change g (F (D y))
    (((mfderiv I J F (D y)).comp (mfderiv I I D y)) u)
    (((mfderiv I J F (D y)).comp (mfderiv I I D y)) v) = _
  rw [hder, hpoint]
  exact hg (mfderiv I J F y u) (mfderiv I J F y v)
end AbstractNaturality
#print axioms mfderiv_comp_fixed
#print axioms mfderiv_commuting_square
#print axioms tensorPullback_commuting_deck
end KnotHolonomy.ContractRevision20261111.SourceMetricPullbackNaturality002
