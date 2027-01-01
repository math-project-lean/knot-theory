import KnotHolonomy.ContractRevision20261111.SourceMetricPullbackNaturality002
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261111.SourceMetricPullbackPointwise003
open SourceMetricPullbackNaturality002
variable {E H M E' H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace N] [ChartedSpace H' N]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')

theorem mfderiv_comp_fixed_apply (F : M → N) (D : M → M) (y : M)
    (hF : MDifferentiableAt I J F (D y)) (hD : MDifferentiableAt I I D y)
    (hFD : F ∘ D = F) (v : TangentSpace I y) :
    @Eq E' (mfderiv I J F (D y) (mfderiv I I D y v)) (mfderiv I J F y v) := by
  have h := mfderiv_comp_fixed I J F D y hF hD hFD
  exact congrArg (fun L => L v) h

theorem mfderiv_commuting_square_apply (F : M → N) (D : M → M) (G : N → N) (y : M)
    (hFD : MDifferentiableAt I J F (D y)) (hD : MDifferentiableAt I I D y)
    (hGF : MDifferentiableAt J J G (F y)) (hF : MDifferentiableAt I J F y)
    (hcomm : F ∘ D = G ∘ F) (v : TangentSpace I y) :
    @Eq E' (mfderiv I J F (D y) (mfderiv I I D y v))
      (mfderiv J J G (F y) (mfderiv I J F y v)) := by
  have h := mfderiv_commuting_square I J F D G y hFD hD hGF hF hcomm
  exact congrArg (fun L => L v) h

#print axioms mfderiv_comp_fixed_apply
#print axioms mfderiv_commuting_square_apply
end KnotHolonomy.ContractRevision20261111.SourceMetricPullbackPointwise003
