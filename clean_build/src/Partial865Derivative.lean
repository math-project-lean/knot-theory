import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

open scoped Manifold ContDiff
set_option autoImplicit false

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

universe uE uF uH uK uM uN

/-- A smooth partial diffeomorphism has injective manifold derivative at a
point of its open source. The two original outgoing 870 callers use this
with the identical mixed Euclidean/half-space models and true chart composition. -/
theorem partial865_derivative_injective
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Type uH} [TopologicalSpace H] {K : Type uK} [TopologicalSpace K]
    {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
    {N : Type uN} [TopologicalSpace N] [ChartedSpace K N]
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K)
    (e : PartialDiffeomorph I J M N ∞) (x : M) (hx : x ∈ e.source) :
    Function.Injective (mfderiv I J (e : M → N) x) := by
  let q := e.toOpenPartialHomeomorph
  have hq : OpenPartialHomeomorph.MDifferentiable I J q := by
    constructor
    · change MDifferentiableOn I J (e : M → N) e.source
      exact e.contMDiffOn_toFun.mdifferentiableOn (by simp)
    · change MDifferentiableOn J I e.invFun e.target
      exact e.contMDiffOn_invFun.mdifferentiableOn (by simp)
  have hxq : x ∈ q.source := hx
  exact hq.mfderiv_injective hxq

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

#check @KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.partial865_derivative_injective
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.partial865_derivative_injective
