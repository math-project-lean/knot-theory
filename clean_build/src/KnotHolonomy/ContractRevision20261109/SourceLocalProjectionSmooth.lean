import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! A continuous map preserving a smooth projection is locally smooth
where that projection is an actual local diffeomorphism at its image. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceLocalProjectionSmooth
variable {E H M E' H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace N] [ChartedSpace H' N]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')

theorem smooth_of_projection_local_inverse
    (P : M → N) (D : M → M) (f : PartialDiffeomorph I J M N ∞) (z : M)
    (hD : ContinuousAt D z) (hsrc : D z ∈ f.source)
    (hP : P =ᶠ[𝓝 (D z)] f) (hPD : ∀ y, P (D y) = P y)
    (hPsmooth : ContMDiffAt I J ∞ P z) : ContMDiffAt I I ∞ D z := by
  have he : f (D z) = P z := (hP.eq_of_nhds).symm.trans (hPD z)
  have ht : P z ∈ f.target := he ▸ f.map_source hsrc
  have hi : ContMDiffAt J I ∞ f.symm (P z) :=
    (f.contMDiffOn_invFun _ ht).contMDiffAt (f.open_target.mem_nhds ht)
  have hs : ContMDiffAt I I ∞ (fun y => f.symm (P y)) z := hi.comp z hPsmooth
  apply hs.congr_of_eventuallyEq
  have h1 : ∀ᶠ y in 𝓝 z, D y ∈ f.source := hD (f.open_source.mem_nhds hsrc)
  have h2 : ∀ᶠ y in 𝓝 z, P (D y) = f (D y) := hP.comp_tendsto hD
  filter_upwards [h1,h2] with y hy hpy
  exact (f.left_inv hy).symm.trans (congrArg f.symm (hpy.symm.trans (hPD y)))

#print axioms smooth_of_projection_local_inverse
end KnotHolonomy.ContractRevision20261109.SourceLocalProjectionSmooth
