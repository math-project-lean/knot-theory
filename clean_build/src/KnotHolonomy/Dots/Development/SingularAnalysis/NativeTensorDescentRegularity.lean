import KnotHolonomy.Dots.Development.SingularAnalysis.NativeTensorDescent
import KnotHolonomy.Dots.Development.SingularAnalysis.NativeCoverLocalSections

/-! Genuine native smoothness of full equivariant compact test descent,
derived through actual local sheets and the compact support collar. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open SphereIntegration ReferenceConnection SU2HilbertTrace SU2OneForm CompatibleCover NormalCone

/-- The actual radius-preserving covered parameter lands in the stated native ball. -/
theorem nativeTubeCoveredParam_mem_ball (K : Representative) (n : ℕ) {R : ℝ}
    (hR : R ≤ tubeRadius K) (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ < R) :
    nativeTubeCoveredParam K n x ∈ complementTubeBall K R := by
  rw [mem_complementTubeBall_iff K hR]
  refine ⟨nativeTubeParam_mem_puncturedTube K (nativeTubeSourceCover K n x), ?_⟩
  change ‖(tubeInverse K (nativeTubeParam K (nativeTubeSourceCover K n x))).2‖ < R
  rw [tubeInverse_nativeTubeParam]
  change ‖coverMap n x.1.2‖ < R
  rwa [coverMap_norm]

/-- Compact descended support is contained in the actual covered image of the
source topological support. -/
theorem nativeTensorDescent_tsupport (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (F : nativeTubeSourceOpen K → RealForm) (hF : HasCompactSupport F) :
    tsupport (nativeTensorDescent K n ell z₀ F) ⊆ nativeTubeCoveredParam K n '' tsupport F :=
  closure_minimal ((nativeTensorDescent_support K hn ell z₀ F).trans
    (Set.image_mono (subset_tsupport F)))
    (hF.image (nativeTubeCoveredParam_contMDiff K n).continuous).isClosed

/-- Smoothness at each inner native point uses an actual smooth local sheet;
no global argument selector is treated as smooth. -/
theorem nativeTensorDescent_contMDiffAt_inner (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (F : nativeTubeSourceOpen K → RealForm)
    (hF : NativeTensorDeckEquivariant K n ell F)
    (hsm : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F)
    {p : Complement K} (hp : p ∈ complementTubeBall K (innerRadius K)) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ,RealForm) ∞ (nativeTensorDescent K n ell z₀ F) p := by
  have hi : innerRadius K ≤ tubeRadius K := ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K)).le
  have ht := (mem_complementTubeBall_iff K hi p).mp hp
  let x := nativeRegularCoverSection K n p ht.1
  obtain ⟨s,_,hs,hcov,hnorm⟩ := exists_native_smooth_cover_section K hn x
  have hx : nativeTubeCoveredParam K n x = p := nativeRegularCoverSection_covers K hn p ht.1
  rw [hx] at hs
  have hg : ContMDiffAt (𝓡 3) 𝓘(ℝ,RealForm) ∞
      (fun q => regularCoverFiberInverse K n ell z₀ (s q) (F (s q))) p :=
    ((regularCoverFiberInverse_contMDiff K hn ell z₀).contMDiffAt.comp p hs).clm_apply
      (hsm.contMDiffAt.comp p hs)
  apply hg.congr_of_eventuallyEq
  filter_upwards [(complementTubeBall_isOpen K hi).mem_nhds hp] with q hq
  have hqt := (mem_complementTubeBall_iff K hi q).mp hq
  have hr : ‖(s q).1.2‖ ≤ innerRadius K := by rw [hnorm q hqt.1]; exact hqt.2.le
  have he := nativeTensorDescent_sheet K hn ell z₀ F hF (s q) hr
  rwa [hcov q hqt.1] at he

/-- Genuine global native smoothness of an equivariant compact test supported
strictly within the actual inner tube. -/
theorem nativeTensorDescent_contMDiff (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (F : nativeTubeSourceOpen K → RealForm)
    (hF : NativeTensorDeckEquivariant K n ell F)
    (hsm : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F) (hc : HasCompactSupport F)
    (hs : tsupport F ⊆ {x : nativeTubeSourceOpen K | ‖x.1.2‖ < innerRadius K}) :
    ContMDiff (𝓡 3) 𝓘(ℝ,RealForm) ∞ (nativeTensorDescent K n ell z₀ F) := by
  intro p
  have hi : innerRadius K ≤ tubeRadius K := ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K)).le
  have hcimage := hc.image (nativeTubeCoveredParam_contMDiff K n).continuous
  by_cases hp : p ∈ nativeTubeCoveredParam K n '' tsupport F
  · obtain ⟨x,hx,rfl⟩ := hp
    exact nativeTensorDescent_contMDiffAt_inner K hn ell z₀ F hF hsm
      (nativeTubeCoveredParam_mem_ball K n hi x (hs hx))
  · apply (contMDiffAt_const (c := (0 : RealForm))).congr_of_eventuallyEq
    filter_upwards [hcimage.isClosed.isOpen_compl.mem_nhds hp] with q hq
    apply notMem_support.mp
    exact fun hh => hq ((nativeTensorDescent_tsupport K hn ell z₀ F hc) (subset_tsupport _ hh))

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
