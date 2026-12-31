import KnotHolonomy.Dots.Development.SingularAnalysis.RegularCoverFiberDeck
import KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCoverLocalSheets

/-! Actual smooth local sections of the covered map into the original knot
complement. Every local section takes values in the genuine punctured source. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.SharedGeometry
open SphereIntegration ReferenceConnection CompatibleCover NormalCone

/-- A normal sheet is combined with the genuine inverse tube coordinates; the
fallback is used only outside the actual tube. -/
def nativeLocalCoverSection (K : Representative) (x : nativeTubeSourceOpen K)
    (s : E2 → E2) (hs : ∀ z, ‖s z‖ = ‖z‖) (p : Complement K) : nativeTubeSourceOpen K :=
  by
    classical
    exact
      if hp : p ∈ puncturedTube K then
        ⟨((tubeInverse K p).1,s (tubeInverse K p).2), by
          constructor
          · change ‖s (tubeInverse K p).2‖ < tubeRadius K
            rw [hs]
            exact tubeInverse_mem_domain K hp
          · intro he
            change s (tubeInverse K p).2 = 0 at he
            have hz := hs (tubeInverse K p).2
            rw [he,norm_zero] at hz
            exact tubeInverse_normal_ne_zero K hp (norm_eq_zero.mp hz.symm)⟩
      else x

theorem nativeLocalCoverSection_apply (K : Representative) (x : nativeTubeSourceOpen K)
    (s : E2 → E2) (hs : ∀ z, ‖s z‖ = ‖z‖) {p : Complement K} (hp : p ∈ puncturedTube K) :
    (nativeLocalCoverSection K x s hs p : Source) = ((tubeInverse K p).1,s (tubeInverse K p).2) := by
  simp [nativeLocalCoverSection,hp]

/-- The section is a literal right inverse on the true tube whenever the
normal sheet is a literal right inverse off the normal origin. -/
theorem nativeLocalCoverSection_covers (K : Representative) (n : ℕ) (x : nativeTubeSourceOpen K)
    (s : E2 → E2) (hs : ∀ z, ‖s z‖ = ‖z‖)
    (hc : ∀ z : E2, z ≠ 0 → coverMap n (s z) = z)
    {p : Complement K} (hp : p ∈ puncturedTube K) :
    nativeTubeCoveredParam K n (nativeLocalCoverSection K x s hs p) = p := by
  have he : nativeTubeSourceCover K n (nativeLocalCoverSection K x s hs p) =
      nativeTubeSourceOfPoint K p hp := by
    apply Subtype.ext
    change tubeSourceCover n (nativeLocalCoverSection K x s hs p : Source) = tubeInverse K p
    rw [nativeLocalCoverSection_apply K x s hs hp]
    apply Prod.ext
    · rfl
    · exact hc _ (tubeInverse_normal_ne_zero K hp)
  change nativeTubeParam K (nativeTubeSourceCover K n (nativeLocalCoverSection K x s hs p)) = p
  rw [he,nativeTubeParam_sourceOfPoint]

/-- Genuine local smoothness on the actual complement is proved through the
open inclusion and the real smooth normal sheet. -/
theorem nativeLocalCoverSection_contMDiffAt (K : Representative) (x : nativeTubeSourceOpen K)
    (s : E2 → E2) (hs : ∀ z, ‖s z‖ = ‖z‖) {p : Complement K} (hp : p ∈ puncturedTube K)
    (hsm : ContDiffAt ℝ ∞ s (tubeInverse K p).2) :
    ContMDiffAt (𝓡 3) sourceModel ∞ (nativeLocalCoverSection K x s hs) p := by
  apply (ContMDiffAt.subtypeVal_comp_iff (nativeTubeSourceOpen K) _ p).mp
  have ht := tubeInverse_contMDiffAt K hp
  have hbase : ContMDiffAt (𝓡 3) sourceModel ∞
      (fun y => ((tubeInverse K y).1,s (tubeInverse K y).2)) p :=
    ht.fst.prodMk (hsm.contMDiffAt.comp p ht.snd)
  apply hbase.congr_of_eventuallyEq
  filter_upwards [(puncturedTube_isOpen K).mem_nhds hp] with y hy
  exact nativeLocalCoverSection_apply K x s hs hy

/-- A genuine smooth local right inverse passes through every actual covered
point, retaining the true longitudinal coordinate and exact radius. -/
theorem exists_native_smooth_cover_section (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (x : nativeTubeSourceOpen K) :
    ∃ s : Complement K → nativeTubeSourceOpen K,
      s (nativeTubeCoveredParam K n x) = x ∧
      ContMDiffAt (𝓡 3) sourceModel ∞ s (nativeTubeCoveredParam K n x) ∧
      (∀ p : Complement K, p ∈ puncturedTube K → nativeTubeCoveredParam K n (s p) = p) ∧
      (∀ p : Complement K, p ∈ puncturedTube K → ‖(s p).1.2‖ = ‖(tubeInverse K p).2‖) := by
  obtain ⟨s,hcenter,hsm,hcover,hnorm⟩ := exists_smooth_cover_section hn x.property.2
  have hp : nativeTubeCoveredParam K n x ∈ puncturedTube K :=
    nativeTubeParam_mem_puncturedTube K (nativeTubeSourceCover K n x)
  have hi : tubeInverse K (nativeTubeCoveredParam K n x) = tubeSourceCover n (x : Source) :=
    tubeInverse_nativeTubeParam K (nativeTubeSourceCover K n x)
  refine ⟨nativeLocalCoverSection K x s hnorm, ?_, ?_,
    fun p hp => nativeLocalCoverSection_covers K n x s hnorm hcover hp, ?_⟩
  · apply Subtype.ext
    rw [nativeLocalCoverSection_apply K x s hnorm hp,hi]
    apply Prod.ext
    · rfl
    · exact hcenter
  · apply nativeLocalCoverSection_contMDiffAt K x s hnorm hp
    rw [hi]
    exact hsm
  · intro p hp
    have he := nativeLocalCoverSection_apply K x s hnorm hp
    simpa only [he] using hnorm (tubeInverse K p).2

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
