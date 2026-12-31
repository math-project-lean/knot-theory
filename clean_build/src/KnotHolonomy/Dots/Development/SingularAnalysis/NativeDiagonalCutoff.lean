import KnotHolonomy.Dots.Development.SingularAnalysis.DiagonalAxisCutoff
import KnotHolonomy.Dots.Development.SphereIntegration.ComplementTubeBall

/-! Genuine global logarithmic diagonal cutoffs on the original complement.
The tube inverse is used only on its proved domain. A constant collar gives
smoothness across the tube edge; the true exterior is compact. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Metric Manifold
open scoped Manifold ContDiff
namespace KnotHolonomy.Dots.Development.SingularAnalysis.DiagonalCutoff
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open ReferenceConnection SphereIntegration

/-- Constant exterior extension of the actual normal-plane logarithmic cutoff. -/
def nativeCutoff (K : Representative) (L : ℝ) (p : Complement K) : ℝ := by
  classical
  exact if p ∈ puncturedTube K then planeCutoff L (tubeInverse K p).2 else 1

def nativeCutoffError (K : Representative) (L : ℝ) (p : Complement K) : ℝ := 1 - nativeCutoff K L p

theorem nativeCutoff_eq_tube (K : Representative) (L : ℝ) {p : Complement K}
    (hp : p ∈ puncturedTube K) : nativeCutoff K L p = planeCutoff L (tubeInverse K p).2 := by
  simp only [nativeCutoff, hp, ↓reduceIte]

theorem nativeCutoff_range (K : Representative) (L : ℝ) (p : Complement K) :
    0 ≤ nativeCutoff K L p ∧ nativeCutoff K L p ≤ 1 := by
  by_cases hp : p ∈ puncturedTube K
  · rw [nativeCutoff_eq_tube K L hp]; exact planeCutoff_range L _
  · simp [nativeCutoff, hp]

theorem nativeCutoff_eq_one_outside (K : Representative) {L : ℝ} (hL : 0 < L)
    (hR : Real.exp (-L) ≤ outerRadius K) {p : Complement K} (hp : p ∉ cutoffRegion K) :
    nativeCutoff K L p = 1 := by
  by_cases ht : p ∈ puncturedTube K
  · rw [nativeCutoff_eq_tube K L ht]
    apply planeCutoff_eq_one hL
    apply hR.trans
    by_contra h
    apply hp
    exact ⟨tubeInverse K p, (le_of_lt (lt_of_not_ge h)), tubeInverse_right_inv K ht⟩
  · simp [nativeCutoff, ht]

theorem nativeCutoff_tube_germ (K : Representative) (L : ℝ) {p : Complement K}
    (hp : p ∈ puncturedTube K) : nativeCutoff K L =ᶠ[𝓝 p]
      (fun q => planeCutoff L (tubeInverse K q).2) := by
  filter_upwards [(puncturedTube_isOpen K).mem_nhds hp] with q hq
  exact nativeCutoff_eq_tube K L hq

/-- Genuine global smoothness, with a proved constant collar across the tube edge. -/
theorem nativeCutoff_contMDiff (K : Representative) {L : ℝ} (hL : 0 < L)
    (hR : Real.exp (-L) ≤ outerRadius K) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (nativeCutoff K L) := by
  intro p
  by_cases hp : p ∈ puncturedTube K
  · have hs := ((planeCutoff_contDiff hL).contMDiff.comp contMDiff_snd).contMDiffAt.comp p
      (tubeInverse_contMDiffAt K hp)
    exact hs.congr_of_eventuallyEq (nativeCutoff_tube_germ K L hp)
  · have hc : p ∉ cutoffRegion K := fun h => hp (cutoffRegion_subset_puncturedTube K h)
    apply contMDiffAt_const.congr_of_eventuallyEq
    filter_upwards [(cutoffRegion_isClosed K).isOpen_compl.mem_nhds hc] with q hq
    exact nativeCutoff_eq_one_outside K hL hR hq

theorem nativeCutoffError_contMDiff (K : Representative) {L : ℝ} (hL : 0 < L)
    (hR : Real.exp (-L) ≤ outerRadius K) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (nativeCutoffError K L) :=
  contMDiff_const.sub (nativeCutoff_contMDiff K hL hR)

/-- The actual cutoff vanishes on a whole native tube around the removed knot. -/
theorem nativeCutoff_eq_zero_inner (K : Representative) {L : ℝ} (hL : 0 < L)
    (hR : Real.exp (-2 * L) ≤ tubeRadius K) {p : Complement K}
    (hp : p ∈ complementTubeBall K (Real.exp (-2 * L))) : nativeCutoff K L p = 0 := by
  obtain ⟨ht, hr⟩ := (mem_complementTubeBall_iff K hR p).mp hp
  rw [nativeCutoff_eq_tube K L ht]
  exact planeCutoff_eq_zero hL _ hr.le

/-- Compact support is in the actual open complement, justified by the genuine compact exterior. -/
theorem nativeCutoff_hasCompactSupport (K : Representative) {L : ℝ} (hL : 0 < L)
    (hR : Real.exp (-2 * L) ≤ tubeRadius K) : HasCompactSupport (nativeCutoff K L) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (complementTubeBall_compl_isCompact K (Real.exp_pos _) hR)
  intro p hp ht
  exact hp (nativeCutoff_eq_zero_inner K hL hR ht)

/-- Every actual complement point eventually lies on the plateau. -/
theorem nativeCutoff_eventually_one (K : Representative) (p : Complement K) :
    ∀ᶠ L : ℝ in atTop, nativeCutoff K L p = 1 := by
  by_cases hp : p ∈ puncturedTube K
  · filter_upwards [planeCutoff_eventually_one (tubeInverse_normal_ne_zero K hp)] with L hL
    rwa [nativeCutoff_eq_tube K L hp]
  · exact Eventually.of_forall (fun L => by simp [nativeCutoff, hp])

theorem nativeCutoffError_range (K : Representative) (L : ℝ) (p : Complement K) :
    0 ≤ nativeCutoffError K L p ∧ nativeCutoffError K L p ≤ 1 := by
  have h := nativeCutoff_range K L p
  constructor <;> dsimp [nativeCutoffError] <;> linarith

end KnotHolonomy.Dots.Development.SingularAnalysis.DiagonalCutoff
