import KnotHolonomy.Dots.Development.ImmersedCobordism.SignedSiteNormalization
import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupLiftEmbeddings
import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupAttachmentDiffeomorphism

/-! # Signed source lifts and their actual sheet-map squares

At a negative original double point, the second lift uses conj u. This keeps
the original oriented source parameter u in the commuting map square.
-/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal ComplexConjugate
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

/-- Source-coordinate correction corresponding to the ambient second-plane reflection. -/
def siteSecondParameter {d : ImmersedDisk K} {y : ActualDoublePoint d} (_s : DoublePointSite d y) :
    ℂ ≃L[ℝ] ℂ := by
  classical
  exact if y.val ∈ negativeDoubleImages d.map then Complex.conjCLE else ContinuousLinearEquiv.refl ℝ ℂ

@[simp] theorem siteSecondParameter_involutive {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (u : ℂ) : siteSecondParameter s (siteSecondParameter s u) = u := by
  classical
  by_cases h : y.val ∈ negativeDoubleImages d.map <;> simp [siteSecondParameter, h]

theorem siteNormalizer_complexFour {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (z : ℂ × ℂ) :
    siteNormalizer s (complexFour z) = complexFour (z.1, siteSecondParameter s z.2) := by
  classical
  by_cases h : y.val ∈ negativeDoubleImages d.map <;>
    simp [siteNormalizer, siteSecondParameter, h]

/-- The first source lift stays exactly as originally constructed. -/
def normalizedFirstAxisLift {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (_s : DoublePointSite d y) : ℂ → LocalBlowup := firstAxisLift

/-- Only the second lift is conjugated, precisely at a negative original site. -/
def normalizedSecondAxisLift {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) : ℂ → LocalBlowup := fun u => secondAxisLift (siteSecondParameter s u)

theorem normalizedSecondAxisLift_negative {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (hn : y.val ∈ negativeDoubleImages d.map) (u : ℂ) :
    normalizedSecondAxisLift s u = secondAxisLift (conj u) := by
  simp [normalizedSecondAxisLift, siteSecondParameter, hn]

theorem normalizedSecondAxisLift_positive {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (hp : y.val ∈ positiveDoubleImages d.map) (u : ℂ) :
    normalizedSecondAxisLift s u = secondAxisLift u := by
  have hn : y.val ∉ negativeDoubleImages d.map := fun hn =>
    Set.disjoint_left.mp (signedDoubleImages_disjoint d) hp hn
  simp [normalizedSecondAxisLift, siteSecondParameter, hn]

def normalizedSiteBlowdown {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) : LocalBlowup → E4 := fun x => normalizedSiteChart s (realBlowdown x)

theorem normalizedSiteBlowdown_smooth {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, E4) ∞ (normalizedSiteBlowdown s) :=
  (normalizedSiteChart_smooth s).contMDiff.comp realBlowdown_smooth

/-- First actual square, with the original source parameter on the right. -/
theorem normalizedSiteBlowdown_first_sheet {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (u : ℂ) :
    normalizedSiteBlowdown s (normalizedFirstAxisLift s u) =
      d.map (s.first + Complex.orthonormalBasisOneI.repr u) := by
  change s.chart (siteNormalizer s (complexFour (localBlowdown (firstAxisLift u)))) = _
  rw [localBlowdown_firstAxisLift, siteNormalizer_complexFour, map_zero,
    complexFour_first_axis, s.first_plane]

/-- Second actual square. Conjugation on both ambient and lift sides cancels,
so the original second disk-sheet orientation is recorded without changing d. -/
theorem normalizedSiteBlowdown_second_sheet {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (u : ℂ) :
    normalizedSiteBlowdown s (normalizedSecondAxisLift s u) =
      d.map (s.second + Complex.orthonormalBasisOneI.repr u) := by
  change s.chart (siteNormalizer s (complexFour (localBlowdown
    (secondAxisLift (siteSecondParameter s u))))) = _
  rw [localBlowdown_secondAxisLift, siteNormalizer_complexFour, siteSecondParameter_involutive,
    complexFour_second_axis, s.second_plane]

theorem normalizedFirstAxisLift_smooth {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (normalizedFirstAxisLift s) := firstAxisLift_smooth

theorem normalizedSecondAxisLift_smooth {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (normalizedSecondAxisLift s) :=
  secondAxisLift_smooth.comp (siteSecondParameter s).contDiff.contMDiff

theorem normalizedSecondAxisLift_isClosedEmbedding {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) : IsClosedEmbedding (normalizedSecondAxisLift s) :=
  secondAxisLift_isClosedEmbedding.comp (siteSecondParameter s).toHomeomorph.isClosedEmbedding

theorem normalizedAxisLift_ranges_disjoint {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) :
    Disjoint (range (normalizedFirstAxisLift s)) (range (normalizedSecondAxisLift s)) :=
  axisLift_ranges_disjoint.mono (fun _ hx => hx) (by rintro x ⟨u, rfl⟩; exact ⟨_, rfl⟩)

theorem normalizedSecondAxisLift_mem_exceptional_iff {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (u : ℂ) : normalizedSecondAxisLift s u ∈ exceptionalFiber ↔ u = 0 := by
  rw [normalizedSecondAxisLift, secondAxisLift_mem_exceptional_iff]
  exact (siteSecondParameter s).map_eq_zero_iff

end KnotHolonomy.Dots.Development.ImmersedCobordism
