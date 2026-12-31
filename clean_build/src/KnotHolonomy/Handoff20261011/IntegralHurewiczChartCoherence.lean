import KnotHolonomy.Handoff20261011.IntegralHurewiczSphereLocalization
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalCompactHomology

/-!
# Actual relative-chart coherence of a global integral class

The original chart/excision maps and the original closed-ball translation
homotopy show that one global singular class has constant normalized local
coordinates on every actual chart with full vector-space target. The proof
uses an explicit ball containing the two chart points. No coherent orientation
or locally constant coordinate is assumed.
-/
noncomputable section
open CategoryTheory ContinuousMap Set Metric
open scoped Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.Handoff20261011.IntegralHurewiczChartCoherence
open DifferentialGeometry.Topology
universe u
variable {X E : Type u} [TopologicalSpace X] [T2Space X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

theorem subsetComplementPoint_mapsToZ (K : Set X) (x : X) (hx : x ∈ K) :
    MapsTo (ContinuousMap.id X) Kᶜ ({x}ᶜ : Set X) := by
  intro y hy he
  change y = x at he
  exact hy (he.symm ▸ hx)

/-- Literal restriction of the original absolute-to-relative class. -/
theorem absoluteClass_point_restrictionZ (n : ℕ) (K : Set X) (x : X) (hx : x ∈ K)
    (a : integralSingularHomology n X) :
    integralRelativeHomologyMap n (ContinuousMap.id X) (subsetComplementPoint_mapsToZ K x hx)
      (integralAbsoluteToRelative n Kᶜ a) = integralAbsoluteToRelative n ({x}ᶜ : Set X) a := by
  have h := LinearMap.congr_fun
    (integralAbsoluteToRelative_natural n (ContinuousMap.id X)
      (subsetComplementPoint_mapsToZ K x hx)) a
  rw [integralSingularHomologyMap_id] at h
  exact h.symm

/-- The actual chart image of the same original local class. -/
def chartLocalImageZ (n : ℕ) (e : OpenPartialHomeomorph X E) (x : X) (hx : x ∈ e.source)
    (a : integralSingularHomology n X) : integralLocalHomology n (e x) :=
  (integralLocalHomologyOpenPartialHomeomorphIso n e x hx).hom.hom
    (integralAbsoluteToRelative n ({x}ᶜ : Set X) a)

theorem chartCenterTranslation_mapsToZ (c y : E) :
    MapsTo (Homeomorph.addRight (c - y)) ({y}ᶜ : Set E) ({c}ᶜ : Set E) := by
  intro z hz he
  apply hz
  apply (Homeomorph.addRight (c - y)).injective
  have hy : Homeomorph.addRight (c - y) y = c := by
    change y + (c - y) = c
    abel
  exact he.trans hy.symm

theorem chartBallInverse_subset_sourceZ (e : OpenPartialHomeomorph X E)
    (c : E) (r : ℝ) (hball : closedBall c r ⊆ e.target) :
    e.symm '' closedBall c r ⊆ e.source := by
  rintro x ⟨y, hy, rfl⟩
  exact e.map_target (hball hy)

theorem chartBallInverse_memZ (e : OpenPartialHomeomorph X E)
    (c : E) (r : ℝ) (hball : closedBall c r ⊆ e.target)
    (x : X) (hx : x ∈ e.symm '' closedBall c r) : e x ∈ closedBall c r := by
  rcases hx with ⟨y, hy, rfl⟩
  simpa only [e.right_inv (hball hy)] using hy

/-- Coherence on an actual compact chart ball follows from the original relative square and translation. -/
theorem chartLocalImageZ_translation_on_ball (n : ℕ) (e : OpenPartialHomeomorph X E)
    (p : X) (hp : p ∈ e.source) (r : ℝ) (hr : 0 ≤ r)
    (hball : closedBall (e p) r ⊆ e.target)
    (x : X) (hx : x ∈ e.symm '' closedBall (e p) r)
    (a : integralSingularHomology n X) :
    integralRelativeHomologyMap n (toContinuousMap (Homeomorph.addRight (e p - e x)))
      (chartCenterTranslation_mapsToZ (e p) (e x))
      (chartLocalImageZ n e x (chartBallInverse_subset_sourceZ e (e p) r hball hx) a) =
        chartLocalImageZ n e p hp a := by
  let K := e.symm '' closedBall (e p) r
  let C := integralRelativeHomologyOpenPartialHomeomorphIso n e (closedBall (e p) r)
    (isCompact_closedBall (e p) r) hball
  let b := C.hom.hom (integralAbsoluteToRelative n Kᶜ a)
  have hK : K ⊆ e.source := chartBallInverse_subset_sourceZ e (e p) r hball
  have H (y : X) (hy : y ∈ K) :
      chartLocalImageZ n e y (hK hy) a =
        integralRelativeHomologyMap n (ContinuousMap.id E)
          (subsetComplementPoint_mapsToZ (closedBall (e p) r) (e y)
            (chartBallInverse_memZ e (e p) r hball y hy)) b := by
    have hs := LinearMap.congr_fun
      (integralRelativeHomologyOpenPartialHomeomorphIso_local_restriction n e
        (closedBall (e p) r) (isCompact_closedBall (e p) r) hball y hy)
      (integralAbsoluteToRelative n Kᶜ a)
    change (integralLocalHomologyOpenPartialHomeomorphIso n e y (hK hy)).hom.hom
      (integralRelativeHomologyMap n (ContinuousMap.id X)
        (subsetComplementPoint_mapsToZ K y hy) (integralAbsoluteToRelative n Kᶜ a)) = _ at hs
    rw [absoluteClass_point_restrictionZ n K y hy a] at hs
    exact hs
  have hpK : p ∈ K := ⟨e p, mem_closedBall_self hr, e.left_inv hp⟩
  rw [H x hx, H p hpK]
  exact LinearMap.congr_fun
    (integralRelativeHomologyMap_closedBall_translation n (e p) r (e x)
      (chartBallInverse_memZ e (e p) r hball x hx)) b

/-- On a chart with full vector-space target, the actual local values are related by the literal translation. -/
theorem chartLocalImageZ_translation (n : ℕ) (e : OpenPartialHomeomorph X E)
    (htarget : e.target = univ) (p x : X) (hp : p ∈ e.source) (hx : x ∈ e.source)
    (a : integralSingularHomology n X) :
    integralRelativeHomologyMap n (toContinuousMap (Homeomorph.addRight (e p - e x)))
      (chartCenterTranslation_mapsToZ (e p) (e x)) (chartLocalImageZ n e x hx a) =
        chartLocalImageZ n e p hp a := by
  let r := dist (e x) (e p)
  have hball : closedBall (e p) r ⊆ e.target := by rw [htarget]; exact subset_univ _
  have hxK : x ∈ e.symm '' closedBall (e p) r :=
    ⟨e x, mem_closedBall.mpr (le_refl r), e.left_inv hx⟩
  exact chartLocalImageZ_translation_on_ball n e p hp r dist_nonneg hball x hxK a

theorem chartZeroTranslation_mapsToZ (c : E) :
    MapsTo (Homeomorph.subRight c) ({c}ᶜ : Set E) ({0}ᶜ : Set E) :=
  fun _ hz => sub_ne_zero.mpr hz

/-- Original chart coordinates, normalized to the original local group at zero. -/
def chartZeroImageZ (n : ℕ) (e : OpenPartialHomeomorph X E) (x : X) (hx : x ∈ e.source)
    (a : integralSingularHomology n X) : integralLocalHomology n (0 : E) :=
  integralRelativeHomologyMap n (toContinuousMap (Homeomorph.subRight (e x)))
    (chartZeroTranslation_mapsToZ (e x)) (chartLocalImageZ n e x hx a)

/-- The exact normalized native chart class is constant, proved without a coherence premise. -/
theorem chartZeroImageZ_constant (n : ℕ) (e : OpenPartialHomeomorph X E)
    (htarget : e.target = univ) (p x : X) (hp : p ∈ e.source) (hx : x ∈ e.source)
    (a : integralSingularHomology n X) : chartZeroImageZ n e x hx a = chartZeroImageZ n e p hp a := by
  have ht := chartLocalImageZ_translation n e htarget p x hp hx a
  have h := congrArg (integralRelativeHomologyMap n (toContinuousMap (Homeomorph.subRight (e p)))
    (chartZeroTranslation_mapsToZ (e p))) ht
  have hmaps : (toContinuousMap (Homeomorph.subRight (e p))).comp
      (toContinuousMap (Homeomorph.addRight (e p - e x))) =
      toContinuousMap (Homeomorph.subRight (e x)) := by
    ext z
    change z + (e p - e x) - e p = z - e x
    abel
  change ((integralRelativeHomologyMap n (toContinuousMap (Homeomorph.subRight (e p)))
      (chartZeroTranslation_mapsToZ (e p))).comp
      (integralRelativeHomologyMap n (toContinuousMap (Homeomorph.addRight (e p - e x)))
        (chartCenterTranslation_mapsToZ (e p) (e x)))) (chartLocalImageZ n e x hx a) = _ at h
  rw [← integralRelativeHomologyMap_comp] at h
  simpa only [hmaps, chartZeroImageZ] using h

end KnotHolonomy.Handoff20261011.IntegralHurewiczChartCoherence
