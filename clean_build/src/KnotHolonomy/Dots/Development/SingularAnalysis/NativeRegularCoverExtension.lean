import KnotHolonomy.Dots.Development.SingularAnalysis.NativeRegularCoverCoefficients
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeTubeBound

/-! A concrete regular-cover smooth-extension condition on actual native 0+1
fields. Its physical bound and L2 value are proved; no self-adjointness is built in. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.SharedGeometry SphereIntegration ReferenceConnection SU2HilbertTrace SU2OneForm CompatibleCover

/-- The actual gauged covered Cartesian coefficients extend smoothly across
the full circle times normal axis. Integer compatibility n*q=ell is a separate
connection hypothesis when this geometric candidate is applied to a baseline. -/
def RegularCoverSmooth (K : Representative) (n ell : ℕ) (u : NativeField K) : Prop :=
  ∃ R : ℝ, 0 < R ∧ R ≤ innerRadius K ∧ ∃ F : Source → RealForm,
    ContMDiffOn sourceModel 𝓘(ℝ, RealForm) ∞ F {x : Source | ‖x.2‖ < R} ∧
    ∀ x : nativeTubeSourceOpen K, ‖x.1.2‖ < R →
      F (x : Source) = regularCoverCoefficients K n ell u x

/-- Smooth extension on the actual circle times disk gives a genuine uniform
physical bound on a positive smaller native tube, through the proved cover selector. -/
theorem regularCoverSmooth_tube_bound (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (u : NativeField K) (hu : RegularCoverSmooth K n ell u) :
    ∃ R : ℝ, 0 < R ∧ R ≤ tubeRadius K ∧ ∃ B : ℝ, 0 ≤ B ∧
      ∀ p ∈ complementTubeBall K R, ‖fieldCoordinates K (n : ℝ) z₀ u p‖ ≤ B := by
  obtain ⟨R,hR,hRi,F,hF,hmatch⟩ := hu
  have hhalf : R/2 < R := by linarith
  have hRt : R ≤ tubeRadius K := hRi.trans ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K)).le
  have hc : IsCompact ((Set.univ : Set Circle) ×ˢ Metric.closedBall (0 : E2) (R/2)) :=
    isCompact_univ.prod (isCompact_closedBall _ _)
  have hsub : ((Set.univ : Set Circle) ×ˢ Metric.closedBall (0 : E2) (R/2)) ⊆
      {x : Source | ‖x.2‖ < R} := by
    intro x hx
    exact (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx.2 : ‖x.2‖ ≤ R/2).trans_lt hhalf
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (hF.continuousOn.mono hsub)
  refine ⟨R/2, by positivity, (le_of_lt hhalf).trans hRt, max 0 C, le_max_left _ _, ?_⟩
  intro p hp
  obtain ⟨ht,hr⟩ := (mem_complementTubeBall_iff K ((le_of_lt hhalf).trans hRt) p).mp hp
  let x := nativeRegularCoverSection K n p ht
  have hx : ‖x.1.2‖ < R/2 := by simpa only [x, nativeRegularCoverSection_norm] using hr
  have hxR : ‖x.1.2‖ < R := hx.trans hhalf
  have hxC : (x : Source) ∈ (Set.univ : Set Circle) ×ˢ Metric.closedBall (0 : E2) (R/2) := by
    exact ⟨Set.mem_univ _, by simpa only [Metric.mem_closedBall, dist_zero_right] using hx.le⟩
  have hnrm := regularCoverCoefficients_norm K hn ell z₀ u x (hxR.le.trans hRi)
  rw [show nativeTubeCoveredParam K n x = p from nativeRegularCoverSection_covers K hn p ht] at hnrm
  rw [← hnrm, ← hmatch x hxR]
  exact (hC (x : Source) hxC).trans (le_max_right _ _)

/-- Genuine global physical boundedness is derived from regular-cover extension
and smoothness on the actual compact exterior. -/
theorem regularCoverSmooth_global_bound (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (u : SmoothExtended K)
    (hu : RegularCoverSmooth K n ell (smoothNativeField K u)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p, ‖fieldCoordinates K (n : ℝ) z₀ (smoothNativeField K u) p‖ ≤ B := by
  obtain ⟨R,hR,hRt,B,_,hB⟩ := regularCoverSmooth_tube_bound K hn ell z₀ _ hu
  exact smoothNativeField_global_bound K (by exact_mod_cast hn) z₀ u hR hRt B hB

/-- Actual value admission into fixed H follows from the finite native cone volume. -/
theorem regularCoverSmooth_memL2 (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (u : SmoothExtended K)
    (hu : RegularCoverSmooth K n ell (smoothNativeField K u)) :
    NativeMemL2 K (n : ℝ) z₀ (smoothNativeField K u) := by
  obtain ⟨R,hR,hRt,B,_,hB⟩ := regularCoverSmooth_tube_bound K hn ell z₀ _ hu
  exact smoothNativeField_memL2_of_tube_bound K (by exact_mod_cast Nat.pos_of_ne_zero hn)
    z₀ u hR hRt B hB

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
