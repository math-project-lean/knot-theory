import KnotHolonomy.Dots.Development.SingularAnalysis.RegularCoverFiberInverse

/-! Exact tensor/color covariance of the actual inverse fibers and full native
fiber-orbit independence for test descent. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold Bundle
open scoped Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SphereIntegration ReferenceConnection SU2HilbertTrace SU2OneForm CompatibleCover

/-- Exact operator-valued deck law, derived from the actual native field lift. -/
theorem regularCoverFiberMap_deck (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (c : Circle) (hc : c^n=1)
    (x : nativeTubeSourceOpen K) (v : RealForm) :
    regularCoverFiberMap K n ell z₀ (nativeDeckRotation K c x) v =
      extendedDeckAction ell c (regularCoverFiberMap K n ell z₀ x v) := by
  let u : NativeField K := fun p => fiberReconstruct K (n : ℝ) z₀ p v
  have hf (y : nativeTubeSourceOpen K) :
      fieldCoordinates K (n : ℝ) z₀ u (nativeTubeCoveredParam K n y) = v :=
    fiberCoordinates_reconstruct K (by exact_mod_cast hn) z₀ _ v
  have h := regularCoverCoefficients_deck K n ell c hc u x
  rw [← regularCoverFiberMap_field K hn ell z₀ u (nativeDeckRotation K c x),
    ← regularCoverFiberMap_field K hn ell z₀ u x, hf, hf] at h
  exact h

/-- The actual inverse fiber cancels the full tangent-plus-color deck action. -/
theorem regularCoverFiberInverse_deck (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (c : Circle) (hc : c^n=1)
    (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ ≤ innerRadius K) (v : RealForm) :
    regularCoverFiberInverse K n ell z₀ (nativeDeckRotation K c x) (extendedDeckAction ell c v) =
      regularCoverFiberInverse K n ell z₀ x v := by
  have hy : ‖(nativeDeckRotation K c x).1.2‖ ≤ innerRadius K := by
    change ‖normalRotation c x.1.2‖ ≤ _
    rwa [normalRotation_norm]
  have he := regularCoverFiberMap_deck K hn ell z₀ c hc x
    (regularCoverFiberInverse K n ell z₀ x v)
  rw [regularCoverFiberInverse_right K hn ell z₀ x hx] at he
  rw [← he, regularCoverFiberInverse_left K hn ell z₀ (nativeDeckRotation K c x) hy]

/-- Every genuine native covered fiber is exactly one actual deck orbit. -/
theorem nativeTubeCoveredParam_fiber_iff (K : Representative) (n : ℕ)
    (x y : nativeTubeSourceOpen K) :
    nativeTubeCoveredParam K n y = nativeTubeCoveredParam K n x ↔
      ∃ c : Circle, c^n=1 ∧ y = nativeDeckRotation K c x := by
  constructor
  · intro he
    have hi := congrArg (tubeInverse K) he
    change tubeInverse K (nativeTubeParam K (nativeTubeSourceCover K n y)) =
      tubeInverse K (nativeTubeParam K (nativeTubeSourceCover K n x)) at hi
    rw [tubeInverse_nativeTubeParam,tubeInverse_nativeTubeParam] at hi
    have hfirst := congrArg Prod.fst hi
    have hnormal := congrArg Prod.snd hi
    obtain ⟨c,hc,hy⟩ := (coverMap_fiber_iff n x.property.2 y.1.2).mp hnormal
    refine ⟨c,hc,?_⟩
    apply Subtype.ext
    exact Prod.ext hfirst hy
  · rintro ⟨c,hc,rfl⟩
    exact nativeTubeCoveredParam_deck K n c hc x

/-- Full tensor/color equivariance of an actual punctured source coefficient field. -/
def NativeTensorDeckEquivariant (K : Representative) (n ell : ℕ)
    (F : nativeTubeSourceOpen K → RealForm) : Prop :=
  ∀ c : Circle, c^n=1 → ∀ x, F (nativeDeckRotation K c x) = extendedDeckAction ell c (F x)

/-- Sheet independence for literal physical descent, with the actual native
covered point and both tangent and SU2 factors retained. -/
theorem regularCoverFiberInverse_sheet_independent (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (F : nativeTubeSourceOpen K → RealForm)
    (hF : NativeTensorDeckEquivariant K n ell F)
    (x y : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ ≤ innerRadius K)
    (he : nativeTubeCoveredParam K n y = nativeTubeCoveredParam K n x) :
    regularCoverFiberInverse K n ell z₀ y (F y) = regularCoverFiberInverse K n ell z₀ x (F x) := by
  obtain ⟨c,hc,rfl⟩ := (nativeTubeCoveredParam_fiber_iff K n x y).mp he
  rw [hF c hc x, regularCoverFiberInverse_deck K hn ell z₀ c hc x hx]

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
