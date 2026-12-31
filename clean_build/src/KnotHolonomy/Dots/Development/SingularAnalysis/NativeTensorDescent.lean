import KnotHolonomy.Dots.Development.SingularAnalysis.RegularCoverFiberDeck

/-! Literal full tensor/color descent into the existing native physical
coefficient carrier, with actual fiber independence and compact support. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SphereIntegration ReferenceConnection SU2HilbertTrace SU2OneForm CompatibleCover

/-- Choose a true sheet over the actual tube and undo the physical fiber map.
Outside the tube the coefficient field is defined to be zero. -/
def nativeTensorDescent (K : Representative) (n ell : ℕ) (z₀ : Circle)
    (F : nativeTubeSourceOpen K → RealForm) (p : Complement K) : RealForm := by
  classical
  exact if hp : p ∈ puncturedTube K then
    regularCoverFiberInverse K n ell z₀ (nativeRegularCoverSection K n p hp)
      (F (nativeRegularCoverSection K n p hp)) else 0

/-- Sheet independence gives the value on every actual inner covered point. -/
theorem nativeTensorDescent_sheet (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (F : nativeTubeSourceOpen K → RealForm)
    (hF : NativeTensorDeckEquivariant K n ell F) (x : nativeTubeSourceOpen K)
    (hx : ‖x.1.2‖ ≤ innerRadius K) :
    nativeTensorDescent K n ell z₀ F (nativeTubeCoveredParam K n x) =
      regularCoverFiberInverse K n ell z₀ x (F x) := by
  have hp : nativeTubeCoveredParam K n x ∈ puncturedTube K :=
    nativeTubeParam_mem_puncturedTube K (nativeTubeSourceCover K n x)
  simp only [nativeTensorDescent, dite_eq_left hp]
  exact regularCoverFiberInverse_sheet_independent K hn ell z₀ F hF x _ hx
    (nativeRegularCoverSection_covers K hn _ hp)

/-- The descended native coefficients lift back to the literal equivariant
source field on the genuine inner tube. -/
theorem nativeTensorDescent_lifts (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (F : nativeTubeSourceOpen K → RealForm)
    (hF : NativeTensorDeckEquivariant K n ell F) (x : nativeTubeSourceOpen K)
    (hx : ‖x.1.2‖ ≤ innerRadius K) :
    regularCoverFiberMap K n ell z₀ x
      (nativeTensorDescent K n ell z₀ F (nativeTubeCoveredParam K n x)) = F x := by
  rw [nativeTensorDescent_sheet K hn ell z₀ F hF x hx,
    regularCoverFiberInverse_right K hn ell z₀ x hx]

/-- Nonzero descended values come from actual nonzero source values over the
same original complement point. -/
theorem nativeTensorDescent_support (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (F : nativeTubeSourceOpen K → RealForm) :
    Function.support (nativeTensorDescent K n ell z₀ F) ⊆
      nativeTubeCoveredParam K n '' Function.support F := by
  intro p hp
  by_cases ht : p ∈ puncturedTube K
  · let x := nativeRegularCoverSection K n p ht
    refine ⟨x, ?_, nativeRegularCoverSection_covers K hn p ht⟩
    intro hz
    apply hp
    simp only [nativeTensorDescent, dite_eq_left ht]
    change regularCoverFiberInverse K n ell z₀ x (F x) = 0
    rw [hz,map_zero]
  · exact False.elim (hp (by simp [nativeTensorDescent,ht]))

/-- Genuine compact support descends through the continuous actual map. -/
theorem nativeTensorDescent_hasCompactSupport (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (F : nativeTubeSourceOpen K → RealForm) (hF : HasCompactSupport F) :
    HasCompactSupport (nativeTensorDescent K n ell z₀ F) :=
  HasCompactSupport.of_support_subset_isCompact
    (hF.image (nativeTubeCoveredParam_contMDiff K n).continuous)
    ((nativeTensorDescent_support K hn ell z₀ F).trans (Set.image_mono (subset_tsupport F)))

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
