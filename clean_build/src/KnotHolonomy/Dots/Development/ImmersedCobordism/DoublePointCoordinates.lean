import KnotHolonomy.Dots.Development.ImmersedCobordism.FullCollarPreimages

/-! # Literal two-sheet coordinates and the frozen actual crossing determinant -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

/-- The second literal oriented coordinate plane; it is not an assumed normal bundle. -/
def secondPlane : E2 →L[ℝ] E4 :=
  splitFour.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ E2 E2)

def secondProjection : E4 →L[ℝ] E2 :=
  (ContinuousLinearMap.snd ℝ E2 E2).comp splitFour.toContinuousLinearMap

@[simp] theorem splitFour_secondPlane (u : E2) : splitFour (secondPlane u) = (0, u) :=
  splitFour.apply_symm_apply (0, u)

@[simp] theorem secondProjection_secondPlane (u : E2) : secondProjection (secondPlane u) = u := by
  change (splitFour (secondPlane u)).2 = u
  rw [splitFour_secondPlane]

@[simp] theorem secondProjection_sourcePlane (u : E2) : secondProjection (sourcePlane u) = 0 := by
  change (splitFour (sourcePlane u)).2 = 0
  rw [splitFour_sourcePlane]

@[simp] theorem sourceProjection_secondPlane (u : E2) : sourceProjection (secondPlane u) = 0 := by
  change (splitFour (secondPlane u)).1 = 0
  rw [splitFour_secondPlane]

theorem secondPlane_coordinates (u : E2) : secondPlane u = WithLp.toLp 2 ![0, 0, u 0, u 1] := by
  apply splitFour.injective
  rw [splitFour_secondPlane]
  ext i <;> fin_cases i <;> rfl

theorem coordinate_planes_injective : Injective sourcePlane ∧ Injective secondPlane := by
  constructor
  · intro u v h
    have hh := congrArg sourceProjection h
    simpa only [sourceProjection_sourcePlane] using hh
  · intro u v h
    have hh := congrArg secondProjection h
    simpa only [secondProjection_secondPlane] using hh

/-- The two actual coordinate planes meet only at their shared zero. -/
theorem sourcePlane_eq_secondPlane_iff (u v : E2) :
    sourcePlane u = secondPlane v ↔ u = 0 ∧ v = 0 := by
  constructor
  · intro h
    have hu := congrArg sourceProjection h
    have hv := congrArg secondProjection h
    simpa only [sourceProjection_sourcePlane, sourceProjection_secondPlane,
      secondProjection_sourcePlane, secondProjection_secondPlane, eq_comm] using And.intro hu hv
  · rintro ⟨rfl, rfl⟩
    simp

/-- The actual differential completion dictated by both sheets simultaneously. -/
def doubleSheetDifferential (f : E2 → E4) (p q : E2) : E4 →L[ℝ] E4 :=
  (fderiv ℝ f p).comp sourceProjection + (fderiv ℝ f q).comp secondProjection

theorem doubleSheetDifferential_apply (f : E2 → E4) (p q : E2) (v : E4) :
    doubleSheetDifferential f p q v =
      fderiv ℝ f p (sourceProjection v) + fderiv ℝ f q (secondProjection v) := rfl

/-- Its standard matrix is literally the frozen ordered two-sheet matrix. -/
theorem doubleSheetDifferential_toMatrix (f : E2 → E4) (p q : E2) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (doubleSheetDifferential f p q).toLinearMap =
      doublePointMatrix f p q := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have hs0 : sourceProjection (b 0) = basis2 0 := by
    simp only [b, EuclideanSpace.basisFun_apply]
    ext i
    fin_cases i <;> rfl
  have hs1 : sourceProjection (b 1) = basis2 1 := by
    simp only [b, EuclideanSpace.basisFun_apply]
    ext i
    fin_cases i <;> rfl
  have hs2 : sourceProjection (b 2) = 0 := by
    simp only [b, EuclideanSpace.basisFun_apply]
    ext i
    fin_cases i <;> rfl
  have hs3 : sourceProjection (b 3) = 0 := by
    simp only [b, EuclideanSpace.basisFun_apply]
    ext i
    fin_cases i <;> rfl
  have ht0 : secondProjection (b 0) = 0 := by
    simp only [b, EuclideanSpace.basisFun_apply]
    ext i
    fin_cases i <;> rfl
  have ht1 : secondProjection (b 1) = 0 := by
    simp only [b, EuclideanSpace.basisFun_apply]
    ext i
    fin_cases i <;> rfl
  have ht2 : secondProjection (b 2) = basis2 0 := by
    simp only [b, EuclideanSpace.basisFun_apply]
    ext i
    fin_cases i <;> rfl
  have ht3 : secondProjection (b 3) = basis2 1 := by
    simp only [b, EuclideanSpace.basisFun_apply]
    ext i
    fin_cases i <;> rfl
  ext i j
  rw [LinearMap.toMatrix_apply]
  change (doubleSheetDifferential f p q (b j)) i = doublePointMatrix f p q i j
  rw [doubleSheetDifferential_apply]
  fin_cases j <;> simp [hs0, hs1, hs2, hs3, ht0, ht1, ht2, ht3, doublePointMatrix]

/-- The actual completion's determinant is exactly the original signed crossing determinant. -/
theorem doubleSheetDifferential_det (f : E2 → E4) (p q : E2) :
    LinearMap.det (doubleSheetDifferential f p q).toLinearMap = doublePointDeterminant f p q := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,
    doubleSheetDifferential_toMatrix]
  rfl

/-- Nonzero frozen determinant gives a genuine bijective ambient differential. -/
theorem doubleSheetDifferential_bijective (f : E2 → E4) (p q : E2)
    (h : doublePointDeterminant f p q ≠ 0) : Bijective (doubleSheetDifferential f p q) := by
  have hd : LinearMap.det (doubleSheetDifferential f p q).toLinearMap ≠ 0 := by
    rwa [doubleSheetDifferential_det]
  have hk : (doubleSheetDifferential f p q).toLinearMap.ker = ⊥ := by
    by_contra hn
    exact hd (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hn)
  have hi : Injective (doubleSheetDifferential f p q) := LinearMap.ker_eq_bot.mp hk
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩

end KnotHolonomy.Dots.Development.ImmersedCobordism
