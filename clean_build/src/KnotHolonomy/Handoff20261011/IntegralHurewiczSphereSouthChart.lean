import KnotHolonomy.Handoff20261011.IntegralHurewiczSphereHalfTurn

/-!
# The same positive class and actual outward frame in the transported south chart

The south chart is the original north chart precomposed with the literal
determinant-one half-turn. Its local homology map is compared with the original
relative map. Its inverse is the actual half-turn of the original inverse,
and its derivative frame has the same positive determinant in the same E3.
-/
noncomputable section
open CategoryTheory ContinuousMap Metric Set Module
open scoped Topology InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.Handoff20261011.IntegralHurewiczSphereSouthChart
open DifferentialGeometry.Topology
open IntegralHurewiczChartCoherence IntegralHurewiczSphereEquator
open IntegralHurewiczSphereLocalOrientation IntegralHurewiczSphereChartOrientation
open IntegralHurewiczSphereChartCoherence IntegralHurewiczSphereHalfTurn
open TargetLinkingGaussMap (E3 Sphere2)

/-- The exact original north chart after the actual orientation-preserving half-turn. -/
def southStereographicZ : OpenPartialHomeomorph Sphere2 NorthEquatorPlaneZ :=
  sphereHalfTurnZ.toOpenPartialHomeomorph.trans northStereographicZ

@[simp] theorem southStereographicZ_apply (x : Sphere2) :
    southStereographicZ x = northStereographicZ (sphereHalfTurnZ x) := rfl

@[simp] theorem southStereographicZ_source : southStereographicZ.source = NorthComplementZ := by
  ext x
  change (x ∈ (univ : Set Sphere2) ∧ sphereHalfTurnZ x ≠ -standardNorthPoleZ) ↔
    x ≠ standardNorthPoleZ
  rw [← sphereHalfTurnZ_north]
  simp only [mem_univ, true_and, sphereHalfTurnZ.injective.ne_iff]

@[simp] theorem southStereographicZ_target : southStereographicZ.target = univ := by
  change northStereographicZ.target ∩ northStereographicZ.symm ⁻¹' (univ : Set Sphere2) = univ
  simp

@[simp] theorem southStereographicZ_south : southStereographicZ (-standardNorthPoleZ) = 0 := by
  rw [southStereographicZ_apply, sphereHalfTurnZ_south, northStereographicZ_north]

/-- Even when written as a global partial chart, the map is the native relative map. -/
theorem sphereHalfTurnZ_localChartMap (n : ℕ) (x : Sphere2) :
    (integralLocalHomologyOpenPartialHomeomorphIso n sphereHalfTurnZ.toOpenPartialHomeomorph
      x (mem_univ x)).hom.hom =
      integralRelativeHomologyMap n (toContinuousMap sphereHalfTurnZ)
        (sphereHalfTurnZ_mapsTo_pointComplement x) := by
  let J := integralLocalHomologyNeighborhoodIso n x univ isOpen_univ (mem_univ x)
  have hc :
      (integralLocalHomologyOpenPartialHomeomorphIso n sphereHalfTurnZ.toOpenPartialHomeomorph
        x (mem_univ x)).hom.hom.comp J.hom.hom =
      (integralRelativeHomologyMap n (toContinuousMap sphereHalfTurnZ)
        (sphereHalfTurnZ_mapsTo_pointComplement x)).comp J.hom.hom := by
    rw [integralLocalHomologyOpenPartialHomeomorphIso_comp_neighborhood
      n sphereHalfTurnZ.toOpenPartialHomeomorph x univ isOpen_univ (mem_univ x) Subset.rfl]
    change integralRelativeHomologyMap n _ _ =
      (integralRelativeHomologyMap n _ _).comp (integralRelativeHomologyMap n _ _)
    rw [← integralRelativeHomologyMap_comp]
    rfl
  apply LinearMap.ext
  intro z
  have hz : J.hom.hom (J.inv.hom z) = z :=
    congrArg (fun f => f.hom z) J.inv_hom_id
  have h := LinearMap.congr_fun hc (J.inv.hom z)
  change (integralLocalHomologyOpenPartialHomeomorphIso n sphereHalfTurnZ.toOpenPartialHomeomorph
      x (mem_univ x)).hom.hom (J.hom.hom (J.inv.hom z)) =
    integralRelativeHomologyMap n (toContinuousMap sphereHalfTurnZ)
      (sphereHalfTurnZ_mapsTo_pointComplement x) (J.hom.hom (J.inv.hom z)) at h
  rw [hz] at h
  exact h

/-- Literal chart composition commutes with localization of every native global H2 class. -/
theorem southChartLocalImageZ_eq_north (x : Sphere2) (hx : x ∈ southStereographicZ.source)
    (a : integralSingularHomology 2 Sphere2) :
    chartLocalImageZ 2 southStereographicZ x hx a =
      chartLocalImageZ 2 northStereographicZ (sphereHalfTurnZ x) hx.2 a := by
  unfold chartLocalImageZ southStereographicZ
  rw [integralLocalHomologyOpenPartialHomeomorphIso_trans
    2 sphereHalfTurnZ.toOpenPartialHomeomorph northStereographicZ x (mem_univ x) hx.2]
  simp only [Iso.trans_hom, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [sphereHalfTurnZ_localChartMap]
  have hn := LinearMap.congr_fun
    (integralAbsoluteToRelative_natural 2 (toContinuousMap sphereHalfTurnZ)
      (sphereHalfTurnZ_mapsTo_pointComplement x)) a
  rw [LinearMap.comp_apply, LinearMap.comp_apply, sphereHalfTurnZ_H2] at hn
  exact congrArg
    (integralLocalHomologyOpenPartialHomeomorphIso 2 northStereographicZ
      (sphereHalfTurnZ x) hx.2).hom.hom hn.symm

/-- Normalization uses the identical original plane value on both sides of the actual square. -/
theorem southChartZeroImageZ_eq_north (x : Sphere2) (hx : x ∈ southStereographicZ.source)
    (a : integralSingularHomology 2 Sphere2) :
    chartZeroImageZ 2 southStereographicZ x hx a =
      chartZeroImageZ 2 northStereographicZ (sphereHalfTurnZ x) hx.2 a := by
  unfold chartZeroImageZ
  rw [southChartLocalImageZ_eq_north]
  rfl

/-- The same fixed equatorial class is the independently positive class throughout the south chart. -/
theorem southChartZeroImageZ_generator_positive (x : Sphere2)
    (hx : x ∈ southStereographicZ.source) :
    chartZeroImageZ 2 southStereographicZ x hx sphere2EquatorGeneratorZ = northPlanePositiveLocalZ := by
  rw [southChartZeroImageZ_eq_north]
  exact northChartZeroImageZ_generator_positive (sphereHalfTurnZ x) hx.2

/-- The actual inverse chart in the unchanged ambient Euclidean space. -/
def southChartInverseE3Z (w : NorthEquatorPlaneZ) : E3 :=
  halfTurnE3Z (northChartInverseE3Z w)

theorem southStereographicZ_inverse_coe (w : NorthEquatorPlaneZ) :
    ((southStereographicZ.symm w : Sphere2) : E3) = southChartInverseE3Z w := rfl

theorem southChartInverseE3Z_at_chart (x : Sphere2) (hx : x ∈ southStereographicZ.source) :
    southChartInverseE3Z (southStereographicZ x) = (x : E3) := by
  change halfTurnE3Z (northChartInverseE3Z (northStereographicZ (sphereHalfTurnZ x))) = _
  rw [northChartInverseE3Z_at_chart (sphereHalfTurnZ x) hx.2]
  exact halfTurnE3Z_involutive (x : E3)

/-- The derivative is the original derivative followed by the same fixed ambient half-turn. -/
def southChartDerivativeZ (w : NorthEquatorPlaneZ) : NorthEquatorPlaneZ →L[ℝ] E3 :=
  halfTurnE3Z.toContinuousLinearEquiv.toContinuousLinearMap.comp (northChartDerivativeZ w)

theorem southChartInverseE3Z_hasFDerivAt_everywhere (w : NorthEquatorPlaneZ) :
    HasFDerivAt southChartInverseE3Z (southChartDerivativeZ w) w :=
  halfTurnE3Z.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp w
    (northChartInverseE3Z_hasFDerivAt_everywhere w)

/-- Actual outward position and actual inverse derivatives in the fixed `e0,e1` order. -/
def southInverseOutwardFrameZ (w : NorthEquatorPlaneZ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![fun i => southChartInverseE3Z w i,
    fun i => fderiv ℝ southChartInverseE3Z w (northEquatorVectorZ 0) i,
    fun i => fderiv ℝ southChartInverseE3Z w (northEquatorVectorZ 1) i]

theorem southInverseOutwardFrameZ_det_eq_north (w : NorthEquatorPlaneZ) :
    (southInverseOutwardFrameZ w).det = (northInverseOutwardFrameZ w).det := by
  unfold southInverseOutwardFrameZ northInverseOutwardFrameZ
  rw [(southChartInverseE3Z_hasFDerivAt_everywhere w).fderiv,
    (northChartInverseE3Z_hasFDerivAt_everywhere w).fderiv]
  simp [Matrix.det_fin_three, southChartInverseE3Z, southChartDerivativeZ, halfTurnE3Z]

theorem southInverseOutwardFrameZ_det (w : NorthEquatorPlaneZ) :
    (southInverseOutwardFrameZ w).det = 16 / (‖w‖ ^ 2 + 4) ^ 2 := by
  rw [southInverseOutwardFrameZ_det_eq_north, northInverseOutwardFrameZ_det]

theorem southInverseOutwardFrameZ_det_pos (w : NorthEquatorPlaneZ) :
    0 < (southInverseOutwardFrameZ w).det := by
  rw [southInverseOutwardFrameZ_det_eq_north]
  exact northInverseOutwardFrameZ_det_pos w

/-- Same local class, same original sphere point, and actual outward-positive south derivative frame. -/
theorem southChart_generator_and_outward_frame (x : Sphere2)
    (hx : x ∈ southStereographicZ.source) :
    chartZeroImageZ 2 southStereographicZ x hx sphere2EquatorGeneratorZ = northPlanePositiveLocalZ ∧
      southChartInverseE3Z (southStereographicZ x) = (x : E3) ∧
      0 < (southInverseOutwardFrameZ (southStereographicZ x)).det :=
  ⟨southChartZeroImageZ_generator_positive x hx, southChartInverseE3Z_at_chart x hx,
    southInverseOutwardFrameZ_det_pos (southStereographicZ x)⟩

end KnotHolonomy.Handoff20261011.IntegralHurewiczSphereSouthChart
