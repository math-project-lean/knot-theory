import KnotHolonomy.Handoff20261011.IntegralHurewiczSphereLocalOrientation

/-!
# Literal normalized north chart in the original equatorial plane

This public supplier re-establishes the generic private computation from
Task0302ActualTenNorthChart using the same south-puncture homeomorphism and
NorthEquatorPlaneZ.  It introduces no target rotation, degree or fibre premise.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology

namespace KnotHolonomy.ProofExecution20261018.Task0302.NorthChartFormula
open KnotHolonomy.Handoff20261011
open IntegralHurewiczSphereEquator IntegralHurewiczSphereLocalOrientation
open TargetLinkingGaussMap (E3 Sphere2)
open DifferentialGeometry.Topology

private theorem south_inner (D : TargetLinkingGaussMap.E3) :
    inner ℝ ((-standardNorthPoleZ : TargetLinkingGaussMap.Sphere2) : TargetLinkingGaussMap.E3) D = -D 2 := by
  change inner ℝ (-(EuclideanSpace.basisFun (Fin 3) ℝ 2)) D = -D 2
  rw [inner_neg_left, EuclideanSpace.basisFun_inner]

theorem projection_coordinate (D : TargetLinkingGaussMap.E3) (i : Fin 2) :
    ((NorthEquatorPlaneZ.orthogonalProjectionOnto D : NorthEquatorPlaneZ) :
      TargetLinkingGaussMap.E3) i.castSucc = D i.castSucc := by
  have h := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left
    (K := NorthEquatorPlaneZ) (northEquatorVectorZ i) D
  change inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc)
      ((NorthEquatorPlaneZ.orthogonalProjectionOnto D : NorthEquatorPlaneZ) : TargetLinkingGaussMap.E3) =
    inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc) D at h
  simpa only [EuclideanSpace.basisFun_inner] using h

theorem projection_decomposition (D : TargetLinkingGaussMap.E3) :
    NorthEquatorPlaneZ.orthogonalProjectionOnto D =
      D 0 • northEquatorVectorZ 0 + D 1 • northEquatorVectorZ 1 := by
  have h0 := projection_coordinate D (0 : Fin 2)
  have h1 := projection_coordinate D (1 : Fin 2)
  change ((NorthEquatorPlaneZ.orthogonalProjectionOnto D : NorthEquatorPlaneZ) :
    TargetLinkingGaussMap.E3) 0 = D 0 at h0
  change ((NorthEquatorPlaneZ.orthogonalProjectionOnto D : NorthEquatorPlaneZ) :
    TargetLinkingGaussMap.E3) 1 = D 1 at h1
  have h := northEquatorVectorZ_decomposition (NorthEquatorPlaneZ.orthogonalProjectionOnto D)
  rw [h0, h1] at h
  exact h

/-- The literal south-puncture stereographic expression in the SAME original plane. -/
def northChartFormula (D : E3) : NorthEquatorPlaneZ :=
  (2 / (‖D‖ + D 2)) • NorthEquatorPlaneZ.orthogonalProjectionOnto D

/-- Positive height makes the original stereographic scale strictly positive. -/
theorem northChartFormula_scale_pos (D : E3) (hz : 0 < D 2) :
    0 < 2 / (‖D‖ + D 2) := by
  exact div_pos (by norm_num) (add_pos_of_nonneg_of_pos (norm_nonneg D) hz)

/-- The ordered native plane coordinates are the same positive scalar times D₀,D₁. -/
theorem formula_coordinate (D : E3) (i : Fin 2) :
    (northChartFormula D : E3) i.castSucc =
      (2 / (‖D‖ + D 2)) * D i.castSucc := by
  change (2 / (‖D‖ + D 2)) *
    (NorthEquatorPlaneZ.orthogonalProjectionOnto D : E3) i.castSucc = _
  rw [projection_coordinate]

/-- The formula is expressed in the original ordered equatorial vectors. -/
theorem formula_decomposition (D : E3) :
    northChartFormula D =
      (2 / (‖D‖ + D 2)) •
        (D 0 • northEquatorVectorZ 0 + D 1 • northEquatorVectorZ 1) := by
  rw [northChartFormula, projection_decomposition]

theorem normalized_north_chart (D : TargetLinkingGaussMap.E3)
    (x : TargetLinkingGaussMap.Sphere2)
    (hx : (x : TargetLinkingGaussMap.E3) = ‖D‖⁻¹ • D) (hz : 0 < D 2) :
    ∃ hs : x ∈ SouthComplementZ,
      spherePunctureHomeomorph (-standardNorthPoleZ) ⟨x, hs⟩ =
        northChartFormula D := by
  unfold northChartFormula
  have hD : D ≠ 0 := by intro he; rw [he] at hz; exact (lt_irrefl 0) hz
  have hn : 0 < ‖D‖ := norm_pos_iff.mpr hD
  have hi : 0 < ‖D‖⁻¹ := inv_pos.mpr hn
  have hx2 : (x : TargetLinkingGaussMap.E3) 2 = ‖D‖⁻¹ * D 2 := by
    rw [hx]
    rfl
  have hs : x ∈ SouthComplementZ := by
    change x ≠ -standardNorthPoleZ
    intro he
    have he2 := congrArg (fun z : TargetLinkingGaussMap.Sphere2 =>
      (z : TargetLinkingGaussMap.E3) 2) he
    have hp : ((-standardNorthPoleZ : TargetLinkingGaussMap.Sphere2) :
        TargetLinkingGaussMap.E3) 2 = -1 := by
      change -((EuclideanSpace.basisFun (Fin 3) ℝ 2) 2) = -1
      norm_num [EuclideanSpace.basisFun_apply]
    rw [hp, hx2] at he2
    have hpos := mul_pos hi hz
    linarith
  refine ⟨hs, ?_⟩
  rw [spherePunctureHomeomorph_apply, stereographic_apply, south_inner, hx2]
  have hp : NorthEquatorPlaneZ.orthogonalProjectionOnto
      (x : TargetLinkingGaussMap.E3) =
        ‖D‖⁻¹ • NorthEquatorPlaneZ.orthogonalProjectionOnto D := by
    rw [hx, map_smul]
  rw [hp, smul_smul]
  congr 1
  have hden : 0 < 1 + ‖D‖⁻¹ * D 2 := by positivity
  have hden' : 0 < ‖D‖ + D 2 := by positivity
  change 2 / (1 - -(‖D‖⁻¹ * D 2)) * ‖D‖⁻¹ = 2 / (‖D‖ + D 2)
  rw [sub_neg_eq_add]
  field_simp [ne_of_gt hn, ne_of_gt hden, ne_of_gt hden']

/-- Joint continuity on the actual positive-height half-space. -/
theorem formula_continuousOn_positive :
    ContinuousOn northChartFormula {D : E3 | 0 < D 2} := by
  have hc : Continuous (fun D : E3 => D 2) :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2
  have hd : Continuous (fun D : E3 => ‖D‖ + D 2) := continuous_norm.add hc
  intro D hD
  have hden : 0 < ‖D‖ + D 2 := add_pos_of_nonneg_of_pos (norm_nonneg D) hD
  have hs : ContinuousAt (fun v : E3 => 2 / (‖v‖ + v 2)) D :=
    continuousAt_const.div hd.continuousAt (ne_of_gt hden)
  have hp : ContinuousAt (fun v : E3 => NorthEquatorPlaneZ.orthogonalProjectionOnto v) D :=
    NorthEquatorPlaneZ.orthogonalProjectionOnto.continuous.continuousAt
  exact (hs.smul hp).continuousWithinAt

end KnotHolonomy.ProofExecution20261018.Task0302.NorthChartFormula
