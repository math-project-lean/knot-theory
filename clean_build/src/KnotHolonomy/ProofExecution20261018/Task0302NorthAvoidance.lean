import KnotHolonomy.ProofExecution20261018.Task0302BoundaryCover
import KnotHolonomy.ProofExecution20261018.Task0302UniformCoreBoundary

/-! Actual final shear-removed Gauss north avoidance, followed only then by
original integral-class and relative-coordinate consumption. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
namespace KnotHolonomy.ProofExecution20261018.Task0302.NorthAvoidance
open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap TargetSeifertPairing
open KnotHolonomy.Geometry KnotHolonomy.Family
open SeifertPositiveSurfaceSpine DoubleTwistSeifertPositiveBandSurface DoubleTwistSeifertNegativeBowl
open CapShearRemoval BoundaryGauss BoundaryCover BowlConnector StemRemoval
open DifferentialGeometry.Topology
open IntegralSingularLoopClass IntegralTorusGaussCycle
open IntegralHurewiczSphereEquator IntegralHurewiczSphereLocalOrientation
variable (m : ℕ) (hm : 0 < m)

private theorem open_core_clock (s : unitInterval) (hs : ¬ boundaryClock s) :
    (s : ℝ) ∈ Ioo (1 / 2) (3 / 4) := by
  change ¬ ((s : ℝ) ≤ 1 / 2 ∨ 3 / 4 ≤ (s : ℝ)) at hs
  exact ⟨lt_of_not_ge (not_or.mp hs).1, lt_of_not_ge (not_or.mp hs).2⟩

private theorem final_boundary_pair (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) (hεle : ε ≤ 1)
    (s t : unitInterval) (ht : boundaryClock t) :
    (capShearGaussMap m hm ε hε hεle 1
        (((s : ℝ) : LoopCircle), ((t : ℝ) : LoopCircle)) : TargetLinkingGaussMap.E3) =
      (carrierPairGaussMap m hm ε hε
        (boundaryCoreLoop m hm 1 s, boundaryCoreLoop m hm 0 t) : TargetLinkingGaussMap.E3) := by
  obtain ⟨z, hz⟩ := boundaryCoreLoop_boundaryClock m hm 0 t ht
  have hheight : (boundaryCoreLoop m hm 0 t : DoubleTwistSeifertPositiveBandSurface.Space) 2 = 0 := by
    rw [hz]
    exact BoundaryPlane.bowlBoundaryCircle_height_zero m hm z
  have hfixed := (capShearRemoval_properties m hm).2.2.2.2 1
    (boundaryCoreLoop m hm 0 t : DoubleTwistSeifertPositiveBandSurface.Space) hheight
  have hd : capShearDifference m hm ε
      (1, (((s : ℝ) : LoopCircle), ((t : ℝ) : LoopCircle))) =
      carrierPairDifference m hm ε (boundaryCoreLoop m hm 1 s, boundaryCoreLoop m hm 0 t) := by
    change r3ToE3 (capShearRemoval m hm 1
        (closedLoopMap (boundaryCoreLoop m hm 0) ((t : ℝ) : LoopCircle) :
          DoubleTwistSeifertPositiveBandSurface.Space)) -
      r3ToE3 (rawNormalOffset m hm (-ε)
        (closedLoopMap (boundaryCoreLoop m hm 1) ((s : ℝ) : LoopCircle))) =
      r3ToE3 (boundaryCoreLoop m hm 0 t : DoubleTwistSeifertPositiveBandSurface.Space) -
        r3ToE3 (rawNormalOffset m hm (-ε) (boundaryCoreLoop m hm 1 s))
    rw [closedLoopMap_apply, closedLoopMap_apply, hfixed]
  change ‖capShearDifference m hm ε
      (1, (((s : ℝ) : LoopCircle), ((t : ℝ) : LoopCircle)))‖⁻¹ •
      capShearDifference m hm ε (1, (((s : ℝ) : LoopCircle), ((t : ℝ) : LoopCircle))) =
    ‖carrierPairDifference m hm ε (boundaryCoreLoop m hm 1 s, boundaryCoreLoop m hm 0 t)‖⁻¹ •
      carrierPairDifference m hm ε (boundaryCoreLoop m hm 1 s, boundaryCoreLoop m hm 0 t)
  rw [hd]

private theorem final_core_core_avoid (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) (hεle : ε ≤ 1)
    (s t : unitInterval) (hs : (s : ℝ) ∈ Ioo (1 / 2) (3 / 4))
    (ht : (t : ℝ) ∈ Ioo (1 / 2) (3 / 4)) :
    (capShearGaussMap m hm ε hε hεle 1
      (((s : ℝ) : LoopCircle), ((t : ℝ) : LoopCircle)) : TargetLinkingGaussMap.E3) ≠
      r3ToE3 ![0, 0, 1] := by
  let u : unitInterval := ⟨4 * (s : ℝ) - 2, by constructor <;> linarith [hs.1, hs.2]⟩
  let v : unitInterval := ⟨4 * (t : ℝ) - 2, by constructor <;> linarith [ht.1, ht.2]⟩
  let D := capShearDifference m hm ε
    (1, (((s : ℝ) : LoopCircle), ((t : ℝ) : LoopCircle)))
  have hy : D 1 = carrierPairDifference m hm ε
      (physicalCorePath m hm 1 u, physicalCorePath m hm 0 v) 1 := by
    change capShearRemoval m hm 1
        (closedLoopMap (boundaryCoreLoop m hm 0) ((t : ℝ) : LoopCircle) :
          DoubleTwistSeifertPositiveBandSurface.Space) 1 -
      rawNormalOffset m hm (-ε)
        (closedLoopMap (boundaryCoreLoop m hm 1) ((s : ℝ) : LoopCircle)) 1 = _
    rw [closedLoopMap_apply, closedLoopMap_apply,
      boundaryCoreLoop_coreClock m hm 0 t ht, boundaryCoreLoop_coreClock m hm 1 s hs]
    change capShearRemoval m hm 1
        (physicalCorePath m hm 0 v : DoubleTwistSeifertPositiveBandSurface.Space) 1 -
      rawNormalOffset m hm (-ε) (physicalCorePath m hm 1 u) 1 =
      (physicalCorePath m hm 0 v : DoubleTwistSeifertPositiveBandSurface.Space) 1 -
        rawNormalOffset m hm (-ε) (physicalCorePath m hm 1 u) 1
    rw [((capShearRemoval_properties m hm).2.2.2.1 1
      (physicalCorePath m hm 0 v : DoubleTwistSeifertPositiveBandSurface.Space)).1]
  have hsmall : |ε| < 2 := by rw [abs_of_pos hε.1]; linarith
  have hny := PortCoordinate.carrierPairDifference_opposite_physicalCore_coordinate_one_ne_zero
    m hm ε hsmall 1 0 (by decide) u v
  have hne : D ≠ 0 := capShearDifference_ne_zero m hm ε hε hεle _
  intro he
  change ‖D‖⁻¹ • D = r3ToE3 ![0, 0, 1] at he
  have hcoord : ‖D‖⁻¹ * D 1 = 0 := by
    have hh := congrArg (fun w : TargetLinkingGaussMap.E3 => w 1) he
    simpa using hh
  have hz : D 1 = 0 := (mul_eq_zero.mp hcoord).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hne))
  rw [hy] at hz
  exact hny hz

/-- Every point of the actual final ambient Gauss map avoids the original
literal north pole below one produced admissible threshold. -/
theorem exists_all_small_capShearGauss_avoid :
    ∃ δ : ℝ, ∃ hδ : δ ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm),
      ∃ hδle : δ ≤ 1, ∀ ε (hεδ : ε ∈ Ioo 0 δ) (q : Torus),
        (capShearGaussMap m hm ε ⟨hεδ.1, lt_trans hεδ.2 hδ.2⟩
          (le_trans hεδ.2.le hδle) 1 q : TargetLinkingGaussMap.E3) ≠ r3ToE3 ![0, 0, 1] := by
  obtain ⟨δB, hδB, hδBle, hB⟩ := BoundaryCover.exists_boundaryClock_actualGauss_avoid m hm
  obtain ⟨δU, hδU, hδUle, hU⟩ := UniformCoreBoundary.exists_uniform_core_boundary_avoid m hm
  let δ := min δB δU
  have hδ : δ ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm) :=
    ⟨lt_min hδB.1 hδU.1, lt_of_le_of_lt (min_le_left _ _) hδB.2⟩
  have hδle : δ ≤ 1 := (min_le_left _ _).trans hδBle
  refine ⟨δ, hδ, hδle, ?_⟩
  intro ε hεδ q
  have hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm) :=
    ⟨hεδ.1, lt_trans hεδ.2 hδ.2⟩
  have hεle : ε ≤ 1 := hεδ.2.le.trans hδle
  have hεB : ε ∈ Ioo 0 δB := ⟨hεδ.1, lt_of_lt_of_le hεδ.2 (min_le_left _ _)⟩
  have hεU : ε ∈ Ioo 0 δU := ⟨hεδ.1, lt_of_lt_of_le hεδ.2 (min_le_right _ _)⟩
  rcases q with ⟨x, y⟩
  obtain ⟨s, rfl⟩ := unitInterval_coe_surjective x
  obtain ⟨t, rfl⟩ := unitInterval_coe_surjective y
  by_cases ht : boundaryClock t
  · rw [final_boundary_pair m hm ε hε hεle s t ht]
    obtain ⟨z, hz⟩ := boundaryCoreLoop_boundaryClock m hm 0 t ht
    rw [hz]
    by_cases hs : boundaryClock s
    · obtain ⟨a, ha⟩ := boundaryCoreLoop_boundaryClock m hm 1 s hs
      rw [ha]
      exact carrierPairGaussMap_boundary_bowl_ne_e3 m hm ε hε a (bowlBoundaryCircle m hm z)
    · rw [boundaryCoreLoop_coreClock m hm 1 s (open_core_clock s hs)]
      exact hU ε hεU 1 _ z
  · have hto := open_core_clock t ht
    by_cases hs : boundaryClock s
    · exact hB ε hεB s t hs hto
    · exact final_core_core_avoid m hm ε hε hεle s t (open_core_clock s hs) hto

/-- The original (0,1) integer component, in the original m >= 2 domain.
Only after global final-map avoidance do class equality and actual exactness enter. -/
theorem actualGaussMatrixZ_zero_one_eq_zero (hm2 : 2 ≤ m) :
    KnotHolonomy.ProofContracts20261013.Classical.actualGaussMatrixZ m hm
      (0 : Fin 2) (1 : Fin 2) = 0 := by
  obtain ⟨δ, hδ, hδle, havoid⟩ := exists_all_small_capShearGauss_avoid m hm
  let ε := δ / 2
  have hεδ : ε ∈ Ioo 0 δ := by
    dsimp only [ε]
    constructor <;> linarith [hδ.1]
  have hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm) :=
    ⟨hεδ.1, lt_trans hεδ.2 hδ.2⟩
  have hεle : ε ≤ 1 := hεδ.2.le.trans hδle
  let f := capShearGaussMap m hm ε hε hεle 1
  have havoidf (x : Torus) : (f x : TargetLinkingGaussMap.E3) ≠ r3ToE3 ![0, 0, 1] :=
    havoid ε hεδ x
  have hpole : (standardNorthPoleZ : TargetLinkingGaussMap.E3) = r3ToE3 ![0, 0, 1] := by
    ext i
    fin_cases i <;> norm_num [standardNorthPoleZ, EuclideanSpace.basisFun_apply]
  have hf : ∀ x : Torus, f x ∈ NorthComplementZ := by
    intro x
    change f x ≠ standardNorthPoleZ
    intro hx
    exact havoidf x ((congrArg (fun z : Sphere2 => (z : TargetLinkingGaussMap.E3)) hx).trans hpole)
  let fA : C(Torus, NorthComplementZ) :=
    ⟨fun x => ⟨f x, hf x⟩, f.continuous.subtype_mk hf⟩
  have hfac : (singularSubspaceInclusion NorthComplementZ).comp fA = f := rfl
  have hmap : integralSingularHomologyMap 2 f torus2ClassZ =
      integralSingularHomologyMap 2 (singularSubspaceInclusion NorthComplementZ)
        (integralSingularHomologyMap 2 fA torus2ClassZ) := by
    have h := LinearMap.congr_fun
      (integralSingularHomologyMap_comp 2 fA
        (singularSubspaceInclusion NorthComplementZ)) torus2ClassZ
    rw [hfac] at h
    simpa only [LinearMap.comp_apply] using h
  have hrel : integralAbsoluteToRelative 2 NorthComplementZ (mappedTorus2ClassZ f) = 0 := by
    rw [← torus2ClassZ_naturality f]
    change integralAbsoluteToRelative 2 NorthComplementZ
      (integralSingularHomologyMap 2 f torus2ClassZ) = 0
    rw [hmap]
    exact (integralRelative_exact_absolute 2 NorthComplementZ).apply_apply_eq_zero _
  change sphere2EquatorCoordinatesZ (actualGauss2ClassZ m hm 0 1) = 0
  rw [actualGaussClass_eq_capShearRemoved m hm ε hε hεle,
    sphere2EquatorCoordinatesZ_eq_local, sphereNorthGlobalToLocalZ_apply]
  change northPlaneLocalCoordinatesZ
    (sphereNorthLocalToPlaneZ (integralAbsoluteToRelative 2 NorthComplementZ
      (mappedTorus2ClassZ f))) = 0
  rw [hrel]
  simp only [map_zero]

#check exists_all_small_capShearGauss_avoid
#check actualGaussMatrixZ_zero_one_eq_zero
#print axioms exists_all_small_capShearGauss_avoid
#print axioms actualGaussMatrixZ_zero_one_eq_zero
#print exists_all_small_capShearGauss_avoid
#print actualGaussMatrixZ_zero_one_eq_zero
end KnotHolonomy.ProofExecution20261018.Task0302.NorthAvoidance
