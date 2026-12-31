import KnotHolonomy.Handoff20261011.IntegralHurewiczSphere2

/-!
# Actual positive normal-size invariance of the original Gauss classes

The original positive separation interval is convex. Its literal affine path
keeps every original pushed loop disjoint from every original base loop.
Joint continuity comes from the original raw normal family, with time still
negative. Normalization therefore constructs an actual sphere-valued homotopy.
The original singular homology functor gives equality of its actual images and
of their constructed integer coordinates, including the canonical size.

Neither a homotopy nor a degree equality is a supplied input. Absolute sphere
and torus orientation and actual numerical linking values remain separate.
-/
noncomputable section
open CategoryTheory ContinuousMap Set
open scoped Topology Manifold ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace KnotHolonomy.Handoff20261011.IntegralHurewiczGaussParameter
open IntegralSingularLoopClass IntegralTorusGaussCycle IntegralHurewiczSphere2
open TargetLinkingGaussMap TargetSeifertPairing
open KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface

/-- Literal affine interpolation of the two original positive normal sizes. -/
def gaussParameterSegment (ε δ : ℝ) (t : unitInterval) : ℝ :=
  (1 - (t : ℝ)) * ε + (t : ℝ) * δ

@[simp] theorem gaussParameterSegment_zero (ε δ : ℝ) :
    gaussParameterSegment ε δ 0 = ε := by simp [gaussParameterSegment]

@[simp] theorem gaussParameterSegment_one (ε δ : ℝ) :
    gaussParameterSegment ε δ 1 = δ := by simp [gaussParameterSegment]

theorem gaussParameterSegment_continuous (ε δ : ℝ) :
    Continuous (gaussParameterSegment ε δ) := by
  unfold gaussParameterSegment
  fun_prop

/-- Every actual intermediate size stays in the original open separation interval. -/
theorem gaussParameterSegment_mem (w ε δ : ℝ) (hε : ε ∈ Ioo 0 w) (hδ : δ ∈ Ioo 0 w)
    (t : unitInterval) : gaussParameterSegment ε δ t ∈ Ioo 0 w := by
  exact (convex_Ioo (𝕜 := ℝ) 0 w) hε hδ
    (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 (t : ℝ))

variable (m : ℕ) (hm : 0 < m)
local instance : ChartedSpace NativeHalfSpace (PositiveCarrier m hm) := positiveChartedSpace m hm
local instance : IsManifold (𝓡∂ 2) ∞ (PositiveCarrier m hm) := positive_isManifold m hm

/-- The original beta-minus-alpha vector along the literal positive-size path. -/
def gaussParameterDifference (ε δ : ℝ) (i j : Fin 2) :
    C(unitInterval × Torus, TargetLinkingGaussMap.E3) where
  toFun z := gaussDifference m hm (gaussParameterSegment ε δ z.1) i j z.2
  continuous_toFun := by
    have ht : Continuous (fun z : unitInterval × Torus => -gaussParameterSegment ε δ z.1) :=
      ((gaussParameterSegment_continuous ε δ).comp continuous_fst).neg
    have hc : Continuous (fun z : unitInterval × Torus => carrierCircle m hm i z.2.1) :=
      (carrierCircle m hm i).continuous.comp (continuous_fst.comp continuous_snd)
    have hn := (rawNormalOffset_joint_contMDiff m hm).continuous.comp (ht.prodMk hc)
    exact ((baseEuclideanCircle m hm j).continuous.comp
      (continuous_snd.comp continuous_snd)).sub (r3ToE3.continuous.comp hn)

/-- The full homotopy difference is nonzero by the same actual surface separation. -/
theorem gaussParameterDifference_ne_zero (ε δ : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm))
    (hδ : δ ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm))
    (i j : Fin 2) (z : unitInterval × Torus) : gaussParameterDifference m hm ε δ i j z ≠ 0 :=
  gaussDifference_ne_zero m hm (gaussParameterSegment ε δ z.1)
    (gaussParameterSegment_mem _ ε δ hε hδ z.1) i j z.2

/-- A produced homotopy between the original normalized Gauss maps at both actual sizes. -/
def actualTargetGaussParameterHomotopy (ε δ : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm))
    (hδ : δ ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) (i j : Fin 2) :
    (actualTargetGaussMap m hm ε hε i j).Homotopy (actualTargetGaussMap m hm δ hδ i j) where
  toContinuousMap := normalizeMap (gaussParameterDifference m hm ε δ i j)
    (gaussParameterDifference_ne_zero m hm ε δ hε hδ i j)
  map_zero_left q := by
    apply Subtype.ext
    change ‖gaussDifference m hm (gaussParameterSegment ε δ 0) i j q‖⁻¹ •
        gaussDifference m hm (gaussParameterSegment ε δ 0) i j q =
      ‖gaussDifference m hm ε i j q‖⁻¹ • gaussDifference m hm ε i j q
    rw [gaussParameterSegment_zero]
  map_one_left q := by
    apply Subtype.ext
    change ‖gaussDifference m hm (gaussParameterSegment ε δ 1) i j q‖⁻¹ •
        gaussDifference m hm (gaussParameterSegment ε δ 1) i j q =
      ‖gaussDifference m hm δ i j q‖⁻¹ • gaussDifference m hm δ i j q
    rw [gaussParameterSegment_one]

/-- At every time the homotopy is exactly the original factory at the actual affine size. -/
theorem actualTargetGaussParameterHomotopy_apply (ε δ : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm))
    (hδ : δ ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm))
    (i j : Fin 2) (t : unitInterval) (q : Torus) :
    actualTargetGaussParameterHomotopy m hm ε δ hε hδ i j (t, q) =
      actualTargetGaussMap m hm (gaussParameterSegment ε δ t)
        (gaussParameterSegment_mem _ ε δ hε hδ t) i j q := rfl

theorem actualTargetGaussMap_homotopic (ε δ : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm))
    (hδ : δ ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) (i j : Fin 2) :
    (actualTargetGaussMap m hm ε hε i j).Homotopic (actualTargetGaussMap m hm δ hδ i j) :=
  ⟨actualTargetGaussParameterHomotopy m hm ε δ hε hδ i j⟩

/-- Native H2 of the actual sphere sees the same original torus image at any two allowed sizes. -/
theorem actualTargetGaussMap_class_size_independent (ε δ : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm))
    (hδ : δ ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) (i j : Fin 2) :
    mappedTorus2ClassZ (actualTargetGaussMap m hm ε hε i j) =
      mappedTorus2ClassZ (actualTargetGaussMap m hm δ hδ i j) := by
  rw [← torus2ClassZ_naturality, ← torus2ClassZ_naturality,
    Hn_map_eq_of_homotopic 2 (actualTargetGaussMap_homotopic m hm ε δ hε hδ i j)]

theorem actualTargetGaussMap_coordinate_size_independent (ε δ : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm))
    (hδ : δ ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) (i j : Fin 2) :
    torusGaussCoordinateZ (actualTargetGaussMap m hm ε hε i j) =
      torusGaussCoordinateZ (actualTargetGaussMap m hm δ hδ i j) :=
  torusGaussCoordinateZ_homotopic (actualTargetGaussMap_homotopic m hm ε δ hε hδ i j)

/-- Any allowed actual size specializes to the exact canonical Gauss class. -/
theorem actualTargetGaussMap_class_eq_canonical (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) (i j : Fin 2) :
    mappedTorus2ClassZ (actualTargetGaussMap m hm ε hε i j) = actualGauss2ClassZ m hm i j :=
  actualTargetGaussMap_class_size_independent m hm ε (positiveGaussSize m hm)
    hε (positiveGaussSize_mem m hm) i j

/-- The produced integer coordinate is independent of the canonical choice of size. -/
theorem actualTargetGaussMap_coordinate_eq_canonical (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) (i j : Fin 2) :
    torusGaussCoordinateZ (actualTargetGaussMap m hm ε hε i j) = actualGauss2CoordinateZ m hm i j :=
  actualTargetGaussMap_coordinate_size_independent m hm ε (positiveGaussSize m hm)
    hε (positiveGaussSize_mem m hm) i j

end KnotHolonomy.Handoff20261011.IntegralHurewiczGaussParameter
