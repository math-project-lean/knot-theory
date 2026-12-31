import KnotHolonomy.ProofContracts20261013.ClassicalPairing
import KnotHolonomy.Handoff20261011.IntegralHurewiczGaussParameter

/-!
# Task 03.03: genuine all-loop Gauss maps and the exact basis interface

These are partial results towards the unchanged three-part contract. They
construct the literal normalized B-minus-A map for every loop and allowed
normal size, prove actual size invariance, and identify all physical-basis
values. They do not assert homological bilinearity for arbitrary loops or
the positive winding of the prescribed square radial map.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory Set Topology
open scoped Manifold ContDiff

namespace KnotHolonomy.ProofExecution20261020.Task0303ActualPairing

open KnotHolonomy.ProofContracts20261013.Classical
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
open IntegralSingularLoopClass IntegralHurewiczPhysicalBasis
open IntegralHurewiczSphereEquator IntegralTorusGaussCycle
open TargetLinkingGaussMap TargetSeifertPairing IntegralHurewiczGaussParameter
open IntegralHurewiczTorusLocalCycle IntegralHurewiczTorusBoundaryLoop

/-- This proves only the explicit basis conjunct, with no numerical input. -/
theorem pairingBasisValues : PairingBasisValuesGoal := by
  intro m hm i j
  have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℤ => A i j)
    (LinearMap.BilinForm.toMatrix_toBilin (targetCarrierIntegralBasis m hm)
      (actualGaussMatrixZ m hm))
  simpa only [LinearMap.BilinForm.toMatrix_apply, gaussBilinearForm] using h

section AllLoops

variable (m : ℕ) (hm : 0 < m)
local instance : ChartedSpace NativeHalfSpace (PositiveCarrier m hm) := positiveChartedSpace m hm
local instance : IsManifold (𝓡∂ 2) ∞ (PositiveCarrier m hm) := positive_isManifold m hm
variable {a b : PositiveCarrier m hm} (α : Path a a) (β : Path b b)

/-- The original loop difference is continuous before normalization. -/
theorem loopGaussDifference_continuous (ε : ℝ) :
    Continuous (loopGaussDifference m hm α β ε) := by
  have hβ : Continuous (fun q : Torus =>
      ((closedLoopMap β q.2 : PositiveCarrier m hm) : Space)) :=
    (positiveInclusion_contMDiff m hm).continuous.comp
      ((closedLoopMap β).continuous.comp continuous_snd)
  have hα : Continuous (fun q : Torus =>
      rawNormalOffset m hm (-ε) (closedLoopMap α q.1)) :=
    (rawNormalOffset_contMDiff m hm (-ε)).continuous.comp
      ((closedLoopMap α).continuous.comp continuous_fst)
  exact (r3ToE3.continuous.comp hβ).sub (r3ToE3.continuous.comp hα)

/-- Whole-surface separation applies to arbitrary loops, not only the basis. -/
theorem loopGaussDifference_ne_zero (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm))
    (q : Torus) : loopGaussDifference m hm α β ε q ≠ 0 := by
  intro hzero
  have heq : r3ToE3 ((closedLoopMap β q.2 : PositiveCarrier m hm) : Space) =
      r3ToE3 (rawNormalOffset m hm (-ε) (closedLoopMap α q.1)) :=
    sub_eq_zero.mp hzero
  have hraw := r3ToE3_injective heq
  have hn := TargetPushOffSeparation.rawNormalOffset_small_not_mem m hm (-ε)
    (by simpa only [abs_neg, abs_of_pos hε.1] using hε.2)
    (neg_ne_zero.mpr (ne_of_gt hε.1)) (closedLoopMap α q.1)
  apply hn
  rw [← hraw]
  exact (closedLoopMap β q.2).property

/-- An actual sphere map is produced for every pair of loops and allowed size. -/
def actualLoopGaussMap (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) : C(Torus, Sphere2) :=
  normalizeToSphere2 (loopGaussDifference m hm α β ε)
    (loopGaussDifference_continuous m hm α β ε)
    (loopGaussDifference_ne_zero m hm α β ε hε)

/-- Literal pointwise equality with the complete prescribed Gauss map. -/
theorem actualLoopGaussMap_isActual (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) :
    IsActualLoopGaussMap m hm α β ε (actualLoopGaussMap m hm α β ε hε) := by
  intro q
  rfl

/-- The exact-map clause admits at most one map, not an arbitrary degree witness. -/
theorem isActualLoopGaussMap_unique (ε : ℝ) {G H : C(Torus, Sphere2)}
    (hG : IsActualLoopGaussMap m hm α β ε G)
    (hH : IsActualLoopGaussMap m hm α β ε H) : G = H := by
  apply ContinuousMap.ext
  intro q
  apply Subtype.ext
  exact (hG q).trans (hH q).symm

/-- Existence in the realization clause is nonvacuous for all original loops. -/
theorem actualLoopGaussMap_exists (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) :
    ∃ G : C(Torus, Sphere2), IsActualLoopGaussMap m hm α β ε G :=
  ⟨actualLoopGaussMap m hm α β ε hε, actualLoopGaussMap_isActual m hm α β ε hε⟩

/-- Jointly continuous actual B-minus-A vector along the original affine size path. -/
def loopGaussParameterDifference (ε δ : ℝ) : C(unitInterval × Torus, TargetLinkingGaussMap.E3) where
  toFun z := loopGaussDifference m hm α β (gaussParameterSegment ε δ z.1) z.2
  continuous_toFun := by
    have ht : Continuous (fun z : unitInterval × Torus => -gaussParameterSegment ε δ z.1) :=
      ((gaussParameterSegment_continuous ε δ).comp continuous_fst).neg
    have hc : Continuous (fun z : unitInterval × Torus => closedLoopMap α z.2.1) :=
      (closedLoopMap α).continuous.comp (continuous_fst.comp continuous_snd)
    have hn := (rawNormalOffset_joint_contMDiff m hm).continuous.comp (ht.prodMk hc)
    have hb : Continuous (fun z : unitInterval × Torus =>
        ((closedLoopMap β z.2.2 : PositiveCarrier m hm) : Space)) :=
      (positiveInclusion_contMDiff m hm).continuous.comp
        ((closedLoopMap β).continuous.comp (continuous_snd.comp continuous_snd))
    exact (r3ToE3.continuous.comp hb).sub (r3ToE3.continuous.comp hn)

theorem loopGaussParameterDifference_ne_zero (ε δ : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm))
    (hδ : δ ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm))
    (z : unitInterval × Torus) : loopGaussParameterDifference m hm α β ε δ z ≠ 0 :=
  loopGaussDifference_ne_zero m hm α β (gaussParameterSegment ε δ z.1)
    (gaussParameterSegment_mem _ ε δ hε hδ z.1) z.2

/-- Actual size homotopy for every loop pair, with raw negative time preserved. -/
def actualLoopGaussParameterHomotopy (ε δ : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm))
    (hδ : δ ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) :
    (actualLoopGaussMap m hm α β ε hε).Homotopy (actualLoopGaussMap m hm α β δ hδ) where
  toContinuousMap := normalizeMap (loopGaussParameterDifference m hm α β ε δ)
    (loopGaussParameterDifference_ne_zero m hm α β ε δ hε hδ)
  map_zero_left q := by
    apply Subtype.ext
    change ‖loopGaussDifference m hm α β (gaussParameterSegment ε δ 0) q‖⁻¹ •
        loopGaussDifference m hm α β (gaussParameterSegment ε δ 0) q =
      ‖loopGaussDifference m hm α β ε q‖⁻¹ • loopGaussDifference m hm α β ε q
    rw [gaussParameterSegment_zero]
  map_one_left q := by
    apply Subtype.ext
    change ‖loopGaussDifference m hm α β (gaussParameterSegment ε δ 1) q‖⁻¹ •
        loopGaussDifference m hm α β (gaussParameterSegment ε δ 1) q =
      ‖loopGaussDifference m hm α β δ q‖⁻¹ • loopGaussDifference m hm α β δ q
    rw [gaussParameterSegment_one]

/-- The prescribed fixed-coordinate integer degree is independent of allowed size. -/
theorem actualLoopGaussMap_coordinate_size_independent (ε δ : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm))
    (hδ : δ ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) :
    gaussCoordinate (actualLoopGaussMap m hm α β ε hε) =
      gaussCoordinate (actualLoopGaussMap m hm α β δ hδ) := by
  unfold gaussCoordinate
  rw [Hn_map_eq_of_homotopy 2 (actualLoopGaussParameterHomotopy m hm α β ε δ hε hδ)]

end AllLoops

/-- The constructed map agrees with the existing factory on every physical basis loop. -/
theorem actualLoopGaussMap_carrierLoop (m : ℕ) (hm : 0 < m) (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) (i j : Fin 2) :
    actualLoopGaussMap m hm (carrierLoop m hm i) (carrierLoop m hm j) ε hε =
      actualTargetGaussMap m hm ε hε i j := by
  apply ContinuousMap.ext
  intro q
  apply Subtype.ext
  rfl

/-- The actual all-size degree equality is proved on the literal physical basis. -/
theorem pairing_carrierLoop_realization (m : ℕ) (hm : 0 < m) (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) (i j : Fin 2) :
    gaussBilinearForm m hm (loopClassZ (carrierLoop m hm i))
      (loopClassZ (carrierLoop m hm j)) =
        gaussCoordinate (actualLoopGaussMap m hm (carrierLoop m hm i) (carrierLoop m hm j) ε hε) := by
  rw [← targetCarrierIntegralBasis_loopClass, ← targetCarrierIntegralBasis_loopClass,
    pairingBasisValues, actualLoopGaussMap_carrierLoop]
  unfold gaussCoordinate
  rw [torus2ClassZ_naturality, actualTargetGaussMap_class_eq_canonical]
  rfl

/-- The prescribed square radial vector is continuous on the punctured square. -/
theorem squareRadialVector_continuous (p : SquareZ) : Continuous (squareRadialVector p) := by
  unfold squareRadialVector
  fun_prop

/-- Removing the actual point makes the literal x+iy vector nonzero. -/
theorem squareRadialVector_ne_zero (p : SquareZ) (q : ({p}ᶜ : Set SquareZ)) :
    squareRadialVector p q ≠ 0 := by
  intro he
  have hx : (q.1.1 : ℝ) - (p.1 : ℝ) = 0 := by
    simpa [squareRadialVector] using congrArg Complex.re he
  have hy : (q.1.2 : ℝ) - (p.2 : ℝ) = 0 := by
    simpa [squareRadialVector] using congrArg Complex.im he
  apply q.property
  change q.1 = p
  apply Prod.ext
  · exact Subtype.ext (sub_eq_zero.mp hx)
  · exact Subtype.ext (sub_eq_zero.mp hy)

/-- The unique specified radial map exists on the entire punctured square. -/
def squareRadialMap (p : SquareZ) : C(({p}ᶜ : Set SquareZ), Circle) where
  toFun q := ⟨‖squareRadialVector p q‖⁻¹ • squareRadialVector p q, by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (squareRadialVector_ne_zero p q))]⟩
  continuous_toFun :=
    (((squareRadialVector_continuous p).norm.inv₀ (fun q => norm_ne_zero_iff.mpr
      (squareRadialVector_ne_zero p q))).smul (squareRadialVector_continuous p)).subtype_mk _

@[simp] theorem squareRadialMap_coe (p : SquareZ) (q : ({p}ᶜ : Set SquareZ)) :
    (squareRadialMap p q : ℂ) = ‖squareRadialVector p q‖⁻¹ • squareRadialVector p q := rfl

end KnotHolonomy.ProofExecution20261020.Task0303ActualPairing
