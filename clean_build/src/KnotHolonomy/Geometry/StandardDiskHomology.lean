import KnotHolonomy.Geometry.StandardDiskManifold
import KnotHolonomy.Topology.RationalHurewiczEquiv

/-!
# Actual first singular homology of the literal standard closed disk

The disk is the unchanged SharedGeometry.closedD2 subtype. A literal convex
contraction fixes its center, contracts actual based loops, and proves the
actual rational singular H1 is zero through the genuine degree-one Hurewicz
isomorphism. This is not a classification of arbitrary genus-zero surfaces.
-/
noncomputable section
open Function Topology
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Geometry.StandardDiskHomology
open KnotHolonomy.Dots.SharedGeometry StandardDiskManifold SurfaceHomology
open KnotHolonomy.Topology.RationalHurewicz

attribute [local instance] diskPathConnectedSpace

/-- The actual convex radial contraction inside the unchanged closed disk. -/
def radialContraction (t : unitInterval) (p : Disk) : Disk :=
  ⟨(1 - (t : ℝ)) • (p : E2), by
    simp only [closedD2, Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr t.property.2)]
    have hp := disk_norm_le_one p
    have hn := norm_nonneg (p : E2)
    have ht₀ := t.property.1
    have ht₁ := t.property.2
    nlinarith⟩

theorem radialContraction_continuous :
    Continuous (fun q : unitInterval × Disk => radialContraction q.1 q.2) := by
  apply Continuous.subtype_mk
  exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
    (continuous_subtype_val.comp continuous_snd)

@[simp] theorem radialContraction_zero (p : Disk) : radialContraction 0 p = p := by
  apply Subtype.ext
  simp [radialContraction]

@[simp] theorem radialContraction_one (p : Disk) : radialContraction 1 p = center := by
  apply Subtype.ext
  simp [radialContraction, center]

@[simp] theorem radialContraction_center (t : unitInterval) : radialContraction t center = center := by
  apply Subtype.ext
  simp [radialContraction, center]

/-- A genuine homotopy from the identity map to the center constant map. -/
def diskContraction : ContinuousMap.Homotopy (ContinuousMap.id Disk) (ContinuousMap.const Disk center) where
  toFun q := radialContraction q.1 q.2
  continuous_toFun := radialContraction_continuous
  map_zero_left := radialContraction_zero
  map_one_left := radialContraction_one

/-- The same actual contraction of every literal based loop, with endpoints fixed. -/
def basedLoopContraction (γ : Path center center) : Path.Homotopy γ (Path.refl center) where
  toFun q := radialContraction q.1 (γ q.2)
  continuous_toFun := radialContraction_continuous.comp
    (continuous_fst.prodMk (γ.continuous.comp continuous_snd))
  map_zero_left t := radialContraction_zero (γ t)
  map_one_left t := radialContraction_one (γ t)
  prop' t s hs := by
    rcases hs with hs | hs
    · simp [hs]
    · rw [Set.mem_singleton_iff] at hs
      simp [hs]

/-- Every actual based fundamental-group element equals its identity. -/
theorem fundamentalGroup_eq_one (g : FundamentalGroup Disk center) : g = 1 := by
  induction g using Path.Homotopic.Quotient.ind with
  | mk γ =>
    change Path.Homotopic.Quotient.mk γ = Path.Homotopic.Quotient.mk (Path.refl center)
    exact Path.Homotopic.Quotient.eq.mpr ⟨basedLoopContraction γ⟩

theorem fundamentalGroupSubsingleton : Subsingleton (FundamentalGroup Disk center) :=
  ⟨fun g h => (fundamentalGroup_eq_one g).trans (fundamentalGroup_eq_one h).symm⟩
attribute [local instance] fundamentalGroupSubsingleton

/-- Actual abelianized loops are trivial, a consequence of the proved contraction. -/
theorem abelianLoopSubsingleton : Subsingleton (AbelianLoopModule center) := by
  have hab : ∀ a : Abelianization (FundamentalGroup Disk center), a = 1 := by
    intro a
    exact QuotientGroup.induction_on a (fun g => by
      change Abelianization.of g = 1
      rw [fundamentalGroup_eq_one g, map_one])
  refine ⟨fun a b => ?_⟩
  apply Additive.toMul.injective
  exact (hab _).trans (hab _).symm
attribute [local instance] abelianLoopSubsingleton

/-- Actual rationalized abelianized loops are trivial by the native tensor construction. -/
theorem loopTensorSubsingleton : Subsingleton (ℚ ⊗[ℤ] AbelianLoopModule center) := by
  infer_instance
attribute [local instance] loopTensorSubsingleton

/-- The genuine degree-one Hurewicz equivalence transfers this proved triviality to actual H1. -/
theorem h1Subsingleton : Subsingleton (H1Q Disk) := by
  refine ⟨fun a b => (degreeOneHurewiczQ center).symm.injective ?_⟩
  exact Subsingleton.elim _ _
attribute [local instance] h1Subsingleton

/-- Every element of the actual first rational singular-homology module is zero. -/
theorem h1_eq_zero (h : H1Q Disk) : h = 0 := Subsingleton.elim _ _

/-- Actual H1 coordinates in the zero-dimensional rational module. -/
def h1ZeroCoordinates : H1Q Disk ≃ₗ[ℚ] (Fin 0 → ℚ) :=
  LinearEquiv.ofSubsingleton _ _

/-- The exact standard disk has the proved homological-genus-zero relation. -/
theorem disk_hasHomologicalGenus_zero : HasHomologicalGenus Disk 0 := ⟨h1ZeroCoordinates⟩

theorem h1_finiteDimensional : FiniteDimensional ℚ (H1Q Disk) :=
  finiteDimensional_of_hasHomologicalGenus disk_hasHomologicalGenus_zero

theorem h1_finrank_zero : Module.finrank ℚ (H1Q Disk) = 0 := by
  simpa using finrank_of_hasHomologicalGenus disk_hasHomologicalGenus_zero

end KnotHolonomy.Geometry.StandardDiskHomology
