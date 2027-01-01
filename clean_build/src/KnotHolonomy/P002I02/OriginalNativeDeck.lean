import KnotHolonomy.P002I02.OriginalNativeCoverTopology
import Mathlib.Data.ZMod.Basic

/-! The original integer rotations descend to the exact native cyclic group.
The four-dimensional deck transformation is a fixed continuous linear
equivalence, including on the axis. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.P002I02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development.SingularAnalysis

def originalIntegerDeckCircleHom (nu : ℕ) : ℤ →+ Additive Circle where
  toFun k := Additive.ofMul (ASDAdjoint.deckCircle nu k)
  map_zero' := by simp [ASDAdjoint.deckCircle]
  map_add' := by
    intro j k
    change Circle.exp (2 * Real.pi * ((j + k : ℤ) : ℝ) / (nu : ℝ)) =
      Circle.exp (2 * Real.pi * (j : ℝ) / (nu : ℝ)) *
        Circle.exp (2 * Real.pi * (k : ℝ) / (nu : ℝ))
    rw [Int.cast_add, mul_add, add_div, Circle.exp_add]

theorem originalIntegerDeckCircleHom_order (nu : ℕ) :
    originalIntegerDeckCircleHom nu (nu : ℤ) = 0 := by
  change ASDAdjoint.deckCircle nu (nu : ℤ) = 1
  by_cases hn : nu = 0
  · simp [ASDAdjoint.deckCircle, hn]
  · have hn' : (nu : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    simp [ASDAdjoint.deckCircle, hn']

def originalZModDeckCircleHom (nu : ℕ) : ZMod nu →+ Additive Circle :=
  ZMod.lift nu ⟨originalIntegerDeckCircleHom nu, originalIntegerDeckCircleHom_order nu⟩

def originalZModDeckCircle (nu : ℕ) (g : ZMod nu) : Circle :=
  Additive.toMul (originalZModDeckCircleHom nu g)

theorem originalZModDeckCircle_intCast (nu : ℕ) (k : ℤ) :
    originalZModDeckCircle nu (k : ZMod nu) = ASDAdjoint.deckCircle nu k := by
  simp [originalZModDeckCircle, originalZModDeckCircleHom, originalIntegerDeckCircleHom]

theorem originalZModDeckCircle_zero (nu : ℕ) : originalZModDeckCircle nu 0 = 1 := by
  exact congrArg Additive.toMul (map_zero (originalZModDeckCircleHom nu))

theorem originalZModDeckCircle_add (nu : ℕ) (g h : ZMod nu) :
    originalZModDeckCircle nu (g + h) =
      originalZModDeckCircle nu g * originalZModDeckCircle nu h := by
  exact congrArg Additive.toMul (map_add (originalZModDeckCircleHom nu) g h)

theorem originalZModDeckCircle_pow (nu : ℕ) (g : ZMod nu) :
    originalZModDeckCircle nu g ^ nu = 1 := by
  have hg : nu • g = 0 := by simp [nsmul_eq_mul]
  have h := congrArg Additive.toMul (map_nsmul (originalZModDeckCircleHom nu) nu g)
  rw [hg, map_zero] at h
  exact h.symm

/-- Every actual root rotation occurs in this precise cyclic action. -/
theorem originalZModDeckCircle_surjective_roots {nu : ℕ} (hnu : 0 < nu)
    (c : Circle) (hc : c ^ nu = 1) : ∃ g : ZMod nu, originalZModDeckCircle nu g = c := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective c
  have h : Circle.exp ((nu : ℝ) * t) = 1 := by
    rw [Circle.exp_natCast_mul]
    exact hc
  obtain ⟨k, hk⟩ := Circle.exp_eq_one.mp h
  refine ⟨(k : ZMod nu), ?_⟩
  rw [originalZModDeckCircle_intCast, ASDAdjoint.deckCircle]
  congr 1
  apply (div_eq_iff (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hnu))).mpr
  calc
    2 * Real.pi * (k : ℝ) = (k : ℝ) * (2 * Real.pi) := by ring
    _ = (nu : ℝ) * t := hk.symm
    _ = t * (nu : ℝ) := mul_comm _ _

/-- Identity on the first two coordinates and the literal original rotation
on the last two, bundled without any arbitrary derivative selection. -/
def originalFullRotation (c : Circle) : Model 4 ≃L[ℝ] Model 4 :=
  (originalNormalSplit.trans
    ((ContinuousLinearEquiv.refl ℝ (Model 2)).prodCongr
      (CompatibleCover.normalRotation c).toContinuousLinearEquiv)).trans
    originalNormalSplit.symm

theorem originalNormalSplit_fullRotation (c : Circle) (z : Model 4) :
    originalNormalSplit (originalFullRotation c z) =
      (originalBaseProjection z, CompatibleCover.normalRotation c (ASDGeometry.normalProjection z)) := by
  simp [originalFullRotation, originalNormalSplit_apply]

theorem originalFullRotation_apply (c : Circle) (z : Model 4) :
    originalFullRotation c z = ASDGeometry.tangentialProjection z +
      ASDGeometry.normalInclusion (CompatibleCover.normalRotation c (ASDGeometry.normalProjection z)) := by
  have h := congrArg originalNormalSplit.symm (originalNormalSplit_fullRotation c z)
  simp only [originalNormalSplit.symm_apply_apply, originalNormalSplit_symm_apply] at h
  rw [h]
  congr 1
  ext i
  fin_cases i <;> simp [originalBaseProjection, originalBaseInclusion,
    ASDGeometry.tangentialProjection, EuclideanSpace.inner_single_left]

theorem originalFullRotation_one (z : Model 4) : originalFullRotation 1 z = z := by
  apply originalNormalSplit.injective
  rw [originalNormalSplit_fullRotation, CompatibleCover.normalRotation_one,
    originalNormalSplit_apply]

theorem originalFullRotation_mul (c e : Circle) (z : Model 4) :
    originalFullRotation (c * e) z = originalFullRotation c (originalFullRotation e z) := by
  apply originalNormalSplit.injective
  have hz := originalNormalSplit_fullRotation e z
  rw [originalNormalSplit_apply, Prod.mk.injEq] at hz
  rw [originalNormalSplit_fullRotation, originalNormalSplit_fullRotation, hz.1, hz.2,
    CompatibleCover.normalRotation_mul]

theorem originalFullRotation_uniformizingCoordinates (nu : ℕ) (c : Circle)
    (hc : c ^ nu = 1) (z : Model 4) :
    ASDGeometry.normalUniformizingCoordinates nu (originalFullRotation c z) =
      ASDGeometry.normalUniformizingCoordinates nu z := by
  apply originalNormalSplit.injective
  have hz := originalNormalSplit_fullRotation c z
  rw [originalNormalSplit_apply, Prod.mk.injEq] at hz
  rw [originalNormalSplit_uniformizingCoordinates, originalNormalSplit_uniformizingCoordinates,
    hz.1, hz.2, CompatibleCover.coverMap_deck nu c hc]

def originalNativeDeckLinear (nu : ℕ) (g : ZMod nu) : Model 4 ≃L[ℝ] Model 4 :=
  originalFullRotation (originalZModDeckCircle nu g)

theorem originalNativeDeckLinear_intCast (nu : ℕ) (k : ℤ) (z : Model 4) :
    originalNativeDeckLinear nu (k : ZMod nu) z = ASDAdjoint.deckCoordinates nu k z := by
  rw [originalNativeDeckLinear, originalZModDeckCircle_intCast, originalFullRotation_apply]
  rfl

theorem originalNativeDeckLinear_zero (nu : ℕ) (z : Model 4) :
    originalNativeDeckLinear nu 0 z = z := by
  rw [originalNativeDeckLinear, originalZModDeckCircle_zero, originalFullRotation_one]

theorem originalNativeDeckLinear_add (nu : ℕ) (g h : ZMod nu) (z : Model 4) :
    originalNativeDeckLinear nu (g + h) z =
      originalNativeDeckLinear nu g (originalNativeDeckLinear nu h z) := by
  rw [originalNativeDeckLinear, originalZModDeckCircle_add, originalFullRotation_mul]
  rfl

theorem originalNativeDeckLinear_uniformizingCoordinates (nu : ℕ) (g : ZMod nu) (z : Model 4) :
    ASDGeometry.normalUniformizingCoordinates nu (originalNativeDeckLinear nu g z) =
      ASDGeometry.normalUniformizingCoordinates nu z :=
  originalFullRotation_uniformizingCoordinates nu _ (originalZModDeckCircle_pow nu g) z

theorem originalUniformizingCoordinates_fibres {nu : ℕ} (hnu : 0 < nu) (z w : Model 4) :
    ASDGeometry.normalUniformizingCoordinates nu z = ASDGeometry.normalUniformizingCoordinates nu w ↔
      ∃ g : ZMod nu, originalNativeDeckLinear nu g z = w := by
  constructor
  · intro h
    have hs := congrArg originalNormalSplit h
    rw [originalNormalSplit_uniformizingCoordinates, originalNormalSplit_uniformizingCoordinates,
      Prod.mk.injEq] at hs
    obtain ⟨c, hc, hw⟩ := (originalNormalCover_fiber nu
      (ASDGeometry.normalProjection z) (ASDGeometry.normalProjection w)).mp hs.2.symm
    obtain ⟨g, hg⟩ := originalZModDeckCircle_surjective_roots hnu c hc
    refine ⟨g, originalNormalSplit.injective ?_⟩
    rw [originalNativeDeckLinear, hg, originalNormalSplit_fullRotation,
      originalNormalSplit_apply, hs.1, hw]
  · rintro ⟨g, rfl⟩
    exact (originalNativeDeckLinear_uniformizingCoordinates nu g z).symm

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}

theorem originalNativeDeckLinear_mem (nu : ℕ) (C : ASDGeometry.AdaptedNormalChart G)
    (g : ZMod nu) (z : Model 4) (hz : z ∈ ASDGeometry.uniformizingSource G nu C) :
    originalNativeDeckLinear nu g z ∈ ASDGeometry.uniformizingSource G nu C := by
  change ASDGeometry.normalUniformizingCoordinates nu (originalNativeDeckLinear nu g z) ∈ C.chart.source
  rwa [originalNativeDeckLinear_uniformizingCoordinates]

theorem originalNativeDeckLinear_projection (nu : ℕ) (C : ASDGeometry.AdaptedNormalChart G)
    (g : ZMod nu) (z : Model 4) :
    ASDGeometry.uniformizingMap G nu C (originalNativeDeckLinear nu g z) =
      ASDGeometry.uniformizingMap G nu C z := by
  change C.chart (ASDGeometry.normalUniformizingCoordinates nu (originalNativeDeckLinear nu g z)) = _
  rw [originalNativeDeckLinear_uniformizingCoordinates]
  rfl

theorem originalUniformizingMap_fibres {nu : ℕ} (hnu : 0 < nu)
    (C : ASDGeometry.AdaptedNormalChart G) (z w : Model 4)
    (hz : z ∈ ASDGeometry.uniformizingSource G nu C)
    (hw : w ∈ ASDGeometry.uniformizingSource G nu C) :
    ASDGeometry.uniformizingMap G nu C z = ASDGeometry.uniformizingMap G nu C w ↔
      ∃ g : ZMod nu, originalNativeDeckLinear nu g z = w := by
  rw [← originalUniformizingCoordinates_fibres hnu]
  exact ⟨fun h => C.chart.injOn hz hw h, fun h => congrArg C.chart h⟩

#print axioms originalNativeDeckLinear_intCast
#print axioms originalUniformizingCoordinates_fibres
#print axioms originalUniformizingMap_fibres

end KnotHolonomy.P002I02
