import KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalLinearMaps

/-!
# Actual unit-sphere action of a real linear isometry

The original point-complement connecting map and original radial normalization
transport the proved local determinant-sign action to the same singular sphere
homology. In real dimension three the actual antipodal map acts by negation.
This action is independent of the chosen generator; it does not select an
absolute boundary orientation or assign any actual linking number.
-/
noncomputable section
open CategoryTheory ContinuousMap Metric Set Module
open scoped Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
namespace KnotHolonomy.Handoff20261011.IntegralHurewiczSphereSigns
open DifferentialGeometry.Topology
open IntegralSingularLoopClass

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The actual restriction of the same real linear isometry to the unit sphere. -/
def unitSphereMap (A : E ≃ₗᵢ[ℝ] E) : C(sphere (0 : E) 1, sphere (0 : E) 1) :=
  toContinuousMap (A.toHomeomorph.subtype (fun x => by
    change (x ∈ sphere (0 : E) 1) ↔ A x ∈ sphere (0 : E) 1
    simp only [mem_sphere, dist_zero_right, A.norm_map]) :
      sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1)

@[simp] theorem unitSphereMap_coe (A : E ≃ₗᵢ[ℝ] E) (x : sphere (0 : E) 1) :
    (unitSphereMap A x : E) = A (x : E) := rfl

/-- The original isometry preserves the original point complement. -/
theorem isometry_mapsTo_pointComplement (A : E ≃ₗᵢ[ℝ] E) :
    MapsTo A ({0}ᶜ : Set E) ({0}ᶜ : Set E) :=
  fun _ hx h => hx (A.injective (h.trans (map_zero A).symm))

/-- The original radial normalization commutes with the same isometry. -/
theorem unitSphereMap_radial (A : E ≃ₗᵢ[ℝ] E) :
    (puncturedSpaceSphereHomotopyEquiv E).toFun.comp
      (singularPairRestriction (toContinuousMap A) (isometry_mapsTo_pointComplement A)) =
    (unitSphereMap A).comp (puncturedSpaceSphereHomotopyEquiv E).toFun := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  change ((puncturedSpaceSphereHomotopyEquiv E).toFun
      (singularPairRestriction (toContinuousMap A) (isometry_mapsTo_pointComplement A) x) : E) =
    A ((puncturedSpaceSphereHomotopyEquiv E).toFun x : E)
  rw [puncturedSpaceSphereHomotopyEquiv_apply, puncturedSpaceSphereHomotopyEquiv_apply]
  change ‖A (x : E)‖⁻¹ • A (x : E) = A (‖(x : E)‖⁻¹ • (x : E))
  rw [A.norm_map, map_smul]

/-- The actual point-complement connecting map followed by actual radial normalization. -/
def localToSphereZ (n : ℕ) (hn : n ≠ 0) :
    integralRelativeHomology (n + 1) ({0}ᶜ : Set E) ≃ₗ[ℤ]
      HnZ n (sphere (0 : E) 1) :=
  (integralRelativeConnectingEquivOfContractible n hn ({0}ᶜ : Set E)).trans
    (integralPuncturedSpaceSphereHomologyEquiv E n)

/-- Naturality is proved from the original pair map and the literal radial square. -/
theorem localToSphereZ_natural (n : ℕ) (hn : n ≠ 0) (A : E ≃ₗᵢ[ℝ] E)
    (a : integralRelativeHomology (n + 1) ({0}ᶜ : Set E)) :
    localToSphereZ n hn
      (integralRelativeHomologyMap (n + 1) (toContinuousMap A)
        (isometry_mapsTo_pointComplement A) a) =
    ((HnFunctorZ n).map (TopCat.ofHom (unitSphereMap A))).hom (localToSphereZ n hn a) := by
  have hsquare :
      (integralSingularHomologyMap n (puncturedSpaceSphereHomotopyEquiv E).toFun).comp
        (integralSingularHomologyMap n
          (singularPairRestriction (toContinuousMap A) (isometry_mapsTo_pointComplement A))) =
      (integralSingularHomologyMap n (unitSphereMap A)).comp
        (integralSingularHomologyMap n (puncturedSpaceSphereHomotopyEquiv E).toFun) := by
    simpa only [integralSingularHomologyMap_comp] using
      congrArg (integralSingularHomologyMap n) (unitSphereMap_radial A)
  have hconnect := LinearMap.congr_fun
    (integralRelativeConnecting_natural n (toContinuousMap A)
      (isometry_mapsTo_pointComplement A)) a
  simp only [LinearMap.comp_apply] at hconnect
  change integralSingularHomologyMap n (puncturedSpaceSphereHomotopyEquiv E).toFun
      (integralRelativeConnecting n ({0}ᶜ : Set E)
        (integralRelativeHomologyMap (n + 1) (toContinuousMap A)
          (isometry_mapsTo_pointComplement A) a)) =
    integralSingularHomologyMap n (unitSphereMap A)
      (integralSingularHomologyMap n (puncturedSpaceSphereHomotopyEquiv E).toFun
        (integralRelativeConnecting n ({0}ᶜ : Set E) a))
  rw [← hconnect]
  exact LinearMap.congr_fun hsquare (integralRelativeConnecting n ({0}ᶜ : Set E) a)

/-- The actual top-sphere action is the proved determinant sign, on every original class. -/
theorem unitSphereMap_homology_sign [FiniteDimensional ℝ E]
    (n : ℕ) (hn : n ≠ 0) (hd : finrank ℝ E = n + 1) (A : E ≃ₗᵢ[ℝ] E)
    (h : HnZ n (sphere (0 : E) 1)) :
    ((HnFunctorZ n).map (TopCat.ofHom (unitSphereMap A))).hom h =
      (SignType.sign (LinearMap.det A.toContinuousLinearEquiv.toLinearMap) : ℤ) • h := by
  let e := localToSphereZ (E := E) n hn
  have hl := integralRelativeHomologyMap_linearEquiv_eq_det_sign A.toContinuousLinearEquiv
  have hA : toContinuousMap A.toContinuousLinearEquiv = toContinuousMap A := by
    ext x
    rfl
  rw [hd] at hl
  simp only [hA] at hl
  have hv := LinearMap.congr_fun hl (e.symm h)
  change integralRelativeHomologyMap (n + 1) (toContinuousMap A)
      (isometry_mapsTo_pointComplement A) (e.symm h) =
    (SignType.sign (LinearMap.det A.toContinuousLinearEquiv.toLinearMap) : ℤ) •
      (e.symm h) at hv
  have hnat := localToSphereZ_natural n hn A (e.symm h)
  change e
      (integralRelativeHomologyMap (n + 1) (toContinuousMap A)
        (isometry_mapsTo_pointComplement A) (e.symm h)) =
    ((HnFunctorZ n).map (TopCat.ofHom (unitSphereMap A))).hom (e (e.symm h)) at hnat
  rw [hv, map_zsmul, e.apply_symm_apply] at hnat
  exact hnat.symm

/-- The exact antipodal map of the original Euclidean unit sphere. -/
def sphereAntipodal : C(sphere (0 : E) 1, sphere (0 : E) 1) :=
  unitSphereMap (LinearIsometryEquiv.neg ℝ)

@[simp] theorem sphereAntipodal_coe (x : sphere (0 : E) 1) :
    (sphereAntipodal x : E) = -(x : E) := rfl

/-- In ambient real dimension three, antipodal acts by minus identity on actual integral H2. -/
theorem sphereAntipodal_H2 [FiniteDimensional ℝ E] (hd : finrank ℝ E = 3)
    (h : HnZ 2 (sphere (0 : E) 1)) :
    ((HnFunctorZ 2).map (TopCat.ofHom (sphereAntipodal (E := E)))).hom h = -h := by
  let A : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have hlin : A.toContinuousLinearEquiv.toLinearMap =
      (-1 : ℝ) • (LinearMap.id : E →ₗ[ℝ] E) := by
    ext x
    simp [A]
  have hdet : LinearMap.det A.toContinuousLinearEquiv.toLinearMap = (-1 : ℝ) := by
    rw [hlin, LinearMap.det_smul, LinearMap.det_id, hd]
    norm_num
  have hsign : (SignType.sign (LinearMap.det A.toContinuousLinearEquiv.toLinearMap) : ℤ) = -1 := by
    rw [hdet]
    norm_num
  have hmap := unitSphereMap_homology_sign 2 (by decide) hd A h
  rw [hsign] at hmap
  simpa only [sphereAntipodal, A, neg_one_zsmul] using hmap

end KnotHolonomy.Handoff20261011.IntegralHurewiczSphereSigns
