import KnotHolonomy.P002I02.OriginalOffAxisDensity
import KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCoverFibers
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
Exact topological preparation for the original native atlas. All maps below
use the original radius-preserving normal angle cover and the original four
coordinates. No axis is removed and no alternate atlas is assumed.
-/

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

/-- The first two original coordinates, bundled as their literal linear map. -/
def originalBaseProjection : Model 4 →L[ℝ] Model 2 :=
  (innerSL ℝ (EuclideanSpace.basisFun (Fin 4) ℝ 0)).smulRight
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
    (innerSL ℝ (EuclideanSpace.basisFun (Fin 4) ℝ 1)).smulRight
      (EuclideanSpace.basisFun (Fin 2) ℝ 1)

def originalBaseInclusion : Model 2 →L[ℝ] Model 4 :=
  (innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 0)).smulRight
      (EuclideanSpace.basisFun (Fin 4) ℝ 0) +
    (innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 1)).smulRight
      (EuclideanSpace.basisFun (Fin 4) ℝ 1)

theorem originalBaseProjection_eq (z : Model 4) :
    originalBaseProjection z = ASDGeometry.baseCoordinates z := by
  ext i
  fin_cases i <;> simp [originalBaseProjection, ASDGeometry.baseCoordinates,
    EuclideanSpace.inner_single_left]

/-- Split only the existing ordered coordinates into their tangential and
normal pairs. This is an exact coordinate equivalence, not a new base space. -/
def originalNormalSplitLinear : Model 4 ≃ₗ[ℝ] Model 2 × Model 2 where
  toFun z := (originalBaseProjection z, ASDGeometry.normalProjection z)
  invFun p := originalBaseInclusion p.1 + ASDGeometry.normalInclusion p.2
  map_add' := by intro z w; simp
  map_smul' := by intro r z; simp
  left_inv := by
    intro z
    ext i
    fin_cases i <;> simp [originalBaseProjection, originalBaseInclusion,
      ASDGeometry.normalProjection, ASDGeometry.normalInclusion,
      EuclideanSpace.inner_single_left]
  right_inv := by
    intro p
    apply Prod.ext <;> ext i <;> fin_cases i <;>
      simp [originalBaseProjection, originalBaseInclusion, ASDGeometry.normalProjection,
        ASDGeometry.normalInclusion, EuclideanSpace.inner_single_left]

def originalNormalSplit : Model 4 ≃L[ℝ] Model 2 × Model 2 :=
  originalNormalSplitLinear.toContinuousLinearEquiv

theorem originalNormalSplit_apply (z : Model 4) :
    originalNormalSplit z = (originalBaseProjection z, ASDGeometry.normalProjection z) := rfl

theorem originalNormalSplit_symm_apply (p : Model 2 × Model 2) :
    originalNormalSplit.symm p = originalBaseInclusion p.1 + ASDGeometry.normalInclusion p.2 := rfl

theorem originalNormalSplit_uniformizingCoordinates (nu : ℕ) (z : Model 4) :
    originalNormalSplit (ASDGeometry.normalUniformizingCoordinates nu z) =
      (originalBaseProjection z, NormalCone.coverMap nu (ASDGeometry.normalProjection z)) := by
  apply Prod.ext
  · ext i
    fin_cases i <;> simp [originalNormalSplit_apply, originalBaseProjection,
      ASDGeometry.normalUniformizingCoordinates, ASDGeometry.tangentialProjection,
      ASDGeometry.normalInclusion, EuclideanSpace.inner_single_left]
  · exact originalNormalUniformizingCoordinates_normalProjection nu z

/-- Full surjectivity, including the axis, of the literal original four
dimensional normal cover. -/
theorem originalUniformizingCoordinates_surjective {nu : ℕ} (hnu : 0 < nu) :
    Surjective (ASDGeometry.normalUniformizingCoordinates nu) := by
  intro y
  obtain ⟨w, hw⟩ := NormalCone.coverMap_surjective (Nat.ne_of_gt hnu)
    (ASDGeometry.normalProjection y)
  let z := originalNormalSplit.symm (originalBaseProjection y, w)
  refine ⟨z, originalNormalSplit.injective ?_⟩
  rw [originalNormalSplit_uniformizingCoordinates, originalNormalSplit_apply]
  have hz := originalNormalSplit.apply_symm_apply (originalBaseProjection y, w)
  change (originalBaseProjection z, ASDGeometry.normalProjection z) =
    (originalBaseProjection y, w) at hz
  rw [Prod.mk.injEq] at hz
  rw [hz.1, hz.2, hw]

/-- The norm-preserving original angle cover is proper, including at zero. -/
theorem originalNormalCover_proper (nu : ℕ) : IsProperMap (NormalCone.coverMap nu) := by
  apply isProperMap_of_comp_of_t2 (ASDGeometry.normalCoverMap_continuous nu)
    (g := dist (0 : Model 2)) (by fun_prop)
  have heq : dist (0 : Model 2) ∘ NormalCone.coverMap nu = dist (0 : Model 2) := by
    funext x
    simp only [Function.comp_apply, dist_zero_left, NormalCone.coverMap_norm]
  rw [heq]
  exact isProperMap_dist (0 : Model 2)

/-- The original orbit description also holds on the axis. -/
theorem originalNormalCover_fiber (nu : ℕ) (z w : Model 2) :
    NormalCone.coverMap nu w = NormalCone.coverMap nu z ↔
      ∃ c : Circle, c ^ nu = 1 ∧ w = CompatibleCover.normalRotation c z := by
  by_cases hz : z = 0
  · subst z
    constructor
    · intro h
      have hw : ‖w‖ = 0 := by
        simpa only [NormalCone.coverMap_norm, norm_zero] using congrArg norm h
      refine ⟨1, one_pow _, ?_⟩
      rw [norm_eq_zero.mp hw, map_zero]
    · rintro ⟨c, hc, rfl⟩
      exact CompatibleCover.coverMap_deck nu c hc 0
  · exact CompatibleCover.coverMap_fiber_iff nu hz w

theorem originalNormalCover_saturation (nu : ℕ) (U : Set (Model 2)) :
    NormalCone.coverMap nu ⁻¹' (NormalCone.coverMap nu '' U) =
      ⋃ c : {c : Circle // c ^ nu = 1}, CompatibleCover.normalRotation c.val '' U := by
  ext w
  constructor
  · rintro ⟨z, hz, heq⟩
    obtain ⟨c, hc, hw⟩ := (originalNormalCover_fiber nu z w).mp heq.symm
    exact mem_iUnion.mpr ⟨⟨c, hc⟩, z, hz, hw.symm⟩
  · intro hw
    obtain ⟨c, z, hz, rfl⟩ := mem_iUnion.mp hw
    exact ⟨z, hz, (CompatibleCover.coverMap_deck nu c.val c.property z).symm⟩

/-- Openness is proved from the exact compact-fibre quotient and the actual
rotation saturation; no local inverse at the branch axis is assumed. -/
theorem originalNormalCover_open {nu : ℕ} (hnu : 0 < nu) :
    IsOpenMap (NormalCone.coverMap nu) := by
  have hq := (originalNormalCover_proper nu).isClosedMap.isQuotientMap
    (ASDGeometry.normalCoverMap_continuous nu)
    (NormalCone.coverMap_surjective (Nat.ne_of_gt hnu))
  intro U hU
  apply hq.isCoinducing.isOpen_preimage.mp
  rw [originalNormalCover_saturation]
  exact isOpen_iUnion fun c =>
    (CompatibleCover.normalRotation c.val).toHomeomorph.isOpenMap U hU

theorem originalUniformizingCoordinates_open {nu : ℕ} (hnu : 0 < nu) :
    IsOpenMap (ASDGeometry.normalUniformizingCoordinates nu) := by
  have heq : ASDGeometry.normalUniformizingCoordinates nu =
      originalNormalSplit.symm ∘ Prod.map id (NormalCone.coverMap nu) ∘
        originalNormalSplit := by
    funext z
    apply originalNormalSplit.injective
    simpa only [Function.comp_apply, originalNormalSplit.apply_symm_apply,
      originalNormalSplit_apply, Prod.map_apply, id_eq] using
      originalNormalSplit_uniformizingCoordinates nu z
  rw [heq]
  exact originalNormalSplit.symm.toHomeomorph.isOpenMap.comp
    ((IsOpenMap.id.prodMap (originalNormalCover_open hnu)).comp
      originalNormalSplit.toHomeomorph.isOpenMap)

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}

/-- The exact original full uniformizer has the full target of its adapted
normal chart, not just the punctured target. -/
theorem originalUniformizingMap_image_source (nu : ℕ) (hnu : 0 < nu)
    (C : ASDGeometry.AdaptedNormalChart G) :
    ASDGeometry.uniformizingMap G nu C '' ASDGeometry.uniformizingSource G nu C =
      C.chart.target := by
  apply Set.Subset.antisymm
  · rintro q ⟨z, hz, rfl⟩
    exact C.chart.map_source hz
  · intro q hq
    obtain ⟨z, hz⟩ := originalUniformizingCoordinates_surjective hnu (C.chart.symm q)
    refine ⟨z, ?_, ?_⟩
    · change ASDGeometry.normalUniformizingCoordinates nu z ∈ C.chart.source
      rw [hz]
      exact C.chart.map_target hq
    · change C.chart (ASDGeometry.normalUniformizingCoordinates nu z) = q
      rw [hz]
      exact C.chart.right_inv hq

theorem originalUniformizingMap_open (nu : ℕ) (hnu : 0 < nu)
    (C : ASDGeometry.AdaptedNormalChart G) (U : Set (Model 4))
    (hU : IsOpen U) (hsub : U ⊆ ASDGeometry.uniformizingSource G nu C) :
    IsOpen (ASDGeometry.uniformizingMap G nu C '' U) := by
  have hU' := originalUniformizingCoordinates_open hnu U hU
  have hsub' : ASDGeometry.normalUniformizingCoordinates nu '' U ⊆ C.chart.source := by
    rintro _ ⟨x, hx, rfl⟩
    exact hsub hx
  simpa only [ASDGeometry.uniformizingMap, Set.image_image, Function.comp_def] using
    C.chart.isOpen_image_of_subset_source hU' hsub'

theorem originalSurfacePoint_fullUniformizer_lift
    (E : ASDSectors.FramedSU2Bundle.{u} d G) {nu : ℕ} {omega : ℝ}
    (L : ASDAdjoint.OrbifoldAtlas E nu omega) (p : Completion.Surface d) :
    ∃ z : Model 4, z ∈ ASDGeometry.uniformizingSource G nu (L.charts p).chart ∧
      ASDGeometry.uniformizingMap G nu (L.charts p).chart z = Completion.surfaceMap d p := by
  have h := L.covers_surface p
  rw [← originalUniformizingMap_image_source nu (L.charts p).positive_order] at h
  exact h

#print axioms originalUniformizingCoordinates_surjective
#print axioms originalUniformizingCoordinates_open
#print axioms originalUniformizingMap_open
#print axioms originalUniformizingMap_image_source
#print axioms originalSurfacePoint_fullUniformizer_lift

end KnotHolonomy.P002I02
