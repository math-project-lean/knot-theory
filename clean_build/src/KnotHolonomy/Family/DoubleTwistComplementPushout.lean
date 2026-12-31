import KnotHolonomy.Family.DoubleTwistCutBoundaryAction
import KnotHolonomy.Family.DoubleTwistComplementInfinity
import KnotHolonomy.Family.DoubleTwistCutMeridianComparison
import KnotHolonomy.Topology.BasedVanKampen
import Mathlib.GroupTheory.PresentedGroup

/-! Actual whole spatial-complement group pushout and actual geometric
four-generator/four-relator presentation. The Free2 word VALUES are noncomputable
images of actual based inclusions. They are not assumed CPresentation strings.
Both inverse maps are proved from actual SVK and native quotient universal properties. -/
noncomputable section
open Set Function
open scoped unitInterval

set_option maxHeartbeats 100000
namespace KnotHolonomy.Family.DoubleTwistComplementPushout
open DoubleTwistComplementCover DoubleTwistOverlapRetraction
open DoubleTwistUntwistedFactorGeometry
open DoubleTwistSharpCapPi1 DoubleTwistCutBoundaryAction
open KnotHolonomy.Topology
open FourPuncturedPlane FourPuncturedPlaneFree

abbrev SpatialGroup (m : ℕ) := FundamentalGroup (SpatialComplement m) (coverBasePoint m)
abbrev LeftGroup (m : ℕ) := FundamentalGroup (LeftFactor m) (leftBasePoint m)
abbrev RightGroup (m : ℕ) := FundamentalGroup (RightFactor m) (rightBasePoint m)
abbrev IntersectionGroup (m : ℕ) := FundamentalGroup (Overlap m) (overlapBasePoint m)

def overlapToLeft (m : ℕ) : IntersectionGroup m →* LeftGroup m :=
  FundamentalGroup.map (BasedVanKampen.leftMap (leftRegion m) (rightRegion m)) (overlapBasePoint m)
def overlapToRight (m : ℕ) : IntersectionGroup m →* RightGroup m :=
  FundamentalGroup.map (BasedVanKampen.rightMap (leftRegion m) (rightRegion m)) (overlapBasePoint m)
def leftToSpatial (m : ℕ) : LeftGroup m →* SpatialGroup m :=
  FundamentalGroup.map (BasedVanKampen.ambientMap (leftRegion m)) (leftBasePoint m)
def rightToSpatial (m : ℕ) : RightGroup m →* SpatialGroup m :=
  FundamentalGroup.map (BasedVanKampen.ambientMap (rightRegion m)) (rightBasePoint m)

/-- These aliases reuse the literal existing original cut inclusions and basepoints. -/
def planeToLeft (m : ℕ) : PlaneGroup →* LeftGroup m :=
  FundamentalGroup.mapOfEq (leftCutInclusion m) (leftCutInclusion_basePoint m)
def planeToRight (m : ℕ) : PlaneGroup →* RightGroup m :=
  FundamentalGroup.mapOfEq (rightCutInclusion m) (rightCutInclusion_basePoint m)

/-- The actual slab is nonempty convex, and the actual product homeomorphism supplies PC. -/
theorem overlap_pathConnected (m : ℕ) : PathConnectedSpace (Overlap m) := by
  have hs : IsPathConnected (slabInterval m) :=
    (convex_Ioo (cutAxis m - 1) (cutAxis m + 1)).isPathConnected
      ⟨cutAxis m, by constructor <;> linarith⟩
  let : PathConnectedSpace (Slab m) := isPathConnected_iff_pathConnectedSpace.mp hs
  exact (overlapProductHomeomorph m).symm.pathConnectedSpace

theorem cover_square (m : ℕ) :
    (leftToSpatial m).comp (overlapToLeft m) = (rightToSpatial m).comp (overlapToRight m) := by
  apply MonoidHom.ext
  intro q
  change (q.toPath.map (BasedVanKampen.leftMap (leftRegion m) (rightRegion m))).map
    (BasedVanKampen.ambientMap (leftRegion m)) =
    (q.toPath.map (BasedVanKampen.rightMap (leftRegion m) (rightRegion m))).map
    (BasedVanKampen.ambientMap (rightRegion m))
  rw [← Path.Homotopic.Quotient.map_comp, ← Path.Homotopic.Quotient.map_comp]
  rfl

theorem overlapToLeft_cut (m : ℕ) (j : Fin 4) :
    overlapToLeft m (overlapPlanarMeridianClass m j) = planeToLeft m (meridianClass j) := by
  rw [overlapPlanarMeridianClass_map]
  unfold planeToLeft
  rw [FundamentalGroup.mapOfEq_apply]
  change ((meridianClass j).toPath.map (planeInclusion m)).map
    (BasedVanKampen.leftMap (leftRegion m) (rightRegion m)) =
    ((meridianClass j).toPath.map (leftCutInclusion m)).cast _ _
  rw [← Path.Homotopic.Quotient.map_comp]
  rfl

theorem overlapToRight_cut (m : ℕ) (j : Fin 4) :
    overlapToRight m (overlapPlanarMeridianClass m j) = planeToRight m (meridianClass j) := by
  rw [overlapPlanarMeridianClass_map]
  unfold planeToRight
  rw [FundamentalGroup.mapOfEq_apply]
  change ((meridianClass j).toPath.map (planeInclusion m)).map
    (BasedVanKampen.rightMap (leftRegion m) (rightRegion m)) =
    ((meridianClass j).toPath.map (rightCutInclusion m)).cast _ _
  rw [← Path.Homotopic.Quotient.map_comp]
  rfl

theorem intersection_hom_ext (m : ℕ) (G : Type*) [Group G]
    (f g : IntersectionGroup m →* G)
    (h : ∀ j, f (overlapPlanarMeridianClass m j) = g (overlapPlanarMeridianClass m j)) : f = g := by
  obtain ⟨k, hk, hu⟩ := overlapFourMeridianUniversal m G (fun j => f (overlapPlanarMeridianClass m j))
  exact (hu f (fun _ => rfl)).trans (hu g (fun j => (h j).symm)).symm

/-- Every topology/basepoint input is supplied by the frozen actual cover, not a certificate. -/
theorem spatialCoverUniversal (m : ℕ) (G : Type) [Group G]
    (fL : LeftGroup m →* G) (fR : RightGroup m →* G)
    (h : fL.comp (overlapToLeft m) = fR.comp (overlapToRight m)) :
    ∃! f : SpatialGroup m →* G, f.comp (leftToSpatial m) = fL ∧ f.comp (rightToSpatial m) = fR := by
  let : PathConnectedSpace (LeftFactor m) := originalLeft_pathConnected m
  let : PathConnectedSpace (RightFactor m) := originalRight_pathConnected m
  let : PathConnectedSpace (Overlap m) := overlap_pathConnected m
  exact BasedVanKampen.basedOpenCoverUniversal (leftRegion m) (rightRegion m)
    (coverBasePoint m) (coverBasePoint_mem_intersection m)
    (leftRegion_isOpen m) (rightRegion_isOpen m) (leftRegion_union_rightRegion m) G fL fR h

theorem spatial_hom_ext (m : ℕ) (G : Type) [Group G]
    (f g : SpatialGroup m →* G)
    (hL : f.comp (leftToSpatial m) = g.comp (leftToSpatial m))
    (hR : f.comp (rightToSpatial m) = g.comp (rightToSpatial m)) : f = g := by
  have hc : (f.comp (leftToSpatial m)).comp (overlapToLeft m) =
      (f.comp (rightToSpatial m)).comp (overlapToRight m) := by
    change f.comp ((leftToSpatial m).comp (overlapToLeft m)) =
      f.comp ((rightToSpatial m).comp (overlapToRight m))
    rw [cover_square]
  obtain ⟨k, hk, hu⟩ := spatialCoverUniversal m G (f.comp (leftToSpatial m)) (f.comp (rightToSpatial m)) hc
  exact (hu f ⟨rfl, rfl⟩).trans (hu g ⟨hL.symm, hR.symm⟩).symm

/-- NONCOMPUTABLE actual geometric image word, without a guessed string. -/
def actualLeftWord (m : ℕ) (j : Fin 4) : FreeGroup (Fin 2) :=
  originalLeftPi1EquivFree m (planeToLeft m (meridianClass j))
def actualRightWord (m : ℕ) (j : Fin 4) : FreeGroup (Fin 2) :=
  originalRightPi1EquivFree m (planeToRight m (meridianClass j))

theorem actualLeftWord_eq_annular (m : ℕ) (j : Fin 4) :
    actualLeftWord m j = leftSharpFrozenBasePi1EquivFree m
      (straightLeftCutHom m (kPlaneGroupEquiv m (meridianClass j))) :=
  originalLeftPi1EquivFree_annular m (meridianClass j)
theorem actualRightWord_eq_annular (m : ℕ) (j : Fin 4) :
    actualRightWord m j = rightSharpFrozenBasePi1EquivFree m
      (straightRightCutHom m (lPlaneGroupEquiv m (meridianClass j))) :=
  originalRightPi1EquivFree_annular m (meridianClass j)

/-- Literal equality transport; this carries no geometric or group-isomorphism assumption. -/
private def basedEquivOfEq {Y G : Type} [TopologicalSpace Y] [Group G]
    {b b' : Y} (h : b = b') (E : FundamentalGroup Y b ≃* G) : FundamentalGroup Y b' ≃* G := by
  rw [← h]
  exact E

private theorem transportedEquiv_mapOfEq {X Y G : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [Group G] {a : X} {b b' : Y}
    (h : b = b') (E : FundamentalGroup Y b ≃* G) (f : C(X, Y)) (hf : f a = b)
    (r : FundamentalGroup X a) :
    (basedEquivOfEq h E) (FundamentalGroup.mapOfEq f (hf.trans h) r) =
      E (FundamentalGroup.mapOfEq f hf r) := by
  cases h
  rfl

/-- The first original cut loop is fixed by the actual K untwist and is the literal left sharp basis loop. -/
theorem actualLeftWord_zero (m : ℕ) : actualLeftWord m 0 = FreeGroup.of 0 := by
  rw [actualLeftWord_eq_annular, kPlaneGroupEquiv_meridianClass m 0 (Or.inl rfl)]
  change (basedEquivOfEq (DoubleTwistSharpCapOpenCover.basePoint_left m)
    (cutPi1EquivFree m 0))
      (FundamentalGroup.mapOfEq (cutMap m 0)
        ((cutMap_base m 0).trans (DoubleTwistSharpCapOpenCover.basePoint_left m)) (meridianClass 0)) = _
  have h := transportedEquiv_mapOfEq (DoubleTwistSharpCapOpenCover.basePoint_left m)
    (cutPi1EquivFree m 0) (cutMap m 0) (cutMap_base m 0) (meridianClass 0)
  exact h.trans (by simpa [normalizedCutWord, cutMeridianClass, cutHom] using cutPi1EquivFree_cutMeridian m 0 0)

abbrev CutGenerator := (Fin 2) ⊕ (Fin 2)
def cutRelator (m : ℕ) (j : Fin 4) : FreeGroup CutGenerator :=
  FreeGroup.map Sum.inl (actualLeftWord m j) * (FreeGroup.map Sum.inr (actualRightWord m j))⁻¹
def cutRelations (m : ℕ) : Set (FreeGroup CutGenerator) := range (cutRelator m)
abbrev CutPresented (m : ℕ) := PresentedGroup (cutRelations m)

def leftToPresented (m : ℕ) : LeftGroup m →* CutPresented m :=
  ((PresentedGroup.mk (cutRelations m)).comp (FreeGroup.map Sum.inl)).comp (originalLeftPi1EquivFree m).toMonoidHom
def rightToPresented (m : ℕ) : RightGroup m →* CutPresented m :=
  ((PresentedGroup.mk (cutRelations m)).comp (FreeGroup.map Sum.inr)).comp (originalRightPi1EquivFree m).toMonoidHom

def spatialGenerator (m : ℕ) : CutGenerator → SpatialGroup m := Sum.elim
  (fun i => leftToSpatial m ((originalLeftPi1EquivFree m).symm (FreeGroup.of i)))
  (fun i => rightToSpatial m ((originalRightPi1EquivFree m).symm (FreeGroup.of i)))

private theorem liftSumLeft {A B G : Type} [Group A] [Group B] [Group G]
    (eL : A ≃* FreeGroup (Fin 2)) (eR : B ≃* FreeGroup (Fin 2))
    (fL : A →* G) (fR : B →* G) (w : FreeGroup (Fin 2)) :
    FreeGroup.lift (Sum.elim (fun i => fL (eL.symm (FreeGroup.of i)))
      (fun i => fR (eR.symm (FreeGroup.of i)))) (FreeGroup.map Sum.inl w) = fL (eL.symm w) := by
  have h : (FreeGroup.lift (Sum.elim (fun i => fL (eL.symm (FreeGroup.of i)))
      (fun i => fR (eR.symm (FreeGroup.of i))))).comp (FreeGroup.map Sum.inl) =
      fL.comp eL.symm.toMonoidHom := by
    apply FreeGroup.ext_hom
    intro i
    change FreeGroup.lift _ (FreeGroup.map Sum.inl (FreeGroup.of i)) = fL (eL.symm (FreeGroup.of i))
    rw [FreeGroup.map.of, FreeGroup.lift_apply_of]
    rfl
  exact DFunLike.congr_fun h w

private theorem liftSumRight {A B G : Type} [Group A] [Group B] [Group G]
    (eL : A ≃* FreeGroup (Fin 2)) (eR : B ≃* FreeGroup (Fin 2))
    (fL : A →* G) (fR : B →* G) (w : FreeGroup (Fin 2)) :
    FreeGroup.lift (Sum.elim (fun i => fL (eL.symm (FreeGroup.of i)))
      (fun i => fR (eR.symm (FreeGroup.of i)))) (FreeGroup.map Sum.inr w) = fR (eR.symm w) := by
  have h : (FreeGroup.lift (Sum.elim (fun i => fL (eL.symm (FreeGroup.of i)))
      (fun i => fR (eR.symm (FreeGroup.of i))))).comp (FreeGroup.map Sum.inr) =
      fR.comp eR.symm.toMonoidHom := by
    apply FreeGroup.ext_hom
    intro i
    change FreeGroup.lift _ (FreeGroup.map Sum.inr (FreeGroup.of i)) = fR (eR.symm (FreeGroup.of i))
    rw [FreeGroup.map.of, FreeGroup.lift_apply_of]
    rfl
  exact DFunLike.congr_fun h w

private theorem spatialGenerator_left_word (m : ℕ) (w : FreeGroup (Fin 2)) :
    FreeGroup.lift (spatialGenerator m) (FreeGroup.map Sum.inl w) =
      leftToSpatial m ((originalLeftPi1EquivFree m).symm w) :=
  liftSumLeft (originalLeftPi1EquivFree m) (originalRightPi1EquivFree m)
    (leftToSpatial m) (rightToSpatial m) w
private theorem spatialGenerator_right_word (m : ℕ) (w : FreeGroup (Fin 2)) :
    FreeGroup.lift (spatialGenerator m) (FreeGroup.map Sum.inr w) =
      rightToSpatial m ((originalRightPi1EquivFree m).symm w) :=
  liftSumRight (originalLeftPi1EquivFree m) (originalRightPi1EquivFree m)
    (leftToSpatial m) (rightToSpatial m) w

def spatialCutMeridian (m : ℕ) (j : Fin 4) : SpatialGroup m :=
  leftToSpatial m (planeToLeft m (meridianClass j))
theorem spatialCutMeridian_right (m : ℕ) (j : Fin 4) :
    spatialCutMeridian m j = rightToSpatial m (planeToRight m (meridianClass j)) := by
  unfold spatialCutMeridian
  rw [← overlapToLeft_cut, ← overlapToRight_cut]
  exact DFunLike.congr_fun (cover_square m) (overlapPlanarMeridianClass m j)

theorem spatialGenerator_kills_relations (m : ℕ) :
    ∀ r ∈ cutRelations m, FreeGroup.lift (spatialGenerator m) r = 1 := by
  rintro r ⟨j, rfl⟩
  rw [cutRelator, map_mul, map_inv, spatialGenerator_left_word, spatialGenerator_right_word,
    actualLeftWord, actualRightWord, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
  apply mul_inv_eq_one.mpr
  exact spatialCutMeridian_right m j

def presentedToSpatial (m : ℕ) : CutPresented m →* SpatialGroup m :=
  PresentedGroup.toGroup (spatialGenerator_kills_relations m)

theorem presented_factor_compatibility (m : ℕ) :
    (leftToPresented m).comp (overlapToLeft m) = (rightToPresented m).comp (overlapToRight m) := by
  apply intersection_hom_ext m
  intro j
  change PresentedGroup.mk (cutRelations m)
    (FreeGroup.map Sum.inl (originalLeftPi1EquivFree m (overlapToLeft m (overlapPlanarMeridianClass m j)))) =
    PresentedGroup.mk (cutRelations m)
    (FreeGroup.map Sum.inr (originalRightPi1EquivFree m (overlapToRight m (overlapPlanarMeridianClass m j))))
  rw [overlapToLeft_cut, overlapToRight_cut]
  apply eq_of_mul_inv_eq_one
  have hr : PresentedGroup.mk (cutRelations m) (cutRelator m j) = 1 :=
    PresentedGroup.one_of_mem ⟨j, rfl⟩
  simpa [cutRelator, actualLeftWord, actualRightWord] using hr

def spatialToPresented (m : ℕ) : SpatialGroup m →* CutPresented m :=
  (spatialCoverUniversal m (CutPresented m) (leftToPresented m) (rightToPresented m)
    (presented_factor_compatibility m)).choose

theorem spatialToPresented_left (m : ℕ) :
    (spatialToPresented m).comp (leftToSpatial m) = leftToPresented m :=
  (spatialCoverUniversal m (CutPresented m) (leftToPresented m) (rightToPresented m)
    (presented_factor_compatibility m)).choose_spec.1.1
theorem spatialToPresented_right (m : ℕ) :
    (spatialToPresented m).comp (rightToSpatial m) = rightToPresented m :=
  (spatialCoverUniversal m (CutPresented m) (leftToPresented m) (rightToPresented m)
    (presented_factor_compatibility m)).choose_spec.1.2

theorem presentedToSpatial_left (m : ℕ) :
    (presentedToSpatial m).comp (leftToPresented m) = leftToSpatial m := by
  apply MonoidHom.ext
  intro g
  change FreeGroup.lift (spatialGenerator m) (FreeGroup.map Sum.inl (originalLeftPi1EquivFree m g)) = leftToSpatial m g
  rw [spatialGenerator_left_word, MulEquiv.symm_apply_apply]
theorem presentedToSpatial_right (m : ℕ) :
    (presentedToSpatial m).comp (rightToPresented m) = rightToSpatial m := by
  apply MonoidHom.ext
  intro g
  change FreeGroup.lift (spatialGenerator m) (FreeGroup.map Sum.inr (originalRightPi1EquivFree m g)) = rightToSpatial m g
  rw [spatialGenerator_right_word, MulEquiv.symm_apply_apply]

theorem spatial_inverse (m : ℕ) :
    (presentedToSpatial m).comp (spatialToPresented m) = MonoidHom.id (SpatialGroup m) := by
  apply spatial_hom_ext m
  · change (presentedToSpatial m).comp ((spatialToPresented m).comp (leftToSpatial m)) = leftToSpatial m
    rw [spatialToPresented_left, presentedToSpatial_left]
  · change (presentedToSpatial m).comp ((spatialToPresented m).comp (rightToSpatial m)) = rightToSpatial m
    rw [spatialToPresented_right, presentedToSpatial_right]

private theorem restrictionInverseGenerator {A G H : Type} [Group A] [Group G] [Group H]
    (e : A ≃* FreeGroup (Fin 2)) (f : A →* G) (k : G →* H) (q : FreeGroup (Fin 2) →* H)
    (h : k.comp f = q.comp e.toMonoidHom) (i : Fin 2) :
    k (f (e.symm (FreeGroup.of i))) = q (FreeGroup.of i) := by
  have hh := DFunLike.congr_fun h (e.symm (FreeGroup.of i))
  change k (f (e.symm (FreeGroup.of i))) = q (e (e.symm (FreeGroup.of i))) at hh
  rw [MulEquiv.apply_symm_apply] at hh
  exact hh

private theorem restrictionSumGenerator {A B G H : Type} [Group A] [Group B] [Group G] [Group H]
    (eL : A ≃* FreeGroup (Fin 2)) (eR : B ≃* FreeGroup (Fin 2))
    (fL : A →* G) (fR : B →* G) (k : G →* H) (q : FreeGroup CutGenerator →* H)
    (hL : k.comp fL = (q.comp (FreeGroup.map Sum.inl)).comp eL.toMonoidHom)
    (hR : k.comp fR = (q.comp (FreeGroup.map Sum.inr)).comp eR.toMonoidHom) (g : CutGenerator) :
    k (Sum.elim (fun i => fL (eL.symm (FreeGroup.of i)))
      (fun i => fR (eR.symm (FreeGroup.of i))) g) = q (FreeGroup.of g) := by
  cases g with
  | inl i =>
      have h := restrictionInverseGenerator eL fL k (q.comp (FreeGroup.map Sum.inl)) hL i
      rw [MonoidHom.comp_apply, FreeGroup.map.of] at h
      exact h
  | inr i =>
      have h := restrictionInverseGenerator eR fR k (q.comp (FreeGroup.map Sum.inr)) hR i
      rw [MonoidHom.comp_apply, FreeGroup.map.of] at h
      exact h

private theorem spatialToPresented_generator (m : ℕ) (g : CutGenerator) :
    spatialToPresented m (spatialGenerator m g) = PresentedGroup.of g :=
  restrictionSumGenerator (originalLeftPi1EquivFree m) (originalRightPi1EquivFree m)
    (leftToSpatial m) (rightToSpatial m) (spatialToPresented m) (PresentedGroup.mk (cutRelations m))
    (spatialToPresented_left m) (spatialToPresented_right m) g

theorem presented_inverse (m : ℕ) :
    (spatialToPresented m).comp (presentedToSpatial m) = MonoidHom.id (CutPresented m) := by
  apply PresentedGroup.ext
  intro g
  change spatialToPresented m (presentedToSpatial m (PresentedGroup.of g)) = PresentedGroup.of g
  rw [presentedToSpatial, PresentedGroup.toGroup.of]
  exact spatialToPresented_generator m g

/-- Genuine actual whole spatial group equivalence, only after the two actual inverse laws. -/
def spatialPi1EquivCutPresented (m : ℕ) : SpatialGroup m ≃* CutPresented m where
  toFun := spatialToPresented m
  invFun := presentedToSpatial m
  left_inv g := DFunLike.congr_fun (spatial_inverse m) g
  right_inv g := DFunLike.congr_fun (presented_inverse m) g
  map_mul' := map_mul _

theorem spatialPi1EquivCutPresented_cut (m : ℕ) (j : Fin 4) :
    spatialPi1EquivCutPresented m (spatialCutMeridian m j) =
      PresentedGroup.mk (cutRelations m) (FreeGroup.map Sum.inl (actualLeftWord m j)) :=
  DFunLike.congr_fun (spatialToPresented_left m) (planeToLeft m (meridianClass j))

/- The following transport uses the positive ambient chart and the literal existing j0 access. -/

open DoubleTwistComplementInfinity DoubleTwistCutMeridians
open DoubleTwistCutMeridianComparison KnotExteriorPeripheralLoops
open KnotHolonomy.Topology.FourPuncturedPlaneBasedMaps

theorem spatialCutMeridian_eq_planar (m : ℕ) (j : Fin 4) :
    spatialCutMeridian m j = FundamentalGroup.mapOfEq (planeSpatialMap m)
      (planeSpatialMap_base m) (meridianClass j) := by
  unfold spatialCutMeridian planeToLeft
  rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply]
  change (((meridianClass j).toPath.map (leftCutInclusion m)).cast _ _).map
    (BasedVanKampen.ambientMap (leftRegion m)) =
      ((meridianClass j).toPath.map (planeSpatialMap m)).cast _ _
  rfl

def positiveBoundaryGroupEquiv (m : ℕ) :
    SpatialGroup m ≃* ComplementGroup (positiveRepresentative m) :=
  (positiveInfinityGroupEquiv m).trans
    (FundamentalGroup.fundamentalGroupMulEquivOfPath (cutPeripheralWhisker m 0))

theorem positiveInfinityGroupEquiv_cut (m : ℕ) (j : Fin 4) :
    positiveInfinityGroupEquiv m (spatialCutMeridian m j) = positivePlanarMeridianClass m j := by
  rw [positiveInfinityGroupEquiv_apply, spatialCutMeridian_eq_planar]
  have h := mapOfEq_comp planeBasePoint (coverBasePoint m) (planeSpatialMap m)
    (planeSpatialMap_base m)
    (positiveChartComplementMap m (coverBasePoint m)) (positiveChartComplementMap m) rfl
  rw [mapOfEq_rfl] at h
  exact (DFunLike.congr_fun h (meridianClass j)).symm

theorem positiveBoundaryGroupEquiv_cut_zero (m : ℕ) :
    positiveBoundaryGroupEquiv m (spatialCutMeridian m 0) = complementMeridian (positiveRepresentative m) := by
  change FundamentalGroup.fundamentalGroupMulEquivOfPath (cutPeripheralWhisker m 0)
    (positiveInfinityGroupEquiv m (spatialCutMeridian m 0)) = _
  rw [positiveInfinityGroupEquiv_cut]
  exact (positivePlanarMeridianClass_sign_table m).1

def positiveComplementPi1EquivCutPresented (m : ℕ) :
    ComplementGroup (positiveRepresentative m) ≃* CutPresented m :=
  (positiveBoundaryGroupEquiv m).symm.trans (spatialPi1EquivCutPresented m)

-- This literal actual-image normalization is honest even before a first-generator string adapter.
theorem positiveComplementPi1EquivCutPresented_meridian_image (m : ℕ) :
    positiveComplementPi1EquivCutPresented m (complementMeridian (positiveRepresentative m)) =
      PresentedGroup.mk (cutRelations m) (FreeGroup.map Sum.inl (actualLeftWord m 0)) := by
  rw [← positiveBoundaryGroupEquiv_cut_zero]
  change spatialPi1EquivCutPresented m ((positiveBoundaryGroupEquiv m).symm
    (positiveBoundaryGroupEquiv m (spatialCutMeridian m 0))) = _
  rw [MulEquiv.symm_apply_apply]
  exact spatialPi1EquivCutPresented_cut m 0


/-- Actual positive j0 geometric-image class, before any separate Free4 string calculation. -/
def cutPresentedMeridian (m : ℕ) : CutPresented m :=
  PresentedGroup.mk (cutRelations m) (FreeGroup.map Sum.inl (actualLeftWord m 0))

theorem positiveComplementPi1EquivCutPresented_meridian (m : ℕ) :
    positiveComplementPi1EquivCutPresented m (complementMeridian (positiveRepresentative m)) =
      cutPresentedMeridian m :=
  positiveComplementPi1EquivCutPresented_meridian_image m
/-- Explicit first native quotient generator, after proving the actual geometric word equality. -/
theorem cutPresentedMeridian_eq_of (m : ℕ) :
    cutPresentedMeridian m = PresentedGroup.of (Sum.inl (0 : Fin 2)) := by
  unfold cutPresentedMeridian
  rw [actualLeftWord_zero, FreeGroup.map.of]
  rfl

/-- The actual positive knot meridian maps to the literal first quotient generator. -/
theorem positiveComplementPi1EquivCutPresented_meridian_eq_of (m : ℕ) :
    positiveComplementPi1EquivCutPresented m (complementMeridian (positiveRepresentative m)) =
      PresentedGroup.of (Sum.inl (0 : Fin 2)) := by
  rw [positiveComplementPi1EquivCutPresented_meridian, cutPresentedMeridian_eq_of]

end KnotHolonomy.Family.DoubleTwistComplementPushout









