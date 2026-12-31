import KnotHolonomy.Geometry.SurfaceTopologicalClassification
import KnotHolonomy.Geometry.SurfaceClassificationNativeBoundary
import KnotHolonomy.Geometry.SurfaceTopologicalOrientation
import KnotHolonomy.Geometry.SurfaceClassificationHomology
import KnotHolonomy.Geometry.SurfaceGenusUniverse
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Intrinsic boundary counts and consumers for actual genus production

The actual whole native-boundary factories and original oriented-atlas
nonorientable obstruction are consumed below with the accepted classifier and
genuine singular H1 calculations. The original Core and connected intrinsic
boundary are the only inputs to general genus existence.
-/
noncomputable section
universe u v
namespace KnotHolonomy.Geometry.SurfaceClassificationGenus
open SurfaceLocalGeometry SurfaceGenus

/-- A connected nonempty finite disjoint family of copies of a nonempty space
has exactly one index. This includes the actual family of boundary circles. -/
theorem connectedFiniteProductCount (n : ℕ) (X : Type v) [TopologicalSpace X]
    [Nonempty X] [ConnectedSpace (Fin n × X)] : n = 1 := by
  have hf : Function.Surjective (Prod.fst : Fin n × X → Fin n) := by
    intro i
    exact ⟨(i, Classical.choice (inferInstance : Nonempty X)), rfl⟩
  let _ : ConnectedSpace (Fin n) := hf.connectedSpace continuous_fst
  let _ : Subsingleton (Fin n) := subsingleton_of_preconnected_totallyDisconnected
  obtain ⟨i⟩ := (inferInstance : Nonempty (Fin n))
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  by_contra hn1
  have hn2 : 1 < n := by omega
  have he : (⟨0, hn⟩ : Fin n) = ⟨1, hn2⟩ := Subsingleton.elim _ _
  have hv := congrArg Fin.val he
  norm_num at hv

theorem connectedBoundaryCircleFamilyCount (n : ℕ)
    [ConnectedSpace (Fin n × Circle)] : n = 1 :=
  connectedFiniteProductCount n Circle

/-- Explicit conditional consumer. The e below must be produced from the
actual model boundary traces and the actual classification homeomorphism; it
is not supplied by either a naked normal-form index or boundary-edge counts. -/
theorem actualCoreBoundaryCountOfHomeomorph (S : CompactSurfaceCore.{u})
    (hb : IsConnected (boundaryModel.boundary S.carrier)) (n : ℕ)
    (e : (boundaryModel.boundary S.carrier) ≃ₜ (Fin n × Circle)) : n = 1 := by
  let _ : ConnectedSpace (boundaryModel.boundary S.carrier) :=
    isConnected_iff_connectedSpace.mp hb
  let _ : ConnectedSpace (Fin n × Circle) := e.connectedSpace_iff.mp inferInstance
  exact connectedBoundaryCircleFamilyCount n


/-! Actual common-Core native boundary and classification consumers. -/
open SurfaceClassificationHomology
open LeanEval.Topology.ClassificationOfSurfaces

theorem actualCoreHomeomorph_boundary_iff (S : CompactSurfaceCore.{u})
    (T : CompactSurfaceCore.{v}) (e : S.carrier ≃ₜ T.carrier) (x : S.carrier) :
    e x ∈ boundaryModel.boundary T.carrier ↔ x ∈ boundaryModel.boundary S.carrier :=
  nativeHomeomorph_isBoundaryPoint_iff boundaryModel e x

/-- The whole actual intrinsic boundaries are homeomorphic under the original
homeomorphism. No smoothness or orientation-preserving property is asserted. -/
def actualCoreBoundaryHomeomorph (S : CompactSurfaceCore.{u})
    (T : CompactSurfaceCore.{v}) (e : S.carrier ≃ₜ T.carrier) :
    (boundaryModel.boundary S.carrier) ≃ₜ (boundaryModel.boundary T.carrier) :=
  e.subtype (fun x => (actualCoreHomeomorph_boundary_iff S T e x).symm)

@[simp] theorem actualCoreBoundaryHomeomorph_val (S : CompactSurfaceCore.{u})
    (T : CompactSurfaceCore.{v}) (e : S.carrier ≃ₜ T.carrier)
    (x : boundaryModel.boundary S.carrier) :
    (actualCoreBoundaryHomeomorph S T e x).val = e x.val := rfl

/-- Actual one-boundary Core data rules out the real sphere representative by
native boundary invariance between the half-space and the full-plane models. -/
theorem actualCore_not_sphere (S : CompactSurfaceCore.{u})
    (hb : IsConnected (boundaryModel.boundary S.carrier)) :
    ¬ Nonempty (S.carrier ≃ₜ SphereRepresentative) := by
  rintro ⟨e⟩
  obtain ⟨x, hx⟩ := hb.nonempty
  have hSphere : ordinaryModel.IsInteriorPoint (e x) := BoundarylessManifold.isInteriorPoint
  have hS : boundaryModel.IsInteriorPoint x :=
    (nativeHomeomorph_between_models_isInteriorPoint_iff boundaryModel ordinaryModel e x).mp hSphere
  exact (boundaryModel.isBoundaryPoint_iff_not_isInteriorPoint x).mp hx hS

theorem actualCoreOrientableBoundary_in_fullSeam (S : CompactSurfaceCore.{u})
    (p n : ℕ) (e : S.carrier ≃ₜ Quot (OrientableRel p n)) :
    e '' (boundaryModel.boundary S.carrier) ⊆ actualModelFaceSeam (OrientableRel p n) :=
  nativeBoundary_homeomorph_image_subset_actualSeam _ (orientableRel_outside_discInterior p n) e

theorem actualCoreNonOrientableBoundary_in_fullSeam (S : CompactSurfaceCore.{u})
    (p n : ℕ) (e : S.carrier ≃ₜ Quot (NonOrientableRel p n)) :
    e '' (boundaryModel.boundary S.carrier) ⊆ actualModelFaceSeam (NonOrientableRel p n) :=
  nativeBoundary_homeomorph_image_subset_actualSeam _ (nonOrientableRel_outside_discInterior p n) e

/-- The actual accepted SAME-Core classifier is consumed with real native
boundary facts and actual singular H1 transport. The full seam includes glued
edges and vertices; it is not claimed to be the n unpaired boundary circles.
Neither nonorientable exclusion nor model H1 rank is an input or a conclusion. -/
theorem actualCore_classification_with_nativeBoundary_and_H1
    (S : CompactSurfaceCore.{u}) (hb : IsConnected (boundaryModel.boundary S.carrier)) :
    ∃ p n,
      (((1 ≤ p ∨ 1 ≤ n) ∧ ∃ e : S.carrier ≃ₜ Quot (OrientableRel p n),
        (e '' (boundaryModel.boundary S.carrier) ⊆ actualModelFaceSeam (OrientableRel p n)) ∧
        Nonempty (SurfaceHomology.H1Q S.carrier ≃ₗ[ℚ] SurfaceHomology.H1Q (Quot (OrientableRel p n)))) ∨
       (1 ≤ p ∧ ∃ e : S.carrier ≃ₜ Quot (NonOrientableRel p n),
        (e '' (boundaryModel.boundary S.carrier) ⊆ actualModelFaceSeam (NonOrientableRel p n)) ∧
        Nonempty (SurfaceHomology.H1Q S.carrier ≃ₗ[ℚ] SurfaceHomology.H1Q (Quot (NonOrientableRel p n))))) := by
  rcases ClassificationReusePort.actual_core_topological_classification S with hs | ⟨p, n, h⟩
  · exact False.elim (actualCore_not_sphere S hb hs)
  · refine ⟨p, n, ?_⟩
    rcases h with ⟨hv, ⟨e⟩⟩ | ⟨hp, ⟨e⟩⟩
    · exact Or.inl ⟨hv, e, actualCoreOrientableBoundary_in_fullSeam S p n e,
        ⟨ClassificationReusePort.actual_core_small_H1_transport S e⟩⟩
    · exact Or.inr ⟨hp, e, actualCoreNonOrientableBoundary_in_fullSeam S p n e,
        ⟨ClassificationReusePort.actual_core_small_H1_transport S e⟩⟩
/-- Actual original Core singular H1 coordinates in the literal p0/n1 branch.
The classifier homeomorphism is consumed through the already proved universe
transport; the nontrivial original c-glued model calculation supplies H1=0. -/
def actualCoreZeroHandleOneBoundaryH1Coordinates (S : CompactSurfaceCore.{u})
    (e : S.carrier ≃ₜ Quot (LeanEval.Topology.ClassificationOfSurfaces.OrientableRel 0 1)) :
    SurfaceHomology.H1Q S.carrier ≃ₗ[ℚ] (Fin 0 → ℚ) :=
  (ClassificationReusePort.actual_core_small_H1_transport S e).trans
    SurfaceClassificationHomology.orientableZeroHandleOneBoundaryH1Coordinates

/-- Actual all-universe Core genus zero in this proved concrete classification
branch. General genus existence for all other branches remains a supplier
obligation; no homeomorphism is promoted to a native smooth Disk. -/
theorem actualCoreZeroHandleOneBoundary_hasGenusZero (S : CompactSurfaceCore.{u})
    (e : S.carrier ≃ₜ Quot (LeanEval.Topology.ClassificationOfSurfaces.OrientableRel 0 1)) :
    SurfaceHomology.HasHomologicalGenus S.carrier 0 := by
  refine ⟨?_⟩
  simpa using actualCoreZeroHandleOneBoundaryH1Coordinates S e

/-- Bounded consumer of an actual given orientable one-boundary classification Homeomorph.
The actual general boundary/orientation suppliers are still required for final all-Core existence. -/
def actualCoreOrientableOneBoundaryH1Coordinates (S : CompactSurfaceCore.{u}) (p : ℕ)
    (e : S.carrier ≃ₜ Quot (OrientableRel p 1)) :
    SurfaceHomology.H1Q S.carrier ≃ₗ[ℚ] (Fin (2 * p) → ℚ) :=
  (ClassificationReusePort.actual_core_small_H1_transport S e).trans
    (SurfaceClassificationHomology.orientableActualSingleBoundaryH1Coordinates p)

theorem actualCoreOrientableOneBoundary_hasGenus (S : CompactSurfaceCore.{u}) (p : ℕ)
    (e : S.carrier ≃ₜ Quot (OrientableRel p 1)) :
    SurfaceHomology.HasHomologicalGenus S.carrier p :=
  ⟨actualCoreOrientableOneBoundaryH1Coordinates S p e⟩

theorem actualCoreOrientableOneBoundary_H1_finrank (S : CompactSurfaceCore.{u}) (p : ℕ)
    (e : S.carrier ≃ₜ Quot (OrientableRel p 1)) :
    Module.finrank ℚ (SurfaceHomology.H1Q S.carrier) = 2 * p := by
  simpa using (actualCoreOrientableOneBoundaryH1Coordinates S p e).finrank_eq


theorem actualCoreOrientableOneBoundaryH1Finite (S : CompactSurfaceCore.{u}) (p : ℕ)
    (e : S.carrier ≃ₜ Quot (OrientableRel p 1)) :
    FiniteDimensional ℚ (SurfaceHomology.H1Q S.carrier) :=
  (actualCoreOrientableOneBoundaryH1Coordinates S p e).symm.finiteDimensional

/-! Unconditional all-universe genus for the original compact surface Core. -/

/-- The actual classifier, whole intrinsic-boundary factories, and the original
positive atlas produce an orientable one-boundary representative. No chosen
classification, boundary comparison, or orientability certificate is an input. -/
theorem actualCore_orientable_singleBoundary_classification
    (S : CompactSurfaceCore.{u}) (hb : IsConnected (boundaryModel.boundary S.carrier)) :
    ∃ p : ℕ, Nonempty (S.carrier ≃ₜ Quot (OrientableRel p 1)) := by
  obtain ⟨p, n, h⟩ := actualCore_classification_with_nativeBoundary_and_H1 S hb
  rcases h with ⟨hv, e, _hseam, _hH1⟩ | ⟨hp, e, _hseam, _hH1⟩
  · have hn : n = 1 := actualCoreBoundaryCountOfHomeomorph S hb n
      (SurfaceClassificationNativeBoundary.orientableNativeBoundaryHomeomorph
        (S := S.carrier) p n hv e)
    subst n
    exact ⟨p, ⟨e⟩⟩
  · have hn : n = 1 := actualCoreBoundaryCountOfHomeomorph S hb n
      (SurfaceClassificationNativeBoundary.nonOrientableNativeBoundaryHomeomorph
        (S := S.carrier) p n hp e)
    subst n
    exact False.elim
      (SurfaceTopologicalOrientation.nonOrientable_singleBoundary_no_homeomorph S p hp ⟨e⟩)

/-- An actual supplier of the original common statement for every Type-u Core.
The genus comes from the genuine singular H1 coordinates of the generated
orientable representative, including its zero-handle case. -/
theorem generalGenusExistence : SurfaceGenus.GeneralGenusExistenceStatement.{u} := by
  intro S hb
  obtain ⟨p, ⟨e⟩⟩ := actualCore_orientable_singleBoundary_classification S hb
  exact ⟨p, actualCoreOrientableOneBoundary_hasGenus S p e⟩

/-- Genuine singular H1 of every original one-boundary Core is finite dimensional. -/
theorem actualCore_H1_finite (S : CompactSurfaceCore.{u})
    (hb : IsConnected (boundaryModel.boundary S.carrier)) :
    FiniteDimensional ℚ (SurfaceHomology.H1Q S.carrier) := by
  obtain ⟨g, ⟨e⟩⟩ := generalGenusExistence S hb
  exact e.symm.finiteDimensional

/-- The actual singular H1 rank is even; no finite-rank or parity premise is used. -/
theorem actualCore_H1_finrank_even (S : CompactSurfaceCore.{u})
    (hb : IsConnected (boundaryModel.boundary S.carrier)) :
    Even (Module.finrank ℚ (SurfaceHomology.H1Q S.carrier)) := by
  obtain ⟨g, ⟨e⟩⟩ := generalGenusExistence S hb
  have hr : Module.finrank ℚ (SurfaceHomology.H1Q S.carrier) = 2 * g := by
    simpa using e.finrank_eq
  exact ⟨g, by omega⟩

end KnotHolonomy.Geometry.SurfaceClassificationGenus
