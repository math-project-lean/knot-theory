import ClassificationOfSurfaces.EvalStatement
import KnotHolonomy.Geometry.SurfaceGenusUniverse

noncomputable section
open scoped Manifold ContDiff
universe u

namespace KnotHolonomy.Geometry.ClassificationReusePort
open SurfaceLocalGeometry
open LeanEval.Topology.ClassificationOfSurfaces

/-- C0 on the original actual carrier and its original charted instance.
The only input is the frozen C-infinity Core, with no replacement atlas. -/
theorem actual_core_c0 (S : SurfaceGenus.CompactSurfaceCore.{u}) :
    IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 S.carrier := by
  letI : IsManifold (modelWithCornersEuclideanHalfSpace 2) ∞ S.carrier := S.manifold
  exact IsManifold.of_le (n := ∞) (by simp)

/-- Exact foreign result applied to the SAME Core carrier, topology and charts.
The foreign p,n are not asserted to be local genus or boundary count. -/
theorem actual_core_topological_classification (S : SurfaceGenus.CompactSurfaceCore.{u}) :
    Nonempty (S.carrier ≃ₜ SphereRepresentative) ∨
      ∃ p n,
        ((1 ≤ p ∨ 1 ≤ n) ∧ Nonempty (S.carrier ≃ₜ Quot (OrientableRel p n))) ∨
          (1 ≤ p ∧ Nonempty (S.carrier ≃ₜ Quot (NonOrientableRel p n))) := by
  letI : ChartedSpace (EuclideanHalfSpace 2) S.carrier := S.chartedSpace
  letI : IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 S.carrier := actual_core_c0 S
  exact LeanEval.Topology.ClassificationOfSurfaces.classification_of_surfaces S.carrier

/-- Actual singular H1 transport across the SAME Core homeomorphism to a Type-0
foreign representative. This supplies transport, not a model H1 rank calculation. -/
def actual_core_small_H1_transport (S : SurfaceGenus.CompactSurfaceCore.{u})
    {Y : Type} [TopologicalSpace Y] (e : S.carrier ≃ₜ Y) :
    SurfaceHomology.H1Q S.carrier ≃ₗ[ℚ] SurfaceHomology.H1Q Y :=
  SurfaceGenusUniverse.h1SmallHomeomorphLinearEquiv e

/-- The classifier's actual representative and its actual singular H1 transport.
No orientation branch, boundary count, H1 rank or smooth Disk conclusion is added. -/
theorem actual_core_classification_with_H1_transport (S : SurfaceGenus.CompactSurfaceCore.{u}) :
    (∃ e : S.carrier ≃ₜ SphereRepresentative,
      Nonempty (SurfaceHomology.H1Q S.carrier ≃ₗ[ℚ] SurfaceHomology.H1Q SphereRepresentative)) ∨
      ∃ p n,
        ((1 ≤ p ∨ 1 ≤ n) ∧ ∃ e : S.carrier ≃ₜ Quot (OrientableRel p n),
          Nonempty (SurfaceHomology.H1Q S.carrier ≃ₗ[ℚ]
            SurfaceHomology.H1Q (Quot (OrientableRel p n)))) ∨
        (1 ≤ p ∧ ∃ e : S.carrier ≃ₜ Quot (NonOrientableRel p n),
          Nonempty (SurfaceHomology.H1Q S.carrier ≃ₗ[ℚ]
            SurfaceHomology.H1Q (Quot (NonOrientableRel p n)))) := by
  rcases actual_core_topological_classification S with hs | ⟨p, n, h⟩
  · rcases hs with ⟨e⟩
    exact Or.inl ⟨e, ⟨actual_core_small_H1_transport S e⟩⟩
  · apply Or.inr
    refine ⟨p, n, ?_⟩
    rcases h with ⟨ha, ⟨e⟩⟩ | ⟨ha, ⟨e⟩⟩
    · exact Or.inl ⟨ha, e, ⟨actual_core_small_H1_transport S e⟩⟩
    · exact Or.inr ⟨ha, e, ⟨actual_core_small_H1_transport S e⟩⟩

end KnotHolonomy.Geometry.ClassificationReusePort