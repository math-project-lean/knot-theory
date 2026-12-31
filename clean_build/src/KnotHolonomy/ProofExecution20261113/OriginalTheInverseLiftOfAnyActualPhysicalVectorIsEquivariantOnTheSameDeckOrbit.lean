import KnotHolonomy.ProofExecution20261113.OriginalAnyLinearMapPreservingThePhysicalProjectionIntertwinesTheTrueCoverTangent

noncomputable section
open Set Filter Function Manifold
open scoped Classical _root_.Topology Manifold ContDiff
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalAnyLinearMapPreservingThePhysicalProjectionIntertwinesTheTrueCoverTangent

namespace KnotHolonomy.ProofExecution20261113.OriginalTheInverseLiftOfAnyActualPhysicalVectorIsEquivariantOnTheSameDeckOrbit

universe u

theorem the_inverse_lift_of_any_actual_physical_vector_is_equivariant_on_the_same_deck_orbit :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    0 < ν →
      ∀ s : Completion.Surface disk,
        let C := (S.atlas.charts s).chart
        let D := ASDAdjoint.OffAxisSource (G := G) ν C
        let φ : D → P := ASDAdjoint.coverPoint ν C
        let j := ASDAdjoint.coverTangent ν C
        let E := Model 4
        ∀ (hG : S.GeometryConditions) (U : ∀ p : P, TangentSpace (𝓡 4) p),
          let V := fun x : E => if h : x ∈ D then
            (actualOriginalCoverNativeFrameEquiv S hG s ⟨x, h⟩).symm (U (φ ⟨x, h⟩)) else 0
          (∀ z : D, j z (V z.val) = U (φ z)) ∧
            ∀ L : E ≃ₗᵢ[ℝ] E,
              (∀ z : D, ∃ w : D, w.val = L z.val ∧ φ w = φ z) →
              ∀ x ∈ D, V (L x) = L (V x) := by
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro hν s C D φ j E hG U V
  have hread (z : D) : j z (V z.val) = U (φ z) := by
    dsimp only [V]
    rw [dite_eq_left z.property]
    exact (actualOriginalCoverNativeFrameEquiv S hG s z).apply_symm_apply (U (φ z))
  refine ⟨hread, ?_⟩
  intro L hL x hx
  let z : D := ⟨x, hx⟩
  obtain ⟨w, hw, _⟩ := hL z
  have hs := (any_linear_map_preserving_the_physical_projection_intertwines_the_true_cover_tangent
    S hν s L hL z w hw (V z.val) U).mp (hread z)
  have heq : V w.val = L (V z.val) := by
    apply (actualOriginalCoverNativeFrameEquiv S hG s w).injective
    exact (hread w).trans hs.symm
  rw [hw] at heq
  exact heq

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    0 < ν →
      ∀ s : Completion.Surface disk,
        let C := (S.atlas.charts s).chart
        let D := ASDAdjoint.OffAxisSource (G := G) ν C
        let φ : D → P := ASDAdjoint.coverPoint ν C
        let j := ASDAdjoint.coverTangent ν C
        let E := Model 4
        ∀ (hG : S.GeometryConditions) (U : ∀ p : P, TangentSpace (𝓡 4) p),
          let V := fun x : E => if h : x ∈ D then
            (actualOriginalCoverNativeFrameEquiv S hG s ⟨x, h⟩).symm (U (φ ⟨x, h⟩)) else 0
          (∀ z : D, j z (V z.val) = U (φ z)) ∧
            ∀ L : E ≃ₗᵢ[ℝ] E,
              (∀ z : D, ∃ w : D, w.val = L z.val ∧ φ w = φ z) →
              ∀ x ∈ D, V (L x) = L (V x) := the_inverse_lift_of_any_actual_physical_vector_is_equivariant_on_the_same_deck_orbit.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheInverseLiftOfAnyActualPhysicalVectorIsEquivariantOnTheSameDeckOrbit
