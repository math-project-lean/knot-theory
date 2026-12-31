import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientReferenceOperator
import Mathlib.Geometry.Manifold.VectorField.LieBracket

noncomputable section
open Set Function Bundle Manifold
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped Topology Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace Pro002Resume.OriginalEndInverseVectorTransport

variable {K : Representative} {disk : ImmersedDisk K}

/-- The existing original inverse coordinates have invertible derivative,
and their native vector-field pullback is exactly the original `endVector`.
No continuous inverse, collar supplier, or Sobolev return is assumed. -/
theorem original_end_inverse_has_the_same_exact_vector_pullback
    (G : Completion.Geometry disk) (side : Bool)
    (p₀ : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∃ τ : ASDGeometry.Complement G →
        ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime,
      ∀ (p : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
        (hp : ASDGeometry.openEndMap (K := K) (d := disk) side p ∉
          Set.range (Completion.surfaceMap disk)),
        let q := ASDGeometry.endPoint G side p hp
        τ q = p ∧
        ContMDiffAt (𝓡 4) Completion.ambientEndModel ∞ τ q ∧
        (mfderiv (𝓡 4) Completion.ambientEndModel τ q).IsInvertible ∧
        (∀ (W : ∀ r : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime,
            TangentSpace Completion.ambientEndModel r),
          VectorField.mpullback (𝓡 4) Completion.ambientEndModel τ W q =
            ASDGeometry.endVector G side p hp (W p)) ∧
        (∀ (V W : ∀ r : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime,
            TangentSpace Completion.ambientEndModel r),
          MDifferentiableAt Completion.ambientEndModel Completion.ambientEndModel.tangent
            (fun r => (⟨r,V r⟩ : TangentBundle Completion.ambientEndModel
              (ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime))) p →
          MDifferentiableAt Completion.ambientEndModel Completion.ambientEndModel.tangent
            (fun r => (⟨r,W r⟩ : TangentBundle Completion.ambientEndModel
              (ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime))) p →
          VectorField.mlieBracket (𝓡 4)
              (VectorField.mpullback (𝓡 4) Completion.ambientEndModel τ V)
              (VectorField.mpullback (𝓡 4) Completion.ambientEndModel τ W) q =
            ASDGeometry.endVector G side p hp
              (VectorField.mlieBracket Completion.ambientEndModel V W p)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : IsManifold (𝓡 4) ∞ (ASDGeometry.Complement G) :=
    ASDGeometry.complementManifold G
  letI : IsManifold (𝓡 4) (minSmoothness ℝ 2) (ASDGeometry.Complement G) := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using
      (inferInstance : IsManifold (𝓡 4) 2 (ASDGeometry.Complement G))
  letI : IsManifold Completion.ambientEndModel (minSmoothness ℝ 2)
      (ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime) := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using
      (inferInstance : IsManifold Completion.ambientEndModel 2
        (ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime))
  obtain ⟨τ,hτ⟩ := original_actual_end_has_same_native_inverse_coordinates G side p₀
  refine ⟨τ,?_⟩
  intro p hp q
  obtain ⟨hValue,hSmooth,hDeriv⟩ := hτ p hp
  obtain ⟨e,he⟩ := original_actual_endVector_is_continuous_linear_equivalence G side p hp
  have hInv : mfderiv (𝓡 4) Completion.ambientEndModel τ q =
      e.symm.toContinuousLinearMap := by
    ext v
    obtain ⟨u,rfl⟩ := e.surjective v
    exact (congrArg (fun z : Model 4 =>
      mfderiv (𝓡 4) Completion.ambientEndModel τ q z) (he u)).trans
      ((hDeriv u).trans (e.symm_apply_apply u).symm)
  have hInvertible : (mfderiv (𝓡 4) Completion.ambientEndModel τ q).IsInvertible :=
    ⟨e.symm,hInv.symm⟩
  have hPull (W : ∀ r : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime,
      TangentSpace Completion.ambientEndModel r) :
      VectorField.mpullback (𝓡 4) Completion.ambientEndModel τ W q =
        ASDGeometry.endVector G side p hp (W p) := by
    rw [VectorField.mpullback_apply,hValue]
    exact hInvertible.inverse_apply_eq.mpr (hDeriv (W p)).symm
  refine ⟨hValue,hSmooth,hInvertible,hPull,?_⟩
  intro V W hV hW
  have hV' : MDifferentiableAt Completion.ambientEndModel Completion.ambientEndModel.tangent
      (fun r => (⟨r,V r⟩ : TangentBundle Completion.ambientEndModel
        (ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime))) (τ q) := by
    rw [hValue]
    exact hV
  have hW' : MDifferentiableAt Completion.ambientEndModel Completion.ambientEndModel.tangent
      (fun r => (⟨r,W r⟩ : TangentBundle Completion.ambientEndModel
        (ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime))) (τ q) := by
    rw [hValue]
    exact hW
  rw [← VectorField.mpullback_mlieBracket hV' hW' hSmooth (by simp)]
  exact hPull (VectorField.mlieBracket Completion.ambientEndModel V W)

end Pro002Resume.OriginalEndInverseVectorTransport
