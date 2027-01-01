import KnotHolonomy.ContractRevision20261020.NativeNormalCoverPullbackFields

/-! Contractions of one original physical tensor and one actual normal
lift use the same global test fields throughout. The native reference
derivative formula is derived from the original CoverConnectionCondition
for this exact contraction, with no separately selected derivative lift. -/
noncomputable section
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeNormalCoverTensorContraction
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open NativeNormalCoverPullbackFields NativeOrbifoldBaseDifferential NativeCovariantCalculus
open NativeCoverGradientRelation NativeCoverCoefficientCurvature NativeReferenceCoverEnergy
open NativeReferenceCoverCurvature

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

include hS in
theorem actualAtlasCover_tensor_contraction_germ {p : ℕ}
    (s : Completion.Surface d) (q₀ : ASDGeometry.Complement S.completion)
    (T : CovariantTensor S.bundle p)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (heq : ∀ (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (v : Fin p → Model 4), f z.val v = (S.atlas.charts s).fiberIsometry z
        (T (coverPoint nu (S.atlas.charts s).chart z)
          (fun j => coverTangent nu (S.atlas.charts s).chart z (v j))))
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (X : Fin p → ASDConfiguration.VectorField (G := S.completion)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    localLift S.bundle (S.atlas.charts s) (fun q => T q (fun j => X j q)) =ᶠ[𝓝 z.val]
      (fun y => f y (fun j => _root_.VectorField.mpullback (𝓡 4) (𝓡 4)
        (coverBaseExtension S.bundle (S.atlas.charts s) q₀) (X j) y)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  filter_upwards [(S.atlas.charts s).offAxis_open.mem_nhds z.property] with y hy
  let zz : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := ⟨y,hy⟩
  rw [heq zz]
  simp only [localLift,dif_pos hy]
  congr 1
  apply congrArg (T (coverPoint nu (S.atlas.charts s).chart zz))
  funext j
  exact (actualAtlasCover_mpullback_apply S hS s q₀ zz (X j)).symm

include hS in
theorem actualAtlasCover_covariant_contraction {p : ℕ}
    (s : Completion.Surface d) (q₀ : ASDGeometry.Complement S.completion)
    (T : CovariantTensor S.bundle p)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (heq : ∀ (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (v : Fin p → Model 4), f z.val v = (S.atlas.charts s).fiberIsometry z
        (T (coverPoint nu (S.atlas.charts s).chart z)
          (fun j => coverTangent nu (S.atlas.charts s).chart z (v j))))
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) (v : Model 4) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ (hT : SmoothTensor AdjointModel T)
      (X : Fin p → ASDConfiguration.VectorField (G := S.completion)),
      (∀ j, ASDConfiguration.SmoothVectorField (X j)) →
      (S.atlas.charts s).fiberIsometry z
        (S.nativeAdjoint.val (fun q => T q (fun j => X j q))
          (coverPoint nu (S.atlas.charts s).chart z)
          (coverTangent nu (S.atlas.charts s).chart z v)) =
        fderiv ℝ (fun y => f y (fun j => _root_.VectorField.mpullback (𝓡 4) (𝓡 4)
          (coverBaseExtension S.bundle (S.atlas.charts s) q₀) (X j) y)) z.val v +
        referenceCoverCoefficients S hS s z.val v
          (f z.val (fun j => _root_.VectorField.mpullback (𝓡 4) (𝓡 4)
            (coverBaseExtension S.bundle (S.atlas.charts s) q₀) (X j) z.val)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro hT X hX
  have hcontract : SmoothSection S.bundle S.adjoint (fun q => T q (fun j => X j q)) :=
    smoothTensor_contraction_contMDiff AdjointModel T hT X hX
  have h := coverDirection_localLift S.bundle (S.atlas.charts s) S.adjoint S.reference S.nativeAdjoint
    (referenceCoverCoefficients S hS s) (referenceCoverCoefficients_condition S hS s)
    (fun q => T q (fun j => X j q)) hcontract z v
  have he := actualAtlasCover_tensor_contraction_germ S hS s q₀ T f heq z X
  change fderiv ℝ (localLift S.bundle (S.atlas.charts s) (fun q => T q (fun j => X j q)))
      z.val v + referenceCoverCoefficients S hS s z.val v
        (localLift S.bundle (S.atlas.charts s) (fun q => T q (fun j => X j q)) z.val) = _ at h
  rw [he.fderiv_eq,he.self_of_nhds] at h
  exact h.symm

#print axioms actualAtlasCover_tensor_contraction_germ
#print axioms actualAtlasCover_covariant_contraction

end KnotHolonomy.ContractRevision20261020.NativeNormalCoverTensorContraction
