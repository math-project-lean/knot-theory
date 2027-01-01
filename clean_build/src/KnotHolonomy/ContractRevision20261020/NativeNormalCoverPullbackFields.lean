import KnotHolonomy.ContractRevision20261020.NativeNormalCoverLeviCivita
import KnotHolonomy.ContractRevision20261020.NativeGlobalTangentValues

/-! Genuine pullback vector fields for the same covering map. Their
values and smoothness use the actual derivative and its proved inverse,
and all prescribed values are realized by one global physical family. -/
noncomputable section
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeNormalCoverPullbackFields
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open NativeNormalCoverLeviCivita NativeOrbifoldBaseDifferential NativeGlobalTangentValues

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

include hS in
theorem actualAtlasCover_mpullback_apply (s : Completion.Surface d)
    (q₀ : ASDGeometry.Complement S.completion)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ X : VectorField (n := 4) (M := ASDGeometry.Complement S.completion),
      coverTangent nu (S.atlas.charts s).chart z
        (_root_.VectorField.mpullback (𝓡 4) (𝓡 4)
          (coverBaseExtension S.bundle (S.atlas.charts s) q₀) X z.val) =
        X (coverPoint nu (S.atlas.charts s).chart z) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  intro X
  let f := coverBaseExtension S.bundle (S.atlas.charts s) q₀
  have hi := actualAtlasCover_mfderiv_isInvertible S hS s q₀ z
  have hv := coverBaseExtension_mfderiv_apply S.bundle (S.atlas.charts s) q₀ z
    (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f X z.val)
  rw [← hv]
  have h := hi.self_apply_inverse (X (f z.val))
  change mfderiv (𝓡 4) (𝓡 4) f z.val
    ((mfderiv (𝓡 4) (𝓡 4) f z.val).inverse (X (f z.val))) = _
  exact h.trans (congrArg X (coverBaseExtension_apply S.bundle (S.atlas.charts s) q₀ z))

include hS in
theorem actualAtlasCover_mpullback_eq_of_value (s : Completion.Surface d)
    (q₀ : ASDGeometry.Complement S.completion)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) (v : Model 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ X : VectorField (n := 4) (M := ASDGeometry.Complement S.completion),
      X (coverPoint nu (S.atlas.charts s).chart z) = coverTangent nu (S.atlas.charts s).chart z v →
      _root_.VectorField.mpullback (𝓡 4) (𝓡 4)
        (coverBaseExtension S.bundle (S.atlas.charts s) q₀) X z.val = v := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  intro X hX
  let f := coverBaseExtension S.bundle (S.atlas.charts s) q₀
  have hi := actualAtlasCover_mfderiv_isInvertible S hS s q₀ z
  have hv := coverBaseExtension_mfderiv_apply S.bundle (S.atlas.charts s) q₀ z v
  change (mfderiv (𝓡 4) (𝓡 4) f z.val).inverse (X (f z.val)) = v
  rw [show X (f z.val) = coverTangent nu (S.atlas.charts s).chart z v from
    (congrArg X (coverBaseExtension_apply S.bundle (S.atlas.charts s) q₀ z)).trans hX,← hv]
  exact hi.inverse_apply_self ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)

include hS in
theorem actualAtlasCover_mpullback_contDiffAt (s : Completion.Surface d)
    (q₀ : ASDGeometry.Complement S.completion)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ X : VectorField (n := 4) (M := ASDGeometry.Complement S.completion),
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,Model 4)) ∞
        (fun q => (⟨q,X q⟩ : TotalSpace (Model 4) (TangentSpace (𝓡 4))))
          (coverPoint nu (S.atlas.charts s).chart z) →
      ContDiffAt ℝ ∞ (_root_.VectorField.mpullback (𝓡 4) (𝓡 4)
        (coverBaseExtension S.bundle (S.atlas.charts s) q₀) X) z.val := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  intro X hX
  have hbase := coverBaseExtension_apply S.bundle (S.atlas.charts s) q₀ z
  have hX' : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,Model 4)) ∞
      (fun q => (⟨q,X q⟩ : TotalSpace (Model 4) (TangentSpace (𝓡 4))))
        (coverBaseExtension S.bundle (S.atlas.charts s) q₀ z.val) := by
    rw [hbase]
    exact hX
  have h := hX'.mpullback_vectorField_preimage
    (coverBaseExtension_contMDiffAt S.bundle (S.atlas.charts s) q₀ z)
    (actualAtlasCover_mfderiv_isInvertible S hS s q₀ z) (by simp)
  exact contMDiffAt_vectorSpace_iff_contDiffAt.mp h

include hS in
theorem actualAtlasCover_mpullback_leviCivita (s : Completion.Surface d)
    (q₀ : ASDGeometry.Complement S.completion)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let f := coverBaseExtension S.bundle (S.atlas.charts s) q₀
    ∀ X Y : VectorField (n := 4) (M := ASDGeometry.Complement S.completion),
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,Model 4)) ∞
        (fun q => (⟨q,X q⟩ : TotalSpace (Model 4) (TangentSpace (𝓡 4))))
          (coverPoint nu (S.atlas.charts s).chart z) →
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,Model 4)) ∞
        (fun q => (⟨q,Y q⟩ : TotalSpace (Model 4) (TangentSpace (𝓡 4))))
          (coverPoint nu (S.atlas.charts s).chart z) →
      coverTangent nu (S.atlas.charts s).chart z
        (leviCivitaFormula (actualAtlasCoverSmoothMetric S hS s)
          (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f Y)
          (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f X) z.val) =
        leviCivitaFormula S.metricData.metric Y X (coverPoint nu (S.atlas.charts s).chart z) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  intro f X Y hX hY
  have hbase := coverBaseExtension_apply S.bundle (S.atlas.charts s) q₀ z
  have hX' : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,Model 4)) ∞
      (fun q => (⟨q,X q⟩ : TotalSpace (Model 4) (TangentSpace (𝓡 4))))
        (coverBaseExtension S.bundle (S.atlas.charts s) q₀ z.val) := by
    rw [hbase]
    exact hX
  have hY' : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,Model 4)) ∞
      (fun q => (⟨q,Y q⟩ : TotalSpace (Model 4) (TangentSpace (𝓡 4))))
        (coverBaseExtension S.bundle (S.atlas.charts s) q₀ z.val) := by
    rw [hbase]
    exact hY
  have h := actualAtlasCover_leviCivita_mpullback S hS s q₀ z X Y
    hX' hY'
  have hv := coverBaseExtension_mfderiv_apply S.bundle (S.atlas.charts s) q₀ z
    (leviCivitaFormula (actualAtlasCoverSmoothMetric S hS s)
      (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f Y)
      (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f X) z.val)
  rw [← hv]
  change mfderiv (𝓡 4) (𝓡 4) f z.val
    (leviCivitaFormula (actualAtlasCoverSmoothMetric S hS s)
      (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f Y)
      (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f X) z.val) = _
  exact h.trans (congrArg (leviCivitaFormula S.metricData.metric Y X) hbase)

#print axioms actualAtlasCover_mpullback_apply
#print axioms actualAtlasCover_mpullback_eq_of_value
#print axioms actualAtlasCover_mpullback_contDiffAt
#print axioms actualAtlasCover_mpullback_leviCivita

end KnotHolonomy.ContractRevision20261020.NativeNormalCoverPullbackFields
