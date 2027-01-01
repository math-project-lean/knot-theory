import KnotHolonomy.ContractRevision20261020.NativeNormalCoverTensorContraction
import KnotHolonomy.ContractRevision20261020.NativeModelCovariantAlgebra
import KnotHolonomy.ContractRevision20261020.NativeCovariantTensorChart

/-! Propagation of the SAME original tensor lift through the SAME native
reference covariant derivative. The covering tensor is explicitly built
from its actual derivative, B, and the actual covering Levi-Civita
symbols; its pointwise agreement is proved using one common global
physical field family. No derivative lift is supplied as an assumption. -/
noncomputable section
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeNormalCoverCovariantTensor
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open NativeNormalCoverLeviCivita NativeNormalCoverPullbackFields NativeNormalCoverTensorContraction
open NativeOrbifoldBaseDifferential NativeGlobalTangentValues NativeCovariantCalculus
open NativeModelTensorCoefficients NativeModelCovariantTensor NativeModelCovariantAlgebra
open NativeCoverCoefficientCurvature

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

def actualReferenceCoverCovariantTensor {p : ℕ} (s : Completion.Surface d)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  actualModelCovariantTensor (actualAtlasCoverSmoothMetric S hS s)
    (referenceCoverCoefficients S hS s) f

include hS in
theorem actualReferenceCoverCovariantTensor_contDiffOn {p : ℕ} (s : Completion.Surface d)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (hf : ContDiffOn ℝ ∞ f
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)) :
    ContDiffOn ℝ ∞ (actualReferenceCoverCovariantTensor S hS s f)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :=
  actualModelCovariantTensor_contDiffOn (actualAtlasCoverSmoothMetric S hS s)
    (referenceCoverCoefficients S hS s) f _ (S.atlas.charts s).uniformizing_open
    (referenceCoverCoefficients_condition S hS s).1 hf

include hS in
theorem actualReferenceCoverCovariantTensor_eq {p : ℕ} (s : Completion.Surface d)
    (q₀ : ASDGeometry.Complement S.completion) (T : CovariantTensor S.bundle p)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (hf : ContDiffOn ℝ ∞ f
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart))
    (heq : ∀ (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (v : Fin p → Model 4), f z.val v = (S.atlas.charts s).fiberIsometry z
        (T (coverPoint nu (S.atlas.charts s).chart z)
          (fun j => coverTangent nu (S.atlas.charts s).chart z (v j)))) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ (hT : SmoothTensor AdjointModel T)
      (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (v : Fin (p+1) → Model 4),
      actualReferenceCoverCovariantTensor S hS s f z.val v = (S.atlas.charts s).fiberIsometry z
        (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT
          (coverPoint nu (S.atlas.charts s).chart z)
          (fun j => coverTangent nu (S.atlas.charts s).chart z (v j))) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro hT z v
  let q := coverPoint nu (S.atlas.charts s).chart z
  let I := (S.atlas.charts s).fiberIsometry z
  let P : ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model 4) AdjointModel :=
    I.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
      ((nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT q).compContinuousLinearMap
        (fun _ => coverTangent nu (S.atlas.charts s).chart z))
  have hmaps : actualReferenceCoverCovariantTensor S hS s f z.val = P := by
    apply actualModelTensor_ext_basis
    intro index
    let e : Fin (p+1) → Model 4 := fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j)
    obtain ⟨X,hXs,hXvalue⟩ := exists_globalSmoothTangentValues q
      (fun j : Fin (p+1) => coverTangent nu (S.atlas.charts s).chart z (e j))
    let base := coverBaseExtension S.bundle (S.atlas.charts s) q₀
    let Y : Fin (p+1) → VectorField (n := 4) (M := Model 4) :=
      fun j => _root_.VectorField.mpullback (𝓡 4) (𝓡 4) base (X j)
    have hy (j : Fin (p+1)) : Y j z.val = e j :=
      actualAtlasCover_mpullback_eq_of_value S hS s q₀ z (e j) (X j) (hXvalue j)
    have hY (j : Fin (p+1)) : DifferentiableAt ℝ (Y j) z.val :=
      (actualAtlasCover_mpullback_contDiffAt S hS s q₀ z (X j) (hXs j q)).differentiableAt (by simp)
    have hfz : DifferentiableAt ℝ f z.val :=
      (hf.contDiffAt ((S.atlas.charts s).uniformizing_open.mem_nhds z.property.1)).differentiableAt (by simp)
    have hmodel := actualModelCovariantTensor_basis_moving_fields
      (actualAtlasCoverSmoothMetric S hS s) (referenceCoverCoefficients S hS s) f z.val
      index Y hy hfz hY
    have hdirection := actualAtlasCover_covariant_contraction S hS s q₀ T f heq z (e 0) hT
      (fun j : Fin p => X j.succ) (fun j => hXs j.succ)
    change I (S.nativeAdjoint.val
        (fun q => T q (fun j : Fin p => X j.succ q)) q
        (coverTangent nu (S.atlas.charts s).chart z (e 0))) =
      fderiv ℝ (fun y => f y (fun j : Fin p => Y j.succ y)) z.val (e 0) +
        referenceCoverCoefficients S hS s z.val (e 0)
          (f z.val (fun j : Fin p => Y j.succ z.val)) at hdirection
    have hcorr (slot : Fin p) :
        f z.val (Function.update (fun j : Fin p => Y j.succ z.val) slot
          (leviCivitaFormula (actualAtlasCoverSmoothMetric S hS s) (Y slot.succ) (Y 0) z.val)) =
        I (T q (Function.update (fun j : Fin p => X j.succ q) slot
          (leviCivitaFormula S.metricData.metric (X slot.succ) (X 0) q))) := by
      rw [heq z]
      congr 1
      apply congrArg (T q)
      funext j
      by_cases hj : j = slot
      · subst j
        simp only [Function.update_self]
        exact actualAtlasCover_mpullback_leviCivita S hS s q₀ z (X 0) (X slot.succ)
          (hXs 0 q) (hXs slot.succ q)
      · simp only [Function.update_of_ne hj]
        exact actualAtlasCover_mpullback_apply S hS s q₀ z (X j.succ)
    have hn := nativeCovariantTensor_on_differentiable_fields AdjointModel S.metricData.metric
      S.nativeAdjoint.val T hT X q (fun j => (hXs j q).mdifferentiableAt (by simp))
    rw [nativeCovariantStep_eq_action] at hn
    change nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT q
      (fun j => X j q) = S.nativeAdjoint.val (fun q => T q (fun j => X j.succ q)) q (X 0 q) -
        ∑ slot : Fin p, T q (Function.update (fun j => X j.succ q) slot
          (leviCivitaFormula S.metricData.metric (X slot.succ) (X 0) q)) at hn
    have hargs : (fun j => X j q) =
        (fun j => coverTangent nu (S.atlas.charts s).chart z (e j)) := funext hXvalue
    rw [hargs,hXvalue 0] at hn
    change actualModelCovariantTensor (actualAtlasCoverSmoothMetric S hS s)
      (referenceCoverCoefficients S hS s) f z.val (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j)) =
        I (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT q
          (fun j => coverTangent nu (S.atlas.charts s).chart z (e j)))
    rw [hmodel,hn,map_sub,map_sum]
    simp only [hy] at hdirection ⊢
    rw [hdirection]
    congr 1
    apply Finset.sum_congr rfl
    intro slot hs
    simpa only [hy] using hcorr slot
  exact congrArg (fun A => A v) hmaps

#print axioms actualReferenceCoverCovariantTensor_contDiffOn
#print axioms actualReferenceCoverCovariantTensor_eq

end KnotHolonomy.ContractRevision20261020.NativeNormalCoverCovariantTensor
