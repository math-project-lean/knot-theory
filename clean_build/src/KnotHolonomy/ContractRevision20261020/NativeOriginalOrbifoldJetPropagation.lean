import KnotHolonomy.ContractRevision20261020.NativeNormalCoverCovariantTensor
import KnotHolonomy.ContractRevision20261020.NativeOrbifoldTensorDeck
import KnotHolonomy.ContractRevision20261020.NativeSmoothTensorJet

/-! All-order propagation in the original orbifold core. Starting with
ONE actual lift, one recursive family uses the SAME original B, full-cover
metric and covariant formula at every order. Every family member is
proved to lift the corresponding SAME original nativeSmoothTensorJet,
which already agrees with the literal original jetAt. -/
noncomputable section
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeOriginalOrbifoldJetPropagation
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open NativeNormalCoverCovariantTensor NativeOrbifoldTensorDeck NativeCovariantCalculus

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

def actualReferenceCoverTensorJet {p : ℕ} (s : Completion.Surface d)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :
    (j : ℕ) → Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank p j) => Model 4) AdjointModel
  | 0 => f
  | j+1 => actualReferenceCoverCovariantTensor S hS s (actualReferenceCoverTensorJet s f j)

theorem actualReferenceCoverTensorJet_zero {p : ℕ} (s : Completion.Surface d)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :
    actualReferenceCoverTensorJet S hS s f 0 = f := rfl

theorem actualReferenceCoverTensorJet_succ {p : ℕ} (s : Completion.Surface d)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) (j : ℕ) :
    actualReferenceCoverTensorJet S hS s f (j+1) =
      actualReferenceCoverCovariantTensor S hS s (actualReferenceCoverTensorJet S hS s f j) := rfl

include hS in
theorem actualReferenceCoverTensorJet_lifts {p : ℕ} (s : Completion.Surface d)
    (T : CovariantTensor S.bundle p)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (hf : ContDiffOn ℝ ∞ f
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart))
    (heq : ∀ (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (v : Fin p → Model 4), f z.val v = (S.atlas.charts s).fiberIsometry z
        (T (coverPoint nu (S.atlas.charts s).chart z)
          (fun l => coverTangent nu (S.atlas.charts s).chart z (v l)))) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ (hT : SmoothTensor AdjointModel T) (j : ℕ),
      ContDiffOn ℝ ∞ (actualReferenceCoverTensorJet S hS s f j)
        (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) ∧
      ∀ (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
        (v : Fin (tensorRank p j) → Model 4),
        actualReferenceCoverTensorJet S hS s f j z.val v = (S.atlas.charts s).fiberIsometry z
          ((nativeSmoothTensorJet AdjointModel ASDDomains.coefficientBasis S.metricData.metric
            S.nativeAdjoint.val S.nativeAdjoint.property.1 T hT j).val
            (coverPoint nu (S.atlas.charts s).chart z)
            (fun l => coverTangent nu (S.atlas.charts s).chart z (v l))) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro hT j
  induction j with
  | zero => exact ⟨hf,heq⟩
  | succ j ih =>
      refine ⟨actualReferenceCoverCovariantTensor_contDiffOn S hS s _ ih.1,?_⟩
      intro z v
      exact actualReferenceCoverCovariantTensor_eq S hS s
        (coverPoint nu (S.atlas.charts s).chart z)
        (nativeSmoothTensorJet AdjointModel ASDDomains.coefficientBasis S.metricData.metric
          S.nativeAdjoint.val S.nativeAdjoint.property.1 T hT j).val
        (actualReferenceCoverTensorJet S hS s f j) ih.1 ih.2
        (nativeSmoothTensorJet AdjointModel ASDDomains.coefficientBasis S.metricData.metric
          S.nativeAdjoint.val S.nativeAdjoint.property.1 T hT j).property z v

include hS in
theorem originalOrbifoldTensor_covariant_inChart (s : Completion.Surface d) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ (p : ℕ) (T : CovariantTensor S.bundle p) (hT : SmoothTensor AdjointModel T),
      OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) p T →
      OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) (p+1)
        (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro p T hT hOrb
  obtain ⟨f,hf,heq,hdeck⟩ := hOrb
  apply actualOrbifoldSmoothTensorInChart_of_smooth_pullback S.bundle (S.atlas.charts s)
    (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT)
    (actualReferenceCoverCovariantTensor S hS s f)
    (actualReferenceCoverCovariantTensor_contDiffOn S hS s f hf)
  intro z v
  exact actualReferenceCoverCovariantTensor_eq S hS s
    (coverPoint nu (S.atlas.charts s).chart z) T f hf heq hT z v

include hS in
theorem originalSmoothTensorJet_orbifold :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ (p : ℕ) (T : CovariantTensor S.bundle p) (hT : SmoothTensor AdjointModel T),
      OrbifoldSmoothTensor S.bundle S.atlas p T → ∀ j : ℕ,
      OrbifoldSmoothTensor S.bundle S.atlas (tensorRank p j)
        (nativeSmoothTensorJet AdjointModel ASDDomains.coefficientBasis S.metricData.metric
          S.nativeAdjoint.val S.nativeAdjoint.property.1 T hT j).val := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro p T hT hOrb j s
  obtain ⟨f,hf,heq,hdeck⟩ := hOrb s
  have h := actualReferenceCoverTensorJet_lifts S hS s T f hf heq hT j
  exact actualOrbifoldSmoothTensorInChart_of_smooth_pullback S.bundle (S.atlas.charts s)
    (nativeSmoothTensorJet AdjointModel ASDDomains.coefficientBasis S.metricData.metric
      S.nativeAdjoint.val S.nativeAdjoint.property.1 T hT j).val
    (actualReferenceCoverTensorJet S hS s f j) h.1 h.2

include hS in
theorem originalSmoothTensorJet_cover_eq_jetAt {p : ℕ} (s : Completion.Surface d)
    (T : CovariantTensor S.bundle p)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (hf : ContDiffOn ℝ ∞ f
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart))
    (heq : ∀ (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (v : Fin p → Model 4), f z.val v = (S.atlas.charts s).fiberIsometry z
        (T (coverPoint nu (S.atlas.charts s).chart z)
          (fun l => coverTangent nu (S.atlas.charts s).chart z (v l)))) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ (hT : SmoothTensor AdjointModel T) (j : ℕ)
      (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (v : Fin (tensorRank p j) → Model 4),
      actualReferenceCoverTensorJet S hS s f j z.val v = (S.atlas.charts s).fiberIsometry z
        (jetAt AdjointModel S.metricData.metric S.nativeAdjoint.val T j
          (coverPoint nu (S.atlas.charts s).chart z)
          (fun l => coverTangent nu (S.atlas.charts s).chart z (v l))) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro hT j z v
  rw [(actualReferenceCoverTensorJet_lifts S hS s T f hf heq hT j).2 z v]
  congr 1
  exact nativeSmoothTensorJet_eq_jetAt AdjointModel ASDDomains.coefficientBasis S.metricData.metric
    S.nativeAdjoint.val S.nativeAdjoint.property.1 T hT j _ _

#print axioms actualReferenceCoverTensorJet_lifts
#print axioms originalOrbifoldTensor_covariant_inChart
#print axioms originalSmoothTensorJet_orbifold
#print axioms originalSmoothTensorJet_cover_eq_jetAt

end KnotHolonomy.ContractRevision20261020.NativeOriginalOrbifoldJetPropagation
