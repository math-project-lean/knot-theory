import KnotHolonomy.ContractRevision20261020.NativeOriginalOrbifoldJetPartials
import KnotHolonomy.ContractRevision20261021.ASDDomains

/-!
One fixed genuine full-cover jet family for a member of the E21 original
orbifold core. The initial actual smooth lift is chosen ONCE from its
unchanged orbifold condition. Every subsequent cover tensor is computed
by the same original reference connection and metric recursion.

This is a versioned port of CP028 NativeOriginalCoreCoverJets (172_04).
Only the core carrier is E21; its new coefficient MemLp field is not used
by these geometric proofs. There is no conversion to the old core,
no assumption of global weak-domain density, and no selected-coordinate
Lp comparison. Every cover jet matches the same physical jetAt.
SOURCE CANDIDATE until source and fresh owner audit both pass.
-/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261021.OriginalCoreCoverJets
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeOriginalOrbifoldJetPropagation NativeOriginalOrbifoldJetPartials
open NativeModelCovariantPartials NativeNormalCoverLeviCivita NativeCoverCoefficientCurvature
open NativeCovariantCalculus

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)

def originalCoreCoverLift (s : Completion.Surface d) (degree k : ℕ)
    (a : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k) :
    Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin degree => Model 4) AdjointModel := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact Classical.choose (a.property s)

theorem originalCoreCoverLift_spec (s : Completion.Surface d) (degree k : ℕ)
    (a : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ContDiffOn ℝ ∞ (originalCoreCoverLift S s degree k a)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) ∧
    ∀ (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (v : Fin degree → Model 4), originalCoreCoverLift S s degree k a z.val v =
        (S.atlas.charts s).fiberIsometry z
          (a.val.val (coverPoint nu (S.atlas.charts s).chart z)
            (fun l => coverTangent nu (S.atlas.charts s).chart z (v l))) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact ⟨(Classical.choose_spec (a.property s)).1,(Classical.choose_spec (a.property s)).2.1⟩

variable (hS : S.GeometryConditions)

def originalCoreCoverTensorJet (s : Completion.Surface d) (degree k : ℕ)
    (a : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k) (j : ℕ) :
    Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank degree j) => Model 4) AdjointModel :=
  actualReferenceCoverTensorJet S hS s (originalCoreCoverLift S s degree k a) j

include hS in
theorem originalCoreCoverTensorJet_spec (s : Completion.Surface d) (degree k : ℕ)
    (a : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k) (j : ℕ) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ContDiffOn ℝ ∞ (originalCoreCoverTensorJet S hS s degree k a j)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) ∧
    ∀ (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (v : Fin (tensorRank degree j) → Model 4), originalCoreCoverTensorJet S hS s degree k a j z.val v =
        (S.atlas.charts s).fiberIsometry z
          ((nativeSmoothTensorJet AdjointModel KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis S.metricData.metric
            S.nativeAdjoint.val S.nativeAdjoint.property.1 a.val.val a.val.property.1 j).val
            (coverPoint nu (S.atlas.charts s).chart z)
            (fun l => coverTangent nu (S.atlas.charts s).chart z (v l))) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have h := originalCoreCoverLift_spec S s degree k a
  exact actualReferenceCoverTensorJet_lifts S hS s a.val.val (originalCoreCoverLift S s degree k a)
    h.1 h.2 a.val.property.1 j

include hS in
theorem originalCoreCoverTensorJet_eq_jetAt (s : Completion.Surface d) (degree k : ℕ)
    (a : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k) (j : ℕ) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (v : Fin (tensorRank degree j) → Model 4), originalCoreCoverTensorJet S hS s degree k a j z.val v =
        (S.atlas.charts s).fiberIsometry z
          (jetAt AdjointModel S.metricData.metric S.nativeAdjoint.val a.val.val j
            (coverPoint nu (S.atlas.charts s).chart z)
            (fun l => coverTangent nu (S.atlas.charts s).chart z (v l))) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have h := originalCoreCoverLift_spec S s degree k a
  exact originalSmoothTensorJet_cover_eq_jetAt S hS s a.val.val (originalCoreCoverLift S s degree k a)
    h.1 h.2 a.val.property.1 j

include hS in
theorem originalCoreCoverTensorJet_partial_eq (s : Completion.Surface d) (degree k : ℕ)
    (a : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k) (j : ℕ) (z : Model 4)
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (i : Fin 4) (index : Fin (tensorRank degree j) → Fin 4) :
    fderiv ℝ (actualModelTensorCoefficient (originalCoreCoverTensorJet S hS s degree k a j) index) z
        (EuclideanSpace.basisFun (Fin 4) ℝ i) =
      actualModelPartialCoefficient (actualAtlasCoverSmoothMetric S hS s) (referenceCoverCoefficients S hS s)
        (originalCoreCoverTensorJet S hS s degree k a j)
        (originalCoreCoverTensorJet S hS s degree k a (j+1)) i index z := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have h := originalCoreCoverLift_spec S s degree k a
  exact originalSmoothTensorJet_cover_partial_eq S hS s a.val.val (originalCoreCoverLift S s degree k a)
    h.1 h.2 a.val.property.1 j z hz i index

#print axioms originalCoreCoverTensorJet_spec
#print axioms originalCoreCoverTensorJet_eq_jetAt
#print axioms originalCoreCoverTensorJet_partial_eq

end KnotHolonomy.ContractRevision20261021.OriginalCoreCoverJets
