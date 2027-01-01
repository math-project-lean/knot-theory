import KnotHolonomy.ContractRevision20261020.NativeOriginalOrbifoldJetPropagation
import KnotHolonomy.ContractRevision20261020.NativeModelCovariantPartials

/-! The actual Euclidean partial formula for the ONE recursively
constructed original covering jet family. Each right-hand side uses
the next member of that SAME family and the SAME original B and metric.
This identifies the precise functions to pass through the L2 weak limit. -/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeOriginalOrbifoldJetPartials
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open NativeOriginalOrbifoldJetPropagation NativeModelCovariantPartials
open NativeNormalCoverLeviCivita NativeCoverCoefficientCurvature

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

include hS in
theorem originalSmoothTensorJet_cover_partial_eq {p : ℕ} (s : Completion.Surface d)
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
    ∀ (hT : SmoothTensor AdjointModel T) (j : ℕ) (z : Model 4),
      z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart →
      ∀ (i : Fin 4) (index : Fin (tensorRank p j) → Fin 4),
        fderiv ℝ (actualModelTensorCoefficient (actualReferenceCoverTensorJet S hS s f j) index) z
          (EuclideanSpace.basisFun (Fin 4) ℝ i) =
        actualModelPartialCoefficient (actualAtlasCoverSmoothMetric S hS s)
          (referenceCoverCoefficients S hS s)
          (actualReferenceCoverTensorJet S hS s f j)
          (actualReferenceCoverTensorJet S hS s f (j+1)) i index z := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro hT j z hz i index
  have hfj := (actualReferenceCoverTensorJet_lifts S hS s T f hf heq hT j).1
  have hdiff := (hfj.contDiffAt ((S.atlas.charts s).uniformizing_open.mem_nhds hz)).differentiableAt (by simp)
  exact actualModelTensorCoefficient_partial_eq (actualAtlasCoverSmoothMetric S hS s)
    (referenceCoverCoefficients S hS s) (actualReferenceCoverTensorJet S hS s f j) z hdiff i index

#print axioms originalSmoothTensorJet_cover_partial_eq

end KnotHolonomy.ContractRevision20261020.NativeOriginalOrbifoldJetPartials
