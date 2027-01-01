import KnotHolonomy.ContractRevision20261020.NativeModelCurvatureSmoothness
import KnotHolonomy.ContractRevision20261020.NativeNormalCurvaturePolynomial
import KnotHolonomy.ContractRevision20261021.OriginalCoreCoverJets
import KnotHolonomy.ContractRevision20261020.NativeOriginalCoreFirstTensor

/-! The full-cover curvature of each member of the ORIGINAL core is
computed from its one fixed original lift and its first actual covariant
jet. The recovered reference tensor belongs to the same reference B.
Every off-axis tuple agrees with that same original curvature polynomial. -/
/-! E21 SOURCE CANDIDATE. The original smooth actual geometry and physical
curvature equations are retained. Only the core carrier and its single
chosen full-cover lift use the E21 namespace. No old-vector MemLp or
old-core conversion is called. Any explicit smooth CurvatureRepresents
premise below is to be supplied by the SAME adopted E21 nonlinear graph
core sequence, not added to a Raw input or to the final contract. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261021.OriginalCoreCoverCurvature
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeFirstJetCurvature
open KnotHolonomy.ContractRevision20261021.OriginalCoreCoverJets
open KnotHolonomy.ContractRevision20261020.NativeModelCurvaturePolynomial
open KnotHolonomy.ContractRevision20261020.NativeNormalCurvaturePolynomial
open KnotHolonomy.ContractRevision20261020.NativeCoverCoefficientCurvature
open KnotHolonomy.ContractRevision20261020.NativeReferenceCoverCurvature
open KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

local instance nativeCoreCoverCurvatureMeasurable : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance nativeCoreCoverCurvatureBorel : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

def originalCoreCoverCurvature (s : Completion.Surface d) (k : ℕ)
    (a : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k) :
    Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel :=
  nativeModelWeakCurvature
    (originalCoreCoverTensorJet S hS s 1 k a 0)
    (originalCoreCoverTensorJet S hS s 1 k a 1)
    (recoveredCoverTensor (referenceCoverCoefficients S hS s))

theorem originalCoreCoverCurvature_contDiffOn (s : Completion.Surface d) (k : ℕ)
    (a : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k) :
    ContDiffOn ℝ ∞ (originalCoreCoverCurvature S hS s k a)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :=
  nativeModelWeakCurvature_contDiffOn _ _ _ _
    (originalCoreCoverTensorJet_spec S hS s 1 k a 0).1
    (originalCoreCoverTensorJet_spec S hS s 1 k a 1).1
    (referenceCoverTensor_contDiffOn S hS s)

theorem originalCoreCoverTensorJet_zero_actualPullback (s : Completion.Surface d) (k : ℕ)
    (a : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) (v : Fin 1 → Model 4) :
    originalCoreCoverTensorJet S hS s 1 k a 0 z.val v = (S.atlas.charts s).fiberIsometry z
      (a.val.val (coverPoint nu (S.atlas.charts s).chart z)
        (fun l => coverTangent nu (S.atlas.charts s).chart z (v l))) :=
  (originalCoreCoverLift_spec S s 1 k a).2 z v

theorem originalCoreCoverTensorJet_first_actualPullback (s : Completion.Surface d) (k : ℕ)
    (a : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) (v : Fin 2 → Model 4),
      originalCoreCoverTensorJet S hS s 1 k a 1 z.val v = (S.atlas.charts s).fiberIsometry z
        (actualFirstJetTensor AdjointModel S.metricData.metric S.nativeAdjoint.val
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis a.val.val (coverPoint nu (S.atlas.charts s).chart z)
          (fun l => coverTangent nu (S.atlas.charts s).chart z (v l))) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro z v
  rw [nativeActualFirstJetTensor_eq_covariant AdjointModel S.metricData.metric S.nativeAdjoint.val
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis a.val.val a.val.property.1]
  exact (originalCoreCoverTensorJet_spec S hS s 1 k a 1).2 z v

/-- All actual tuples of this one core curvature agree with the SAME
physical polynomial used in the original nonlinear graph. -/
theorem originalCoreCoverCurvature_offAxis (s : Completion.Surface d) (k : ℕ)
    (a : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k)
    (Fref : ASDClosedGraph.TwoForm S.bundle)
    (hFref : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val Fref) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) (v : Fin 2 → Model 4),
      originalCoreCoverCurvature S hS s k a z.val v = (S.atlas.charts s).fiberIsometry z
        (actualWeakCurvature S.bundle a.val.val
          (actualFirstJetTensor AdjointModel S.metricData.metric S.nativeAdjoint.val
            KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis a.val.val) Fref (coverPoint nu (S.atlas.charts s).chart z)
          (fun l => coverTangent nu (S.atlas.charts s).chart z (v l))) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro z v
  exact nativeModelWeakCurvature_actualPullback S.bundle (S.atlas.charts s) a.val.val
    (actualFirstJetTensor AdjointModel S.metricData.metric S.nativeAdjoint.val KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis a.val.val)
    Fref (originalCoreCoverTensorJet S hS s 1 k a 0) (originalCoreCoverTensorJet S hS s 1 k a 1)
    (recoveredCoverTensor (referenceCoverCoefficients S hS s))
    (originalCoreCoverTensorJet_zero_actualPullback S hS s k a)
    (originalCoreCoverTensorJet_first_actualPullback S hS s k a)
    (recoveredReferenceCoverTensor_eq S.bundle (S.atlas.charts s) S.adjoint S.reference S.nativeAdjoint
      (referenceCoverCoefficients S hS s) (referenceCoverCoefficients_condition S hS s) Fref hFref) z v

#print axioms originalCoreCoverCurvature_contDiffOn
#print axioms originalCoreCoverTensorJet_zero_actualPullback
#print axioms originalCoreCoverTensorJet_first_actualPullback
#print axioms originalCoreCoverCurvature_offAxis
end KnotHolonomy.ContractRevision20261021.OriginalCoreCoverCurvature
