import KnotHolonomy.ContractRevision20261021.ActualASDCurvatureLimit
import KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature

/-!
SOURCE-ONLY E21 DRAFT. Every solution of the actual revised graph has the
SAME canonical physical curvature, and that curvature is ASD almost everywhere.
One genuine graph sequence supplies the connection, first derivative and target.
No global curvature L2, L4 multiplication, reverse core density, regular-axis
extension, Fredholmness, or index theorem is assumed or claimed here.
This is the forward half of the exact PDE agreement obligation.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261021.ActualSolutionASD
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalWeakFamily
open KnotHolonomy.ContractRevision20261021.PointwiseFrameTransfer
open KnotHolonomy.ContractRevision20261021.ActualASDCurvatureLimit
open KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction
open KnotHolonomy.ContractRevision20261020.NativeFirstJetCurvature

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)
local instance actualSolutionASDMeasurable :
    MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

theorem canonicalBackground_coefficients
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S) :
    nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (canonicalBackground S hS u) = u.val 0 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact originalSobolev_canonicalWeakWitness_weighted S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint hS.volume
    1 (S.order-1) u 0

theorem canonicalDerivative_coefficients
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S) :
    nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (canonicalDerivative S hS u) =
      u.val ⟨1, by have hm := hS.order_admissible; omega⟩ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact originalSobolev_canonicalWeakWitness_weighted S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint hS.volume
    1 (S.order-1) u ⟨1, by have hm := hS.order_admissible; omega⟩

/-- The already supplied physical F is ASD; no new curvature witness is chosen. -/
theorem actualCurvature_asd
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    ∀ᵐ q ∂S.measure, KnotHolonomy.ContractRevision20261021.ASDClosedGraph.selfDualPart
      S.bundle S.metricData.metric (actualCurvature S hS u) q = 0 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨a,b,hcurv,htarget,hca,hcb⟩ := originalCoreGraph_sequence_same_reference
    S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference
    S.nativeAdjoint S.order u (referenceCurvature S u) (referenceCurvature_represents S u)
  have hzero := originalCoreJet_coefficient_tendsto S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference S.nativeAdjoint 1 (S.order-1)
    a u.val.val hca 0
  have ha : Tendsto (fun n => eLpNorm
      (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric (a n).val.val -
       nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric (canonicalBackground S hS u.val))
      2 S.measure) atTop (𝓝 0) := by
    rw [canonicalBackground_coefficients]
    simpa [nativeWeightedJet_order_zero S.bundle S.adjoint S.metricData.metric
      S.reference S.nativeAdjoint] using hzero
  have hfirst := originalCoreJet_coefficient_tendsto S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference S.nativeAdjoint 1 (S.order-1)
    a u.val.val hca ⟨1, by have hm := hS.order_admissible; omega⟩
  have hfirstCoeff (n : ℕ) : nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (actualFirstJetTensor ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (a n).val.val) =
      KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
        ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1)
        (a n).val.val 1 :=
    actualFirstJetTensor_new_weighted ASDAdjoint.AdjointModel S.metricData.metric
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
      S.nativeAdjoint.val S.nativeAdjoint.property.1 (a n).val.val (a n).val.property.1
  have hda : Tendsto (fun n => eLpNorm
      (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
        (actualFirstJetTensor ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (a n).val.val) -
       nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric (canonicalDerivative S hS u.val))
      2 S.measure) atTop (𝓝 0) := by
    simp_rw [hfirstCoeff, canonicalDerivative_coefficients]
    exact hfirst
  have ht := originalCore_zero_target_tendsto S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference S.nativeAdjoint 2 (S.order-2) b hcb
  have htargetCoeff (n : ℕ) : curvatureCoefficients S.bundle S.adjoint S.metricData.metric
      (KnotHolonomy.ContractRevision20261021.ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
        (actualWeakCurvature S.bundle (a n).val.val
          (actualFirstJetTensor ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
            KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (a n).val.val)
          (referenceCurvature S u))) =
      nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric (b n).val.val := by
    unfold curvatureCoefficients
    congr 1
    funext q
    exact (htarget n q).symm
  have htargetLimit : Tendsto (fun n => eLpNorm
      (curvatureCoefficients S.bundle S.adjoint S.metricData.metric
        (KnotHolonomy.ContractRevision20261021.ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
          (actualWeakCurvature S.bundle (a n).val.val
            (actualFirstJetTensor ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
              KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (a n).val.val)
            (referenceCurvature S u)))) 2 S.measure) atTop (𝓝 0) := by
    simp_rw [htargetCoeff]
    exact ht
  exact actualASD_of_new_L2_first_jet_and_target_limits S.bundle S.adjoint S.metricData.metric
    S.measure (fun n => (a n).val.val) (canonicalBackground S hS u.val)
    (fun n => actualFirstJetTensor ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (a n).val.val)
    (canonicalDerivative S hS u.val) (referenceCurvature S u) ha hda htargetLimit

theorem actualCurvature_represents_and_asd
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    KnotHolonomy.ContractRevision20261021.ASDClosedGraph.OriginalCurvatureRepresents
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference S.nativeAdjoint
      S.order u.val (actualCurvature S hS u) ∧
    ∀ᵐ q ∂S.measure, KnotHolonomy.ContractRevision20261021.ASDClosedGraph.selfDualPart
      S.bundle S.metricData.metric (actualCurvature S hS u) q = 0 :=
  ⟨actualCurvature_represents S hS u, actualCurvature_asd S hS u⟩

include hS in
/-- Forward PDE agreement only. The converse requires separate density and
nonlinear approximation results and is not inferred from this theorem. -/
theorem originalSolution_implies_weakASD
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    KnotHolonomy.ContractRevision20261021.ASDClosedGraph.WeakASD
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference S.nativeAdjoint
      S.order (fun _ => 1) u.val := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact ⟨canonicalBackground S hS u.val, canonicalDerivative S hS u.val,
    referenceCurvature S u, actualCurvature S hS u,
    canonicalBackground_realizes S hS u.val, canonicalDerivative_weak S hS u.val,
    referenceCurvature_represents S u, actualWeakCurvature_identity S.bundle S.measure _ _ _,
    actualCurvature_asd S hS u⟩

#print axioms canonicalBackground_coefficients
#print axioms canonicalDerivative_coefficients
#print axioms actualCurvature_asd
#print axioms actualCurvature_represents_and_asd
#print axioms originalSolution_implies_weakASD
end KnotHolonomy.ContractRevision20261021.ActualSolutionASD
