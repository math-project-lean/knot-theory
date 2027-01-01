import KnotHolonomy.ContractRevision20261021.GlobalJetL4Completion
import KnotHolonomy.ContractRevision20261021.ActualCurvatureScalarMeasurability
import KnotHolonomy.ContractRevision20261021.ActualReferenceEnergy
import KnotHolonomy.ContractRevision20261021.ActualCurvatureEnergyIdentity

/-! SOURCE CANDIDATE. The same physical curvature of every E21 solution
has finite global scalar energy under the original geometric/Abelian data.
The actual E21 completion supplies L4 for its own zero jet and L2 for its own
first jet. Its own actual reference curvature has finite scalar energy.
No new energy, measurability, Realizes or Fredholm premise is added. The
axis-continuous representative, index and bulk comparison remain separate. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261021.ActualCurvatureGlobalEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
open KnotHolonomy.ContractRevision20261021.ActualSolutionASD
open KnotHolonomy.ContractRevision20261021.GlobalJetL4Completion
open KnotHolonomy.ContractRevision20261021.ActualCurvaturePointwiseBound
open KnotHolonomy.ContractRevision20261021.ActualCurvatureScalarMeasurability
open KnotHolonomy.ContractRevision20261021.ActualReferenceEnergy
open KnotHolonomy.ContractRevision20261021.ActualCurvatureEnergyIdentity
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)
local instance actualCurvatureGlobalEnergyMeasurable :
    MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

theorem canonicalBackground_memLp_four
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S) :
    MemLp (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (canonicalBackground S hS u)) 4 S.measure := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have hj : 0 < S.order - 1 := by have hm := hS.order_admissible; omega
  exact originalSobolev_canonical_global_memLp_four S hS 1 (S.order-1) 0 hj u

theorem canonicalDerivative_memLp_two
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S) :
    MemLp (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (canonicalDerivative S hS u)) 2 S.measure := by
  rw [canonicalDerivative_coefficients]
  exact Lp.eLpNorm_lt_top _

/-- Global energy of this solution's one fixed canonical F, with all analytic
suppliers derived internally from the same actual Raw and full jet family. -/
theorem actualCurvature_scalarEnergy_integrable
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    Integrable (fun q => ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (fun p => (actualCurvature S hS u p).toContinuousMultilinearMap) q‖ ^ 2) S.measure := by
  have ha := canonicalBackground_memLp_four S hS u.val
  have hda := canonicalDerivative_memLp_two S hS u.val
  have hda2 := (memLp_two_iff_integrable_sq_norm hda.aestronglyMeasurable).mp hda
  have ha4 : Integrable (fun q => ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (canonicalBackground S hS u.val) q‖ ^ 4) S.measure :=
    ha.integrable_norm_pow (by norm_num)
  have hFref := actualReferenceScalarEnergy_integrable_of_new_solution S hS hAbelian u
  have hbound := ((hFref.const_mul 4).add (hda2.const_mul 8)).add (ha4.const_mul 16)
  apply hbound.mono' (actualCurvature_scalarEnergy_aestronglyMeasurable S hS u)
  apply Filter.Eventually.of_forall
  intro q
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simp only [Pi.add_apply]
  exact actualCurvature_newCoefficient_sq_bound S hS u q

theorem actualCurvature_kappa_integrable
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    Integrable (KnotHolonomy.FullContracts20261013.ASDClosedGraph.curvatureKappaDensity
      S.bundle S.metricData.metric (actualCurvature S hS u)) S.measure :=
  actualCurvature_kappa_integrable_of_scalarEnergy S hS u
    (actualCurvature_scalarEnergy_integrable S hS hAbelian u)

/-- The kappa relation uses exactly the F already used for physical curvature
representation, weak ASD and the global scalar-energy estimate. -/
theorem actualCurvature_kappaRelation
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    KnotHolonomy.ContractRevision20261021.ASDClosedGraph.OriginalKappaRelation
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference S.nativeAdjoint
      S.order u.val
      (∫ q, KnotHolonomy.FullContracts20261013.ASDClosedGraph.curvatureKappaDensity
        S.bundle S.metricData.metric (actualCurvature S hS u) q ∂S.measure) :=
  ⟨actualCurvature S hS u, actualCurvature_represents S hS u,
    actualCurvature_kappa_integrable S hS hAbelian u, rfl⟩

#print axioms canonicalBackground_memLp_four
#print axioms canonicalDerivative_memLp_two
#print axioms actualCurvature_scalarEnergy_integrable
#print axioms actualCurvature_kappa_integrable
#print axioms actualCurvature_kappaRelation
end KnotHolonomy.ContractRevision20261021.ActualCurvatureGlobalEnergy
