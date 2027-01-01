import KnotHolonomy.ContractRevision20261021.ActualContinuousCurvature
import KnotHolonomy.ContractRevision20261021.ActualCurvatureGlobalEnergy
import KnotHolonomy.ContractRevision20261021.PhysicalCurvatureUniqueness
import KnotHolonomy.ContractRevision20261020.NativeOriginalActualTailEnergy

/-! SOURCE CANDIDATE. The ONE regular curvature is the same physical
curvature class already used by the E21 graph, ASD and global-energy
proofs. Actual fiber equality almost everywhere transports each scalar
integral explicitly. No old coefficient-vector measurability, old Lp
membership, or new regularity/energy assumption is used.

The final theorem concerns four-dimensional energy on the literal
attached-time tails. It asserts neither a decay rate nor integrability
of the two-dimensional surface monopole on its infinite tails. The
regular representative and its ordinary-chart prerequisites still need
their own native verification. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261021.ActualRegularCurvatureEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
open KnotHolonomy.ContractRevision20261021.ActualSolutionASD
open KnotHolonomy.ContractRevision20261021.ActualContinuousCurvature
open KnotHolonomy.ContractRevision20261021.ActualCurvatureGlobalEnergy
open KnotHolonomy.ContractRevision20261021.PhysicalCurvatureUniqueness
open KnotHolonomy.ContractRevision20261020.NativeOriginalActualTailEnergy

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)
local instance regularEnergyMeasurable : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

/-- The SAME a, da and represented Fref are retained when F is replaced
by the already constructed regular representative of its own AE class. -/
theorem actualRegularCurvature_represents
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    KnotHolonomy.ContractRevision20261021.ASDClosedGraph.OriginalCurvatureRepresents
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference
      S.nativeAdjoint S.order u.val (actualRegularCurvature S hS u) :=
  (originalCurvatureRepresents_ae_congr S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference S.nativeAdjoint S.order u.val
    (actualCurvature S hS u) (actualRegularCurvature S hS u)
    (actualRegularCurvature_ae S hS u)).mp (actualCurvature_represents S hS u)

theorem actualRegularCurvature_asd
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    ∀ᵐ q ∂S.measure, KnotHolonomy.ContractRevision20261021.ASDClosedGraph.selfDualPart
      S.bundle S.metricData.metric (actualRegularCurvature S hS u) q = 0 := by
  filter_upwards [actualRegularCurvature_ae S hS u,
    actualCurvature_asd S hS u] with q hq hASD
  simpa only [KnotHolonomy.ContractRevision20261021.ASDClosedGraph.selfDualPart, hq]
    using hASD

/-- The literal NEW scalar energy of this same regular physical F. -/
def actualRegularCurvatureScalarEnergy
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (q : ASDGeometry.Complement S.completion) : ℝ :=
  ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
    (fun p => (actualRegularCurvature S hS u p).toContinuousMultilinearMap) q‖ ^ 2

/-- Equality comes from equality of actual tensors at q, not from
transporting membership between two different coefficient carriers. -/
theorem actualRegularCurvatureScalarEnergy_ae
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    (fun q => ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (fun p => (actualCurvature S hS u p).toContinuousMultilinearMap) q‖ ^ 2)
      =ᵐ[S.measure] actualRegularCurvatureScalarEnergy S hS u := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  filter_upwards [actualRegularCurvature_ae S hS u] with q hq
  simp only [actualRegularCurvatureScalarEnergy, nativeTensorCoefficient,
    KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor,
    KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedTensorCoefficients,
    KnotHolonomy.ContractRevision20261021.CovariantSobolev.metricTensorCoefficient, hq]

theorem actualRegularCurvatureScalarEnergy_integrable
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    Integrable (actualRegularCurvatureScalarEnergy S hS u) S.measure :=
  (actualCurvature_scalarEnergy_integrable S hS hAbelian u).congr
    (actualRegularCurvatureScalarEnergy_ae S hS u)

theorem actualRegularCurvatureScalarEnergy_integral_eq_canonical
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    (∫ q, actualRegularCurvatureScalarEnergy S hS u q ∂S.measure) =
      ∫ q, ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
        (fun p => (actualCurvature S hS u p).toContinuousMultilinearMap) q‖ ^ 2 ∂S.measure :=
  integral_congr_ae (actualRegularCurvatureScalarEnergy_ae S hS u).symm

theorem actualRegularCurvature_kappaDensity_ae
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    KnotHolonomy.ContractRevision20261021.ASDClosedGraph.curvatureKappaDensity
      S.bundle S.metricData.metric (actualCurvature S hS u) =ᵐ[S.measure]
    KnotHolonomy.ContractRevision20261021.ASDClosedGraph.curvatureKappaDensity
      S.bundle S.metricData.metric (actualRegularCurvature S hS u) :=
  curvatureKappaDensity_ae_congr S.bundle S.metricData.metric S.measure
    (actualCurvature S hS u) (actualRegularCurvature S hS u)
    (actualRegularCurvature_ae S hS u)

theorem actualRegularCurvature_kappa_integrable
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    Integrable (KnotHolonomy.ContractRevision20261021.ASDClosedGraph.curvatureKappaDensity
      S.bundle S.metricData.metric (actualRegularCurvature S hS u)) S.measure :=
  (actualCurvature_kappa_integrable S hS hAbelian u).congr
    (actualRegularCurvature_kappaDensity_ae S hS u)

theorem actualRegularCurvature_kappa_integral_eq_canonical
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    (∫ q, KnotHolonomy.ContractRevision20261021.ASDClosedGraph.curvatureKappaDensity
      S.bundle S.metricData.metric (actualRegularCurvature S hS u) q ∂S.measure) =
    ∫ q, KnotHolonomy.ContractRevision20261021.ASDClosedGraph.curvatureKappaDensity
      S.bundle S.metricData.metric (actualCurvature S hS u) q ∂S.measure :=
  integral_congr_ae (actualRegularCurvature_kappaDensity_ae S hS u).symm

/-- Freg is selected explicitly inside this existential. The numerical
kappa is the SAME canonical integral already supplied by global energy. -/
theorem actualRegularCurvature_kappaRelation
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    KnotHolonomy.ContractRevision20261021.ASDClosedGraph.OriginalKappaRelation
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference S.nativeAdjoint
      S.order u.val
      (∫ q, KnotHolonomy.ContractRevision20261021.ASDClosedGraph.curvatureKappaDensity
        S.bundle S.metricData.metric (actualCurvature S hS u) q ∂S.measure) :=
  ⟨actualRegularCurvature S hS u, actualRegularCurvature_represents S hS u,
    actualRegularCurvature_kappa_integrable S hS hAbelian u,
    (actualRegularCurvature_kappa_integral_eq_canonical S hS u).symm⟩

/-- Actual four-dimensional tail energy vanishes by integrability and
the literal attached-time exhaustion. No decay rate or surface-tail L1
claim is made. The reused CP192_05 theorem is carrier-free. -/
theorem actualRegularCurvature_actual_tail_energy_tendsto_zero
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    Tendsto (fun n : ℕ => ∫ q in actualAttachedTimeTail S.completion n,
      actualRegularCurvatureScalarEnergy S hS u q ∂S.measure) atTop (𝓝 0) :=
  integrable_actualAttachedTime_tail_tendsto_zero S.completion S.measure
    (actualRegularCurvatureScalarEnergy S hS u)
    (actualRegularCurvatureScalarEnergy_integrable S hS hAbelian u)

#print axioms actualRegularCurvature_represents
#print axioms actualRegularCurvature_asd
#print axioms actualRegularCurvatureScalarEnergy_ae
#print axioms actualRegularCurvatureScalarEnergy_integrable
#print axioms actualRegularCurvatureScalarEnergy_integral_eq_canonical
#print axioms actualRegularCurvature_kappaDensity_ae
#print axioms actualRegularCurvature_kappa_integrable
#print axioms actualRegularCurvature_kappa_integral_eq_canonical
#print axioms actualRegularCurvature_kappaRelation
#print axioms actualRegularCurvature_actual_tail_energy_tendsto_zero
end KnotHolonomy.ContractRevision20261021.ActualRegularCurvatureEnergy
