import KnotHolonomy.ContractRevision20261020.NativeKappaEnergyIdentity

/-! The literal same-F kappa integral needs integrability of the intrinsic
scalar energy, with no unnecessary preferred-vector measurability premise. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261020.NativeKappaEnergyIdentity
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
local instance nativeScalarKappaEnergyMeasurable :
    MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)

theorem curvatureKappaDensity_integrable_of_ASD_scalarEnergy
    (F : ASDClosedGraph.TwoForm E)
    (hASD : ∀ᵐ q ∂μ, ASDClosedGraph.selfDualPart E g F q = 0)
    (henergy : Integrable (fun q =>
      ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g
        (fun p : ASDGeometry.Complement G => (F p).toContinuousMultilinearMap) q‖^2) μ) :
    Integrable (ASDClosedGraph.curvatureKappaDensity E g F) μ := by
  apply (henergy.div_const (8 * Real.pi^2)).congr
  filter_upwards [hASD] with q hq
  exact (curvatureKappaDensity_eq_energy_of_ASD E J g F q hq).symm

theorem curvatureKappaIntegral_eq_scalarEnergy_of_ASD
    (F : ASDClosedGraph.TwoForm E)
    (hASD : ∀ᵐ q ∂μ, ASDClosedGraph.selfDualPart E g F q = 0) :
    (∫ q, ASDClosedGraph.curvatureKappaDensity E g F q ∂μ) =
      (∫ q, ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g
        (fun p : ASDGeometry.Complement G => (F p).toContinuousMultilinearMap) q‖^2 ∂μ) / (8 * Real.pi^2) := by
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards [hASD] with q hq
  exact curvatureKappaDensity_eq_energy_of_ASD E J g F q hq

end KnotHolonomy.ContractRevision20261020.NativeKappaEnergyIdentity
