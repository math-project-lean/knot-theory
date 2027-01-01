import KnotHolonomy.ContractRevision20261021.ASDSetup

/-!
E21 CANDIDATE full physical comparison statement. The exact actual Raw,
topology data, characteristic data, physical curvature operations, integrals,
weights and boundary conventions are unchanged. The background/configuration,
solution and Fredholm graph all use the E21 actual Borel-coordinate carriers.
No claim of the full theorem's proof follows from this declaration module.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261021.EndpointIndexContracts
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open DifferentialGeometry.Topology
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
universe u

export KnotHolonomy.FullContracts20261013.EndpointIndexContracts
  (SurfaceCurvature AxisCurvatureRelation monopoleDensity surfaceEndParam
   endParameterRegion endMonopoleDensity fullSurfaceMonopoleIntegral
   SurfaceIntegrability TopologyData AbelianBoundary withWeight)

namespace TopologyData
variable {K : Representative} {d : ImmersedDisk K} (T : TopologyData d)
export KnotHolonomy.FullContracts20261013.EndpointIndexContracts.TopologyData (Conditions surfaceEuler bulk)

/-- Both physical numbers come from ONE actual weak curvature F. The
monopole has its physical axis-curvature definition and normal Euler correction;
the CP line is the ACTUAL DUAL of the native first line, so OmegaCP=-OmegaNative. The actual geometric meridian/Weyl dictionary is a separate supplier; conjugacy alone does not identify these conventions. -/
def PhysicalNumbersRelation {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d nu omega)
    (a : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S) (kappa monopole : ℝ) : Prop := by
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) :=
    borel (ASDGeometry.Complement S.completion)
  exact ∃ (F : ASDClosedGraph.TwoForm S.bundle) (Omega : SurfaceCurvature S.completion),
    KnotHolonomy.ContractRevision20261021.ASDClosedGraph.OriginalCurvatureRepresents S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint S.order a F ∧
    AxisCurvatureRelation S F Omega ∧
    Integrable (ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric F) S.measure ∧
    SurfaceIntegrability S.completion Omega ∧
    kappa = (∫ q, ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric F q ∂S.measure) ∧
    monopole = -fullSurfaceMonopoleIntegral S.completion Omega +
      2 * omega * (T.pairing T.surface T.surface : ℝ)

/-- Actual completed Fredholm index minus the independently defined physical
bulk term. Neither index nor monopole is assigned from an expected formula. -/
def DefectRelation {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d nu omega)
    (a : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S) (r : ℝ) : Prop :=
  ∃ (i : ℤ) (kappa monopole : ℝ), KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.IndexRelation S a i ∧
    PhysicalNumbersRelation T S a kappa monopole ∧
    r = (i : ℝ) - bulk T S kappa monopole

end TopologyData

/-- The target knot may use ANY representative in its original knot class.
The working-disk equality is retained explicitly, never replaced by the chosen
analytic target representative alone. -/
def ComparisonOutput (x : TargetSpectralPoint) (d : x.WorkingDisk) (nu : ℕ)
    (S : ASDSetup.Raw.{u} d.disk nu (x.omega : ℝ)) : Prop :=
  ∀ (T : TopologyData d.disk) (C : S.CharacteristicData), T.Conditions → C.Conditions →
    ∀ a : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S,
      TopologyData.DefectRelation T S a.val
        (ClassicalRealization.TargetClassicalBoundaryCorrection x.m x.hm (x.omega : ℝ) : ℝ)

/-- The incoming term is the Hermitian inertia of the SAME generated actual
unknot Seifert disk. The outgoing term remains the actual target Gauss form.
The incoming boundary of S is literally unknotRepresentative; no arbitrary
signature integer or unrelated endpoint framing is supplied. -/
def ComparisonWithUnknotOutput
    (U : ClassicalUnknotNormalization.UnknotDiskData)
    (x : TargetSpectralPoint) (d : x.WorkingDisk) (nu : ℕ)
    (S : ASDSetup.Raw.{u} d.disk nu (x.omega : ℝ)) : Prop :=
  ∀ (T : TopologyData d.disk) (C : S.CharacteristicData), T.Conditions → C.Conditions →
    ∀ a : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S,
      TopologyData.DefectRelation T S a.val
        ((U.signature (x.omega : ℝ) -
          ClassicalRealization.TargetLTSignature x.m x.hm (x.omega : ℝ) - 1 : ℤ) : ℝ)

/-- A numerical adapter only. It does not supply the actual disk or its
all-loop geometric realization, which must be generated in the full output. -/
theorem comparisonWithUnknot_iff
    (U : ClassicalUnknotNormalization.UnknotDiskData)
    (x : TargetSpectralPoint) (d : x.WorkingDisk) (nu : ℕ)
    (S : ASDSetup.Raw.{u} d.disk nu (x.omega : ℝ)) :
    ComparisonWithUnknotOutput U x d nu S ↔ ComparisonOutput x d nu S := by
  simp only [ComparisonWithUnknotOutput, ComparisonOutput,
    ClassicalUnknotNormalization.UnknotDiskData.signature_eq_zero,
    ClassicalRealization.TargetClassicalBoundaryCorrection]


#print axioms TopologyData.PhysicalNumbersRelation
#print axioms TopologyData.DefectRelation
#print axioms comparisonWithUnknot_iff
end KnotHolonomy.ContractRevision20261021.EndpointIndexContracts
