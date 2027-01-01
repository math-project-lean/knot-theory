import KnotHolonomy.ContractRevision20261021.PhysicalRepresentatives
import KnotHolonomy.ContractRevision20261021.ASDSetup
import KnotHolonomy.ContractRevision20261020.NativeCurvatureUniqueness
import KnotHolonomy.ContractRevision20261020.NativeMetricWeakUniqueness

/-! Uniqueness and change of representative for the original physical
curvature.  The weak derivative is forced by the same original zero jet,
the reference curvature by its genuine Cartan tests, and the resulting F
by the original weak polynomial. The original kappa relation is therefore
single-valued, without using an index or characteristic label to define it. -/

/-! E21 SOURCE ONLY, pending exact native verification. All completed configuration
and physical-realization predicates are E21. The unchanged actual local weak
derivative uniqueness and pointwise Cartan polynomial are reused, without
old coefficient measurability or old/new vector Lp transfer. This proves
uniqueness of the physical integral when it exists, not existence or index. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ContractRevision20261021.PhysicalCurvatureUniqueness
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDDomains ASDSectors
open KnotHolonomy.ContractRevision20261020.NativeCurvatureUniqueness KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val) (m : ℕ)

local instance : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)

/-- Replacing null-set values of F preserves the exact original physical
curvature relation with all the SAME a, da and native Fref witnesses. -/
theorem originalCurvatureRepresents_ae_congr
    (u : KnotHolonomy.ContractRevision20261021.ASDClosedGraph.OriginalConfiguration E J atlas g μ Aref Dref m)
    (F H : KnotHolonomy.ContractRevision20261021.ASDClosedGraph.TwoForm E) (hFH : ∀ᵐ q ∂μ, F q = H q) :
    KnotHolonomy.ContractRevision20261021.ASDClosedGraph.OriginalCurvatureRepresents E J atlas g μ Aref Dref m u F ↔
      KnotHolonomy.ContractRevision20261021.ASDClosedGraph.OriginalCurvatureRepresents E J atlas g μ Aref Dref m u H := by
  constructor
  · rintro ⟨a, da, Fref, ha, hda, hFref, hF⟩
    exact ⟨a, da, Fref, ha, hda, hFref,
      (weakCurvatureIdentity_congr E μ a da Fref F H hFH).mp hF⟩
  · rintro ⟨a, da, Fref, ha, hda, hFref, hH⟩
    exact ⟨a, da, Fref, ha, hda, hFref,
      (weakCurvatureIdentity_congr E μ a da Fref F H hFH).mpr hH⟩

/-- Original physical representatives of the SAME configuration determine
one actual curvature class, using the original metric volume and smooth Dref. -/
theorem originalCurvatureRepresents_ae_unique
    (hμ : ASDGeometry.MetricVolumeCondition G g μ)
    (u : KnotHolonomy.ContractRevision20261021.ASDClosedGraph.OriginalConfiguration E J atlas g μ Aref Dref m)
    (F H : KnotHolonomy.ContractRevision20261021.ASDClosedGraph.TwoForm E)
    (hF : KnotHolonomy.ContractRevision20261021.ASDClosedGraph.OriginalCurvatureRepresents E J atlas g μ Aref Dref m u F)
    (hH : KnotHolonomy.ContractRevision20261021.ASDClosedGraph.OriginalCurvatureRepresents E J atlas g μ Aref Dref m u H) :
    ∀ᵐ q ∂μ, F q = H q := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  obtain ⟨a, da, Fref, ha, hda, hFref, hweakF⟩ := hF
  obtain ⟨b, db, Href, hb, hdb, hHref, hweakH⟩ := hH
  have hab : ∀ᵐ q ∂μ, a q = b q :=
    KnotHolonomy.ContractRevision20261021.PhysicalRepresentatives.physicalRealization_ae_unique
      E J atlas g μ Aref.val.val Dref 1 (m-1) (fun _ => 1) u a b ha hb
  have hdab : ∀ᵐ q ∂μ, da q = db q :=
    nativeMetricWeakDerivative_ae_unique G g μ AdjointModel coefficientBasis Dref.val
      hμ Dref.property.1 a b da db hda hdb hab
  have href : Fref = Href := curvatureRepresents_unique E Aref.val.val Fref Href hFref hHref
  have hpolyF := (weakCurvatureIdentity_iff_ae_eq E μ a da Fref F).mp hweakF
  have hpolyH := (weakCurvatureIdentity_iff_ae_eq E μ b db Href H).mp hweakH
  filter_upwards [hab, hdab, hpolyF, hpolyH] with q haq hdaq hFq hHq
  apply hFq.trans
  apply Eq.trans _ hHq.symm
  change Fref q + antisymmetricDerivative (E.Fiber q) (da q) +
      connectionCommutator (E.Fiber q) (a q) =
    Href q + antisymmetricDerivative (E.Fiber q) (db q) +
      connectionCommutator (E.Fiber q) (b q)
  rw [href, haq, hdaq]

theorem curvatureKappaDensity_ae_congr (F H : KnotHolonomy.ContractRevision20261021.ASDClosedGraph.TwoForm E)
    (hFH : ∀ᵐ q ∂μ, F q = H q) :
    KnotHolonomy.ContractRevision20261021.ASDClosedGraph.curvatureKappaDensity E g F =ᵐ[μ]
      KnotHolonomy.ContractRevision20261021.ASDClosedGraph.curvatureKappaDensity E g H := by
  letI := G.ambientCharts; letI := G.ambientManifold
  filter_upwards [hFH] with q hq
  simp only [KnotHolonomy.ContractRevision20261021.ASDClosedGraph.curvatureKappaDensity, KnotHolonomy.ContractRevision20261021.ASDClosedGraph.traceWedgeCoefficient, hq]

/-- The literal original kappa is independent of which genuine physical
curvature representative realizes this fixed configuration. -/
theorem originalKappaUniquenessGoal (hμ : ASDGeometry.MetricVolumeCondition G g μ) :
    KnotHolonomy.ContractRevision20261021.ASDClosedGraph.OriginalKappaUniquenessGoal E J atlas g μ Aref Dref m := by
  intro u x y hx hy
  obtain ⟨F, hF, hFI, hx⟩ := hx
  obtain ⟨H, hH, hHI, hy⟩ := hy
  rw [hx, hy]
  exact integral_congr_ae (curvatureKappaDensity_ae_congr E g μ F H
    (originalCurvatureRepresents_ae_unique E J atlas g μ Aref Dref m hμ u F H hF hH))

/-- Concrete original goal at an actual Raw setup: its own geometric volume
condition discharges the measure hypothesis of the uniqueness proof. -/
theorem raw_originalKappaUniquenessGoal
    (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d ν omega) (hS : S.GeometryConditions) :
    KnotHolonomy.ContractRevision20261021.ASDClosedGraph.OriginalKappaUniquenessGoal S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint S.order :=
  originalKappaUniquenessGoal S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference S.nativeAdjoint S.order hS.volume

#print axioms originalCurvatureRepresents_ae_congr
#print axioms originalCurvatureRepresents_ae_unique
#print axioms raw_originalKappaUniquenessGoal

end KnotHolonomy.ContractRevision20261021.PhysicalCurvatureUniqueness
