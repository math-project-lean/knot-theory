import KnotHolonomy.FullContracts20261013.ASDClosedGraph
import KnotHolonomy.ContractRevision20261021.ASDDomains

/-!
E21 CANDIDATE: actual Borel-coordinate carrier migration from KnotHolonomy.FullContracts20261013.ASDClosedGraph.
All original files remain unchanged. Physical geometry, covariant derivative,
curvature, and scalar weight convention are retained. No analytic output is an
input field, and this declaration module proves no Fredholm or index theorem.
See DEFINITION_MIGRATION_E21.json for the original source hash and exact scope.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261021.ASDClosedGraph
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ASDSectors
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
variable (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
export KnotHolonomy.FullContracts20261013.ASDClosedGraph (TwoForm nativeCurvatureAction CurvatureRepresents
  selfDualPart WeakCurvatureIdentity traceWedgeCoefficient curvatureKappaDensity)

variable {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  (m : ℕ) (phi : ASDGeometry.Complement G → ℝ)

/-- Imori section2.7 uses connection order m-1 and deformation-operator order m.
This nonlinear equation therefore takes its values at order m-2. A later
order-comparison output must relate the Fredholm realizations. -/
abbrev Configuration := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev E J atlas g μ Aref.val.val Dref 1 (m - 1)

abbrev EquationSpace := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev E J atlas g μ Aref.val.val Dref 2 (m - 2)

abbrev ConnectionCore := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore E J atlas g μ Aref.val.val Dref 1 (m - 1)

abbrev EquationCore := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore E J atlas g μ Aref.val.val Dref 2 (m - 2)

/-- The original end rescaling phi is applied to the physical connection difference. -/
def coreDifference (a : ConnectionCore E J atlas g μ Aref Dref m) :
    ASDAdjoint.CovariantTensor E 1 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    fun q => phi q • a.val.val q

/-- The actual native connection Aref + phi*a, with no assigned curvature. -/
def coreConnection (a : ConnectionCore E J atlas g μ Aref Dref m) : E.NativeConnection := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    ASDAdjoint.addToConnection E Aref.val.val (coreDifference E J atlas g μ Aref Dref m phi a)

/-- Exact graph on the original smooth finite core. Tensoriality/regularity
proofs are not fabricated: a witness must represent the actual commutator. -/
def CoreGraph : Set
    (Configuration E J atlas g μ Aref Dref m × EquationSpace E J atlas g μ Aref Dref m) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    {uv | ∃ (a : ConnectionCore E J atlas g μ Aref Dref m)
        (b : EquationCore E J atlas g μ Aref Dref m) (F : TwoForm E),
      uv.1.val = KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap E J atlas g μ Aref.val.val Dref 1 (m - 1) a ∧
      uv.2.val = KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap E J atlas g μ Aref.val.val Dref 2 (m - 2) b ∧
      CurvatureRepresents E (coreConnection E J atlas g μ Aref Dref m phi a) F ∧
      ∀ q, b.val.val q = (phi q)⁻¹ • (selfDualPart E g F q).toContinuousMultilinearMap}

/-- The graph closure is canonical. It is not asserted to be a function. -/
def NonlinearGraph := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    closure (CoreGraph E J atlas g μ Aref Dref m phi)

/-- Zero fiber of the concrete graph, before division by actual gauge transformations. -/
def IsSolution (a : Configuration E J atlas g μ Aref Dref m) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    ∃ b : EquationSpace E J atlas g μ Aref Dref m,
      b.val = 0 ∧ (a,b) ∈ NonlinearGraph E J atlas g μ Aref Dref m phi

abbrev Solution := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    {a : Configuration E J atlas g μ Aref Dref m // IsSolution E J atlas g μ Aref Dref m phi a}

/-- The original Imori 2.7 connection space is UNWEIGHTED L²_(m-1).
The exponential end rescaling belongs to the deformation operator, not to the
original nonlinear moduli carrier. Generic phi above is only an auxiliary family. -/
abbrev OriginalConfiguration := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    Configuration E J atlas g μ Aref Dref m

def OriginalNonlinearGraph := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    NonlinearGraph E J atlas g μ Aref Dref m (fun _ => 1)

abbrev OriginalSolution := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    Solution E J atlas g μ Aref Dref m (fun _ => 1)

/-- An actual well-defined continuous PDE extension is a theorem output. -/
def WellPosedExtensionGoal : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    ∃ F : Configuration E J atlas g μ Aref Dref m → EquationSpace E J atlas g μ Aref Dref m,
      Continuous F ∧ ∀ a b,
        (a,b) ∈ NonlinearGraph E J atlas g μ Aref Dref m phi ↔ F a = b

/-- Literal original local-weak ASD equation on a physical representative of
this same completed configuration; no fderiv of a nonsmooth representative. -/
def WeakASD (u : Configuration E J atlas g μ Aref Dref m) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    ∃ (a : ASDAdjoint.CovariantTensor E 1) (da : ASDAdjoint.CovariantTensor E 2)
        (Fref F : TwoForm E),
      KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization E J atlas g μ Aref.val.val Dref 1 (m - 1) phi u a ∧
      KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.WeakCovariantDerivative ASDAdjoint.AdjointModel
        g Dref.val KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis a da ∧
      CurvatureRepresents E Aref.val.val Fref ∧
      WeakCurvatureIdentity E μ a da Fref F ∧
      ∀ᵐ q ∂μ, selfDualPart E g F q = 0

/-- Mandatory same-domain identification with the actual weak equation.
The closed-graph construction may be used as the original ASD space only after
this result and the domain/realization outputs have been supplied. -/
def OriginalPDEAgreementGoal : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    ∀ u : Configuration E J atlas g μ Aref Dref m,
      IsSolution E J atlas g μ Aref Dref m phi u ↔
        WeakASD E J atlas g μ Aref Dref m phi u

/-- Actual weak curvature on the original UNWEIGHTED configuration. The witness
is constrained by the same native reference curvature and weak first derivative. -/
def OriginalCurvatureRepresents (u : Configuration E J atlas g μ Aref Dref m)
    (F : TwoForm E) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact ∃ (a : ASDAdjoint.CovariantTensor E 1) (da : ASDAdjoint.CovariantTensor E 2)
      (Fref : TwoForm E),
    KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization E J atlas g μ Aref.val.val Dref 1 (m-1)
      (fun _ => 1) u a ∧
    KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.WeakCovariantDerivative ASDAdjoint.AdjointModel
      g Dref.val KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis a da ∧
    CurvatureRepresents E Aref.val.val Fref ∧ WeakCurvatureIdentity E μ a da Fref F

/-- Kappa on the original completion is fixed by an actual a.e. curvature and
its actual integral. Integrability is not inferred from a total Bochner integral
returning zero. Single-valuedness/existence are separate outputs. -/
def OriginalKappaRelation (u : Configuration E J atlas g μ Aref Dref m)
    (value : ℝ) : Prop := by
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact ∃ F : TwoForm E,
    OriginalCurvatureRepresents E J atlas g μ Aref Dref m u F ∧
    Integrable (curvatureKappaDensity E g F) μ ∧
    value = ∫ q, curvatureKappaDensity E g F q ∂μ

def OriginalKappaUniquenessGoal : Prop :=
  ∀ (u : Configuration E J atlas g μ Aref Dref m) (x y : ℝ),
    OriginalKappaRelation E J atlas g μ Aref Dref m u x →
    OriginalKappaRelation E J atlas g μ Aref Dref m u y → x = y

/-- Finite-energy realization for actual unperturbed ASD solutions is a goal,
not a field inserted into the solution carrier. -/
def OriginalASDKappaExistenceGoal : Prop :=
  ∀ u : OriginalSolution E J atlas g μ Aref Dref m,
    ∃ value : ℝ, OriginalKappaRelation E J atlas g μ Aref Dref m u.val value

/-- Agreement with the already defined literal smooth Cartan integral. -/
def SmoothKappaAgreementGoal : Prop :=
  ∀ (a : ConnectionCore E J atlas g μ Aref Dref m)
    (A : ASDConfiguration.SmoothSU2Connection E),
    A.val.val = coreConnection E J atlas g μ Aref Dref m (fun _ => 1) a →
    ASDConfiguration.KappaIntegrable E g μ A →
    OriginalKappaRelation E J atlas g μ Aref Dref m
      (KnotHolonomy.ContractRevision20261021.ASDDomains.ofCore E J atlas g μ Aref.val.val Dref 1 (m-1) a)
      (ASDConfiguration.kappa E g μ A)


#print axioms OriginalConfiguration
#print axioms OriginalSolution
#print axioms OriginalCurvatureRepresents
end KnotHolonomy.ContractRevision20261021.ASDClosedGraph
