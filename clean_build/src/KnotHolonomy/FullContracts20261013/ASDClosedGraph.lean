import KnotHolonomy.FullContracts20261013.ASDDomains
import KnotHolonomy.FullContracts20261013.ASDConfiguration

/-!
Canonical actual ASD relation on the fixed orbifold Sobolev core. This module
uses the genuine native connection Aref+a, its Cartan curvature and the actual
metric Hodge formula. It closes the graph of this explicitly defined smooth
core relation. Single-valuedness and equality to the original local-weak PDE
are OUTPUTS, not input certificates. No closure of gauge orbits occurs here.
-/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.FullContracts20261013.ASDClosedGraph
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ASDSectors
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
variable (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
abbrev TwoForm := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    (q : ASDGeometry.Complement G) →
     TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q

/-- Curvature of the actual native connection, before tensoriality packaging. -/
def nativeCurvatureAction (A : E.NativeConnection)
    (X Y : ASDConfiguration.VectorField (G := G)) (s : ASDAdjoint.OriginalSection E)
    (q : ASDGeometry.Complement G) : E.Fiber q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    A (fun p => A s p (Y p)) q (X q) -
      A (fun p => A s p (X p)) q (Y q) -
      A s q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)

/-- The tensor represents the actual Cartan operator on all genuine smooth tests. -/
def CurvatureRepresents (A : E.NativeConnection) (B : TwoForm E) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    ∀ (X Y : ASDConfiguration.VectorField (G := G)) (s : ASDAdjoint.OriginalSection E),
      ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
      ASDAdjoint.SmoothOriginalSection E s → ∀ q,
        nativeCurvatureAction E A X Y s q =
          ASDAdjoint.AdjointFiber.toEnd _ (B q ![X q,Y q]) (s q)

def selfDualPart (g : ASDGeometry.Metric G) (B : TwoForm E) : TwoForm E := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    fun q => (1 / 2 : ℝ) • (B q + ASDGeometry.hodgeAt G g q (B q))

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
    ASDDomains.Sobolev E J atlas g μ Aref.val.val Dref 1 (m - 1)

abbrev EquationSpace := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    ASDDomains.Sobolev E J atlas g μ Aref.val.val Dref 2 (m - 2)

abbrev ConnectionCore := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    ASDDomains.OrbifoldCore E J atlas g μ Aref.val.val Dref 1 (m - 1)

abbrev EquationCore := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    ASDDomains.OrbifoldCore E J atlas g μ Aref.val.val Dref 2 (m - 2)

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
      uv.1.val = ASDDomains.jetMap E J atlas g μ Aref.val.val Dref 1 (m - 1) a ∧
      uv.2.val = ASDDomains.jetMap E J atlas g μ Aref.val.val Dref 2 (m - 2) b ∧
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

/-- The weak curvature identity is expressed after applying each genuine
endomorphism to a vector, so no unproved closure of Lie brackets is hidden. -/
def WeakCurvatureIdentity (a : ASDAdjoint.CovariantTensor E 1)
    (da : ASDAdjoint.CovariantTensor E 2) (Fref F : TwoForm E) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    ∀ᵐ q ∂μ, ∀ (X Y : TangentSpace (𝓡 4) q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (F q ![X,Y]) s =
        ASDAdjoint.AdjointFiber.toEnd _ (Fref q ![X,Y]) s +
        ASDAdjoint.AdjointFiber.toEnd _ (da q ![X,Y] - da q ![Y,X]) s +
        ASDAdjoint.AdjointFiber.toEnd _ (a q ![X])
          (ASDAdjoint.AdjointFiber.toEnd _ (a q ![Y]) s) -
        ASDAdjoint.AdjointFiber.toEnd _ (a q ![Y])
          (ASDAdjoint.AdjointFiber.toEnd _ (a q ![X]) s)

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
      ASDDomains.PhysicalRealization E J atlas g μ Aref.val.val Dref 1 (m - 1) phi u a ∧
      CovariantWeakSobolev.WeakCovariantDerivative ASDAdjoint.AdjointModel
        g Dref.val ASDDomains.coefficientBasis a da ∧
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
    ASDDomains.PhysicalRealization E J atlas g μ Aref.val.val Dref 1 (m-1)
      (fun _ => 1) u a ∧
    CovariantWeakSobolev.WeakCovariantDerivative ASDAdjoint.AdjointModel
      g Dref.val ASDDomains.coefficientBasis a da ∧
    CurvatureRepresents E Aref.val.val Fref ∧ WeakCurvatureIdentity E μ a da Fref F

/-- Intrinsic trace of F wedge F in the same actual tangent frame. The ordered
pairs are 01,02,03,23,31,12, so the two minus signs of the 13 convention are
already encoded by 31. No matrix representative or topological label is supplied. -/
def traceWedgeCoefficient (F : TwoForm E) (q : ASDGeometry.Complement G) : ℝ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let T : Fin 6 → E.Fiber q →L[ℂ] E.Fiber q := fun i =>
    ASDAdjoint.AdjointFiber.toEnd _
      (F q ![ASDGeometry.tangentFrame G q (ASDGeometry.pairFirst i),
        ASDGeometry.tangentFrame G q (ASDGeometry.pairSecond i)])
  exact (∑ i : Fin 6, LinearMap.trace ℂ (E.Fiber q)
    ((T i).toLinearMap.comp (T (ASDGeometry.complementaryPair i)).toLinearMap)).re

def curvatureKappaDensity (F : TwoForm E) (q : ASDGeometry.Complement G) : ℝ :=
  traceWedgeCoefficient E F q / (8 * Real.pi ^ 2 * ASDGeometry.volumeCoefficient G g q)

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
      (ASDDomains.ofCore E J atlas g μ Aref.val.val Dref 1 (m-1) a)
      (ASDConfiguration.kappa E g μ A)

end KnotHolonomy.FullContracts20261013.ASDClosedGraph
