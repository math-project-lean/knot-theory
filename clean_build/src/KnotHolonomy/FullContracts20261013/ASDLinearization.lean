import KnotHolonomy.FullContracts20261013.ASDClosedGraph
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
The ordinary native four-dimensional deformation operator (-d_A*, d_A+).
The background is an ACTUAL physical adjoint one-form, added to the same Aref.
Its first-order expression uses the given native adjoint reference connection,
the actual metric Levi-Civita formula, and the literal endomorphism commutator.

The deformation domain is phi L2_m and target phi L2_(m-1); phi multiplies the
variation before the covariant derivative. The background configuration itself
is unweighted L2_(m-1). The target is scalar plus SELF-DUAL two-forms, not all
two-forms. No normalized cylinder block or freely assigned integer is used.

Graph linearity, full-domain realization, Fredholmness, representative independence
and native curvature-variation agreement are explicit output obligations. No
input certificate, new axiom or omitted proof supplies any of these results.
-/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.FullContracts20261013.ASDLinearization
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ASDSectors
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
variable (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
local instance : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)

variable {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  (m : ℕ) (phi : ASDGeometry.Complement G → ℝ)

abbrev SourceSpace := ASDDomains.JetSpace μ 1 m
abbrev TargetSpace := WithLp 2
  (ASDDomains.JetSpace μ 0 (m-1) × ASDDomains.JetSpace μ 2 (m-1))
abbrev InputCore := ASDDomains.OrbifoldCore E J atlas g μ Aref.val.val Dref 1 m
abbrev ScalarCore := ASDDomains.OrbifoldCore E J atlas g μ Aref.val.val Dref 0 (m-1)
abbrev TwoFormCore := ASDDomains.OrbifoldCore E J atlas g μ Aref.val.val Dref 2 (m-1)

def SourceSet : Set (SourceSpace μ m) :=
  ASDDomains.SobolevJetSet E J atlas g μ Aref.val.val Dref 1 m

/-- The genuine scalar plus self-dual smooth core, with the exact real trace
norm and original orbifold regularity. Its closure fixes the target carrier. -/
def TargetCoreSet : Set (TargetSpace μ m) :=
  {v | ∃ (b0 : ScalarCore E J atlas g μ Aref Dref m)
      (b2 : TwoFormCore E J atlas g μ Aref Dref m) (F : ASDClosedGraph.TwoForm E),
    v = WithLp.toLp 2
      (ASDDomains.jetMap E J atlas g μ Aref.val.val Dref 0 (m-1) b0,
       ASDDomains.jetMap E J atlas g μ Aref.val.val Dref 2 (m-1) b2) ∧
    ∀ q, b2.val.val q = (F q).toContinuousMultilinearMap ∧
      ASDGeometry.hodgeAt G g q (F q) = F q}

def TargetSet : Set (TargetSpace μ m) :=
  closure (TargetCoreSet E J atlas g μ Aref Dref m)

/-- Physical variation. It is formed BEFORE the first covariant jet is taken. -/
def physicalVariation (b : InputCore E J atlas g μ Aref Dref m) :
    ASDAdjoint.CovariantTensor E 1 := fun q => phi q • b.val.val q

/-- The literal native first derivative at Aref+a, evaluated as an actual
endomorphism on a vector. The commutator contains no derivative of the rough
background a; the LC correction belongs to the already fixed first jet. -/
def covariantAction (a b : ASDAdjoint.CovariantTensor E 1)
    (q : ASDGeometry.Complement G) (X Y : TangentSpace (𝓡 4) q) (s : E.Fiber q) : E.Fiber q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  exact
    ASDAdjoint.AdjointFiber.toEnd _
      (CovariantSobolev.jetAt ASDAdjoint.AdjointModel g Dref.val b 1 q ![X,Y]) s +
    ASDAdjoint.AdjointFiber.toEnd _ (a q ![X])
      (ASDAdjoint.AdjointFiber.toEnd _ (b q ![Y]) s) -
    ASDAdjoint.AdjointFiber.toEnd _ (b q ![Y])
      (ASDAdjoint.AdjointFiber.toEnd _ (a q ![X]) s)

/-- Ordinary -d_A*: positive metric trace of the actual covariant first jet.
There is no extra sign or factor inherited from a normalized cylinder block. -/
def negativeCodifferentialAction (a b : ASDAdjoint.CovariantTensor E 1)
    (q : ASDGeometry.Complement G) (s : E.Fiber q) : E.Fiber q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    ∑ i : Fin 4, ∑ j : Fin 4,
      ((CovariantSobolev.metricGram g q)⁻¹ i j) •
        covariantAction E J g Aref Dref a b q
          (CovariantSobolev.tangentFrame q i) (CovariantSobolev.tangentFrame q j) s

/-- Ordinary d_A: antisymmetrization of the same genuine covariant derivative. -/
def ExteriorDerivativeRepresents (a b : ASDAdjoint.CovariantTensor E 1)
    (F : ASDClosedGraph.TwoForm E) : Prop :=
  ∀ᵐ q ∂μ, ∀ (X Y : TangentSpace (𝓡 4) q) (s : E.Fiber q),
    ASDAdjoint.AdjointFiber.toEnd _ (F q ![X,Y]) s =
      covariantAction E J g Aref Dref a b q X Y s -
        covariantAction E J g Aref Dref a b q Y X s

/-- Exact input-core graph with completed target representatives. Requiring the
output to be smooth here would wrongly restrict a rough Sobolev background. -/
def CoreGraph (a : ASDAdjoint.CovariantTensor E 1) :
    Set (SourceSpace μ m × TargetSpace μ m) :=
  {uv | ∃ (b : InputCore E J atlas g μ Aref Dref m)
      (u0 : ASDDomains.Sobolev E J atlas g μ Aref.val.val Dref 0 (m-1))
      (u2 : ASDDomains.Sobolev E J atlas g μ Aref.val.val Dref 2 (m-1))
      (r0 : ASDAdjoint.CovariantTensor E 0) (r2 : ASDAdjoint.CovariantTensor E 2)
      (F : ASDClosedGraph.TwoForm E),
    uv.1 = ASDDomains.jetMap E J atlas g μ Aref.val.val Dref 1 m b ∧
    uv.2 = WithLp.toLp 2 (u0.val,u2.val) ∧
    uv.2 ∈ TargetSet E J atlas g μ Aref Dref m ∧
    ASDDomains.PhysicalRealization E J atlas g μ Aref.val.val Dref 0 (m-1) phi u0 r0 ∧
    ASDDomains.PhysicalRealization E J atlas g μ Aref.val.val Dref 2 (m-1) phi u2 r2 ∧
    ExteriorDerivativeRepresents E J g μ Aref Dref a
      (physicalVariation E J atlas g μ Aref Dref m phi b) F ∧
    (∀ᵐ q ∂μ, ∀ s : E.Fiber q,
      ASDAdjoint.AdjointFiber.toEnd _ (r0 q (fun i => Fin.elim0 i)) s =
        negativeCodifferentialAction E J g Aref Dref a
          (physicalVariation E J atlas g μ Aref Dref m phi b) q s) ∧
    (∀ᵐ q ∂μ, r2 q = (ASDClosedGraph.selfDualPart E g F q).toContinuousMultilinearMap)}

/-- Canonical graph closure of the displayed native expression. -/
def ClosedGraph (a : ASDAdjoint.CovariantTensor E 1) :=
  closure (CoreGraph E J atlas g μ Aref Dref m phi a)

/-- An actual bounded operator must realize both exact carriers and the entire
canonical native graph. Source/target linearity is output, never a free input. -/
def Realizes (a : ASDAdjoint.CovariantTensor E 1)
    (P : Submodule ℝ (SourceSpace μ m)) (Q : Submodule ℝ (TargetSpace μ m))
    (L : P →L[ℝ] Q) : Prop :=
  (P : Set (SourceSpace μ m)) = SourceSet E J atlas g μ Aref Dref m ∧
  (Q : Set (TargetSpace μ m)) = TargetSet E J atlas g μ Aref Dref m ∧
  IsClosed (P : Set (SourceSpace μ m)) ∧ IsClosed (Q : Set (TargetSpace μ m)) ∧
  (range (fun x : P => ((x : SourceSpace μ m),((L x : Q) : TargetSpace μ m)))) =
    ClosedGraph E J atlas g μ Aref Dref m phi a

/-- Full-domain bounded Fredholm realization is an explicit analytic output. -/
def FredholmGoal (a : ASDAdjoint.CovariantTensor E 1) : Prop :=
  ∃ (P : Submodule ℝ (SourceSpace μ m)) (Q : Submodule ℝ (TargetSpace μ m))
      (L : P →L[ℝ] Q),
    Realizes E J atlas g μ Aref Dref m phi a P Q L ∧ L.IsFredholm

/-- The integer is the actual index of the exact ordinary operator graph.
This is a relation to prove, not an index assigned to a configuration label. -/
def IndexRelation (a : ASDAdjoint.CovariantTensor E 1) (i : ℤ) : Prop :=
  ∃ (P : Submodule ℝ (SourceSpace μ m)) (Q : Submodule ℝ (TargetSpace μ m))
      (L : P →L[ℝ] Q),
    Realizes E J atlas g μ Aref Dref m phi a P Q L ∧ L.IsFredholm ∧ L.index = i

/-- The original unweighted background configuration carrier. -/
abbrev Background := ASDDomains.Sobolev E J atlas g μ Aref.val.val Dref 1 (m-1)

def RepresentsBackground (u : Background E J atlas g μ Aref Dref m)
    (a : ASDAdjoint.CovariantTensor E 1) : Prop :=
  ASDDomains.PhysicalRealization E J atlas g μ Aref.val.val Dref 1 (m-1) (fun _ => 1) u a

/-- No vacuous quantification over missing representatives and no free background.
Every actual representative of the same original unweighted configuration is covered. -/
def CompletedFredholmGoal (u : Background E J atlas g μ Aref Dref m) : Prop :=
  (∃ a, RepresentsBackground E J atlas g μ Aref Dref m u a) ∧
    ∀ a, RepresentsBackground E J atlas g μ Aref Dref m u a →
      FredholmGoal E J atlas g μ Aref Dref m phi a

def CompletedIndexRelation (u : Background E J atlas g μ Aref Dref m) (i : ℤ) : Prop :=
  (∃ a, RepresentsBackground E J atlas g μ Aref Dref m u a) ∧
    ∀ a, RepresentsBackground E J atlas g μ Aref Dref m u a →
      IndexRelation E J atlas g μ Aref Dref m phi a i

/-- Required a.e.-representative independence for the same literal operator. -/
def RepresentativeIndependenceGoal : Prop :=
  ∀ (a b : ASDAdjoint.CovariantTensor E 1), (∀ᵐ q ∂μ, a q = b q) →
    ClosedGraph E J atlas g μ Aref Dref m phi a =
      ClosedGraph E J atlas g μ Aref Dref m phi b

/-- The exterior part is required to equal the derivative of actual Cartan
curvature, not merely resemble a separately supplied first-order operator. -/
def NativeCurvatureVariationGoal (a b : ASDAdjoint.CovariantTensor E 1) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  exact
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a →
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b →
    ∀ (X Y : ASDConfiguration.VectorField (G := G)) (s : ASDAdjoint.OriginalSection E),
      ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
      ASDAdjoint.SmoothOriginalSection E s → ∀ q,
        HasDerivAt
          (fun t : ℝ => ASDClosedGraph.nativeCurvatureAction E
            (ASDAdjoint.addToConnection E Aref.val.val (fun p => a p + t • b p)) X Y s q)
          (covariantAction E J g Aref Dref a b q (X q) (Y q) (s q) -
            covariantAction E J g Aref Dref a b q (Y q) (X q) (s q)) 0

end KnotHolonomy.FullContracts20261013.ASDLinearization
