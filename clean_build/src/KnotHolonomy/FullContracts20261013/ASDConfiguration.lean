import KnotHolonomy.FullContracts20261013.ASDSectors
import KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement
import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-!
Native arbitrary-rank-two-bundle connection, gauge and curvature objects on the fixed
completed pair. These are actual geometric objects; an ASD solution is never
identified with an integer label. The smooth carrier in this file is explicitly
distinct from the singular weighted Sobolev completion, whose identification
requires the covariant-domain construction and density comparison.
-/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold ComplexConjugate Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.FullContracts20261013.ASDConfiguration
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ASDSectors
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
universe u

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
variable (E : FramedSU2Bundle.{u} d G)
abbrev Base := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    ASDGeometry.Complement G

abbrev Section := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    ∀ q : Base (G := G), E.Fiber q

abbrev VectorField := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    ∀ q : Base (G := G), TangentSpace (𝓡 4) q

def sectionTotal (s : Section E) (q : Base (G := G)) :
    TotalSpace SU2Model E.Fiber := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    ⟨q,s q⟩

def SmoothSection (s : Section E) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞ (sectionTotal E s)

def SmoothVectorField (X : VectorField (G := G)) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,Model 4)) ∞
      (fun q => (⟨q,X q⟩ : TotalSpace (Model 4) (TangentSpace (𝓡 4))))

/-- The complex Leibniz law is stated for the actual native real connection. -/
def ComplexLeibniz (A : E.SmoothConnection) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    ∀ (f : Base (G := G) → ℂ) (s : Section E),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ f → SmoothSection E s →
      ∀ (q : Base (G := G)) (v : TangentSpace (𝓡 4) q),
        A.val (fun p => f p • s p) q v =
          f q • A.val s q v + (mvfderiv (𝓡 4) f q v) • s q

/-- Actual compatibility with the original fiber Hermitian form. -/
def HermitianCompatible (A : E.SmoothConnection) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    ∀ s t : Section E, SmoothSection E s → SmoothSection E t →
      ∀ (q : Base (G := G)) (v : TangentSpace (𝓡 4) q),
        mvfderiv (𝓡 4) (fun p => E.Hermitian p (s p) (t p)) q v =
          E.Hermitian q (A.val s q v) (t q) +
          E.Hermitian q (s q) (A.val t q v)

/-- The determinant is the supplied geometric normalized alternating determinant on the actual rank-two bundle. -/
def DeterminantCompatible (A : E.SmoothConnection) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    ∀ s t : Section E, SmoothSection E s → SmoothSection E t →
      ∀ (q : Base (G := G)) (v : TangentSpace (𝓡 4) q),
        mvfderiv (𝓡 4) (fun p => E.Determinant p (s p) (t p)) q v =
          E.Determinant q (A.val s q v) (t q) +
          E.Determinant q (s q) (A.val t q v)

/-- Genuine smooth SU(2) connections on this arbitrary actual rank-two bundle. No ASD is assumed. -/
def SmoothSU2Connection := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    { A : E.SmoothConnection //
      ComplexLeibniz E A ∧ HermitianCompatible E A ∧ DeterminantCompatible E A }

/-- Curvature is the original Cartan commutator, including the manifold Lie bracket. -/
def curvatureAction (A : SmoothSU2Connection E) (X Y : VectorField (G := G))
    (s : Section E) (q : Base (G := G)) : E.Fiber q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    A.val.val (fun p => A.val.val s p (Y p)) q (X q) -
      A.val.val (fun p => A.val.val s p (X p)) q (Y q) -
      A.val.val s q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)

/-- A genuine bundle gauge transformation, with both total maps smooth.
All fields are defining geometric SU(2) conditions, not PDE conclusions. -/
structure SmoothGauge where
  map (q : Base (G := G)) : E.Fiber q ≃L[ℂ] E.Fiber q
  hermitian : ∀ q v w,
    E.Hermitian q (map q v) (map q w) = E.Hermitian q v w
  determinant : ∀ q v w,
    E.Determinant q (map q v) (map q w) = E.Determinant q v w
  smooth : letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiff ((𝓡 4).prod 𝓘(ℝ,SU2Model))
    ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
    (fun z : TotalSpace SU2Model E.Fiber =>
      (⟨z.proj,map z.proj z.snd⟩ : TotalSpace SU2Model E.Fiber))
  inverse_smooth : letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiff ((𝓡 4).prod 𝓘(ℝ,SU2Model))
    ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
    (fun z : TotalSpace SU2Model E.Fiber =>
      (⟨z.proj,(map z.proj).symm z.snd⟩ : TotalSpace SU2Model E.Fiber))

/-- Literal covariant-derivative intertwining; no supplied gauge action. -/
def Intertwines (g : SmoothGauge E) (A B : SmoothSU2Connection E) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    ∀ s : Section E, SmoothSection E s →
      ∀ (q : Base (G := G)) (v : TangentSpace (𝓡 4) q),
        B.val.val (fun p => g.map p (s p)) q v = g.map q (A.val.val s q v)

def SmoothGaugeEquivalent (A B : SmoothSU2Connection E) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    ∃ g : SmoothGauge E, Intertwines E g A B

/-- The orbit coequalizer of actual smooth bundle gauges.
It is not yet the singular Sobolev configuration quotient. -/
def SmoothGaugeQuotient := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    Quot (SmoothGaugeEquivalent E)

def SmoothBasedGaugeEquivalent (b : Base (G := G))
    (A B : SmoothSU2Connection E) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    ∃ g : SmoothGauge E, g.map b = ContinuousLinearEquiv.refl ℂ (E.Fiber b) ∧
      Intertwines E g A B

def SmoothBasedGaugeQuotient (b : Base (G := G)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    Quot (SmoothBasedGaugeEquivalent E b)

/-- Actual curvature vanishing, evaluated on genuine smooth sections and fields. -/
def IsFlat (A : SmoothSU2Connection E) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    ∀ (X Y : VectorField (G := G)) (s : Section E),
      SmoothVectorField X → SmoothVectorField Y → SmoothSection E s →
        ∀ q, curvatureAction E A X Y s q = 0

/-- An intrinsic parallel Hermitian rank-one projection. The underlying bundle
need not already split; existence of such a projection is the reducibility
condition, not an assumption in the ambient connection carrier. -/
def IsReducible (A : SmoothSU2Connection E) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    ∃ P : ∀ q : Base (G := G), E.Fiber q →L[ℂ] E.Fiber q,
      (∀ q v, P q (P q v) = P q v) ∧
      (∀ q v w, E.Hermitian q (P q v) w = E.Hermitian q v (P q w)) ∧
      (∀ q, Module.finrank ℂ (LinearMap.range (P q).toLinearMap) = 1) ∧
      ContMDiff ((𝓡 4).prod 𝓘(ℝ,SU2Model))
        ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun z : TotalSpace SU2Model E.Fiber =>
          (⟨z.proj,P z.proj z.snd⟩ : TotalSpace SU2Model E.Fiber)) ∧
      ∀ s : Section E, SmoothSection E s →
        ∀ (q : Base (G := G)) (v : TangentSpace (𝓡 4) q),
          A.val.val (fun p => P p (s p)) q v = P q (A.val.val s q v)

/-- Curvature and gauge invariance are goals about the given concrete operators. -/
def SmoothGaugeCurvatureGoal : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    ∀ (A B : SmoothSU2Connection E) (g : SmoothGauge E), Intertwines E g A B →
      ∀ (X Y : VectorField (G := G)) (s : Section E),
        SmoothVectorField X → SmoothVectorField Y → SmoothSection E s →
          ∀ q, curvatureAction E B X Y (fun p => g.map p (s p)) q =
            g.map q (curvatureAction E A X Y s q)

/-- Existence of the smooth native geometric layer is an output obligation. -/
def SmoothReferenceExistenceGoal : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    Nonempty (SmoothSU2Connection E)

/-- The actual native bundle frame, used only to express endomorphism coefficients. -/
def fiberCoordinates (q : Base (G := G)) : E.Fiber q ≃L[ℂ] SU2Model := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    (trivializationAt SU2Model E.Fiber q).continuousLinearEquivAt ℂ q
      (mem_baseSet_trivializationAt _ _ q)

def fiberBasis (q : Base (G := G)) (i : Fin 2) : E.Fiber q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    (fiberCoordinates E q).symm (EuclideanSpace.basisFun (Fin 2) ℂ i)

/-- Curvature matrix entries are evaluations of the genuine Cartan commutator
on native local frame sections. No curvature matrix is an input field. -/
def curvatureMatrixEntry (A : SmoothSU2Connection E) (q : Base (G := G))
    (i j : Fin 4) : Matrix2 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    fun out input =>
     fiberCoordinates E q
       (curvatureAction E A
         (FiberBundle.extend (Model 4) (ASDGeometry.tangentFrame G q i))
         (FiberBundle.extend (Model 4) (ASDGeometry.tangentFrame G q j))
         (FiberBundle.extend SU2Model (fiberBasis E q input)) q) out

/-- Actual alternating curvature reconstructed in the original tangent frame.
Its equality with Cartan curvature for arbitrary smooth test fields is an output. -/
def curvature (A : SmoothSU2Connection E) : ASDGeometry.MatrixTwoForm G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    fun q =>
     ∑ k : Fin 6, (ASDGeometry.twoFormBasis G q k).smulRight
       (curvatureMatrixEntry E A q (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k))

/-- The literal unperturbed smooth ASD equation on the actual rank-two bundle. -/
def IsASD (g : ASDGeometry.Metric G) (A : SmoothSU2Connection E) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    ASDGeometry.matrixSelfDualPart G g (curvature E A) = 0

/-- This smooth solution carrier has no hidden singular Sobolev/end admission. -/
def SmoothASDSolution (g : ASDGeometry.Metric G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    {A : SmoothSU2Connection E // IsASD E g A}

def SmoothASDModuli (g : ASDGeometry.Metric G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    Quot (fun A B : SmoothASDSolution E g => SmoothGaugeEquivalent E A.val B.val)

/-- Smooth reducible solutions are detected by an actual parallel rank-one
projection; their existence/exhaustion by line sectors remains a theorem. -/
def SmoothReducibleASDSolution (g : ASDGeometry.Metric G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    {A : SmoothASDSolution E g // IsReducible E A.val}

/-- Six-shuffle trace of the actual curvature wedge in the chosen tangent frame. -/
def curvatureTraceCoefficient (A : SmoothSU2Connection E) (q : Base (G := G)) : ℝ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    (∑ k : Fin 6, Matrix.trace
      (curvatureMatrixEntry E A q (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k) *
        curvatureMatrixEntry E A q
          (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k))
          (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k)))).re

/-- The oriented metric-volume density of Tr(F wedge F)/(8 pi^2). -/
def kappaDensity (g : ASDGeometry.Metric G) (A : SmoothSU2Connection E)
    (q : Base (G := G)) : ℝ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    curvatureTraceCoefficient E A q /
      (8 * Real.pi ^ 2 * ASDGeometry.volumeCoefficient G g q)

/-- Kappa is an actual curvature integral. Integrability and the metric-volume
identification are explicit premises of every use in the intended moduli theory. -/
def kappa (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
    (A : SmoothSU2Connection E) : ℝ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (Base (G := G)) := borel (Base (G := G))
  exact ∫ q, kappaDensity E g A q ∂μ

def KappaIntegrable (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
    (A : SmoothSU2Connection E) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (Base (G := G)) := borel (Base (G := G))
  exact MeasureTheory.Integrable (kappaDensity E g A) μ

/-- This is an output about the concrete equation, not an assumed gauge-invariance field. -/
def SmoothASDGaugeInvariantGoal (g : ASDGeometry.Metric G) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    ∀ (A B : SmoothSU2Connection E) (h : SmoothGaugeEquivalent E A B),
      IsASD E g A ↔ IsASD E g B

namespace Smooth3
abbrev Connection := KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Connection
abbrev Gauge := KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge
abbrev Configuration := KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.GaugeQuotient
abbrev BasedConfiguration := KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.BasedGaugeQuotient
end Smooth3

end KnotHolonomy.FullContracts20261013.ASDConfiguration

