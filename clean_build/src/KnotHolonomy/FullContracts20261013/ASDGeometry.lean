import KnotHolonomy.FullContracts20261013.Completion
import KnotHolonomy.Dots.Development.ImmersedCobordism.RealCovectorWedge
import KnotHolonomy.Dots.Development.ManifoldConnections.TangentForms
import KnotHolonomy.Dots.Development.GaugeGeometry.LocalGauge
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeMetric
import KnotHolonomy.Dots.Development.SingularAnalysis.NormalConeCover
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
Geometric tensors on the literal cylindrical completion. The Hodge operator is
computed from the actual metric Gram matrix and the fixed ambient orientation.
It is not an assigned operator or an assumed analytic theorem. Connection
curvature below is the actual antisymmetrized derivative plus matrix commutator.
The conical/product metric construction is a separate explicit output goal.
-/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

variable {K : Representative} {d : ImmersedDisk K}

/-- Literally the same open subtype. A named `def`, instead of an `abbrev`, keeps
G visible to instance inference; it does not change any point, set, or topology. -/
def Complement (G : Completion.Geometry d) : Type := G.complementOpen

variable (G : Completion.Geometry d)

instance complementTopology : TopologicalSpace (Complement G) :=
  inferInstanceAs (TopologicalSpace G.complementOpen)

instance complementCharts : ChartedSpace (Model 4) (Complement G) := by
  letI := G.ambientCharts
  exact inferInstanceAs (ChartedSpace (Model 4) G.complementOpen)

instance complementManifold : IsManifold (𝓡 4) ∞ (Complement G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact inferInstanceAs (IsManifold (𝓡 4) ∞ G.complementOpen)

instance complementT2 : T2Space (Complement G) := by
  letI := G.ambientT2
  exact inferInstanceAs (T2Space G.complementOpen)

instance complementSecondCountable : SecondCountableTopology (Complement G) := by
  letI := G.ambientSecondCountable
  exact inferInstanceAs (SecondCountableTopology G.complementOpen)

abbrev Metric : Type := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    SmoothMetric (n := 4) (Complement G)

abbrev TwoForm := (q : Complement G) → TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ
abbrev MatrixTwoForm := (q : Complement G) → TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] Matrix2

/-- The existing ambient orientation pulled back by the actual open inclusion. -/
def orientationForm (q : Complement G) : TangentSpace (𝓡 4) q [⋀^Fin 4]→L[ℝ] ℝ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    (G.ambientOrientation.topForm q.val).compContinuousLinearMap
      (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Completion.Ambient d) q)

/-- The original tangent bundle trivialization; no tangent topology is replaced. -/
def tangentCoordinates (q : Complement G) : TangentSpace (𝓡 4) q ≃L[ℝ] Model 4 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    (trivializationAt (Model 4) (TangentSpace (𝓡 4)) q).continuousLinearEquivAt ℝ q
      (mem_baseSet_trivializationAt _ _ q)

def tangentFrame (q : Complement G) (i : Fin 4) : TangentSpace (𝓡 4) q :=
  (tangentCoordinates G q).symm (EuclideanSpace.basisFun (Fin 4) ℝ i)

def tangentCovector (q : Complement G) (i : Fin 4) : TangentSpace (𝓡 4) q →L[ℝ] ℝ :=
  (innerSL ℝ (EuclideanSpace.basisFun (Fin 4) ℝ i)).comp
    (tangentCoordinates G q).toContinuousLinearMap

/-- Ordered pairs 01,02,03,23,31,12, so the complementary-pair signs are all positive. -/
def pairFirst : Fin 6 → Fin 4 := ![0,0,0,2,3,1]
def pairSecond : Fin 6 → Fin 4 := ![1,2,3,3,1,2]
def complementaryPair : Fin 6 → Fin 6 := ![3,4,5,0,1,2]

def twoFormBasis (q : Complement G) (k : Fin 6) :
    TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ :=
  realCovectorWedge (tangentCovector G q (pairFirst k))
    (tangentCovector G q (pairSecond k))

def metricGram (g : Metric G) (q : Complement G) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => g.tensor q (tangentFrame G q i) (tangentFrame G q j)

/-- Signed metric volume in the actual preferred tangent frame. -/
def volumeCoefficient (g : Metric G) (q : Complement G) : ℝ :=
  (if 0 < orientationForm G q (tangentFrame G q) then 1 else -1) *
    Real.sqrt (metricGram G g q).det

section Hodge
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Raising both indices by the inverse metric, not by the auxiliary coordinate norm. -/
def raisedCoefficient (g : Metric G) (q : Complement G)
    (A : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] F) (i j : Fin 4) : F :=
  ∑ k : Fin 4, ∑ l : Fin 4,
    (((metricGram G g q)⁻¹ i k) * ((metricGram G g q)⁻¹ j l)) •
      A ![tangentFrame G q k,tangentFrame G q l]

/-- Literal four-dimensional metric/orientation Hodge formula on genuine tensors.
Its frame independence and smoothness are separate theorem obligations. -/
def hodgeAt (g : Metric G) (q : Complement G)
    (A : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] F) :
    TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] F :=
  ∑ k : Fin 6, (twoFormBasis G q k).smulRight
    (volumeCoefficient G g q • raisedCoefficient G g q A
      (pairFirst (complementaryPair k)) (pairSecond (complementaryPair k)))

end Hodge

def hodge (g : Metric G) (A : TwoForm G) : TwoForm G := fun q => hodgeAt G g q (A q)
def matrixHodge (g : Metric G) (A : MatrixTwoForm G) : MatrixTwoForm G :=
  fun q => hodgeAt G g q (A q)

def matrixSelfDualPart (g : Metric G) (A : MatrixTwoForm G) : MatrixTwoForm G :=
  (1 / 2 : ℝ) • (A + matrixHodge G g A)

/-- Actual smooth trivial-sector SU(2) forms, retained separately from nontrivial sectors. -/
def TrivialConnection : Type := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    {A : TangentMatrixForm (𝓡 4) (M := Complement G) //
      (∀ q u, A q u ∈ su2) ∧
      ContMDiff (𝓡 4).tangent 𝓘(ℝ, Matrix2) ∞
        (fun z : TangentBundle (𝓡 4) (Complement G) => A z.proj z.2)}

def trivialAdjointConnection (A : TrivialConnection G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    CovariantDerivative (𝓡 4) su2 (Bundle.Trivial (Complement G) su2) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    nativeAdjointConnection (𝓡 4) A.val A.property.1

/-- Genuine coordinate pullback of the connection in its own preferred chart. -/
def connectionInChart (A : TrivialConnection G) (q : Complement G) :
    Model 4 → Model 4 →L[ℝ] Matrix2 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    coordinatePullback (𝓡 4) A.val (extChartAt (𝓡 4) q).symm

/-- Curvature coefficients come from dA+A∧A of the actual connection. -/
def trivialCurvature (A : TrivialConnection G) : MatrixTwoForm G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    fun q =>
     ∑ k : Fin 6, (twoFormBasis G q k).smulRight
       (matrixFormCurvature (connectionInChart G A q) ((extChartAt (𝓡 4) q) q)
         (EuclideanSpace.basisFun (Fin 4) ℝ (pairFirst k))
         (EuclideanSpace.basisFun (Fin 4) ℝ (pairSecond k)))

/-- The literal ASD equation; this definition does not assert a solution exists. -/
def TrivialASD (g : Metric G) (A : TrivialConnection G) : Prop :=
  matrixSelfDualPart G g (trivialCurvature G A) = 0


/-- A genuine smooth chart adapted to the actual surface. Zero normal coordinates
identify the actual completed surface, rather than a separately supplied set. -/
structure AdaptedNormalChart where
  chart : OpenPartialHomeomorph (Model 4) (Completion.Ambient d)
  smooth : letI := G.ambientCharts
    ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ chart chart.source
  smooth_inverse : letI := G.ambientCharts
    ContMDiffOn (𝓡 4) 𝓘(ℝ, Model 4) ∞ chart.symm chart.target
  surface_iff : ∀ z ∈ chart.source,
    chart z ∈ range (Completion.surfaceMap d) ↔ z 2 = 0 ∧ z 3 = 0

/-- Actual normal-plane projection and inclusion in the ordered four coordinates. -/
def normalProjection : Model 4 →L[ℝ] Model 2 :=
  (innerSL ℝ (EuclideanSpace.basisFun (Fin 4) ℝ 2)).smulRight
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
    (innerSL ℝ (EuclideanSpace.basisFun (Fin 4) ℝ 3)).smulRight
      (EuclideanSpace.basisFun (Fin 2) ℝ 1)

def normalInclusion : Model 2 →L[ℝ] Model 4 :=
  (innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 0)).smulRight
      (EuclideanSpace.basisFun (Fin 4) ℝ 2) +
    (innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 1)).smulRight
      (EuclideanSpace.basisFun (Fin 4) ℝ 3)

def tangentialProjection : Model 4 →L[ℝ] Model 4 :=
  (innerSL ℝ (EuclideanSpace.basisFun (Fin 4) ℝ 0)).smulRight
      (EuclideanSpace.basisFun (Fin 4) ℝ 0) +
    (innerSL ℝ (EuclideanSpace.basisFun (Fin 4) ℝ 1)).smulRight
      (EuclideanSpace.basisFun (Fin 4) ℝ 1)

/-- The ORIGINAL radius-preserving integer-angle map from NormalConeCover.
It is deliberately not replaced by the complex power map z ↦ z^ν.
No smoothness of this base map at the axis is asserted. -/
def normalUniformizingCoordinates (ν : ℕ) (z : Model 4) : Model 4 :=
  tangentialProjection z + normalInclusion
    (KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap ν (normalProjection z))

/-- The original radius-preserving base cover is continuous even at the axis.
Its differentiability at the axis is neither required nor claimed. -/
theorem normalCoverMap_continuous (ν : ℕ) :
    Continuous (KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap ν) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst z
    have hzero : KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap ν
        (0 : E2) = 0 := by
      simp [KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap]
    rw [_root_.Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε,hε,?_⟩
    intro y hy
    simpa only [hzero, dist_zero_right,
      KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap_norm] using hy
  · exact (KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap_contDiffAt ν hz).continuousAt

theorem normalUniformizingCoordinates_continuous (ν : ℕ) :
    Continuous (normalUniformizingCoordinates ν) :=
  tangentialProjection.continuous.add
    (normalInclusion.continuous.comp ((normalCoverMap_continuous ν).comp normalProjection.continuous))

theorem normalUniformizingCoordinates_contDiffAt (ν : ℕ) {z : Model 4}
    (hz : normalProjection z ≠ 0) : ContDiffAt ℝ ∞ (normalUniformizingCoordinates ν) z := by
  exact tangentialProjection.contDiff.contDiffAt.add
    (normalInclusion.contDiff.contDiffAt.comp z
      ((KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap_contDiffAt ν hz).comp z
        normalProjection.contDiff.contDiffAt))

/-- Actual chart domain for the normal uniformizing map, including the axis. -/
def uniformizingSource (ν : ℕ) (C : AdaptedNormalChart G) : Set (Model 4) :=
  normalUniformizingCoordinates ν ⁻¹' C.chart.source

theorem uniformizingSource_isOpen (ν : ℕ) (C : AdaptedNormalChart G) :
    IsOpen (uniformizingSource G ν C) :=
  C.chart.open_source.preimage (normalUniformizingCoordinates_continuous ν)

def uniformizingMap (ν : ℕ) (C : AdaptedNormalChart G) :
    Model 4 → Completion.Ambient d := C.chart ∘ normalUniformizingCoordinates ν

theorem uniformizingMap_contMDiffAt (ν : ℕ) (C : AdaptedNormalChart G) {z : Model 4}
    (hz : z ∈ uniformizingSource G ν C) (hn : normalProjection z ≠ 0) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ (uniformizingMap G ν C) z := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    by
     exact (C.smooth.contMDiffAt (C.chart.open_source.mem_nhds hz)).comp z
       (normalUniformizingCoordinates_contDiffAt ν hn).contMDiffAt

/-- Genuine derivative on the covering chart; only off-axis regularity is proved above. -/
def uniformizingDerivative (ν : ℕ) (C : AdaptedNormalChart G) (z : Model 4) :
    letI := G.ambientCharts
    TangentSpace 𝓘(ℝ, Model 4) z →L[ℝ]
      TangentSpace (𝓡 4) (uniformizingMap G ν C z) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (uniformizingMap G ν C) z

/-- The two normal Cartesian coordinates have geodesic radius, not branched
complex base radius. Thus the cone tensor is dr² + r²/ν²(dθ+a)². -/
def baseCoordinates (z : Model 4) : Model 2 :=
  z 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
    z 1 • EuclideanSpace.basisFun (Fin 2) ℝ 1

def normalRadius (z : Model 4) : ℝ := Real.sqrt ((z 2)^2 + (z 3)^2)
def radialCoefficient (z u : Model 4) : ℝ := (z 2 * u 2 + z 3 * u 3) / normalRadius z
def angularCoefficient (z u : Model 4) : ℝ :=
  (z 2 * u 3 - z 3 * u 2) / ((z 2)^2 + (z 3)^2)

def coneTensor (ν : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z u v : Model 4) : ℝ :=
  b.tensor (baseCoordinates z)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (baseCoordinates z)).symm (baseCoordinates u))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (baseCoordinates z)).symm (baseCoordinates v)) +
    radialCoefficient z u * radialCoefficient z v +
    (normalRadius z)^2 / (ν : ℝ)^2 *
      (angularCoefficient z u + a (baseCoordinates z) (baseCoordinates u)) *
      (angularCoefficient z v + a (baseCoordinates z) (baseCoordinates v))

def normalChartPoint (C : AdaptedNormalChart G) (z : Model 4)
    (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) : Complement G :=
  ⟨C.chart z, fun hs => hn ((C.surface_iff z hz).mp hs)⟩

/-- Inverse of the derivative of the actual open inclusion. -/
def inclusionDerivativeInverse (q : Complement G) :
    letI := G.ambientCharts
    TangentSpace (𝓡 4) q.val →L[ℝ] TangentSpace (𝓡 4) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Completion.Ambient d) q).inverse

def normalChartVector (C : AdaptedNormalChart G) (z : Model 4)
    (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0))
    (u : Model 4) : TangentSpace (𝓡 4) (normalChartPoint G C z hz hn) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    inclusionDerivativeInverse G (normalChartPoint G C z hz hn)
      (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u))

/-- Both attached collars use outward distance r. The signed global cylindrical
coordinate is +r on the outgoing (true) end and -r on the incoming (false) end.
The square dt² is unchanged, but first-order operators must retain this sign. -/
def endTimeSign (side : Bool) : ℝ := if side then 1 else -1

def signedEndTime (side : Bool) (t : Completion.PositiveTime) : ℝ :=
  endTimeSign side * t.val

def signedEndVelocity (side : Bool) {p : UnitS3 × Completion.PositiveTime}
    (u : TangentSpace Completion.ambientEndModel p) : ℝ := endTimeSign side * u.2

def openEndMap (side : Bool) : UnitS3 × Completion.PositiveTime → Completion.Ambient d :=
  if side then Completion.outerOpenEnd d else Completion.innerOpenEnd d

def endPoint (side : Bool) (p : UnitS3 × Completion.PositiveTime)
    (hp : openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) : Complement G :=
  ⟨openEndMap (d := d) side p,hp⟩

def endVector (side : Bool) (p : UnitS3 × Completion.PositiveTime)
    (hp : openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (u : TangentSpace Completion.ambientEndModel p) :
    TangentSpace (𝓡 4) (endPoint G side p hp) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact inclusionDerivativeInverse G (endPoint G side p hp)
    (mfderiv Completion.ambientEndModel (𝓡 4) (openEndMap (d := d) side) p u)

/-- Raw geometric choices only. Their cone/end requirements occur in the explicit
output predicate below. No PDE, Fredholm, gluing, or moduli conclusion is stored. -/
structure MetricData where
  metric : Metric G
  normalCharts : Completion.Surface d → AdaptedNormalChart G
  surfaceMetrics : Completion.Surface d → SmoothMetric (n := 2) (Model 2)
  normalConnections : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ

def ConeNormalForm (ν : ℕ) (D : MetricData G) : Prop :=
  (∀ s : Completion.Surface d, Completion.surfaceMap d s ∈ (D.normalCharts s).chart.target) ∧
  (∀ s : Completion.Surface d, ContDiff ℝ ∞ (D.normalConnections s)) ∧
  ∀ (s : Completion.Surface d) (z : Model 4) (hz : z ∈ (D.normalCharts s).chart.source)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) (u v : Model 4),
    D.metric.tensor (normalChartPoint G (D.normalCharts s) z hz hn)
      (normalChartVector G (D.normalCharts s) z hz hn u)
      (normalChartVector G (D.normalCharts s) z hz hn v) =
    coneTensor ν (D.surfaceMetrics s) (D.normalConnections s) z u v

/-- The outgoing end is the literal input knot; the incoming end is the fixed unknot. -/
def endKnot (side : Bool) : Representative := if side then K else unknotRepresentative

def endBoundaryPoint (side : Bool) (p : UnitS3 × Completion.PositiveTime)
    (hp : openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) :
    KnotHolonomy.Family.KnotComplement.Complement (endKnot (K := K) side) := by
  refine ⟨p.1,?_⟩
  intro hk
  apply hp
  cases side with
  | false =>
    change p ∈ Completion.innerOpenEnd d ⁻¹' range (Completion.surfaceMap d)
    rw [G.innerOpenEnd_surface_preimage]
    exact hk
  | true =>
    change p ∈ Completion.outerOpenEnd d ⁻¹' range (Completion.surfaceMap d)
    rw [G.outerOpenEnd_surface_preimage]
    exact hk

def endSpatialVector (side : Bool) (p : UnitS3 × Completion.PositiveTime)
    (hp : openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (u : TangentSpace Completion.ambientEndModel p) :
    TangentSpace (𝓡 3) (endBoundaryPoint G side p hp) :=
  (mfderiv (𝓡 3) (𝓡 3)
    (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement (endKnot (K := K) side) → UnitS3)
      (endBoundaryPoint G side p hp)).inverse u.1

/-- Literal product with the SAME patched cone metric used by the native
three-dimensional Hessian, on the literal input-knot and fixed-unknot complements.
There is no free end metric, reparametrized cone integer, or alternate boundary knot. -/
def ProductEndNormalForm (ν : ℕ) (D : MetricData G) : Prop :=
  ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime)
    (ht : 1 < p.2.val)
    (hp : openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (u v : TangentSpace Completion.ambientEndModel p),
    D.metric.tensor (endPoint G side p hp)
      (endVector G side p hp u) (endVector G side p hp v) =
    u.2 * v.2 + KnotHolonomy.Dots.Development.SphereIntegration.patchedConeInner
      (endKnot (K := K) side) (ν : ℝ) (endBoundaryPoint G side p hp)
      (endSpatialVector G side p hp u) (endSpatialVector G side p hp v)

def MetricConditions (ν : ℕ) (D : MetricData G) : Prop :=
  0 < ν ∧ ConeNormalForm G ν D ∧ ProductEndNormalForm G ν D

/-- The actual metric construction obligation of 08.01, not a proved inhabitant. -/
def MetricGoal (ν : ℕ) : Prop := ∃ D : MetricData G, MetricConditions G ν D


/-- The Borel measurable structure is fixed by the actual complement topology. -/
abbrev VolumeMeasure := @MeasureTheory.Measure (Complement G) (borel (Complement G))

/-- Actual pullback metric Gram matrix in the preferred chart, at any chart target point. -/
def chartMetricGram (g : Metric G) (a : Complement G) (z : Model 4) :
    Matrix (Fin 4) (Fin 4) ℝ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    fun i j =>
     g.tensor ((extChartAt (𝓡 4) a).symm z) (chartFrame a z i) (chartFrame a z j)

/-- Coordinate characterization of genuine Riemannian volume on the fixed Borel
space. The density is sqrt(det g_ij); no free density or reference measure is supplied. -/
def MetricVolumeCondition (g : Metric G) (μ : VolumeMeasure G) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    letI : MeasurableSpace (Complement G) := borel (Complement G)
    ∀ a : Complement G,
      MeasureTheory.Measure.map (extChartAt (𝓡 4) a)
        (μ.restrict (extChartAt (𝓡 4) a).source) =
      ((MeasureTheory.volume : MeasureTheory.Measure (Model 4)).withDensity
        (fun z => ENNReal.ofReal (Real.sqrt (chartMetricGram G g a z).det))).restrict
          (extChartAt (𝓡 4) a).target

/-- Existence is a separate geometric output obligation; the measure is not postulated. -/
def VolumeGoal (g : Metric G) : Prop := ∃ μ : VolumeMeasure G, MetricVolumeCondition G g μ

end KnotHolonomy.FullContracts20261013.ASDGeometry
