import KnotHolonomy.FullContracts20261013.ASDSetup
import KnotHolonomy.FullContracts20261013.ExceptionalPairing

noncomputable section
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Analysis.SU2AngularConnection
open DifferentialGeometry.Topology
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

def axisCoordinates (x : Model 2) : Model 4 :=
  x 0 • EuclideanSpace.basisFun (Fin 4) ℝ 0 +
    x 1 • EuclideanSpace.basisFun (Fin 4) ℝ 1

def normalQuarterTurn (v : Model 2) : Model 2 :=
  -(v 1) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
    v 0 • EuclideanSpace.basisFun (Fin 2) ℝ 1

/-- A chart's actual two normal derivative vectors, not a replacement normal bundle. -/
def chartNormalFrame (G : Completion.Geometry d) (C : ASDGeometry.AdaptedNormalChart G)
    (p : Completion.Surface d) (i : Fin 2) :
    letI := G.ambientCharts
    TangentSpace (𝓡 4) (Completion.surfaceMap d p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact mfderiv 𝓘(ℝ,Model 4) (𝓡 4) C.chart
    (C.chart.symm (Completion.surfaceMap d p))
    (EuclideanSpace.basisFun (Fin 4) ℝ ⟨i.val + 2,by omega⟩)

/-- The native coordinate-positive normal circle is positive for the actual
ambient orientation divided by the actual surface orientation. -/
def PositiveNormalChartCondition (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact ∀ p : Completion.Surface d, Completion.surfaceMap d p ∈ C.chart.target →
    ∀ v : Fin 2 → TangentSpace (𝓡 2) p,
      0 < G.surfaceOrientation.topForm p v →
      0 < G.ambientOrientation.topForm (Completion.surfaceMap d p)
        ![mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (v 0),
          mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (v 1),
          chartNormalFrame G C p 0,chartNormalFrame G C p 1]

/-- The transition on the ACTUAL quotient normal planes is the normal block of
the derivative of the actual chart transition; it is not arbitrary matrix data. -/
def normalTransition (G : Completion.Geometry d)
    (C D : ASDGeometry.AdaptedNormalChart G) (x : Model 2) : Model 2 →L[ℝ] Model 2 :=
  ASDGeometry.normalProjection.comp
    ((fderiv ℝ (fun z => D.chart.symm (C.chart z)) (axisCoordinates x)).comp
      ASDGeometry.normalInclusion)

def baseTransition (G : Completion.Geometry d)
    (C D : ASDGeometry.AdaptedNormalChart G) (x : Model 2) : Model 2 :=
  ASDGeometry.baseCoordinates (D.chart.symm (C.chart (axisCoordinates x)))

def PositiveOrthogonal (g : Model 2 →L[ℝ] Model 2) : Prop :=
  (∀ v w, inner ℝ (g v) (g w) = inner ℝ v w) ∧
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  (g (e 0)) 0 * (g (e 1)) 1 - (g (e 0)) 1 * (g (e 1)) 0 = 1

/-- Exact transformation law dg+a_target Jg=g a_source J for the local
normal connection on the normal bundle determined by the actual embedding. -/
def NormalConnectionCompatibility (G : Completion.Geometry d)
    (D : ASDGeometry.MetricData G) : Prop :=
  ∀ s t : Completion.Surface d, ∀ x : Model 2,
    axisCoordinates x ∈ (D.normalCharts s).chart.source →
    (D.normalCharts s).chart (axisCoordinates x) ∈ (D.normalCharts t).chart.target →
    let g := normalTransition G (D.normalCharts s) (D.normalCharts t)
    let b := baseTransition G (D.normalCharts s) (D.normalCharts t)
    PositiveOrthogonal (g x) ∧ ∀ v w : Model 2,
      (fderiv ℝ g x v) w +
        (D.normalConnections t (b x) (fderiv ℝ b x v)) • normalQuarterTurn (g x w) =
      (D.normalConnections s x v) • g x (normalQuarterTurn w)

/-- Only actual chart orientation and actual normal-connection compatibility.
In particular no Euler integral or zero boundary correction is assumed. -/
def PositiveNormalConvention (S : ASDSetup.Raw.{u} d nu omega) : Prop :=
  (∀ s, PositiveNormalChartCondition S.completion (S.metricData.normalCharts s)) ∧
  NormalConnectionCompatibility S.completion S.metricData

end KnotHolonomy.FullContracts20261013.ASDNormalConventions
