import KnotHolonomy.SourceRevision20261111.SourceNormalConventionContractDefinitions
import KnotHolonomy.FullContracts20261013.PreferredFraming

/-!
Actual positive-normal conventions for the unchanged native reference
A = Abar - omega eta i(2P-id). The CP line is the actual dual of range(P),
so its curvature is minus the native first curvature. No Euler number,
transgression value, holonomy, ASD existence or index theorem is an input.
All comparison/existence declarations below are OPEN OUTPUT goals.
The preferred phase is generated and shared; historical comparison is separate.
This source revision is DRAFT until native elaboration succeeds.
-/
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

/-- Joint construction over EVERY specified actual completion, actual framed
bundle and admissible Sobolev order. In particular a single convenient sector
cannot witness this goal. Sector existence itself is a separate supplier. -/
def PositiveNormalConstructionGoal (ell : ℕ)
    (B : ASDReference.BoundaryConnections (K := K)) : Prop :=
  0 < nu → 0 < omega → omega < 1 / 2 → (nu : ℝ) * omega = ell →
    ASDReference.BoundaryNormalForm nu ell B →
  ∀ (G : Completion.Geometry d) (E : ASDSectors.FramedSU2Bundle.{u} d G)
    (k : ℕ), 3 ≤ k →
  ∃ S : ASDSetup.Raw.{u} d nu omega,
    S.completion = G ∧ HEq S.bundle E ∧ S.order = k + 1 ∧
    S.boundary = B ∧ S.GeometryConditions ∧ PositiveNormalConvention S

def SurfaceTwoForm (G : Completion.Geometry d) : Type := by
  letI := G.surfaceCharts
  exact (p : Completion.Surface d) →
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace (𝓡 2) p) ℝ

def AmbientTwoForm (G : Completion.Geometry d) : Type := by
  letI := G.ambientCharts
  exact (q : Completion.Ambient d) →
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace (𝓡 4) q) ℝ

def localNormalCurvature (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (x v w : Model 2) : ℝ :=
  (fderiv ℝ a x v) w - (fderiv ℝ a x w) v

/-- The candidate intrinsic form is tied in every chart to the derivative of
THIS metric's actual normal connection, with the positive Cartan convention. -/
def NormalCurvatureRepresents (S : ASDSetup.Raw.{u} d nu omega)
    (B : SurfaceTwoForm S.completion) : Prop := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.surfaceCharts
  letI := S.completion.surfaceManifold
  exact ∀ s p : Completion.Surface d,
    Completion.surfaceMap d p ∈ (S.metricData.normalCharts s).chart.target →
    let x := fun q : Completion.Surface d => ASDGeometry.baseCoordinates
      ((S.metricData.normalCharts s).chart.symm (Completion.surfaceMap d q))
    ∀ v : Fin 2 → TangentSpace (𝓡 2) p,
      B p v = localNormalCurvature (S.metricData.normalConnections s) (x p)
        (mfderiv (𝓡 2) 𝓘(ℝ,Model 2) x p (v 0))
        (mfderiv (𝓡 2) 𝓘(ℝ,Model 2) x p (v 1))

def surfaceEndPoint (side : Bool) (z : Model 2) : Completion.Surface d :=
  if side then Completion.outerSurfaceEnd d
    (Circle.exp (z 0),⟨max (z 1) 0,by change (0 : ℝ) ≤ max (z 1) 0; exact le_max_right _ _⟩)
  else Completion.innerSurfaceEnd d
    (Circle.exp (z 0),⟨max (z 1) 0,by change (0 : ℝ) ≤ max (z 1) 0; exact le_max_right _ _⟩)

def endRegion : Set (Model 2) := {z | 0 < z 0 ∧ z 0 < 2 * Real.pi ∧ 0 < z 1}

def surfaceCoreDensity (G : Completion.Geometry d) (B : SurfaceTwoForm G)
    (p : PuncturedSource d) : ℝ := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let e := ASDCharacteristicNumbers.sourceBasis p
  exact B (Completion.surfaceCore d p)
    (fun i => mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p (e i)) /
      properSourceReferenceArea d p e

def endOrientationSign (G : Completion.Geometry d) (side : Bool) (z : Model 2) : ℝ := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let v := fun i : Fin 2 => mfderiv 𝓘(ℝ,Model 2) (𝓡 2)
    (surfaceEndPoint (d := d) side) z (EuclideanSpace.basisFun (Fin 2) ℝ i)
  exact if 0 < G.surfaceOrientation.topForm (surfaceEndPoint (d := d) side z) v then 1 else -1

def surfaceEndDensity (G : Completion.Geometry d) (B : SurfaceTwoForm G)
    (side : Bool) (z : Model 2) : ℝ := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact endOrientationSign G side z * B (surfaceEndPoint (d := d) side z)
    (fun i => mfderiv 𝓘(ℝ,Model 2) (𝓡 2) (surfaceEndPoint (d := d) side) z
      (EuclideanSpace.basisFun (Fin 2) ℝ i))

def fullSurfaceIntegral (G : Completion.Geometry d) (B : SurfaceTwoForm G) : ℝ :=
  (∫ p, surfaceCoreDensity G B p ∂properSourceAreaMeasure d) +
    ∑ side : Bool, ∫ z in endRegion, surfaceEndDensity G B side z

def SurfaceIntegrable (G : Completion.Geometry d) (B : SurfaceTwoForm G) : Prop :=
  Integrable (surfaceCoreDensity G B) (properSourceAreaMeasure d) ∧
    ∀ side, IntegrableOn (surfaceEndDensity G B side) endRegion

/-- The original fixed knot tube, followed by the actual completed end map.
Its derivative at v=0 fixes the normal frame used for boundary transgression. -/
def originalEndTube (side : Bool) (z v : Model 2) : Completion.Ambient d :=
  if side then Completion.outerEnd d
    (KnotHolonomy.Family.KnotTubeMap.tubeMap K (Circle.exp (z 0),v),
      ⟨max (z 1) 0,by change (0 : ℝ) ≤ max (z 1) 0; exact le_max_right _ _⟩)
  else Completion.innerEndMap d
    (KnotHolonomy.Family.KnotTubeMap.tubeMap unknotRepresentative (Circle.exp (z 0),v),
      ⟨max (z 1) 0,by change (0 : ℝ) ≤ max (z 1) 0; exact le_max_right _ _⟩)

/-- Rotation by the SAME generated smooth preferred phase. Its integral-chain
witness is stored in frame; no desired winding or Euler value is assumed. -/
def preferredEndNormalRotation (frame : PreferredFraming.Output K)
    (side : Bool) (z v : Model 2) : Model 2 :=
  if side then
    let w := KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates
      (frame.phase (Circle.exp (z 0)))
    v 0 • w + v 1 • normalQuarterTurn w
  else v

/-- The generated preferred outgoing tube and unchanged standard incoming tube. -/
def preferredEndTube (frame : PreferredFraming.Output K)
    (side : Bool) (z v : Model 2) : Completion.Ambient d :=
  originalEndTube side z (preferredEndNormalRotation frame side z v)

/-- The historical computed phase and Gauss/winding bridge are separate
suppliers in HistoricalPreferredFramingComparison, not imported prerequisites
of normal/CP contracts. No claim of that comparison is made in this module. -/
def endNormalTransitionInFrame (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G)
    (tube : Bool → Model 2 → Model 2 → Completion.Ambient d)
    (side : Bool) (z : Model 2) : Model 2 →L[ℝ] Model 2 :=
  ASDGeometry.normalProjection.comp
    (fderiv ℝ (fun v : Model 2 => C.chart.symm (tube side z v)) 0)

/-- The preferred frame transition on the actual normal planes. -/
def endNormalTransition (G : Completion.Geometry d)
    (frame : PreferredFraming.Output K) (C : ASDGeometry.AdaptedNormalChart G) (side : Bool) (z : Model 2) :
    Model 2 →L[ℝ] Model 2 :=
  endNormalTransitionInFrame G C (preferredEndTube (d := d) frame) side z

/-- The chart is frozen while differentiating the actual frame transition. -/
def endConnectionRateInFrame (S : ASDSetup.Raw.{u} d nu omega)
    (tube : Bool → Model 2 → Model 2 → Completion.Ambient d)
    (side : Bool) (z : Model 2) : ℝ :=
  let p := surfaceEndPoint (d := d) side z
  let C := S.metricData.normalCharts p
  let g := endNormalTransitionInFrame S.completion C tube side
  let x := fun y : Model 2 => ASDGeometry.baseCoordinates (C.chart.symm (tube side y 0))
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  inner ℝ (g z (e 1))
    ((fderiv ℝ g z (e 0)) (e 0) +
      (S.metricData.normalConnections p (x z) (fderiv ℝ x z (e 0))) •
        normalQuarterTurn (g z (e 0)))

def endConnectionRate (S : ASDSetup.Raw.{u} d nu omega) (frame : PreferredFraming.Output K) (side : Bool) (z : Model 2) : ℝ :=
  endConnectionRateInFrame S (preferredEndTube (d := d) frame) side z

def rawEndConnectionRate (S : ASDSetup.Raw.{u} d nu omega) (side : Bool) (z : Model 2) : ℝ :=
  endConnectionRateInFrame S (originalEndTube (d := d)) side z

/-- Actual position and positively orthonormal transition in BOTH the preferred
and raw original frames are geometric OUTPUTS, not zero coefficients. -/
def EndNormalFrameComparisonOutput (S : ASDSetup.Raw.{u} d nu omega) (frame : PreferredFraming.Output K) : Prop :=
  ∀ (preferred side : Bool) (z : Model 2), 0 < z 1 →
    let tube := if preferred then preferredEndTube (d := d) frame else originalEndTube (d := d)
    let p := surfaceEndPoint (d := d) side z
    let C := S.metricData.normalCharts p
    tube side z 0 = Completion.surfaceMap d p ∧
    tube side z 0 ∈ C.chart.target ∧
    PositiveOrthogonal (endNormalTransitionInFrame S.completion C tube side z)

/-- Outward-normal-first boundary orientation, with both actual ends included. -/
def normalBoundaryTraceInFrame (S : ASDSetup.Raw.{u} d nu omega)
    (rate : Bool → Model 2 → ℝ) (r : ℝ) : ℝ :=
  ∑ side : Bool, ∫ t in Set.Icc (0 : ℝ) (2 * Real.pi),
    let z := t • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
      r • EuclideanSpace.basisFun (Fin 2) ℝ 1;
    -(endOrientationSign S.completion side z) * rate side z

def normalBoundaryTrace (S : ASDSetup.Raw.{u} d nu omega) (frame : PreferredFraming.Output K) (r : ℝ) : ℝ :=
  normalBoundaryTraceInFrame S (endConnectionRate S frame) r

def rawNormalBoundaryTrace (S : ASDSetup.Raw.{u} d nu omega) (r : ℝ) : ℝ :=
  normalBoundaryTraceInFrame S (rawEndConnectionRate S) r

/-- Derivative of the actual generated phase rotation, hence an actual framing
correction; its preferred phase has an actual integral-chain witness, not an assigned integer. -/
def preferredNormalRotationRate (frame : PreferredFraming.Output K) (side : Bool) (z : Model 2) : ℝ :=
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let w := fun y : Model 2 => preferredEndNormalRotation frame side y (e 0)
  inner ℝ (normalQuarterTurn (w z)) (fderiv ℝ w z (e 0))

def normalFramingCorrectionTrace (S : ASDSetup.Raw.{u} d nu omega) (frame : PreferredFraming.Output K) (r : ℝ) : ℝ :=
  normalBoundaryTraceInFrame S (preferredNormalRotationRate frame) r

/-- Gauge transformation and boundary integral comparison for the actual
generated phase rotation. The raw original framing is never declared preferred. -/
def PreferredNormalFrameChangeOutput (S : ASDSetup.Raw.{u} d nu omega) (frame : PreferredFraming.Output K) : Prop :=
  (∀ (side : Bool) (z : Model 2), 0 < z 1 →
    endConnectionRate S frame side z = rawEndConnectionRate S side z +
      preferredNormalRotationRate frame side z) ∧
  (∀ r : ℝ, 0 < r → normalBoundaryTrace S frame r =
    rawNormalBoundaryTrace S r + normalFramingCorrectionTrace S frame r)

def NormalEndLimitRelation (S : ASDSetup.Raw.{u} d nu omega) (frame : PreferredFraming.Output K) (b : ℝ) : Prop :=
  Tendsto (normalBoundaryTrace S frame) atTop (nhds b)

/-- The actual relative surface and intersection form; the values of either
are not provided as a desired Euler number. -/
def TopologyConditions (z4 : ExceptionalPairing.Chain 4 (GlobalBlowup d))
    (z2 : ExceptionalPairing.Chain 2 (PuncturedSource d))
    (Q : ExceptionalPairing.IntersectionForm d)
    (s : integralSingularHomology 2 (GlobalBlowup d)) : Prop :=
  ExceptionalPairing.AmbientFundamentalCycle d z4 ∧
  ExceptionalPairing.SourceFundamentalCycle d z2 ∧
  ExceptionalPairing.RealizesIntersection d z4 Q ∧
  ExceptionalPairing.RepresentsSurfaceClass d z2 s

/-- The uncorrected integral is never silently equated to the relative Euler
number. The actual preferred end-frame limit is retained explicitly; the original raw
frame requires the generated phase rotation correction above. -/
def NormalEulerComparisonOutput (S : ASDSetup.Raw.{u} d nu omega) (frame : PreferredFraming.Output K) : Prop :=
  ∀ (z4 : ExceptionalPairing.Chain 4 (GlobalBlowup d))
    (z2 : ExceptionalPairing.Chain 2 (PuncturedSource d))
    (Q : ExceptionalPairing.IntersectionForm d)
    (s : integralSingularHomology 2 (GlobalBlowup d)),
    TopologyConditions z4 z2 Q s →
    ∀ (B : SurfaceTwoForm S.completion) (b : ℝ),
      NormalCurvatureRepresents S B → SurfaceIntegrable S.completion B →
      EndNormalFrameComparisonOutput S frame → NormalEndLimitRelation S frame b →
      fullSurfaceIntegral S.completion B - b = -2 * Real.pi * (Q s s : ℝ)

/-- The corrected raw-frame identity is a consequence of the preferred-frame
comparison and the limit of the ACTUAL generated phase rotation; no chosen integer
can be substituted for the correction. -/
theorem rawNormalEuler_with_actual_framing_correction
    (S : ASDSetup.Raw.{u} d nu omega) (frame : PreferredFraming.Output K)
    (hEuler : NormalEulerComparisonOutput S frame)
    (hFrame : PreferredNormalFrameChangeOutput S frame)
    (z4 : ExceptionalPairing.Chain 4 (GlobalBlowup d))
    (z2 : ExceptionalPairing.Chain 2 (PuncturedSource d))
    (Q : ExceptionalPairing.IntersectionForm d)
    (s : integralSingularHomology 2 (GlobalBlowup d))
    (hTopology : TopologyConditions z4 z2 Q s)
    (B : SurfaceTwoForm S.completion) (bRaw bCorrection : ℝ)
    (hCurvature : NormalCurvatureRepresents S B)
    (hIntegral : SurfaceIntegrable S.completion B)
    (hEnd : EndNormalFrameComparisonOutput S frame)
    (hRaw : Tendsto (rawNormalBoundaryTrace S) atTop (nhds bRaw))
    (hCorrection : Tendsto (normalFramingCorrectionTrace S frame) atTop (nhds bCorrection)) :
    fullSurfaceIntegral S.completion B - bRaw - bCorrection =
      -2 * Real.pi * (Q s s : ℝ) := by
  have hPreferred : NormalEndLimitRelation S frame (bRaw + bCorrection) := by
    apply (hRaw.add hCorrection).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact (hFrame.2 r hr).symm
  have h := hEuler z4 z2 Q s hTopology B (bRaw + bCorrection)
    hCurvature hIntegral hEnd hPreferred
  linarith

/-- Smooth alternating tensors on the actual completed ambient tangent bundle.
The smoothness condition is tested on all genuine smooth tangent fields. -/
def SmoothAmbientTwoForm (G : Completion.Geometry d) (T : AmbientTwoForm G) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    (∀ (q : Completion.Ambient d) (v w : TangentSpace (𝓡 4) q),
      T q ![v,w] = -(T q ![w,v])) ∧
    ∀ (X Y : (q : Completion.Ambient d) → TangentSpace (𝓡 4) q),
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,Model 4)) ∞
        (fun q => (⟨q,X q⟩ : TotalSpace (Model 4) (TangentSpace (𝓡 4)))) →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,Model 4)) ∞
        (fun q => (⟨q,Y q⟩ : TotalSpace (Model 4) (TangentSpace (𝓡 4)))) →
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => T q ![X q,Y q])

/-- The candidate Thom form is the smooth extension of -d(chi eta)/(2pi),
computed from the SAME actual cutoff angular form by the Cartan derivative. -/
def CutoffAngularThomRelation (S : ASDSetup.Raw.{u} d nu omega)
    (T : AmbientTwoForm S.completion) : Prop := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact ∀ (X Y : ASDConfiguration.VectorField (G := S.completion)),
    ASDConfiguration.SmoothVectorField (G := S.completion) X →
    ASDConfiguration.SmoothVectorField (G := S.completion) Y →
    ∀ q : ASDGeometry.Complement S.completion,
      T q.val
        ![mfderiv (𝓡 4) (𝓡 4) (Subtype.val : ASDGeometry.Complement S.completion →
            Completion.Ambient d) q (X q),
          mfderiv (𝓡 4) (𝓡 4) (Subtype.val : ASDGeometry.Complement S.completion →
            Completion.Ambient d) q (Y q)] =
        -(mvfderiv (𝓡 4) (fun p => S.angularForm p (Y p)) q (X q) -
          mvfderiv (𝓡 4) (fun p => S.angularForm p (X p)) q (Y q) -
          S.angularForm q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)) / (2 * Real.pi)

def normalDisk (G : Completion.Geometry d) (C : ASDGeometry.AdaptedNormalChart G)
    (x : Model 2) (r : ℝ) (v : Model 2) : Completion.Ambient d :=
  C.chart (axisCoordinates x + r • ASDGeometry.normalInclusion v)

def normalDiskIntegral (G : Completion.Geometry d) (T : AmbientTwoForm G)
    (C : ASDGeometry.AdaptedNormalChart G) (x : Model 2) (r : ℝ) : ℝ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact ∫ z in Metric.closedBall (0 : Model 2) 1,
    T (normalDisk G C x r z)
      (fun i => mfderiv 𝓘(ℝ,Model 2) (𝓡 4) (normalDisk G C x r) z
        (EuclideanSpace.basisFun (Fin 2) ℝ i))

/-- Positive oriented fiber period, on literal disks in the actual normal charts.
The radius must reach the zero-cutoff region; no small disk is assigned period 1. -/
def NormalThomFiberOutput (S : ASDSetup.Raw.{u} d nu omega)
    (T : AmbientTwoForm S.completion) : Prop :=
  ∀ (s : Completion.Surface d) (x : Model 2) (r : ℝ), 0 < r → S.cutoff r = 0 →
    (∀ z ∈ Metric.closedBall (0 : Model 2) 1,
      axisCoordinates x + r • ASDGeometry.normalInclusion z ∈
        (S.metricData.normalCharts s).chart.source) →
    normalDiskIntegral S.completion T (S.metricData.normalCharts s) x r = 1

/-- The restriction of THIS cutoff-derived Thom form is the native normal
Chern form -da/(2pi), on actual tangent vectors of the actual embedded surface. -/
def ThomRestrictionComparison (S : ASDSetup.Raw.{u} d nu omega)
    (T : AmbientTwoForm S.completion) (B : SurfaceTwoForm S.completion) : Prop := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.surfaceCharts
  letI := S.completion.surfaceManifold
  exact ∀ (p : Completion.Surface d) (v : Fin 2 → TangentSpace (𝓡 2) p),
    T (Completion.surfaceMap d p)
      (fun i => mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (v i)) =
      -(B p v) / (2 * Real.pi)

/-- Analytic existence/integrability and relative normal Euler/Thom comparisons
are supplier outputs. No conclusion is made true by a field of raw geometry. -/
def NormalEulerThomOutput (S : ASDSetup.Raw.{u} d nu omega) (frame : PreferredFraming.Output K) : Prop :=
  NormalEulerComparisonOutput S frame ∧ PreferredNormalFrameChangeOutput S frame ∧
  (∃ (B : SurfaceTwoForm S.completion) (T : AmbientTwoForm S.completion),
    NormalCurvatureRepresents S B ∧ SurfaceIntegrable S.completion B ∧
    SmoothAmbientTwoForm S.completion T ∧ CutoffAngularThomRelation S T ∧
    NormalThomFiberOutput S T ∧ ThomRestrictionComparison S T B)

/-- Literal SU(2) Weyl change of coordinates, with determinant +1. -/
def weylMatrix : Matrix2 := !![0,1;-1,0]
def weylInverse : Matrix2 := !![0,-1;1,0]
def paperMatrix (M : Matrix2) : Matrix2 := weylMatrix * M * weylInverse

theorem weyl_inverse_mul : weylInverse * weylMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [weylInverse,weylMatrix,Matrix.mul_apply,Fin.sum_univ_two]

theorem weyl_mul_inverse : weylMatrix * weylInverse = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [weylInverse,weylMatrix,Matrix.mul_apply,Fin.sum_univ_two]

theorem paperMatrix_diagonal (z : ℂ) :
    paperMatrix !![z,0;0,-z] = !![-z,0;0,z] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [paperMatrix,weylInverse,weylMatrix,Matrix.mul_apply,Fin.sum_univ_two]

def nativeMeridianCoordinates (x : Model 2) (r t : ℝ) : Model 4 :=
  axisCoordinates x + (r * Real.cos t) • EuclideanSpace.basisFun (Fin 4) ℝ 2 +
    (r * Real.sin t) • EuclideanSpace.basisFun (Fin 4) ℝ 3

/-- The paper meridian is the ACTUAL inverse parameterized path, not merely
another loop with conjugate holonomy. The Weyl coordinate change exchanges the
native positive eigenline and its actual determinant-dual line. -/
def paperMeridian {X : Type} (gamma : ℝ → X) (t : ℝ) : X :=
  gamma (2 * Real.pi - t)

/-- Actual matrix parallel transport equation U'=-A U. The endpoint matrix is
never a freely assigned expected holonomy. -/
def ParallelTransportRelation (a : ℝ → Matrix2) (H : Matrix2) : Prop :=
  ∃ U : ℝ → Matrix2, U 0 = 1 ∧ U (2 * Real.pi) = H ∧
    ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi), HasDerivAt U (-(a t * U t)) t

/-- Pullback under the reversed path and constant actual Weyl frame change. -/
def paperMeridianConnection (a : ℝ → Matrix2) (t : ℝ) : Matrix2 :=
  -(paperMatrix (a (2 * Real.pi - t)))

/-- Exact ODE/frame dictionary. The local coefficient a must separately be
shown to be the actual native connection in an actual unitary frame; this
statement alone is not promoted to a physical holonomy comparison. -/
def PaperNativeMeridianDictionaryOutput : Prop :=
  (∀ (a : ℝ → Matrix2) (H Hpaper : Matrix2),
    ContinuousOn a (Set.Icc (0 : ℝ) (2 * Real.pi)) →
    ParallelTransportRelation a H →
    ParallelTransportRelation (paperMeridianConnection a) Hpaper →
    Hpaper = paperMatrix H⁻¹) ∧
  (∀ z : ℂ, paperMatrix !![z,0;0,-z] = !![-z,0;0,z]) ∧
  (∀ t : ℝ,
    paperMatrix (!![Complex.exp (t * Complex.I),0;0,Complex.exp (-t * Complex.I)])⁻¹ =
      !![Complex.exp (t * Complex.I),0;0,Complex.exp (-t * Complex.I)])

/-- Actual smooth unitary frames on open subsets of the unchanged complement.
The first coordinate is pinned to P. These are geometric construction outputs. -/
structure NativeLocalFrame (S : ASDSetup.Raw.{u} d nu omega) where
  domain : TopologicalSpace.Opens (ASDGeometry.Complement S.completion)
  coordinates : ∀ q : domain, S.bundle.Fiber q.val ≃ₗᵢ[ℂ] ASDSectors.SU2Model
  inverse_smooth :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ContMDiff ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model))
      ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
      (fun z : domain × ASDSectors.SU2Model =>
        (⟨z.1.val,(coordinates z.1).symm z.2⟩ : TotalSpace ASDSectors.SU2Model S.bundle.Fiber))
  native_first : ∀ (q : domain) (hq : q.val.val ∈ S.normalReduction.neighborhood)
    (v : S.bundle.Fiber q.val),
    coordinates q (S.normalReduction.projection ⟨q.val.val,hq⟩ v) =
      WithLp.toLp 2 (fun i => if i = 0 then coordinates q v 0 else 0)
  determinant : letI := S.completion.ambientCharts
    ∀ (q : domain) (v w : S.bundle.Fiber q.val),
    S.bundle.bundle.determinant q.val.val ![v,w] =
      coordinates q v 0 * coordinates q w 1 - coordinates q v 1 * coordinates q w 0

/-- Canonical determinant identification of the actual complementary line
with the continuous-linear dual of the actual native range(P), including the
surface itself. The Weyl first coordinate is tied to this very identification,
not merely to a conjugate diagonal matrix or a sign-renamed integer. -/
structure NormalDeterminantDualityOutput (S : ASDSetup.Raw.{u} d nu omega) where
  dual : ∀ q : S.normalReduction.neighborhood,
    LinearMap.ker (S.normalReduction.projection q).toLinearMap ≃L[ℂ]
      (LinearMap.range (S.normalReduction.projection q).toLinearMap →L[ℂ] ℂ)
  evaluation : letI := S.completion.ambientCharts
    ∀ (q : S.normalReduction.neighborhood)
    (w : LinearMap.ker (S.normalReduction.projection q).toLinearMap)
    (v : LinearMap.range (S.normalReduction.projection q).toLinearMap),
    dual q w v = S.bundle.bundle.determinant q.val
      ![(v : S.bundle.AmbientFiber q.val),(w : S.bundle.AmbientFiber q.val)]
  frame_compatibility : ∀ (F : NativeLocalFrame S) (q : F.domain)
    (hq : q.val.val ∈ S.normalReduction.neighborhood)
    (v : LinearMap.range (S.normalReduction.projection ⟨q.val.val,hq⟩).toLinearMap)
    (w : LinearMap.ker (S.normalReduction.projection ⟨q.val.val,hq⟩).toLinearMap),
    dual ⟨q.val.val,hq⟩ w v =
      F.coordinates q (v.val : S.bundle.Fiber q.val) 0 *
        F.coordinates q (w.val : S.bundle.Fiber q.val) 1

/-- Named geometric existence supplier on the unchanged native normal reduction. -/
def NormalDeterminantDualityConstructionGoal (S : ASDSetup.Raw.{u} d nu omega) : Prop :=
  Nonempty (NormalDeterminantDualityOutput S)

def matrixOnVector (M : Matrix2) (v : ASDSectors.SU2Model) : ASDSectors.SU2Model :=
  WithLp.toLp 2 (fun i => ∑ j : Fin 2, M i j * v j)

/-- The paper frame vectors are the native second and negative native first.
Their determinant is +1; the first paper line is the actual dual via det. -/
def localFrameSection (S : ASDSetup.Raw.{u} d nu omega) (F : NativeLocalFrame S)
    (paper : Bool) (j : Fin 2) : ASDConfiguration.Section S.bundle := by
  classical
  exact fun q => if hq : q ∈ F.domain then
    (F.coordinates ⟨q,hq⟩).symm
      (if paper then matrixOnVector weylInverse (EuclideanSpace.basisFun (Fin 2) ℂ j)
       else EuclideanSpace.basisFun (Fin 2) ℂ j)
    else 0

def connectionPathCoefficient (S : ASDSetup.Raw.{u} d nu omega)
    (A : ASDConfiguration.SmoothSU2Connection S.bundle) (F : NativeLocalFrame S)
    (gamma : ℝ → ASDGeometry.Complement S.completion)
    (hgamma : ∀ t, gamma t ∈ F.domain) (t : ℝ) : Matrix2 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact fun i j => F.coordinates ⟨gamma t,hgamma t⟩
    (A.val.val (localFrameSection S F false j) (gamma t)
      (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) gamma t 1)) i

/-- Actual native derivative in the actual Weyl frame along the actual reverse
path. This is computed from the specified actual A, not an expected matrix. -/
def actualPaperConnectionPathCoefficient (S : ASDSetup.Raw.{u} d nu omega)
    (A : ASDConfiguration.SmoothSU2Connection S.bundle) (F : NativeLocalFrame S)
    (gamma : ℝ → ASDGeometry.Complement S.completion)
    (hgamma : ∀ t, gamma t ∈ F.domain) (t : ℝ) : Matrix2 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact fun i j => matrixOnVector weylMatrix
    (F.coordinates ⟨paperMeridian gamma t,hgamma (2 * Real.pi - t)⟩
      (A.val.val (localFrameSection S F true j) (paperMeridian gamma t)
        (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) (paperMeridian gamma) t 1))) i

/-- Native coefficient/ODE comparisons for actual smooth based paths in actual
frames. Conjugacy by itself is insufficient: both reversal and the Weyl frame
are in the displayed native derivative and actual transport relations. -/
def PhysicalConnectionPaperMeridianDictionaryOutput (S : ASDSetup.Raw.{u} d nu omega)
    (A : ASDConfiguration.SmoothSU2Connection S.bundle) : Prop := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact ∀ (F : NativeLocalFrame S) (gamma : ℝ → ASDGeometry.Complement S.completion)
    (hgamma : ∀ t, gamma t ∈ F.domain),
    ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ gamma → gamma 0 = gamma (2 * Real.pi) →
    ContinuousOn (connectionPathCoefficient S A F gamma hgamma) (Set.Icc (0 : ℝ) (2 * Real.pi)) ∧
    (∀ t, actualPaperConnectionPathCoefficient S A F gamma hgamma t =
      paperMeridianConnection (connectionPathCoefficient S A F gamma hgamma) t) ∧
    (∀ H Hpaper : Matrix2,
      ParallelTransportRelation (connectionPathCoefficient S A F gamma hgamma) H →
      ParallelTransportRelation (actualPaperConnectionPathCoefficient S A F gamma hgamma) Hpaper →
      Hpaper = paperMatrix H⁻¹ ∧
      (H = !![Complex.exp (2 * Real.pi * omega * Complex.I),0;
          0,Complex.exp (-(2 * Real.pi * omega * Complex.I))] →
        Hpaper = !![Complex.exp (2 * Real.pi * omega * Complex.I),0;
          0,Complex.exp (-(2 * Real.pi * omega * Complex.I))]))

/-- The original native reference dictionary is a specialization, so its
unchanged 3D end/reference convention is preserved verbatim. -/
abbrev nativePathCoefficient (S : ASDSetup.Raw.{u} d nu omega) :=
  connectionPathCoefficient S S.reference

abbrev actualPaperPathCoefficient (S : ASDSetup.Raw.{u} d nu omega) :=
  actualPaperConnectionPathCoefficient S S.reference

abbrev PhysicalPaperMeridianDictionaryOutput (S : ASDSetup.Raw.{u} d nu omega) : Prop :=
  PhysicalConnectionPaperMeridianDictionaryOutput S S.reference

/-- Named open supplier for actual path reversal and Weyl-frame intertwining
on every specified smooth native connection, not only the reference. -/
def PhysicalConnectionPaperMeridianDictionaryGoal (S : ASDSetup.Raw.{u} d nu omega) : Prop :=
  ∀ A : ASDConfiguration.SmoothSU2Connection S.bundle,
    PhysicalConnectionPaperMeridianDictionaryOutput S A

/-- A genuine native positive normal meridian in a specified actual chart.
The coordinate formula is tied to the actual complement point, not just its
homotopy class or holonomy conjugacy class. -/
def NativeMeridianRealizes (S : ASDSetup.Raw.{u} d nu omega) (F : NativeLocalFrame S)
    (p : Completion.Surface d) (r : ℝ)
    (gamma : ℝ → ASDGeometry.Complement S.completion) : Prop :=
  let C := S.metricData.normalCharts p
  let x := ASDGeometry.baseCoordinates (C.chart.symm (Completion.surfaceMap d p))
  ∀ t : ℝ, nativeMeridianCoordinates x r t ∈ C.chart.source ∧
    (gamma t).val = C.chart (nativeMeridianCoordinates x r t) ∧ gamma t ∈ F.domain

/-- Nonvacuous actual frame/path/transport construction near EVERY surface point.
The expected positive native eigenvalue is a LIMIT of the actual ODE transports.
The paper inverse path plus Weyl frame then has the same positive first limit. -/
def ConnectionMeridianHolonomyOutput (S : ASDSetup.Raw.{u} d nu omega)
    (A : ASDConfiguration.SmoothSU2Connection S.bundle) : Prop := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact ∀ p : Completion.Surface d,
    ∃ (F : NativeLocalFrame S) (r0 : ℝ) (H : ℝ → Matrix2), 0 < r0 ∧
      (∀ r : ℝ, 0 < r → r < r0 →
        ∃ (gamma : ℝ → ASDGeometry.Complement S.completion)
          (hgamma : ∀ t, gamma t ∈ F.domain),
          NativeMeridianRealizes S F p r gamma ∧
          ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ gamma ∧ gamma 0 = gamma (2 * Real.pi) ∧
          ParallelTransportRelation (connectionPathCoefficient S A F gamma hgamma) (H r)) ∧
      Tendsto H (nhdsWithin 0 (Set.Ioi 0))
        (nhds !![Complex.exp (2 * Real.pi * omega * Complex.I),0;
          0,Complex.exp (-(2 * Real.pi * omega * Complex.I))])

/-- The unchanged singular reference is the distinguished specialization. -/
abbrev ReferenceMeridianHolonomyOutput (S : ASDSetup.Raw.{u} d nu omega) : Prop :=
  ConnectionMeridianHolonomyOutput S S.reference

/-- Literal original end-frame coordinates after Weyl change. This does not
claim that a CP split-bundle isomorphism preserves the native first slot. -/
def paperEndCoordinates (S : ASDSetup.Raw.{u} d nu omega) (side : Bool)
    (q : ASDGeometry.Complement S.completion) (v : S.bundle.Fiber q) :
    ASDSectors.SU2Model :=
  matrixOnVector weylMatrix (ASDReference.endCoefficient S.bundle side q v)

/-- Positive-normal construction over EVERY given actual geometry, framed
bundle and original order. Sector-extension and split-bundle realization
suppliers provide each actual sector bundle, to which this SAME goal applies.
All Euler, end, ODE and physical comparisons remain construction outputs. -/
def FullNormalConventionConstructionGoal (ell : ℕ)
    (B : ASDReference.BoundaryConnections (K := K)) : Prop :=
  0 < nu → 0 < omega → omega < 1 / 2 → (nu : ℝ) * omega = ell →
    ASDReference.BoundaryNormalForm nu ell B →
  ∀ (G : Completion.Geometry d) (E : ASDSectors.FramedSU2Bundle.{u} d G)
    (k : ℕ), 3 ≤ k →
  ∃ frame : PreferredFraming.Output K, ∃ S : ASDSetup.Raw.{u} d nu omega,
    S.completion = G ∧ HEq S.bundle E ∧ S.order = k + 1 ∧
    S.boundary = B ∧ S.GeometryConditions ∧ PositiveNormalConvention S ∧
    NormalEulerThomOutput S frame ∧ EndNormalFrameComparisonOutput S frame ∧
    PaperNativeMeridianDictionaryOutput ∧ PhysicalPaperMeridianDictionaryOutput S ∧
    ReferenceMeridianHolonomyOutput S ∧ NormalDeterminantDualityConstructionGoal S

end KnotHolonomy.FullContracts20261013.ASDNormalConventions
