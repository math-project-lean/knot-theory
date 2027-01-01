import KnotHolonomy.FullContracts20261013.ASDNormalConventions

/-! Actual CP reduced-line characteristic numbers. CP uses the genuine complex
dual of the native positive-holonomy first line. Connections are native dual
connections defined by differentiation of evaluation; the number is an actual
Cartan-curvature integral. Sign comparison and integrality are OUTPUTS. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
namespace KnotHolonomy.FullContracts20261013.CPDualCharacteristicNumbers
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (C : S.CharacteristicData)

abbrev NativeFiber := ASDCharacteristicNumbers.ReducedFiber S.bundle S.normalReduction
abbrev Fiber (p : Completion.Surface d) := NativeFiber S p →L[ℂ] ℂ
abbrev Model := ℂ →L[ℂ] ℂ

/-- The canonical real scalar action on the same complex dual and its existing topology. -/
instance realFiberContinuousSMul (p : Completion.Surface d) :
    ContinuousSMul ℝ (Fiber S p) :=
  IsScalarTower.continuousSMul (M := ℝ) ℂ (α := Fiber S p)


/-- Canonical Hom topology of the ACTUAL native reduced line. -/
def totalTopology : TopologicalSpace (TotalSpace Model (Fiber S)) := by
  letI := C.reducedLine.fiberBundle
  letI := C.reducedLine.complexBundle
  exact Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace
    (RingHom.id ℂ) ℂ (NativeFiber S) ℂ (Bundle.Trivial (Completion.Surface d) ℂ)

/-- Smooth geometry on that fixed dual carrier/topology is a construction
output; no unrelated line or freely chosen topology is supplied. -/
structure Geometry where
  fiberBundle : letI := totalTopology S C; FiberBundle Model (Fiber S)
  complexBundle : letI := totalTopology S C; letI := fiberBundle
    VectorBundle ℂ Model (Fiber S)
  realBundle : letI := totalTopology S C; letI := fiberBundle
    VectorBundle ℝ Model (Fiber S)
  smoothBundle : letI := S.completion.surfaceCharts; letI := totalTopology S C
    letI := fiberBundle; letI := realBundle
    ContMDiffVectorBundle ∞ Model (Fiber S) (𝓡 2)

abbrev Section := ∀ p : Completion.Surface d, Fiber S p

def SmoothSection (H : Geometry S C) (f : Section S) : Prop := by
  letI := S.completion.surfaceCharts
  letI := S.completion.surfaceManifold
  letI := totalTopology S C
  letI := H.fiberBundle
  letI := H.realBundle
  letI := H.smoothBundle
  exact ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model)) ∞
    (fun p => (⟨p,f p⟩ : TotalSpace Model (Fiber S)))

abbrev Connection (H : Geometry S C) : Type _ := by
  letI := S.completion.surfaceCharts
  letI := S.completion.surfaceManifold
  letI := totalTopology S C
  letI := H.fiberBundle
  letI := H.realBundle
  exact CovariantDerivative (𝓡 2) Model (Fiber S)

/-- Literal differentiation of the canonical dual evaluation. This pins bCP
to the same native reference b0, without assigning a curvature or an integer. -/
def DualConnectionCondition (H : Geometry S C) (b : Connection S C H) : Prop := by
  letI := S.completion.surfaceCharts
  letI := S.completion.surfaceManifold
  letI := totalTopology S C
  letI := H.fiberBundle
  letI := H.realBundle
  exact ∀ (f : Section S)
      (s : ASDCharacteristicNumbers.ReducedSection S.bundle (R := S.normalReduction)),
    SmoothSection S C H f → ASDCharacteristicNumbers.SmoothReducedSection S.bundle C.reducedLine s →
    ∀ p v, mvfderiv (𝓡 2) (fun q => f q (s q)) p v =
      (b f p v) (s p) + f p (C.lineReference s p v)

/-- Genuine Cartan curvature of the actual dual connection. -/
def curvatureAction (H : Geometry S C) (b : Connection S C H)
    (X Y : letI := S.completion.surfaceCharts; ∀ p : Completion.Surface d, TangentSpace (𝓡 2) p)
    (f : Section S) (p : Completion.Surface d) : Fiber S p := by
  letI := S.completion.surfaceCharts
  letI := S.completion.surfaceManifold
  letI := totalTopology S C
  letI := H.fiberBundle
  letI := H.realBundle
  exact b (fun q => b f q (Y q)) p (X p) -
    b (fun q => b f q (X q)) p (Y p) -
    b f p (_root_.VectorField.mlieBracket (𝓡 2) X Y p)

/-- Scalar curvature read by the native line frame and its exact dual unit.
It is calculated from bCP, not defined as minus the native scalar curvature. -/
def curvatureScalar (H : Geometry S C) (b : Connection S C H)
    (p : Completion.Surface d) (v w : letI := S.completion.surfaceCharts; TangentSpace (𝓡 2) p) : ℂ := by
  letI := S.completion.surfaceCharts
  letI := S.completion.surfaceManifold
  letI := totalTopology S C
  letI := H.fiberBundle
  letI := H.realBundle
  let coord := ASDCharacteristicNumbers.reducedCoordinates S.bundle C.reducedLine p
  exact (curvatureAction S C H b
    (FiberBundle.extend (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 2) v)
    (FiberBundle.extend (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 2) w)
    (FiberBundle.extend Model coord.toContinuousLinearMap) p) (coord.symm 1)

def c1Density (H : Geometry S C) (b : Connection S C H) (p : PuncturedSource d) : ℝ := by
  letI := S.completion.surfaceCharts
  letI := S.completion.surfaceManifold
  let v := fun i : Fin 2 => mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p
    (ASDCharacteristicNumbers.sourceBasis p i)
  exact -(curvatureScalar S C H b (Completion.surfaceCore d p) (v 0) (v 1)).im /
    (2 * Real.pi * properSourceReferenceArea d p (ASDCharacteristicNumbers.sourceBasis p))

/-- CP l is the actual negative c1 integral of this actual dual connection. -/
def realL (H : Geometry S C) (b : Connection S C H) : ℝ :=
  -(∫ p, c1Density S C H b p ∂properSourceAreaMeasure d)

/-- Parallel actual dual units on both positive-width original compact collars. -/
def FramedCondition (H : Geometry S C) (b : Connection S C H) : Prop := by
  letI := S.completion.surfaceCharts
  letI := S.completion.surfaceManifold
  letI := totalTopology S C
  letI := H.fiberBundle
  letI := H.realBundle
  letI := C.reducedLine.fiberBundle
  exact ∃ r : ℝ, 0 < r ∧
    (∀ p : Circle × CollarTime (globalCollarWidth d), p.2.val < r →
      b (fun q => C.reducedFrames.outer.continuousLinearMapAt ℂ q)
        (Completion.surfaceCore d (restrictedOuterSourceCollar d p)) = 0) ∧
    (∀ p : Circle × CollarTime (globalCollarWidth d), p.2.val < r →
      b (fun q => C.reducedFrames.inner.continuousLinearMapAt ℂ q)
        (Completion.surfaceCore d (restrictedInnerSourceCollar d p)) = 0)

/-- Every identification is an OUTPUT of actual dual geometry and native
calculus. This works for any normal reduction, not only global reducibles. -/
structure Output where
  geometry : Geometry S C
  connection : Connection S C geometry
  smooth : letI := S.completion.surfaceCharts; letI := S.completion.surfaceManifold
    letI := totalTopology S C; letI := geometry.fiberBundle; letI := geometry.realBundle
    CovariantDerivative.ContMDiffCovariantDerivative connection ∞
  dual_connection : DualConnectionCondition S C geometry connection
  framed : FramedCondition S C geometry connection
  curvature_opposite : ∀ p v w, curvatureScalar S C geometry connection p v w =
    -ASDCharacteristicNumbers.reducedCurvatureScalar S.bundle C.reducedLine C.lineReference p v w
  integrable : Integrable (c1Density S C geometry connection) (properSourceAreaMeasure d)
  integral_opposite : realL S C geometry connection = -C.realL

namespace Output
variable {S C} (D : Output S C)

abbrev realL : ℝ := CPDualCharacteristicNumbers.realL S C D.geometry D.connection

/-- Both integers are bound to actual integrals. The original k is unchanged;
CP l is obtained from the constructed dual curvature, with a proved comparison. -/
structure IntegerOutput where
  native : C.IntegerOutput
  lCP : ℤ
  lCP_integral : D.realL = (lCP : ℝ)
  lCP_native : lCP = -native.l

/-- Logical extraction from an ALREADY CONSTRUCTED actual dual output. This
is not an existence proof of that output and does not assign a free CP charge. -/
def integerOutput (I : C.IntegerOutput) : D.IntegerOutput where
  native := I
  lCP := -I.l
  lCP_integral := by
    change CPDualCharacteristicNumbers.realL S C D.geometry D.connection = ((-I.l : ℤ) : ℝ)
    rw [D.integral_opposite, I.l_eq]
    simp
  lCP_native := rfl

end Output

/-- Intrinsic native first-line curvature on the completed surface. This
carrier is definitionally the same complex surface tensor used by the physical
axis-curvature relation; it introduces no replacement surface. -/
def ComplexSurfaceTwoForm : Type := by
  letI := S.completion.surfaceCharts
  exact (p : Completion.Surface d) →
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace (𝓡 2) p) ℂ

/-- Actual reduced-line connection coefficient in a specified original unit. -/
def rateInFrame
    (bbar : ASDCharacteristicNumbers.ReducedConnection S.bundle C.reducedLine)
    (frame : Trivialization ℂ
      (TotalSpace.proj : TotalSpace ℂ (NativeFiber S) → Completion.Surface d))
    [frame.IsLinear ℂ] (side : Bool)
    (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 2) : ℝ := by
  letI := S.completion.surfaceCharts
  letI := S.completion.surfaceManifold
  letI := C.reducedLine.fiberBundle
  letI := C.reducedLine.realBundle
  let p := ASDNormalConventions.surfaceEndPoint (d := d) side z
  let v := mfderiv 𝓘(ℝ,KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 2)
    (𝓡 2) (ASDNormalConventions.surfaceEndPoint (d := d) side) z
    (EuclideanSpace.basisFun (Fin 2) ℝ 0)
  exact (frame.continuousLinearMapAt ℂ p
    (bbar (fun q => frame.symmL ℂ q 1) p v)).im

def nativeEndRate
    (bbar : ASDCharacteristicNumbers.ReducedConnection S.bundle C.reducedLine)
    (side : Bool) (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 2) : ℝ :=
  if side then rateInFrame S C bbar C.reducedFrames.outer side z
  else rateInFrame S C bbar C.reducedFrames.inner side z

/-- Both actual end boundary integrals with outward-normal-first orientation.
The same original reduced-line frames and the SAME normal end coordinates are
used; no independently chosen boundary correction is supplied. -/
def NativeReducedEndTrace
    (bbar : ASDCharacteristicNumbers.ReducedConnection S.bundle C.reducedLine) (r : ℝ) : ℝ :=
  ∑ side : Bool, ∫ t in Set.Icc (0 : ℝ) (2 * Real.pi),
    let z := t • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
      r • EuclideanSpace.basisFun (Fin 2) ℝ 1;
    -(ASDNormalConventions.endOrientationSign S.completion side z) * nativeEndRate S C bbar side z

def NativeReducedEndLimitRelation
    (bbar : ASDCharacteristicNumbers.ReducedConnection S.bundle C.reducedLine) (bL : ℝ) : Prop :=
  Filter.Tendsto (NativeReducedEndTrace S C bbar) Filter.atTop (nhds bL)

/-- Actual coupled transgression OUTPUT for one physical native axis curvature.
It constructs a regularized native line connection with literal Cartan
curvature Im(Omega)+omega*deta, retains BOTH genuine end limits, proves Stokes
against the framed reference, and cancels bL-omega*bN jointly. Neither end term
is separately set to zero, and no desired physical monopole integer is input. -/
structure PhysicalReducedTransgressionOutput (frame : PreferredFraming.Output K)
    (Omega : ComplexSurfaceTwoForm S) where
  regularized : ASDCharacteristicNumbers.ReducedConnection S.bundle C.reducedLine
  regularized_compatible : ASDCharacteristicNumbers.ReducedCompatible S.bundle C.reducedLine regularized
  normalCurvature : ASDNormalConventions.SurfaceTwoForm S.completion
  normal_actual : ASDNormalConventions.NormalCurvatureRepresents S normalCurvature
  normal_integrable : ASDNormalConventions.SurfaceIntegrable S.completion normalCurvature
  lineCurvature : ASDNormalConventions.SurfaceTwoForm S.completion
  line_actual : letI := S.completion.surfaceCharts
    ∀ p (v : Fin 2 → TangentSpace (𝓡 2) p), lineCurvature p v =
    (ASDCharacteristicNumbers.reducedCurvatureScalar S.bundle C.reducedLine regularized
      p (v 0) (v 1)).im
  regularization : letI := S.completion.surfaceCharts
    ∀ p (v : Fin 2 → TangentSpace (𝓡 2) p),
    lineCurvature p v = (Omega p v).im + omega * normalCurvature p v
  line_integrable : ASDNormalConventions.SurfaceIntegrable S.completion lineCurvature
  normalEnd : ℝ
  bundleEnd : ℝ
  normal_frame : ASDNormalConventions.EndNormalFrameComparisonOutput S frame
  normal_limit : ASDNormalConventions.NormalEndLimitRelation S frame normalEnd
  bundle_limit : NativeReducedEndLimitRelation S C regularized bundleEnd
  relative_stokes : ASDNormalConventions.fullSurfaceIntegral S.completion lineCurvature - bundleEnd =
    2 * Real.pi * C.realL
  coupled_cancellation : bundleEnd - omega * normalEnd = 0

def ConstructionGoal : Prop := C.Conditions → Nonempty (Output S C)

end KnotHolonomy.FullContracts20261013.CPDualCharacteristicNumbers
