import KnotHolonomy.FullContracts20261013.ASDReference
import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalReferenceMeasure
import KnotHolonomy.Dots.Development.ImmersedCobordism.ProperSourceMeasure

/-!
Actual characteristic-number carriers for the SAME ambient bundle and normal
reduction. The line is the range of the supplied geometric normal projection,
not an independently chosen line or an integer label. Real characteristic
values are curvature integrals on the unchanged compact carriers. Their
integrality and independence of reference connection are open OUTPUT goals.

The framed reference B0 in this file is a separate nonsingular connection on the
same bundle. It is NOT the Abar in ASDReference.NormalReferenceEquation: removing
the physical singularity from an actual connection with irreducible ends does not
make Abar parallel in the global end frames. Comparing the physical kappa with
these characteristic values still requires the actual B0-to-Abar transgression
and the same chosen endpoint CS lifts. The reduced-line reference is likewise
separate when the physical end longitude period is nonzero.
-/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators Matrix
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.FullContracts20261013.ASDCharacteristicNumbers
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ASDSectors ASDReference
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
variable (E : FramedSU2Bundle.{u} d G)

/-- Exact restriction of the normal reduction used by the singular residue. -/
def surfaceProjection (R : NormalReduction E) (p : Completion.Surface d) :
    E.AmbientFiber (Completion.surfaceMap d p) →L[ℂ]
      E.AmbientFiber (Completion.surfaceMap d p) :=
  R.projection ⟨Completion.surfaceMap d p,R.contains_surface (mem_range_self p)⟩

/-- The actual rank-one range inside the same physical rank-two fiber. -/
abbrev ReducedFiber (R : NormalReduction E) (p : Completion.Surface d) : Type u :=
  ↥(LinearMap.range (surfaceProjection E R p).toLinearMap)

def surfaceInclusion : C(Completion.Surface d, Completion.Ambient d) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact
    ⟨Completion.surfaceMap d,G.surfaceEmbedding.isEmbedding.continuous⟩

abbrev SurfaceFiber := ((surfaceInclusion (G := G) : Completion.Surface d →
  Completion.Ambient d) *ᵖ E.AmbientFiber)

/-- The reduced total topology is induced by its literal inclusion into the
pulled-back original bundle. It is not free geometric data. -/
instance reducedTotalTopology (R : NormalReduction E) :
    TopologicalSpace (TotalSpace ℂ (ReducedFiber E R)) := by
  letI := G.ambientCharts
  exact TopologicalSpace.induced
    (fun z : TotalSpace ℂ (ReducedFiber E R) =>
      (⟨z.proj,(z.snd : E.AmbientFiber (Completion.surfaceMap d z.proj))⟩ :
        TotalSpace SU2Model (SurfaceFiber E))) inferInstance

/-- Smooth line-bundle structure on the predetermined range/induced topology.
This is a construction OUTPUT, not an assumed analytic result. -/
structure ReducedLineGeometry (R : NormalReduction E) where
  fiberBundle : FiberBundle ℂ (ReducedFiber E R)
  complexBundle : letI := fiberBundle; VectorBundle ℂ ℂ (ReducedFiber E R)
  realBundle : letI := fiberBundle; VectorBundle ℝ ℂ (ReducedFiber E R)
  smoothBundle : letI := G.surfaceCharts; letI := fiberBundle; letI := realBundle
    ContMDiffVectorBundle ∞ ℂ (ReducedFiber E R) (𝓡 2)

/-- The given normal reduction must have the prescribed first-line end behavior;
no unrelated surface reduction can silently determine its monopole number. -/
def ReductionEndCondition (R : NormalReduction E) : Prop := by
  letI := G.ambientCharts
  exact
    (∀ p : Circle × Completion.EndTime,
      Completion.surfaceMap d (Completion.outerSurfaceEnd d p) ∈ E.outer.baseSet ∧
      ∀ v : SU2Model,
        surfaceProjection E R (Completion.outerSurfaceEnd d p)
          (E.outer.symmL ℂ (Completion.surfaceMap d (Completion.outerSurfaceEnd d p)) v) =
        E.outer.symmL ℂ (Completion.surfaceMap d (Completion.outerSurfaceEnd d p))
          ((v 0) • EuclideanSpace.basisFun (Fin 2) ℂ 0)) ∧
    (∀ p : Circle × Completion.EndTime,
      Completion.surfaceMap d (Completion.innerSurfaceEnd d p) ∈ E.inner.baseSet ∧
      ∀ v : SU2Model,
        surfaceProjection E R (Completion.innerSurfaceEnd d p)
          (E.inner.symmL ℂ (Completion.surfaceMap d (Completion.innerSurfaceEnd d p)) v) =
        E.inner.symmL ℂ (Completion.surfaceMap d (Completion.innerSurfaceEnd d p))
          ((v 0) • EuclideanSpace.basisFun (Fin 2) ℂ 0))

/-- A native connection on the genuine reduced line over the completed surface. -/
abbrev ReducedConnection {R : NormalReduction E} (H : ReducedLineGeometry E R) : Type _ := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := H.fiberBundle
  letI := H.realBundle
  exact CovariantDerivative (𝓡 2) ℂ (ReducedFiber E R)

/-- Reference bulk curvature, independent of the actual singular connection A. -/
def ambientCurvatureAction (B : AmbientConnection E)
    (X Y : letI := G.ambientCharts
      ∀ q : Completion.Ambient d,TangentSpace (𝓡 4) q)
    (s : ∀ q : Completion.Ambient d,E.AmbientFiber q) (q : Completion.Ambient d) :
    E.AmbientFiber q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    B (fun p => B s p (Y p)) q (X q) -
    B (fun p => B s p (X p)) q (Y q) -
    B s q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)

def ambientFiberCoordinates (q : Completion.Ambient d) : E.AmbientFiber q ≃L[ℂ] SU2Model := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    VectorBundle.continuousLinearEquivAt ℂ SU2Model E.AmbientFiber q

def ambientCurvatureMatrix (B : AmbientConnection E) (q : Completion.Ambient d)
    (v w : letI := G.ambientCharts; TangentSpace (𝓡 4) q) : Matrix (Fin 2) (Fin 2) ℂ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    fun i j =>
    ambientFiberCoordinates E q
      (ambientCurvatureAction E B (FiberBundle.extend (Model 4) v)
        (FiberBundle.extend (Model 4) w)
        (FiberBundle.extend SU2Model
          ((ambientFiberCoordinates E q).symm (EuclideanSpace.basisFun (Fin 2) ℂ j))) q) i

def compactBasis (q : GlobalBlowup d) (i : Fin 4) : TangentSpace (𝓡∂ 4) q :=
  EuclideanSpace.basisFun (Fin 4) ℝ i

/-- Original orientation and six-shuffle trace, pulled back by the actual compact
inclusion. Pair order 01,02,03,23,31,12 retains the two negative 13 terms. -/
def ambientC2Density (B : AmbientConnection E) (q : GlobalBlowup d) : ℝ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    let v := fun i : Fin 4 => mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) q (compactBasis q i)
    let F := fun i j => ambientCurvatureMatrix E B (Completion.ambientCore d q) (v i) (v j)
    (∑ k : Fin 6, Matrix.trace (F (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k) *
      F (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k))
        (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k)))).re /
      (8 * Real.pi ^ 2 * globalReferenceFourVolume d q (compactBasis q))

/-- Real relative c2 value of a nonsingular framed reference. Integrality is not
forced by rounding or by a caller-provided integer. -/
def ambientRealK (B : AmbientConnection E) : ℝ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    ∫ q : GlobalBlowup d, ambientC2Density E B q ∂globalReferenceMeasure d

def KIntegrable (B : AmbientConnection E) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    Integrable (ambientC2Density E B) (globalReferenceMeasure d)

/-- The same actual SU(2) compatibility predicate as the physical reference
module; the framed connection B0 itself remains a different reference value. -/
abbrev AmbientSU2Compatible (B : AmbientConnection E) : Prop :=
  ASDReference.AmbientSU2Condition E B

/-- Actual zero reference connection on positive-width original compact collars.
This makes the relative c2 boundary transgression vanish in the given frame. -/
def AmbientFramedReference (B : AmbientConnection E) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    AmbientSU2Compatible E B ∧ CovariantDerivative.ContMDiffCovariantDerivative B ∞ ∧
    ∃ r : ℝ,0 < r ∧
      (∀ p : UnitS3 × CollarTime (globalCollarWidth d),p.2.val < r →
        Completion.ambientCore d (globalOuterCollar d p) ∈ E.outer.baseSet ∧
        ∀ v : SU2Model,B (fun q => E.outer.symmL ℂ q v)
          (Completion.ambientCore d (globalOuterCollar d p)) = 0) ∧
      (∀ p : UnitS3 × CollarTime (globalCollarWidth d),p.2.val < r →
        Completion.ambientCore d (globalInnerCollar d p) ∈ E.inner.baseSet ∧
        ∀ v : SU2Model,B (fun q => E.inner.symmL ℂ q v)
          (Completion.ambientCore d (globalInnerCollar d p)) = 0)

variable {R : NormalReduction E}

abbrev ReducedSection := ∀ p : Completion.Surface d,ReducedFiber E R p

def SmoothReducedSection (H : ReducedLineGeometry E R) (s : ReducedSection E (R := R)) : Prop := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := H.fiberBundle
  letI := H.realBundle
  exact ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞
    (fun p => (⟨p,s p⟩ : TotalSpace ℂ (ReducedFiber E R)))

def ReducedCompatible (H : ReducedLineGeometry E R) (b : ReducedConnection E H) : Prop := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := H.fiberBundle
  letI := H.realBundle
  exact CovariantDerivative.ContMDiffCovariantDerivative b ∞ ∧
    (∀ (f : Completion.Surface d → ℂ) (s : ReducedSection E (R := R)),
      ContMDiff (𝓡 2) 𝓘(ℝ,ℂ) ∞ f → SmoothReducedSection E H s →
      ∀ p v,b (fun q => f q • s q) p v = f p • b s p v +
        (mvfderiv (𝓡 2) f p v) • s p) ∧
    (∀ (s t : ReducedSection E (R := R)),SmoothReducedSection E H s → SmoothReducedSection E H t →
      ∀ p v,mvfderiv (𝓡 2) (fun q => inner ℂ (s q) (t q)) p v =
        inner ℂ (b s p v) (t p) + inner ℂ (s p) (b t p v))

/-- The native Cartan commutator of the genuine reduced-line connection. -/
def reducedCurvatureAction (H : ReducedLineGeometry E R) (b : ReducedConnection E H)
    (X Y : letI := G.surfaceCharts
      ∀ p : Completion.Surface d,TangentSpace (𝓡 2) p)
    (s : ReducedSection E (R := R)) (p : Completion.Surface d) : ReducedFiber E R p := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := H.fiberBundle
  letI := H.realBundle
  exact b (fun q => b s q (Y q)) p (X p) -
    b (fun q => b s q (X q)) p (Y p) -
    b s p (_root_.VectorField.mlieBracket (𝓡 2) X Y p)

def reducedCoordinates (H : ReducedLineGeometry E R) (p : Completion.Surface d) :
    ReducedFiber E R p ≃L[ℂ] ℂ := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := H.fiberBundle
  letI := H.complexBundle
  exact VectorBundle.continuousLinearEquivAt ℂ ℂ (ReducedFiber E R) p

def reducedCurvatureScalar (H : ReducedLineGeometry E R) (b : ReducedConnection E H)
    (p : Completion.Surface d) (v w : letI := G.surfaceCharts; TangentSpace (𝓡 2) p) : ℂ := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := H.fiberBundle
  letI := H.realBundle
  exact reducedCoordinates E H p
    (reducedCurvatureAction E H b (FiberBundle.extend (Model 2) v)
      (FiberBundle.extend (Model 2) w)
      (FiberBundle.extend ℂ ((reducedCoordinates E H p).symm 1)) p)

def sourceBasis (p : PuncturedSource d) (i : Fin 2) : TangentSpace (𝓡∂ 2) p :=
  EuclideanSpace.basisFun (Fin 2) ℝ i

/-- c1 normalization is iF/(2pi), namely minus the imaginary scalar curvature.
The actual source orientation/area measure are the original ones. -/
def reducedC1Density (H : ReducedLineGeometry E R) (b : ReducedConnection E H)
    (p : PuncturedSource d) : ℝ := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact
    let v := fun i : Fin 2 => mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p (sourceBasis p i);
    -(reducedCurvatureScalar E H b (Completion.surfaceCore d p) (v 0) (v 1)).im /
      (2 * Real.pi * properSourceReferenceArea d p (sourceBasis p))

def surfaceRealC1 (H : ReducedLineGeometry E R) (b : ReducedConnection E H) : ℝ := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact
    ∫ p : PuncturedSource d,reducedC1Density E H b p ∂properSourceAreaMeasure d

/-- Absolute l=-c1(reduction)[S]. DISST's monopole convention is nu=2l. -/
def surfaceRealL (H : ReducedLineGeometry E R) (b : ReducedConnection E H) : ℝ := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact
    -surfaceRealC1 E H b

def LIntegrable (H : ReducedLineGeometry E R) (b : ReducedConnection E H) : Prop := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact
    Integrable (reducedC1Density E H b) (properSourceAreaMeasure d)

/-- Original prescribed relative units, on the actual reduced line. -/
structure ReducedBoundaryFraming (H : ReducedLineGeometry E R) where
  outer : Trivialization ℂ
    (TotalSpace.proj : TotalSpace ℂ (ReducedFiber E R) → Completion.Surface d)
  inner : Trivialization ℂ
    (TotalSpace.proj : TotalSpace ℂ (ReducedFiber E R) → Completion.Surface d)
  [outerLinear : outer.IsLinear ℂ]
  [innerLinear : inner.IsLinear ℂ]
  outerAtlas : letI := H.fiberBundle; MemTrivializationAtlas outer
  innerAtlas : letI := H.fiberBundle; MemTrivializationAtlas inner
  outer_end : range (Completion.outerSurfaceEnd d) ⊆ outer.baseSet
  inner_end : range (Completion.innerSurfaceEnd d) ⊆ inner.baseSet
  outer_unit : letI := G.ambientCharts; letI := H.fiberBundle
    ∀ p : Circle × Completion.EndTime,
    (outer.symmL ℂ (Completion.outerSurfaceEnd d p) 1 :
      E.AmbientFiber (Completion.surfaceMap d (Completion.outerSurfaceEnd d p))) =
    E.outer.symmL ℂ (Completion.surfaceMap d (Completion.outerSurfaceEnd d p))
      (EuclideanSpace.basisFun (Fin 2) ℂ 0)
  inner_unit : letI := G.ambientCharts; letI := H.fiberBundle
    ∀ p : Circle × Completion.EndTime,
    (inner.symmL ℂ (Completion.innerSurfaceEnd d p) 1 :
      E.AmbientFiber (Completion.surfaceMap d (Completion.innerSurfaceEnd d p))) =
    E.inner.symmL ℂ (Completion.surfaceMap d (Completion.innerSurfaceEnd d p))
      (EuclideanSpace.basisFun (Fin 2) ℂ 0)

attribute [instance] ReducedBoundaryFraming.outerLinear ReducedBoundaryFraming.innerLinear

/-- Relative c1 transgression vanishes because the literal supplied units are
parallel on genuine positive-width original compact source collars. -/
def ReducedFramedReference (H : ReducedLineGeometry E R)
    (F : ReducedBoundaryFraming E H) (b : ReducedConnection E H) : Prop := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := H.fiberBundle
  letI := H.realBundle
  exact ReducedCompatible E H b ∧ ∃ r : ℝ,0 < r ∧
    (∀ p : Circle × CollarTime (globalCollarWidth d),p.2.val < r →
      Completion.surfaceCore d (restrictedOuterSourceCollar d p) ∈ F.outer.baseSet ∧
      b (fun q => F.outer.symmL ℂ q 1)
        (Completion.surfaceCore d (restrictedOuterSourceCollar d p)) = 0) ∧
    (∀ p : Circle × CollarTime (globalCollarWidth d),p.2.val < r →
      Completion.surfaceCore d (restrictedInnerSourceCollar d p) ∈ F.inner.baseSet ∧
      b (fun q => F.inner.symmL ℂ q 1)
        (Completion.surfaceCore d (restrictedInnerSourceCollar d p)) = 0)

/-- Construction of same-bundle/same-reduction characteristic references.
The singular A and its generally nonzero end connections are separate. -/
def CharacteristicReferenceExistenceGoal (R : NormalReduction E) : Prop :=
  ReductionEndCondition E R →
  ∃ (H : ReducedLineGeometry E R) (F : ReducedBoundaryFraming E H)
    (B : AmbientConnection E) (b : ReducedConnection E H),
    AmbientFramedReference E B ∧ ReducedFramedReference E H F b

/-- Integrality belongs in the theorem OUTPUT and binds the integers to actual
relative curvature integrals. No target kappa/index expression defines them. -/
def CharacteristicIntegralityGoal (R : NormalReduction E) : Prop :=
  ∀ (H : ReducedLineGeometry E R) (F : ReducedBoundaryFraming E H)
    (B : AmbientConnection E) (b : ReducedConnection E H),
    ReductionEndCondition E R → AmbientFramedReference E B →
    ReducedFramedReference E H F b → KIntegrable E B ∧ LIntegrable E H b ∧
      ∃ k l : ℤ,ambientRealK E B = (k : ℝ) ∧ surfaceRealL E H b = (l : ℝ)

/-- Same actual bundle/reduction/relative end frames, with no dependence on which
compatible native reference connection realizes their characteristic values. -/
def CharacteristicIndependenceGoal (R : NormalReduction E) : Prop :=
  ∀ (H1 H2 : ReducedLineGeometry E R)
    (F1 : ReducedBoundaryFraming E H1) (F2 : ReducedBoundaryFraming E H2)
    (B1 B2 : AmbientConnection E)
    (b1 : ReducedConnection E H1) (b2 : ReducedConnection E H2),
    ReductionEndCondition E R → AmbientFramedReference E B1 → AmbientFramedReference E B2 →
    ReducedFramedReference E H1 F1 b1 → ReducedFramedReference E H2 F2 b2 →
    KIntegrable E B1 → KIntegrable E B2 → LIntegrable E H1 b1 → LIntegrable E H2 b2 →
      ambientRealK E B1 = ambientRealK E B2 ∧ surfaceRealL E H1 b1 = surfaceRealL E H2 b2

end KnotHolonomy.FullContracts20261013.ASDCharacteristicNumbers
