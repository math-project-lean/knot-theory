import KnotHolonomy.FullContracts20261013.ASDSectors
import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalTopologicalRelativeLineBundle
import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalIntegerSiteFrames

/-! The original integer compact-bundle bridge, separated from the arbitrary
rank-two configuration carrier. Existing declaration FQNs are preserved.
All existence/classification goals remain explicit unproved propositions. -/
noncomputable section
open Set Function Bundle Manifold Topology
open scoped Topology ContDiff Manifold Bundle BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
universe u
variable {K : Representative}

/-- The compact integer identification is additional OUTPUT on the same arbitrary
actual line. It is not assumed in the unclassified `FramedLine` carrier. -/
structure ExtendedLineSector (d : ImmersedDisk K) (M : Type)
    [TopologicalSpace M] [ChartedSpace (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) M]
    (core : C(GlobalBlowup d, M))
    (outerEnd innerEnd : UnitS3 × Completion.EndTime → M)
    (n : ActualDoublePoint d → ℤ) extends FramedLineData.{u} M outerEnd innerEnd where
  compactIso :
    letI : ∀ q : GlobalBlowup d,
        AddCommGroup (((core : GlobalBlowup d → M) *ᵖ line.Fiber) q) :=
      fun q => inferInstanceAs (AddCommGroup (line.Fiber (core q)))
    letI : ∀ q : GlobalBlowup d,
        Module ℂ (((core : GlobalBlowup d → M) *ᵖ line.Fiber) q) :=
      fun q => inferInstanceAs (Module ℂ (line.Fiber (core q)))
    letI : ∀ q : GlobalBlowup d,
        TopologicalSpace (((core : GlobalBlowup d → M) *ᵖ line.Fiber) q) :=
      fun q => inferInstanceAs (TopologicalSpace (line.Fiber (core q)))
    letI : TopologicalSpace (TotalSpace ℂ ((core : GlobalBlowup d → M) *ᵖ line.Fiber)) :=
      Pullback.TotalSpace.topologicalSpace ℂ line.Fiber (core : GlobalBlowup d → M)
    letI : FiberBundle ℂ ((core : GlobalBlowup d → M) *ᵖ line.Fiber) :=
      FiberBundle.pullback (F := ℂ) (E := line.Fiber) core
    letI : VectorBundle ℂ ℂ ((core : GlobalBlowup d → M) *ᵖ line.Fiber) :=
      VectorBundle.pullback ℂ (F := ℂ) (E := line.Fiber) core
    GlobalTopologicalLineBundleIso d
      ((core : GlobalBlowup d → M) *ᵖ line.Fiber) (GlobalIntegerSiteFiber d n)
  outer_compact_unit :
    letI : ∀ q : GlobalBlowup d,
        AddCommGroup (((core : GlobalBlowup d → M) *ᵖ line.Fiber) q) :=
      fun q => inferInstanceAs (AddCommGroup (line.Fiber (core q)))
    letI : ∀ q : GlobalBlowup d,
        Module ℂ (((core : GlobalBlowup d → M) *ᵖ line.Fiber) q) :=
      fun q => inferInstanceAs (Module ℂ (line.Fiber (core q)))
    letI : ∀ q : GlobalBlowup d,
        TopologicalSpace (((core : GlobalBlowup d → M) *ᵖ line.Fiber) q) :=
      fun q => inferInstanceAs (TopologicalSpace (line.Fiber (core q)))
    letI : TopologicalSpace (TotalSpace ℂ ((core : GlobalBlowup d → M) *ᵖ line.Fiber)) :=
      Pullback.TotalSpace.topologicalSpace ℂ line.Fiber (core : GlobalBlowup d → M)
    letI : FiberBundle ℂ ((core : GlobalBlowup d → M) *ᵖ line.Fiber) :=
      FiberBundle.pullback (F := ℂ) (E := line.Fiber) core
    letI : VectorBundle ℂ ℂ ((core : GlobalBlowup d → M) *ᵖ line.Fiber) :=
      VectorBundle.pullback ℂ (F := ℂ) (E := line.Fiber) core
    ∀ s : UnitS3,
    compactIso.fiberEquiv (globalOuterCollar d (s, globalCollarTimeZero d))
      (outer.symmL ℂ (core (globalOuterCollar d (s, globalCollarTimeZero d))) 1) =
        globalIntegerSiteUnitFrame d n (fun _ => none)
          (globalOuterCollar d (s, globalCollarTimeZero d))
  inner_compact_unit :
    letI : ∀ q : GlobalBlowup d,
        AddCommGroup (((core : GlobalBlowup d → M) *ᵖ line.Fiber) q) :=
      fun q => inferInstanceAs (AddCommGroup (line.Fiber (core q)))
    letI : ∀ q : GlobalBlowup d,
        Module ℂ (((core : GlobalBlowup d → M) *ᵖ line.Fiber) q) :=
      fun q => inferInstanceAs (Module ℂ (line.Fiber (core q)))
    letI : ∀ q : GlobalBlowup d,
        TopologicalSpace (((core : GlobalBlowup d → M) *ᵖ line.Fiber) q) :=
      fun q => inferInstanceAs (TopologicalSpace (line.Fiber (core q)))
    letI : TopologicalSpace (TotalSpace ℂ ((core : GlobalBlowup d → M) *ᵖ line.Fiber)) :=
      Pullback.TotalSpace.topologicalSpace ℂ line.Fiber (core : GlobalBlowup d → M)
    letI : FiberBundle ℂ ((core : GlobalBlowup d → M) *ᵖ line.Fiber) :=
      FiberBundle.pullback (F := ℂ) (E := line.Fiber) core
    letI : VectorBundle ℂ ℂ ((core : GlobalBlowup d → M) *ᵖ line.Fiber) :=
      VectorBundle.pullback ℂ (F := ℂ) (E := line.Fiber) core
    ∀ s : UnitS3,
    compactIso.fiberEquiv (globalInnerCollar d (s, globalCollarTimeZero d))
      (inner.symmL ℂ (core (globalInnerCollar d (s, globalCollarTimeZero d))) 1) =
        globalIntegerSiteUnitFrame d n (fun _ => none)
          (globalInnerCollar d (s, globalCollarTimeZero d))

/-- The canonical core map with its actual quotient continuity proof. -/
def compactInclusion (d : ImmersedDisk K) : C(GlobalBlowup d, Completion.Ambient d) :=
  ⟨Completion.ambientCore d, Completion.core_continuous (Completion.AmbientBoundary d)⟩


/-- A line on the exact completed ambient space and with the exact supplied atlas.
An inhabitant is an output to construct, not a label declared to be an instanton. -/
def LineSector (d : ImmersedDisk K) (G : Completion.Geometry d)
    (n : ActualDoublePoint d → ℤ) : Type (u + 1) :=
  letI := G.ambientCharts
  ExtendedLineSector d (Completion.Ambient d) (compactInclusion d)
    (Completion.outerEnd d) (Completion.innerEndMap d) n

/-- Outstanding extension of all recovered actual compact integer bundles,
including their original boundary unit sections, onto the fixed completion. -/
def SectorExtensionGoal : Prop :=
  ∀ (K : Representative) (d : ImmersedDisk K) (G : Completion.Geometry d)
    (n : ActualDoublePoint d → ℤ), Nonempty (LineSector.{u} d G n)


namespace LineSector
variable {d : ImmersedDisk K} {G : Completion.Geometry d}
variable {n : ActualDoublePoint d → ℤ}

def toFramedLine (L : LineSector.{u} d G n) : FramedLine.{u} d G := by
  letI := G.ambientCharts
  exact L.toFramedLineData

abbrev Fiber (L : LineSector.{u} d G n) :=
  letI := G.ambientCharts
  L.line.Fiber
abbrev DualFiber (L : LineSector.{u} d G n) :=
  letI := G.ambientCharts
  L.line.DualFiber
abbrev AmbientSplitFiber (L : LineSector.{u} d G n) :=
  letI := G.ambientCharts
  L.line.SplitFiber

/-- Actual inclusion of the open surface complement into the same ambient space. -/
def complementInclusion (G : Completion.Geometry d) :
    C(ASDGeometry.Complement G, Completion.Ambient d) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The split bundle on the actual complement, with canonical pullback topology. -/
abbrev SplitFiber (L : LineSector.{u} d G n) :=
  ((complementInclusion G : ASDGeometry.Complement G → Completion.Ambient d) *ᵖ
    L.AmbientSplitFiber)

instance splitNormedFiber (L : LineSector.{u} d G n) (q : ASDGeometry.Complement G) :
    NormedAddCommGroup (L.SplitFiber q) :=
  FramedLine.splitNormedFiber L.toFramedLine q

instance splitRealNormedFiber (L : LineSector.{u} d G n) (q : ASDGeometry.Complement G) :
    NormedSpace ℝ (L.SplitFiber q) :=
  FramedLine.splitRealNormedFiber L.toFramedLine q

instance splitComplexNormedFiber (L : LineSector.{u} d G n) (q : ASDGeometry.Complement G) :
    NormedSpace ℂ (L.SplitFiber q) :=
  FramedLine.splitComplexNormedFiber L.toFramedLine q

instance splitFiberBundle (L : LineSector.{u} d G n) : FiberBundle SplitModel L.SplitFiber :=
  FramedLine.splitFiberBundle L.toFramedLine

/-- The literal restriction of the Riesz-induced split Hermitian form. -/
def SplitHermitian (L : LineSector.{u} d G n) (q : ASDGeometry.Complement G)
    (v w : L.SplitFiber q) : ℂ := by
  letI := G.ambientCharts
  exact L.line.splitHermitian q.val v w

/-- The literal evaluation determinant on the same split fiber. -/
def SplitDeterminant (L : LineSector.{u} d G n) (q : ASDGeometry.Complement G)
    (v w : L.SplitFiber q) : ℂ := by
  letI := G.ambientCharts
  exact L.line.splitDeterminant q.val v w

/-- Native covariant derivatives on the genuine nontrivial split bundle.
This is a carrier only; no connection existence or regularity is asserted. -/
abbrev NativeConnection (L : LineSector.{u} d G n) : Type _ := by
  letI := G.ambientCharts
  letI := L.line.normedFiber
  letI := L.line.fiberBundle
  letI := L.line.splitFiberBundle
  letI := L.splitRegularity.realBundle
  exact CovariantDerivative (𝓡 4) SplitModel L.SplitFiber

/-- Smooth native connections. Unitarity, determinant-one preservation,
singular asymptotics and ASD must still be expressed as actual equations. -/
def SmoothConnection (L : LineSector.{u} d G n) : Type _ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := L.line.normedFiber
  letI := L.line.fiberBundle
  letI := L.line.splitFiberBundle
  letI := L.splitRegularity.realBundle
  letI := L.splitRegularity.smoothBundle
  exact { cov : CovariantDerivative (𝓡 4) SplitModel L.SplitFiber //
    CovariantDerivative.ContMDiffCovariantDerivative cov ∞ }

end LineSector

/-- Whole-carrier classification is an output about EVERY originally supplied
framed completed line, not a tautology about an integer-labelled input family. -/
def CompletedClassificationGoal : Prop :=
  ∀ (K : Representative) (d : ImmersedDisk K) (G : Completion.Geometry d)
    (L : FramedLine.{u} d G), ∃! n : ActualDoublePoint d → ℤ,
      ∃ S : LineSector.{u} d G n, S.toFramedLine = L


/-- Expected numerical expressions are explicitly separate from actual functionals. -/
abbrev IntegerClass (d : ImmersedDisk K) := ActualDoublePoint d → ℤ

def ExpectedEnergy (d : ImmersedDisk K) (omega : ℝ) (n : IntegerClass d) : ℝ := by
  classical
  exact ∑ y : ActualDoublePoint d,
    if y.val ∈ positiveDoubleImages d.map then ((n y : ℝ) - 2 * omega) ^ 2
    else (n y : ℝ) ^ 2

def ExpectedMonopole (d : ImmersedDisk K) (n : IntegerClass d) : ℤ := by
  classical
  exact -4 * ∑ y : ActualDoublePoint d,
    if y.val ∈ positiveDoubleImages d.map then n y else 0

def ExpectedIndex (d : ImmersedDisk K) (n : IntegerClass d) : ℤ := by
  classical
  exact 1 + 8 * ∑ y : ActualDoublePoint d,
    if y.val ∈ positiveDoubleImages d.map then n y * (n y - 1) else (n y) ^ 2


end KnotHolonomy.FullContracts20261013.ASDSectors
