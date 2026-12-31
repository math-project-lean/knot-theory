import KnotHolonomy.FullContracts20261013.ASDGeometry
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import Mathlib.Topology.VectorBundle.Constructions
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
Actual arbitrary completed Hermitian line and rank-two bundles on the fixed
cylindrical completion. The actual integer compact bridge lives separately in
ASDSectorModels, so general configuration types do not import its proof closure.

The bundle carriers contain only genuine geometric data. No ASD solution, Fredholm result, energy formula, monopole
number, orientation sign or count is a field. The split fiber is literally a line
and its continuous complex dual. Native covariant derivatives below satisfy real
Leibniz; unitary/determinant preservation and ASD are separate actual equations.
-/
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

/-- A genuine Hermitian line bundle with the original fiber and total topologies.
The smooth bundle fields describe geometric data, never analysis conclusions. -/
structure NativeHermitianLine (M : Type) [TopologicalSpace M]
    [ChartedSpace (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) M] where
  Fiber : M → Type u
  [normedFiber : ∀ q, NormedAddCommGroup (Fiber q)]
  [hermitianFiber : ∀ q, InnerProductSpace ℂ (Fiber q)]
  [realNormedFiber : ∀ q, NormedSpace ℝ (Fiber q)]
  [scalarTower : ∀ q, IsScalarTower ℝ ℂ (Fiber q)]
  [totalTopology : TopologicalSpace (TotalSpace ℂ Fiber)]
  [fiberBundle : FiberBundle ℂ Fiber]
  [complexVectorBundle : VectorBundle ℂ ℂ Fiber]
  [realVectorBundle : VectorBundle ℝ ℂ Fiber]
  [smoothVectorBundle : ContMDiffVectorBundle ∞ ℂ Fiber (𝓡 4)]
  normSquare_smooth : ContMDiff ((𝓡 4).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞
    (fun p : TotalSpace ℂ Fiber => ‖p.snd‖ ^ 2)

attribute [instance] NativeHermitianLine.normedFiber NativeHermitianLine.hermitianFiber
  NativeHermitianLine.realNormedFiber NativeHermitianLine.scalarTower
  NativeHermitianLine.totalTopology NativeHermitianLine.fiberBundle
  NativeHermitianLine.complexVectorBundle NativeHermitianLine.realVectorBundle
  NativeHermitianLine.smoothVectorBundle

abbrev DualModel := ℂ →L[ℂ] ℂ
abbrev SplitModel := ℂ × DualModel

namespace NativeHermitianLine
variable {M : Type} [TopologicalSpace M] [ChartedSpace (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) M]

/-- The actual complex dual, not another arbitrarily supplied line. -/
abbrev DualFiber (L : NativeHermitianLine.{u} M) (q : M) := L.Fiber q →L[ℂ] ℂ
abbrev SplitFiber (L : NativeHermitianLine.{u} M) := L.Fiber ×ᵇ L.DualFiber

/-- Canonical Hom topology on the genuine continuous dual. -/
instance dualTotalTopology (L : NativeHermitianLine.{u} M) :
    TopologicalSpace (TotalSpace DualModel L.DualFiber) :=
  Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace
    (RingHom.id ℂ) ℂ L.Fiber ℂ (Bundle.Trivial M ℂ)

/-- Canonical product topology, with the actual line/dual models explicit. -/
instance splitTotalTopology (L : NativeHermitianLine.{u} M) :
    TopologicalSpace (TotalSpace SplitModel L.SplitFiber) :=
  FiberBundle.Prod.topologicalSpace ℂ L.Fiber DualModel L.DualFiber

instance dualFiberBundle (L : NativeHermitianLine.{u} M) :
    FiberBundle DualModel L.DualFiber :=
  Bundle.ContinuousLinearMap.fiberBundle
    (RingHom.id ℂ) ℂ L.Fiber ℂ (Bundle.Trivial M ℂ)

instance splitFiberBundle (L : NativeHermitianLine.{u} M) :
    FiberBundle SplitModel L.SplitFiber :=
  FiberBundle.prod ℂ L.Fiber DualModel L.DualFiber

/-- Evaluation is the canonical dual pairing on the genuine fibers. -/
def evaluation (L : NativeHermitianLine.{u} M) (q : M)
    (f : L.DualFiber q) (v : L.Fiber q) : ℂ := f v

/-- Smooth real regularity of the predetermined complex dual/product bundle.
These are geometric construction obligations; their total topology is the
canonical Hom/product topology, and cannot be replaced by a supplied topology. -/
structure SplitRegularity (L : NativeHermitianLine.{u} M) where
  realBundle : VectorBundle ℝ SplitModel L.SplitFiber
  smoothBundle : letI := realBundle
    ContMDiffVectorBundle ∞ SplitModel L.SplitFiber (𝓡 4)

/-- Completeness comes from the actual finite-dimensional model fiber. -/
instance completeFiber (L : NativeHermitianLine.{u} M) (q : M) :
    CompleteSpace (L.Fiber q) :=
  VectorBundle.completeSpace ℂ ℂ L.Fiber q

/-- The dual Hermitian form transported by the conjugate-linear Riesz isometry.
The reversed arguments retain the convention conjugate-linear in the first slot. -/
def dualHermitian (L : NativeHermitianLine.{u} M) (q : M)
    (f g : L.DualFiber q) : ℂ :=
  inner ℂ ((InnerProductSpace.toDual ℂ (L.Fiber q)).symm g)
    ((InnerProductSpace.toDual ℂ (L.Fiber q)).symm f)

/-- The actual direct-sum Hermitian form, with its dual summand determined by L. -/
def splitHermitian (L : NativeHermitianLine.{u} M) (q : M)
    (v w : L.SplitFiber q) : ℂ :=
  inner ℂ v.1 w.1 + L.dualHermitian q v.2 w.2

/-- Canonical determinant trivialization of a line plus its actual complex dual. -/
def splitDeterminant (L : NativeHermitianLine.{u} M) (q : M)
    (v w : L.SplitFiber q) : ℂ :=
  w.2 v.1 - v.2 w.1

end NativeHermitianLine

variable {K : Representative}

/-- Arbitrary actual completed framed Hermitian line data. No integer label or
compact classification witness is part of this carrier. -/
structure FramedLineData (M : Type) [TopologicalSpace M]
    [ChartedSpace (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) M]
    (outerEnd innerEnd : UnitS3 × Completion.EndTime → M) where
  line : NativeHermitianLine.{u} M
  splitRegularity : line.SplitRegularity
  outer : Trivialization ℂ (TotalSpace.proj : TotalSpace ℂ line.Fiber → M)
  inner : Trivialization ℂ (TotalSpace.proj : TotalSpace ℂ line.Fiber → M)
  [outerLinear : outer.IsLinear ℂ]
  [innerLinear : inner.IsLinear ℂ]
  [outerAtlas : MemTrivializationAtlas outer]
  [innerAtlas : MemTrivializationAtlas inner]
  outer_end : range outerEnd ⊆ outer.baseSet
  inner_end : range innerEnd ⊆ inner.baseSet
  outer_unit : ∀ p : UnitS3 × Completion.EndTime, ‖outer.symmL ℂ (outerEnd p) 1‖ = 1
  inner_unit : ∀ p : UnitS3 × Completion.EndTime, ‖inner.symmL ℂ (innerEnd p) 1‖ = 1

attribute [instance] FramedLineData.outerLinear FramedLineData.innerLinear
  FramedLineData.outerAtlas FramedLineData.innerAtlas

/-- All actual framed completed lines, before integer classification. -/
def FramedLine (d : ImmersedDisk K) (G : Completion.Geometry d) : Type (u + 1) :=
  letI := G.ambientCharts
  FramedLineData (Completion.Ambient d) (Completion.outerEnd d) (Completion.innerEndMap d)

namespace FramedLine
variable {d : ImmersedDisk K} {G : Completion.Geometry d}

abbrev Fiber (L : FramedLine.{u} d G) :=
  letI := G.ambientCharts
  L.line.Fiber
abbrev DualFiber (L : FramedLine.{u} d G) :=
  letI := G.ambientCharts
  L.line.DualFiber
abbrev AmbientSplitFiber (L : FramedLine.{u} d G) :=
  letI := G.ambientCharts
  L.line.SplitFiber

def complementInclusion (G : Completion.Geometry d) :
    C(ASDGeometry.Complement G, Completion.Ambient d) :=
  ⟨Subtype.val, continuous_subtype_val⟩

abbrev SplitFiber (L : FramedLine.{u} d G) :=
  ((complementInclusion G : ASDGeometry.Complement G → Completion.Ambient d) *ᵖ
    L.AmbientSplitFiber)

/-- Exact product norm and scalar structures restricted from line plus dual. -/
instance splitNormedFiber (L : FramedLine.{u} d G) (q : ASDGeometry.Complement G) :
    NormedAddCommGroup (L.SplitFiber q) := by
  letI := G.ambientCharts
  change NormedAddCommGroup (L.line.Fiber q.val × L.line.DualFiber q.val)
  infer_instance

instance splitRealNormedFiber (L : FramedLine.{u} d G) (q : ASDGeometry.Complement G) :
    NormedSpace ℝ (L.SplitFiber q) := by
  letI := G.ambientCharts
  change NormedSpace ℝ (L.line.Fiber q.val × L.line.DualFiber q.val)
  infer_instance

instance splitComplexNormedFiber (L : FramedLine.{u} d G) (q : ASDGeometry.Complement G) :
    NormedSpace ℂ (L.SplitFiber q) := by
  letI := G.ambientCharts
  change NormedSpace ℂ (L.line.Fiber q.val × L.line.DualFiber q.val)
  infer_instance

/-- Canonical pullback bundle along the actual continuous open inclusion. -/
instance splitFiberBundle (L : FramedLine.{u} d G) : FiberBundle SplitModel L.SplitFiber := by
  letI := G.ambientCharts
  letI := L.line.normedFiber
  letI := L.line.fiberBundle
  letI := L.line.splitFiberBundle
  exact FiberBundle.pullback (F := SplitModel) (E := L.AmbientSplitFiber)
    (complementInclusion G)

def SplitHermitian (L : FramedLine.{u} d G) (q : ASDGeometry.Complement G)
    (v w : L.SplitFiber q) : ℂ := by
  letI := G.ambientCharts
  exact L.line.splitHermitian q.val v w

def SplitDeterminant (L : FramedLine.{u} d G) (q : ASDGeometry.Complement G)
    (v w : L.SplitFiber q) : ℂ := by
  letI := G.ambientCharts
  exact L.line.splitDeterminant q.val v w

abbrev NativeConnection (L : FramedLine.{u} d G) : Type _ := by
  letI := G.ambientCharts
  letI := L.line.normedFiber
  letI := L.line.fiberBundle
  letI := L.line.splitFiberBundle
  letI := L.splitRegularity.realBundle
  exact CovariantDerivative (𝓡 4) SplitModel L.SplitFiber

def SmoothConnection (L : FramedLine.{u} d G) : Type _ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := L.line.normedFiber
  letI := L.line.fiberBundle
  letI := L.line.splitFiberBundle
  letI := L.splitRegularity.realBundle
  letI := L.splitRegularity.smoothBundle
  exact { cov : CovariantDerivative (𝓡 4) SplitModel L.SplitFiber //
    CovariantDerivative.ContMDiffCovariantDerivative cov ∞ }

end FramedLine

/-- The full SU(2) geometry uses arbitrary rank-two bundles, not only split ones. -/
abbrev SU2Model := EuclideanSpace ℂ (Fin 2)

/-- An arbitrary genuine Hermitian rank-two bundle with a normalized smooth
complex determinant trivialization. No splitting, connection or moduli theorem
is included in these ordinary geometric bundle data. -/
structure NativeSU2Bundle (M : Type) [TopologicalSpace M]
    [ChartedSpace (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) M] where
  Fiber : M → Type u
  [normedFiber : ∀ q, NormedAddCommGroup (Fiber q)]
  [hermitianFiber : ∀ q, InnerProductSpace ℂ (Fiber q)]
  [realNormedFiber : ∀ q, NormedSpace ℝ (Fiber q)]
  [scalarTower : ∀ q, IsScalarTower ℝ ℂ (Fiber q)]
  [totalTopology : TopologicalSpace (TotalSpace SU2Model Fiber)]
  [fiberBundle : FiberBundle SU2Model Fiber]
  [complexVectorBundle : VectorBundle ℂ SU2Model Fiber]
  [realVectorBundle : VectorBundle ℝ SU2Model Fiber]
  [smoothVectorBundle : ContMDiffVectorBundle ∞ SU2Model Fiber (𝓡 4)]
  normSquare_smooth : ContMDiff ((𝓡 4).prod 𝓘(ℝ, SU2Model)) 𝓘(ℝ, ℝ) ∞
    (fun p : TotalSpace SU2Model Fiber => ‖p.snd‖ ^ 2)
  determinant : ∀ q : M, Fiber q [⋀^Fin 2]→L[ℂ] ℂ
  determinant_nonzero : ∀ q, determinant q ≠ 0
  determinant_normalized : ∀ (q : M) (v w : Fiber q),
    ‖determinant q ![v, w]‖ ^ 2 = ‖v‖ ^ 2 * ‖w‖ ^ 2 - ‖inner ℂ v w‖ ^ 2
  determinant_smooth : ∀ (σ τ : ∀ q, Fiber q),
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun q => (⟨q, σ q⟩ : TotalSpace SU2Model Fiber)) →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun q => (⟨q, τ q⟩ : TotalSpace SU2Model Fiber)) →
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun q => determinant q ![σ q, τ q])

attribute [instance] NativeSU2Bundle.normedFiber NativeSU2Bundle.hermitianFiber
  NativeSU2Bundle.realNormedFiber NativeSU2Bundle.scalarTower
  NativeSU2Bundle.totalTopology NativeSU2Bundle.fiberBundle
  NativeSU2Bundle.complexVectorBundle NativeSU2Bundle.realVectorBundle
  NativeSU2Bundle.smoothVectorBundle

/-- Genuine full end framings on an arbitrary rank-two bundle. An integer tuple
or a reducible splitting is deliberately not part of this carrier. -/
structure FramedSU2BundleData (M : Type) [TopologicalSpace M]
    [ChartedSpace (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) M]
    (outerEnd innerEnd : UnitS3 × Completion.EndTime → M) where
  bundle : NativeSU2Bundle.{u} M
  outer : Trivialization SU2Model (TotalSpace.proj : TotalSpace SU2Model bundle.Fiber → M)
  inner : Trivialization SU2Model (TotalSpace.proj : TotalSpace SU2Model bundle.Fiber → M)
  [outerLinear : outer.IsLinear ℂ]
  [innerLinear : inner.IsLinear ℂ]
  [outerAtlas : MemTrivializationAtlas outer]
  [innerAtlas : MemTrivializationAtlas inner]
  outer_end : range outerEnd ⊆ outer.baseSet
  inner_end : range innerEnd ⊆ inner.baseSet
  outer_unitary : ∀ (p : UnitS3 × Completion.EndTime) (v w : SU2Model),
    Inner.inner ℂ (outer.symmL ℂ (outerEnd p) v) (outer.symmL ℂ (outerEnd p) w) = Inner.inner ℂ v w
  inner_unitary : ∀ (p : UnitS3 × Completion.EndTime) (v w : SU2Model),
    Inner.inner ℂ (inner.symmL ℂ (innerEnd p) v) (inner.symmL ℂ (innerEnd p) w) = Inner.inner ℂ v w
  outer_determinant : ∀ (p : UnitS3 × Completion.EndTime) (v w : SU2Model),
    bundle.determinant (outerEnd p) ![outer.symmL ℂ (outerEnd p) v,
      outer.symmL ℂ (outerEnd p) w] = v 0 * w 1 - v 1 * w 0
  inner_determinant : ∀ (p : UnitS3 × Completion.EndTime) (v w : SU2Model),
    bundle.determinant (innerEnd p) ![inner.symmL ℂ (innerEnd p) v,
      inner.symmL ℂ (innerEnd p) w] = v 0 * w 1 - v 1 * w 0

attribute [instance] FramedSU2BundleData.outerLinear FramedSU2BundleData.innerLinear
  FramedSU2BundleData.outerAtlas FramedSU2BundleData.innerAtlas

/-- The full fixed-base rank-two bundle carrier, including potentially nonsplit
bundles needed for irreducible ASD moduli. -/
def FramedSU2Bundle (d : ImmersedDisk K) (G : Completion.Geometry d) : Type (u + 1) :=
  letI := G.ambientCharts
  FramedSU2BundleData (Completion.Ambient d) (Completion.outerEnd d)
    (Completion.innerEndMap d)

namespace FramedSU2Bundle
variable {d : ImmersedDisk K} {G : Completion.Geometry d}

abbrev AmbientFiber (E : FramedSU2Bundle.{u} d G) :=
  letI := G.ambientCharts
  E.bundle.Fiber

/-- The original ambient fiber dictionaries, without changing any structure. -/
instance ambientNormedFiber (E : FramedSU2Bundle.{u} d G) (q : Completion.Ambient d) :
    NormedAddCommGroup (E.AmbientFiber q) := by
  letI := G.ambientCharts
  exact E.bundle.normedFiber q

instance ambientHermitianFiber (E : FramedSU2Bundle.{u} d G) (q : Completion.Ambient d) :
    InnerProductSpace ℂ (E.AmbientFiber q) := by
  letI := G.ambientCharts
  exact E.bundle.hermitianFiber q

instance ambientRealNormedFiber (E : FramedSU2Bundle.{u} d G) (q : Completion.Ambient d) :
    NormedSpace ℝ (E.AmbientFiber q) := by
  letI := G.ambientCharts
  exact E.bundle.realNormedFiber q

instance ambientScalarTower (E : FramedSU2Bundle.{u} d G) (q : Completion.Ambient d) :
    IsScalarTower ℝ ℂ (E.AmbientFiber q) := by
  letI := G.ambientCharts
  exact E.bundle.scalarTower q
abbrev Fiber (E : FramedSU2Bundle.{u} d G) :=
  ((FramedLine.complementInclusion G : ASDGeometry.Complement G → Completion.Ambient d) *ᵖ
    E.AmbientFiber)

/-- Exact inherited fiber dictionaries on the fixed open complement. -/
instance normedFiber (E : FramedSU2Bundle.{u} d G) (q : ASDGeometry.Complement G) :
    NormedAddCommGroup (E.Fiber q) := by
  letI := G.ambientCharts
  exact E.bundle.normedFiber q.val

instance hermitianFiber (E : FramedSU2Bundle.{u} d G) (q : ASDGeometry.Complement G) :
    InnerProductSpace ℂ (E.Fiber q) := by
  letI := G.ambientCharts
  exact E.bundle.hermitianFiber q.val

instance realNormedFiber (E : FramedSU2Bundle.{u} d G) (q : ASDGeometry.Complement G) :
    NormedSpace ℝ (E.Fiber q) := by
  letI := G.ambientCharts
  exact E.bundle.realNormedFiber q.val

instance scalarTower (E : FramedSU2Bundle.{u} d G) (q : ASDGeometry.Complement G) :
    IsScalarTower ℝ ℂ (E.Fiber q) := by
  letI := G.ambientCharts
  exact E.bundle.scalarTower q.val

/-- Canonical restricted bundle instances, exposed for downstream operators. -/
instance fiberBundle (E : FramedSU2Bundle.{u} d G) : FiberBundle SU2Model E.Fiber := by
  letI := G.ambientCharts
  letI := E.bundle.normedFiber
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  exact FiberBundle.pullback (F := SU2Model) (E := E.AmbientFiber)
    (FramedLine.complementInclusion G)

instance realVectorBundle (E : FramedSU2Bundle.{u} d G) :
    VectorBundle ℝ SU2Model E.Fiber := by
  letI := G.ambientCharts
  letI := E.bundle.normedFiber
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.realVectorBundle
  exact VectorBundle.pullback ℝ (F := SU2Model) (E := E.AmbientFiber)
    (FramedLine.complementInclusion G)

instance complexVectorBundle (E : FramedSU2Bundle.{u} d G) :
    VectorBundle ℂ SU2Model E.Fiber := by
  letI := G.ambientCharts
  letI := E.bundle.normedFiber
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  exact VectorBundle.pullback ℂ (F := SU2Model) (E := E.AmbientFiber)
    (FramedLine.complementInclusion G)

def Hermitian (E : FramedSU2Bundle.{u} d G) (q : ASDGeometry.Complement G)
    (v w : E.Fiber q) : ℂ := inner ℂ v w

def Determinant (E : FramedSU2Bundle.{u} d G) (q : ASDGeometry.Complement G)
    (v w : E.Fiber q) : ℂ := by
  letI := G.ambientCharts
  exact E.bundle.determinant q.val ![v, w]

abbrev NativeConnection (E : FramedSU2Bundle.{u} d G) : Type _ := by
  letI := G.ambientCharts
  exact CovariantDerivative (𝓡 4) SU2Model E.Fiber

def SmoothConnection (E : FramedSU2Bundle.{u} d G) : Type _ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact { cov : CovariantDerivative (𝓡 4) SU2Model E.Fiber //
    CovariantDerivative.ContMDiffCovariantDerivative cov ∞ }

end FramedSU2Bundle

/-- Genuine representation of a full rank-two bundle by a line and its dual.
The fiber maps and their two smooth total maps are required mathematical output;
a free bijection of labels cannot inhabit this type. -/
def SplitBundleIso {d : ImmersedDisk K} (G : Completion.Geometry d)
    (L : FramedLine.{u} d G) (E : FramedSU2Bundle.{u} d G) : Type _ := by
  letI := G.ambientCharts
  letI := L.line.normedFiber
  letI := L.line.fiberBundle
  letI := L.line.splitFiberBundle
  letI := L.splitRegularity.realBundle
  letI := L.splitRegularity.smoothBundle
  letI := E.bundle.normedFiber
  letI := E.bundle.fiberBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  letI := E.bundle.totalTopology
  letI : ∀ q, TopologicalSpace (E.bundle.Fiber q) := fun q => inferInstance
  letI : ∀ q, TopologicalSpace (L.line.SplitFiber q) := fun q => inferInstance
  letI := FiberBundle.chartedSpace (B := Completion.Ambient d)
    (HB := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (F := SplitModel) (E := L.line.SplitFiber)
  letI := FiberBundle.chartedSpace (B := Completion.Ambient d)
    (HB := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (F := SU2Model) (E := E.bundle.Fiber)
  exact { e : ∀ q : Completion.Ambient d, L.line.SplitFiber q ≃L[ℂ] E.bundle.Fiber q //
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, SplitModel)) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun p : TotalSpace SplitModel L.line.SplitFiber =>
        (⟨p.proj, e p.proj p.snd⟩ : TotalSpace SU2Model E.bundle.Fiber)) ∧
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ((𝓡 4).prod 𝓘(ℝ, SplitModel)) ∞
      (fun p : TotalSpace SU2Model E.bundle.Fiber =>
        (⟨p.proj, (e p.proj).symm p.snd⟩ : TotalSpace SplitModel L.line.SplitFiber)) ∧
    (∀ (q : Completion.Ambient d) (v w : L.line.SplitFiber q),
      inner ℂ (e q v) (e q w) = L.line.splitHermitian q v w) ∧
    (∀ (q : Completion.Ambient d) (v w : L.line.SplitFiber q),
      E.bundle.determinant q ![e q v, e q w] = L.line.splitDeterminant q v w) ∧
    (∀ (p : UnitS3 × Completion.EndTime) (v : SU2Model),
      e (Completion.outerEnd d p)
        (L.outer.symmL ℂ (Completion.outerEnd d p) (v 0),
          v 1 • L.outer.continuousLinearMapAt ℂ (Completion.outerEnd d p)) =
      E.outer.symmL ℂ (Completion.outerEnd d p) v) ∧
    (∀ (p : UnitS3 × Completion.EndTime) (v : SU2Model),
      e (Completion.innerEndMap d p)
        (L.inner.symmL ℂ (Completion.innerEndMap d p) (v 0),
          v 1 • L.inner.continuousLinearMapAt ℂ (Completion.innerEndMap d p)) =
      E.inner.symmL ℂ (Completion.innerEndMap d p) v) }

/-- A geometric adapter construction for split bundles; not a statement that
all rank-two bundles split, nor an ASD existence assertion. -/
def SplitBundleRealizationGoal : Prop :=
  ∀ (K : Representative) (d : ImmersedDisk K) (G : Completion.Geometry d)
    (L : FramedLine.{u} d G), ∃ E : FramedSU2Bundle.{u} d G, Nonempty (SplitBundleIso G L E)

end KnotHolonomy.FullContracts20261013.ASDSectors
