import P037GlobalSignedCore
import P053E28NativeReconstruction
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.PhysicalPositiveCore

/-! Scalar multiplication on the original global signed compact core.
Only chart smoothness and invariance of the given scalar are used; the
compact support remains the support of the original core section. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalFlat
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open P037NativeAtlas I17FlatCapCoreInternal
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism

universe u v w r
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor)
  {M : Type v} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type r} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {m : ℕ} {ι : Type v}
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (covers : ∀ p : M, ∃ i, p ∈ (C i).source)
  (base : ZMod n → Diffeomorph I I M M ∞)

def atlasScalarMultiplication (φ : M → ℝ)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (fun z => φ ((C i).symm z)) (C i).target) (q : ℕ) :
    (AtlasCore x d S hS hAb anchor I C covers q) →ₗ[ℝ]
      AtlasCore x d S hS hAb anchor I C covers q :=
  P053E28.nativeScalar (ofDiffeomorphicCover I C covers)
    (fun i => NativeAlternating m q
      (nativeFibres x d S hS hAb anchor (ofDiffeomorphicCover I C covers) i))
    (nativeAlternating x d S hS hAb anchor (ofDiffeomorphicCover I C covers) q).toNativeLinearTransport φ hφ

theorem atlasScalarMultiplication_globalSigned (φ : M → ℝ)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (fun z => φ ((C i).symm z)) (C i).target)
    (hφdeck : ∀ (k : ZMod n) p, φ (base k p) = φ p) (q : ℕ)
    (s : AtlasCore x d S hS hAb anchor I C covers q)
    (hs : GlobalSignedCompatible x d S hS hAb anchor D26 I C covers base q s) :
    GlobalSignedCompatible x d S hS hAb anchor D26 I C covers base q
      (atlasScalarMultiplication x d S hS hAb anchor I C covers φ hφ q s) := by
  intro k i j z hz
  apply ContinuousAlternatingMap.ext
  intro v
  have hφeq : φ ((C j).symm (globalDeckChange I C base k i j z)) =
      φ ((C i).symm z) := by
    change φ ((C j).symm ((C j) (base k ((C i).symm z)))) = _
    have hj : base k ((C i).symm z) ∈ (C j).source := hz.2
    exact (congrArg φ ((C j).left_inv hj)).trans (hφdeck k _)
  change φ ((C j).symm (globalDeckChange I C base k i j z)) •
      s.val j (globalDeckChange I C base k i j z)
        (fun a => fderiv ℝ (globalDeckChange I C base k i j) z (v a)) =
    signedTransport x d S hS hAb anchor D26 k
      (φ ((C i).symm z) • s.val i z v)
  rw [hφeq,map_smul]
  exact congrArg (fun a => φ ((C i).symm z) • a)
    (globalSigned_all_slots x d S hS hAb anchor D26 I C covers base q s hs k i j z hz v)

def physicalScalarMultiplication (φ : M → ℝ)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (fun z => φ ((C i).symm z)) (C i).target)
    (hφdeck : ∀ (k : ZMod n) p, φ (base k p) = φ p) (q : ℕ) :
    (physicalCore x d S hS hAb anchor D26 I C covers base q) →ₗ[ℝ]
      physicalCore x d S hS hAb anchor D26 I C covers base q where
  toFun s := ⟨atlasScalarMultiplication x d S hS hAb anchor I C covers φ hφ q s.val,
    atlasScalarMultiplication_globalSigned x d S hS hAb anchor D26 I C covers base
      φ hφ hφdeck q s.val s.property⟩
  map_add' s t := Subtype.ext
    (map_add (atlasScalarMultiplication x d S hS hAb anchor I C covers φ hφ q) s.val t.val)
  map_smul' c s := Subtype.ext
    (map_smul (atlasScalarMultiplication x d S hS hAb anchor I C covers φ hφ q) c s.val)

theorem physicalScalarMultiplication_read (φ : M → ℝ)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (fun z => φ ((C i).symm z)) (C i).target)
    (hφdeck : ∀ (k : ZMod n) p, φ (base k p) = φ p) (q : ℕ)
    (s : physicalCore x d S hS hAb anchor D26 I C covers base q) (i : ι) (z : NativeE m) :
    (physicalScalarMultiplication x d S hS hAb anchor D26 I C covers base φ hφ hφdeck q s).val.val i z =
      φ ((C i).symm z) • s.val.val i z := rfl

#print axioms P053E28.nativeScalar
#print atlasScalarMultiplication
#print axioms atlasScalarMultiplication
#print axioms physicalScalarMultiplication
#print axioms physicalScalarMultiplication_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalFlat
