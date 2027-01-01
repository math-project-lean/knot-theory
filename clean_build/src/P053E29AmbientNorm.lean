import P053E29AuxiliaryNativeForms
import P053CompletionAmbient

/-! The actual original physical norm embeds isometrically in the raw
ordered native completion. The single finite-cover factor 1/n and all
exterior normalization factors 1/q! occur literally on both sides. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096
open Set Function MeasureTheory Manifold
open scoped ContDiff Topology Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap
open Geometry Geometry.GG26CanonicalFibre Geometry.GG26 Geometry.GG17
open GG41Original GG41Product P037OriginalFlat P037ActualNative
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open NativeFiniteJets NativeSobolevCompletion

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor) (hn : 0 < n)
  (G : GG41OriginalSelection x d n S hn anchor) (part : AuxiliaryComponent)
local notation "A" => atlas x d S hS anchor hn G part
local notation "V" => fibres x d S hS hAb anchor hn G part
local notation "C" => connection x d S hS hAb anchor hn G part
local notation "g" => metric x d S hS anchor hn G part
local notation "hC" => connection_coefficient_smooth x d S hS hAb anchor hn G part
local notation "hΓ" => connection_christoffel_smooth x d S hS hAb anchor hn G part
local notation "LC" => rawAtlas_liftComplete x d S hS anchor hn G part
local notation "hCov" => auxiliary_firstArrow x d S hS hAb anchor hn G part
local notation "μ" => nativeMeasure x d S hS anchor hn G part

local instance ambientNativeFinite : IsFiniteMeasureOnCompacts μ :=
  nativeMeasure_finiteOnCompacts x d S hS anchor hn G part

abbrev AmbientOrderedCore (q : ℕ) :=
  NativeCompactCore.Core A (fun i => NativeOrdered (A).dimension q (V i))
    (ordered x d S hS hAb anchor hn G part q).toNativeLinearTransport

def ambientOrderedForm (q m : ℕ) :
    PreInnerProductSpace.Core ℝ (AmbientOrderedCore x d S hS hAb anchor hn G part q) :=
  P053.PhysicalQuotientPairing.scalePullback
    ((n : ℝ≥0∞)⁻¹ * (Nat.factorial q : ℝ≥0∞)⁻¹)
    (P053.RawAtlasScalarDescent.globalFiniteJetPreInner
      (R := ordered x d S hS hAb anchor hn G part q) LC C g hC hΓ hCov m μ)
    LinearMap.id

theorem ambientOrderedForm_inner_readout (q m : ℕ)
    (a b : Core x d S hS hAb anchor D26 hn G part q) :
    (ambientOrderedForm x d S hS hAb anchor hn G part q m).inner
      (orderedReadout x d S hS hAb anchor D26 hn G part q a)
      (orderedReadout x d S hS hAb anchor D26 hn G part q b) =
    (auxiliaryUnweightedForm x d S hS hAb anchor D26 hn G part q m).inner a b := rfl

def physicalOrderedEmbedding (q m : ℕ) :
    completedCore (auxiliaryUnweightedForm x d S hS hAb anchor D26 hn G part q m) →L[ℝ]
      completedCore (ambientOrderedForm x d S hS hAb anchor hn G part q m) :=
  P053.CompletionAmbient.embedding
    (auxiliaryUnweightedForm x d S hS hAb anchor D26 hn G part q m)
    (ambientOrderedForm x d S hS hAb anchor hn G part q m)
    (orderedReadout x d S hS hAb anchor D26 hn G part q)

theorem physicalOrderedEmbedding_core (q m : ℕ)
    (a : Core x d S hS hAb anchor D26 hn G part q) :
    physicalOrderedEmbedding x d S hS hAb anchor D26 hn G part q m
      (coreInsertion (auxiliaryUnweightedForm x d S hS hAb anchor D26 hn G part q m) a) =
      coreInsertion (ambientOrderedForm x d S hS hAb anchor hn G part q m)
        (orderedReadout x d S hS hAb anchor D26 hn G part q a) :=
  P053.CompletionAmbient.embedding_core _ _ _
    (fun a => ambientOrderedForm_inner_readout x d S hS hAb anchor D26 hn G part q m a a) a

theorem physicalOrderedEmbedding_norm (q m : ℕ)
    (a : completedCore (auxiliaryUnweightedForm x d S hS hAb anchor D26 hn G part q m)) :
    ‖physicalOrderedEmbedding x d S hS hAb anchor D26 hn G part q m a‖ = ‖a‖ :=
  P053.CompletionAmbient.embedding_norm _ _ _
    (fun a => ambientOrderedForm_inner_readout x d S hS hAb anchor D26 hn G part q m a a) a

#print axioms ambientOrderedForm_inner_readout
#print axioms physicalOrderedEmbedding_core
#print axioms physicalOrderedEmbedding_norm
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap
