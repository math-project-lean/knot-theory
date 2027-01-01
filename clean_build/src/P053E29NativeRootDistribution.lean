import P053E29NativeSourceDistribution
import P053E29ActualRootI13
import P053RawOrderedDistribution

/-! Original full de Rham root distributions in every exterior degree.
The Cartan-zero and global signed core, actual physical norm, original
positive weight and independent de Rham/ASD input rates are unchanged. -/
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
open NativeSobolevCompletion NativeFiniteJets NativePositiveWeights NativePhysicalWeakAction
open NativeCompactTestStages

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor) (hn : 0 < n)
  (G : GG41OriginalSelection x d n S hn anchor) (part : AuxiliaryComponent) (q : ℕ)
local notation "A" => atlas x d S hS anchor hn G part
local notation "V" => fibres x d S hS hAb anchor hn G part
local notation "C" => connection x d S hS hAb anchor hn G part
local notation "g" => metric x d S hS anchor hn G part
local notation "hC" => connection_coefficient_smooth x d S hS hAb anchor hn G part
local notation "hΓ" => connection_christoffel_smooth x d S hS hAb anchor hn G part
local notation "LC" => rawAtlas_liftComplete x d S hS anchor hn G part
local notation "hCov" => auxiliary_firstArrow x d S hS hAb anchor hn G part
local notation "μ" => nativeMeasure x d S hS anchor hn G part
local notation "N" => actualPhysicalNorm x d S hS hAb anchor D26 hn G part q
local notation "F" => originalRootForm x d S hS hAb anchor D26 hn G part N
local notation "R" => ordered x d S hS hAb anchor hn G part q
local notation "B0" => ambientOrderedForm x d S hS hAb anchor hn G part q 0
local notation "D" => actualRootOrderMap x d S hS hAb anchor D26 hn G part q 0

local instance rootNativeFinite : IsFiniteMeasureOnCompacts μ :=
  nativeMeasure_finiteOnCompacts x d S hS anchor hn G part

def rootOrderedReadout : originalRootCore x d S hS hAb anchor D26 hn G part q →ₗ[ℝ]
    AmbientOrderedCore x d S hS hAb anchor hn G part q :=
  (orderedReadout x d S hS hAb anchor D26 hn G part q).comp
    (originalRootCore x d S hS hAb anchor D26 hn G part q).subtype
local notation "readout" => rootOrderedReadout x d S hS hAb anchor D26 hn G part q

def rootOrderedEmbedding (m : ℕ) : completedCore (F m) →L[ℝ]
    completedCore (ambientOrderedForm x d S hS hAb anchor hn G part q m) :=
  P053.CompletionAmbient.embedding (F m)
    (ambientOrderedForm x d S hS hAb anchor hn G part q m) readout

local notation "J" => rootOrderedEmbedding x d S hS hAb anchor D26 hn G part q 0

variable (φ : PhysicalCarrier x d part → ℝ) (hpos : ∀ p, 0 < φ p)
  (hφ : ∀ i, ContDiffOn ℝ ∞
    (fun z => φ (physicalProjection x d hn part ((atlas x d S hS anchor hn G part).projection i z)))
    ((atlas x d S hS anchor hn G part).domain i))
local notation "w" => auxiliaryBaseWeight x d S hS anchor hn G part φ hφ hpos
local notation "W" => rootScalarMultiplication x d S hS hAb anchor D26 hn G part q φ hφ
include hpos hφ

theorem rootOrderedReadout_weight (a : originalRootCore x d S hS hAb anchor D26 hn G part q) :
    readout (W a) = coreEquiv (R).toNativeLinearTransport w (readout a) :=
  orderedReadout_scalar_weight x d S hS hAb anchor D26 hn G part φ hpos hφ q a.val

/-- The degree-q physical root distribution, continuous in every original
compact coefficient jet stage. It uses the same 1/n and 1/q! and m→0. -/
def rootNativeDistribution (m : ℕ) (u : completedCore (F m)) :
    P053.RawOrderedDistribution.NativeDistributions R :=
  P053.RawOrderedDistribution.weightedDistribution R LC C g hC hΓ hCov μ
    ((n : ℝ≥0∞)⁻¹ * (Nat.factorial q : ℝ≥0∞)⁻¹) w (J (D m (Nat.zero_le m) u))

theorem rootNativeDistribution_value (m : ℕ) (u : completedCore (F m))
    (t : AmbientOrderedCore x d S hS hAb anchor hn G part q) :
    (rootNativeDistribution x d S hS hAb anchor D26 hn G part q φ hpos hφ m u).val t =
      inner ℝ (J (D m (Nat.zero_le m) u))
        (coreInsertion B0 (coreEquiv (R).toNativeLinearTransport w t)) := rfl

set_option maxHeartbeats 200000 in
theorem rootNativeDistribution_restriction (m : ℕ) (u : completedCore (F m))
    (b : originalRootCore x d S hS hAb anchor D26 hn G part q) :
    (rootNativeDistribution x d S hS hAb anchor D26 hn G part q φ hpos hφ m u).val (readout b) =
      (actualRootI13Output x d S hS hAb anchor D26 hn G part q
        (φ := φ) (hφ := hφ) (hpos := hpos)).realization m u b := by
  apply (rootNativeDistribution_value x d S hS hAb anchor D26 hn G part q φ hpos hφ m u (readout b)).trans
  change inner ℝ (J (D m (Nat.zero_le m) u))
      (coreInsertion B0 (coreEquiv (R).toNativeLinearTransport w (readout b))) =
    inner ℝ (D m (Nat.zero_le m) u) (coreInsertion (F 0) (W b))
  exact P053.CompletionPairingReadback.weighted_readback (F 0) B0 readout (fun _ => rfl)
    W (coreEquiv (R).toNativeLinearTransport w).toLinearMap
    (fun a => (rootOrderedReadout_weight x d S hS hAb anchor D26 hn G part q φ hpos hφ a).symm)
    (D m (Nat.zero_le m) u) b

theorem rootNativeDistribution_stage_continuous (m : ℕ) (u : completedCore (F m))
    (i : (A).Chart) (K : Set (A).Model) (hK : IsCompact K) (hU : K ⊆ (A).domain i) :
    letI := P053.RawOrderedDistribution.stageTopology R i K hK hU
    Continuous ((rootNativeDistribution x d S hS hAb anchor D26 hn G part q φ hpos hφ m u).val.comp
      (nativeChartStage (R).toNativeLinearTransport i K).subtype) :=
  (rootNativeDistribution x d S hS hAb anchor D26 hn G part q φ hpos hφ m u).property i K hK hU

abbrev ActualNativeRootWeighted (m : ℕ) :=
  PairedGraph (rootNativeDistribution x d S hS hAb anchor D26 hn G part q φ hpos hφ m)

def actualNativeRootTransport (m : ℕ) : completedCore (F m) ≃ₗᵢ[ℝ]
    ActualNativeRootWeighted x d S hS hAb anchor D26 hn G part q φ hpos hφ m :=
  I13OriginalWeightedTransport.graphTransport
    (rootNativeDistribution x d S hS hAb anchor D26 hn G part q φ hpos hφ m)

#print axioms rootNativeDistribution
#print axioms rootNativeDistribution_restriction
#print axioms rootNativeDistribution_stage_continuous
#print axioms actualNativeRootTransport
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap
