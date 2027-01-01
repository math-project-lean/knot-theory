import P053E29ActualSourceI13
import P053E29AmbientNorm
import P053RawStageDistribution
import P053CompletionPairingReadback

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
local notation "F" => auxiliaryUnweightedForm x d S hS hAb anchor D26 hn G part 1
local notation "R1" => ordered x d S hS hAb anchor hn G part 1
local notation "B0" => ambientOrderedForm x d S hS hAb anchor hn G part 1 0
local notation "J" => physicalOrderedEmbedding x d S hS hAb anchor D26 hn G part 1 0
local notation "D" => auxiliaryOrderMap x d S hS hAb anchor D26 hn G part 1 0

local instance sourceNativeFinite : IsFiniteMeasureOnCompacts μ :=
  nativeMeasure_finiteOnCompacts x d S hS anchor hn G part

variable (φ : PhysicalCarrier x d part → ℝ) (hpos : ∀ p, 0 < φ p)
  (hφ : ∀ i, ContDiffOn ℝ ∞
    (fun z => φ (physicalProjection x d hn part ((atlas x d S hS anchor hn G part).projection i z)))
    ((atlas x d S hS anchor hn G part).domain i))

local notation "w" => auxiliaryBaseWeight x d S hS anchor hn G part φ hφ hpos
local notation "W" => auxiliaryScalarMultiplication x d S hS hAb anchor D26 hn G part φ hφ 1
include hpos hφ

theorem orderedReadout_scalar_weight (q : ℕ)
    (a : Core x d S hS hAb anchor D26 hn G part q) :
    orderedReadout x d S hS hAb anchor D26 hn G part q
      (auxiliaryScalarMultiplication x d S hS hAb anchor D26 hn G part φ hφ q a) =
    coreEquiv (ordered x d S hS hAb anchor hn G part q).toNativeLinearTransport w
      (orderedReadout x d S hS hAb anchor D26 hn G part q a) := by
  apply NativeCompactCore.ext
  intro i z
  change ((auxiliaryScalarMultiplication x d S hS hAb anchor D26 hn G part φ hφ q a).val.val i z).toContinuousMultilinearMap =
    φ (physicalProjection x d hn part ((A).projection i z)) • (a.val.val i z).toContinuousMultilinearMap
  rw [auxiliaryScalarMultiplication_read]
  rfl

/-- The distribution has the original raw native test domain, including
its compact-stage continuity. The coefficient is first sent from m to 0. -/
def sourceNativeDistribution (m : ℕ) (u : completedCore (F m)) :
    SourceNativeDistributions R1 :=
  P053.RawStageDistribution.weightedSourceDistribution LC C g hC hΓ hCov μ R1
    ((n : ℝ≥0∞)⁻¹ * (Nat.factorial 1 : ℝ≥0∞)⁻¹) w (J (D m (Nat.zero_le m) u))

theorem sourceNativeDistribution_value (m : ℕ) (u : completedCore (F m))
    (t : ActualNativeCores.Source A V (adjoint x d S hS hAb anchor hn G part) R1) :
    (sourceNativeDistribution x d S hS hAb anchor D26 hn G part φ hpos hφ m u).val t =
      inner ℝ (J (D m (Nat.zero_le m) u))
        (coreInsertion B0 (coreEquiv (R1).toNativeLinearTransport w t)) := rfl

set_option maxHeartbeats 200000 in
/-- Equality with the already constructed signed-core I13 realization:
the same order-zero physical pairing and the same weight are retained. -/
theorem sourceNativeDistribution_restriction (m : ℕ) (u : completedCore (F m))
    (b : Core x d S hS hAb anchor D26 hn G part 1) :
    (sourceNativeDistribution x d S hS hAb anchor D26 hn G part φ hpos hφ m u).val
      (orderedReadout x d S hS hAb anchor D26 hn G part 1 b) =
      (actualSourceI13Output x d S hS hAb anchor D26 hn G part φ hpos hφ).realization m u b := by
  apply (sourceNativeDistribution_value x d S hS hAb anchor D26 hn G part φ hpos hφ m u
    (orderedReadout x d S hS hAb anchor D26 hn G part 1 b)).trans
  change inner ℝ (J (D m (Nat.zero_le m) u))
      (coreInsertion B0 (coreEquiv (R1).toNativeLinearTransport w
        (orderedReadout x d S hS hAb anchor D26 hn G part 1 b))) =
    inner ℝ (D m (Nat.zero_le m) u) (coreInsertion (F 0) (W b))
  exact P053.CompletionPairingReadback.weighted_readback (F 0) B0
    (orderedReadout x d S hS hAb anchor D26 hn G part 1)
    (fun a => ambientOrderedForm_inner_readout x d S hS hAb anchor D26 hn G part 1 0 a a)
    W (coreEquiv (R1).toNativeLinearTransport w).toLinearMap
    (fun a => (orderedReadout_scalar_weight x d S hS hAb anchor D26 hn G part φ hpos hφ 1 a).symm)
    (D m (Nat.zero_le m) u) b

theorem sourceNativeDistribution_stage_continuous (m : ℕ) (u : completedCore (F m))
    (i : (A).Chart) (K : Set (A).Model) (hK : IsCompact K) (hU : K ⊆ (A).domain i) :
    letI := actualSourceStageTopology R1 i K hK hU
    Continuous ((sourceNativeDistribution x d S hS hAb anchor D26 hn G part φ hpos hφ m u).val.comp
      (nativeChartStage (R1).toNativeLinearTransport i K).subtype) :=
  (sourceNativeDistribution x d S hS hAb anchor D26 hn G part φ hpos hφ m u).property i K hK hU

abbrev ActualNativeSourceWeighted (m : ℕ) :=
  PairedGraph (sourceNativeDistribution x d S hS hAb anchor D26 hn G part φ hpos hφ m)

def actualNativeSourceTransport (m : ℕ) : completedCore (F m) ≃ₗᵢ[ℝ]
    ActualNativeSourceWeighted x d S hS hAb anchor D26 hn G part φ hpos hφ m :=
  I13OriginalWeightedTransport.graphTransport
    (sourceNativeDistribution x d S hS hAb anchor D26 hn G part φ hpos hφ m)

#print axioms orderedReadout_scalar_weight
#print axioms sourceNativeDistribution
#print axioms sourceNativeDistribution_restriction
#print axioms sourceNativeDistribution_stage_continuous
#print axioms actualNativeSourceTransport
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap
