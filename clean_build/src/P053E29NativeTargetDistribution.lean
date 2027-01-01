import P053E29NativeSourceDistribution
import P053E29ConstructedTargetI13
import P053AuxiliaryHodgeData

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
open NativeCompactTestStages NativeTargetJets NativeExteriorJets

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor) (hn : 0 < n)
  (G : GG41OriginalSelection x d n S hn anchor) (part : AuxiliaryComponent)
local notation "A" => atlas x d S hS anchor hn G part
local notation "V" => fibres x d S hS hAb anchor hn G part
local notation "B" => adjoint x d S hS hAb anchor hn G part
local notation "C" => connection x d S hS hAb anchor hn G part
local notation "g" => metric x d S hS anchor hn G part
local notation "hC" => connection_coefficient_smooth x d S hS hAb anchor hn G part
local notation "hΓ" => connection_christoffel_smooth x d S hS hAb anchor hn G part
local notation "LC" => rawAtlas_liftComplete x d S hS anchor hn G part
local notation "hCov" => auxiliary_firstArrow x d S hS hAb anchor hn G part
local notation "μ" => nativeMeasure x d S hS anchor hn G part
local notation "R0" => ordered x d S hS hAb anchor hn G part 0
local notation "R2" => ordered x d S hS hAb anchor hn G part 2
local notation "Ra" => alternating x d S hS hAb anchor hn G part 2
local notation "N0" => actualPhysicalNorm x d S hS hAb anchor D26 hn G part 0
local notation "N2" => actualPhysicalNorm x d S hS hAb anchor D26 hn G part 2

local instance targetNativeFinite : IsFiniteMeasureOnCompacts μ :=
  nativeMeasure_finiteOnCompacts x d S hS anchor hn G part

variable (H : NativeHodgeTwoData (atlas x d S hS anchor hn G part)
  (fibres x d S hS hAb anchor hn G part))
local notation "F" => genuineForm x d S hS hAb anchor D26 hn G part H N0 N2

local instance rawTargetSelfDualAdd : AddCommGroup (ActualNativeCores.SelfDual A V B Ra H) := inferInstance
local instance rawTargetAdd : AddCommGroup (ActualNativeCores.Target A V B Ra H R0) := inferInstance

def selfDualNativeReadout : signedSelfDual x d S hS hAb anchor D26 hn G part H →ₗ[ℝ]
    ActualNativeCores.SelfDual A V B Ra H where
  toFun a := ⟨a.val.val,a.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def genuineNativeReadout : GenuineCore x d S hS hAb anchor D26 hn G part H →ₗ[ℝ]
    ActualNativeCores.Target A V B Ra H R0 :=
  LinearMap.prodMap (orderedReadout x d S hS hAb anchor D26 hn G part 0)
    (selfDualNativeReadout x d S hS hAb anchor D26 hn G part H)

def ambientGenuineForm (m : ℕ) :
    PreInnerProductSpace.Core ℝ (ActualNativeCores.Target A V B Ra H R0) :=
  P053.RawStageDistribution.targetForm LC C g hC hΓ hCov μ R0 Ra R2 H (n : ℝ≥0∞)⁻¹ m
local notation "GF" => ambientGenuineForm x d S hS hAb anchor hn G part H
local notation "readout" => genuineNativeReadout x d S hS hAb anchor D26 hn G part H

theorem genuineNativeReadout_inner (m : ℕ)
    (a b : GenuineCore x d S hS hAb anchor D26 hn G part H) :
    (GF m).inner (readout a) (readout b) = (F m).inner a b := by
  let U0 := P053.RawAtlasScalarDescent.globalFiniteJetPreInner (R := R0) LC C g hC hΓ hCov m μ
  let U2 := P053.RawAtlasScalarDescent.globalFiniteJetPreInner (R := R2) LC C g hC hΓ hCov m μ
  let a0 := orderedReadout x d S hS hAb anchor D26 hn G part 0 a.1
  let b0 := orderedReadout x d S hS hAb anchor D26 hn G part 0 b.1
  let a2 := orderedReadout x d S hS hAb anchor D26 hn G part 2 a.2.val
  let b2 := orderedReadout x d S hS hAb anchor D26 hn G part 2 b.2.val
  change ((n : ℝ≥0∞)⁻¹).toReal * U0.inner a0 b0 +
    (1/2 : ℝ) * (((n : ℝ≥0∞)⁻¹).toReal * U2.inner a2 b2) =
    ((n : ℝ≥0∞)⁻¹ * (Nat.factorial 0 : ℝ≥0∞)⁻¹).toReal * U0.inner a0 b0 +
    ((n : ℝ≥0∞)⁻¹ * (Nat.factorial 2 : ℝ≥0∞)⁻¹).toReal * U2.inner a2 b2
  simp only [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    Nat.factorial_zero,Nat.factorial_two,Nat.cast_one,Nat.cast_ofNat,inv_one,mul_one]
  norm_num <;> ring

def genuineNativeEmbedding (m : ℕ) : completedCore (F m) →L[ℝ] completedCore (GF m) :=
  P053.CompletionAmbient.embedding (F m) (GF m) readout

theorem genuineNativeEmbedding_core (m : ℕ)
    (a : GenuineCore x d S hS hAb anchor D26 hn G part H) :
    genuineNativeEmbedding x d S hS hAb anchor D26 hn G part H m (coreInsertion (F m) a) =
      coreInsertion (GF m) (readout a) :=
  P053.CompletionAmbient.embedding_core _ _ _
    (fun a => genuineNativeReadout_inner x d S hS hAb anchor D26 hn G part H m a a) a

variable (φ : PhysicalCarrier x d part → ℝ) (hpos : ∀ p, 0 < φ p)
  (hφ : ∀ i, ContDiffOn ℝ ∞
    (fun z => φ (physicalProjection x d hn part ((atlas x d S hS anchor hn G part).projection i z)))
    ((atlas x d S hS anchor hn G part).domain i))
local notation "w" => auxiliaryBaseWeight x d S hS anchor hn G part φ hφ hpos
local notation "W" => genuineScalarMultiplication x d S hS hAb anchor D26 hn G part H φ hφ
local notation "J" => genuineNativeEmbedding x d S hS hAb anchor D26 hn G part H 0
local notation "D" => actualGenuineOrderMap x d S hS hAb anchor D26 hn G part H 0
include hpos hφ

theorem genuineNativeReadout_weight (a : GenuineCore x d S hS hAb anchor D26 hn G part H) :
    readout (W a) = targetEquiv R0 Ra H w (readout a) := by
  apply Prod.ext
  · exact orderedReadout_scalar_weight x d S hS hAb anchor D26 hn G part φ hpos hφ 0 a.1
  · apply Subtype.ext
    apply NativeCompactCore.ext
    intro i z
    change (W a).2.val.val.val i z =
      φ (physicalProjection x d hn part ((A).projection i z)) • a.2.val.val.val i z
    exact genuineScalarMultiplication_form_read x d S hS hAb anchor D26 hn G part H φ hφ a i z

def targetNativeDistribution (m : ℕ) (u : completedCore (F m)) :
    TargetNativeDistributions R0 Ra R2 H :=
  P053.RawStageDistribution.weightedTargetDistribution LC C g hC hΓ hCov μ R0 Ra R2 H
    (n : ℝ≥0∞)⁻¹ w (J (D m (Nat.zero_le m) u))

theorem targetNativeDistribution_value (m : ℕ) (u : completedCore (F m))
    (t : ActualNativeCores.Target A V B Ra H R0) :
    (targetNativeDistribution x d S hS hAb anchor D26 hn G part H φ hpos hφ m u).val t =
      inner ℝ (J (D m (Nat.zero_le m) u)) (coreInsertion (GF 0) (targetEquiv R0 Ra H w t)) := rfl

abbrev ConstructedNativeTargetWeighted (m : ℕ) :=
  PairedGraph (targetNativeDistribution x d S hS hAb anchor D26 hn G part H φ hpos hφ m)

def constructedNativeTargetTransport (m : ℕ) : completedCore (F m) ≃ₗᵢ[ℝ]
    ConstructedNativeTargetWeighted x d S hS hAb anchor D26 hn G part H φ hpos hφ m :=
  I13OriginalWeightedTransport.graphTransport
    (targetNativeDistribution x d S hS hAb anchor D26 hn G part H φ hpos hφ m)

theorem targetNativeDistribution_stage_continuous (m : ℕ) (u : completedCore (F m))
    (i : (A).Chart) (K : Set (A).Model) (hK : IsCompact K) (hU : K ⊆ (A).domain i) :
    letI := actualTargetStageTopology R0 Ra R2 H i K hK hU
    Continuous ((targetNativeDistribution x d S hS hAb anchor D26 hn G part H φ hpos hφ m u).val.comp
      (targetStageInsertion R0 Ra H i K)) :=
  (targetNativeDistribution x d S hS hAb anchor D26 hn G part H φ hpos hφ m u).property i K hK hU

variable (hH : ∀ i z, z ∈ (atlas x d S hS anchor hn G part).domain i →
    ∀ a : NativeAlternating (atlas x d S hS anchor hn G part).dimension 2 ((fibres x d S hS hAb anchor hn G part) i),
    H.star i z a = originalStarField x d S hS hAb anchor hn G part i z a)
include hH

set_option maxHeartbeats 200000 in
theorem targetNativeDistribution_restriction (m : ℕ) (u : completedCore (F m))
    (b : GenuineCore x d S hS hAb anchor D26 hn G part H) :
    (targetNativeDistribution x d S hS hAb anchor D26 hn G part H φ hpos hφ m u).val (readout b) =
      (constructedTargetI13Output x d S hS hAb anchor D26 hn G part H
        (φ := φ) (hφ := hφ) (hpos := hpos) (hH := hH)).realization m u b := by
  apply (targetNativeDistribution_value x d S hS hAb anchor D26 hn G part H φ hpos hφ m u (readout b)).trans
  change inner ℝ (J (D m (Nat.zero_le m) u))
      (coreInsertion (GF 0) (targetEquiv R0 Ra H w (readout b))) =
    inner ℝ (D m (Nat.zero_le m) u) (coreInsertion (F 0) (W b))
  exact P053.CompletionPairingReadback.weighted_readback (F 0) (GF 0) readout
    (fun a => genuineNativeReadout_inner x d S hS hAb anchor D26 hn G part H 0 a a)
    W (targetEquiv R0 Ra H w).toLinearMap
    (fun a => (genuineNativeReadout_weight x d S hS hAb anchor D26 hn G part H φ hpos hφ a).symm)
    (D m (Nat.zero_le m) u) b

#print axioms genuineNativeReadout_inner
#print axioms genuineNativeEmbedding_core
#print axioms genuineNativeReadout_weight
#print axioms targetNativeDistribution
#print axioms targetNativeDistribution_restriction
#print axioms targetNativeDistribution_stage_continuous
#print axioms constructedNativeTargetTransport
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap
