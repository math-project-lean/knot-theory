import GeometryTargetMetric

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open Set Function
open scoped ContDiff Topology BigOperators Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry

private theorem smooth_smul_clm {X E G : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set X} {a : X → ℝ} {L : X → E →L[ℝ] G}
    (ha : ContDiffOn ℝ ∞ a U) (hL : ContDiffOn ℝ ∞ L U) :
    ContDiffOn ℝ ∞ (fun z => a z • L z) U := by
  letI : IsBoundedSMul ℝ (E →L[ℝ] G) :=
    .of_norm_smul_le (fun c T => norm_smul_le c T)
  exact ha.smul hL

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ASDNormalConventions ASDCharacteristicNumbers
open P026OriginalContext GG28Construction P030ExactHodge
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction
local notation "A" => Q.D7.native
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "H" => originalSelectedHodge x d n S hS hAb anchor hn Q
local notation "B" => (P).D28.native

/-- The actual physical source chart coefficient map. The W04 normalized
chart density, including its single deck-order factor, occurs once. -/
def originalPhysicalSource (i : (A).Chart) (z : E4) :
    NativeOrdered 4 1 (F i) →L[ℝ] EuclideanSpace ℝ (Fin 12) :=
  originalHalfDensity x d n S anchor hn Q i z •
    (actualSourceFrame Q.D8.metric B i z).toContinuousLinearMap

def originalPhysicalSourceInverse (i : (A).Chart) (z : E4) :
    EuclideanSpace ℝ (Fin 12) →L[ℝ] NativeOrdered 4 1 (F i) :=
  originalInverseHalfDensity x d n S anchor hn Q i z •
    (actualSourceFrame Q.D8.metric B i z).symm.toContinuousLinearMap

/-- This ambient target map first takes the actual positive Hodge projection. -/
def originalPhysicalTarget (i : (A).Chart) (z : E4) :
    (F i × NativeAlternating 4 2 (F i)) →L[ℝ] EuclideanSpace ℝ (Fin 12) :=
  originalHalfDensity x d n S anchor hn Q i z •
    originalTargetReadout x d n S hS hAb pos anchor hn Q hReduction i z

def originalPhysicalTargetInverse (i : (A).Chart) (z : E4) :
    EuclideanSpace ℝ (Fin 12) →L[ℝ] (F i × NativeAlternating 4 2 (F i)) :=
  originalInverseHalfDensity x d n S anchor hn Q i z •
    originalTargetInverse x d n S hS hAb pos anchor hn Q hReduction i z

theorem originalPhysicalSource_smooth (i : (A).Chart) :
    ContDiffOn ℝ ∞ (originalPhysicalSource x d n S hS hAb pos anchor hn Q hReduction i)
      ((A).domain i) :=
  smooth_smul_clm (originalHalfDensity_smooth x d n S anchor hn Q i)
    (actualSourceFrame_smooth Q.D8.metric B i)

theorem originalPhysicalSourceInverse_smooth (i : (A).Chart) :
    ContDiffOn ℝ ∞ (originalPhysicalSourceInverse x d n S hS hAb pos anchor hn Q hReduction i)
      ((A).domain i) :=
  smooth_smul_clm (originalInverseHalfDensity_smooth x d n S anchor hn Q i)
    (actualSourceFrame_inverse_smooth Q.D8.metric B i)

theorem originalPhysicalTarget_smooth (i : (A).Chart) :
    ContDiffOn ℝ ∞ (originalPhysicalTarget x d n S hS hAb pos anchor hn Q hReduction i)
      ((A).domain i) :=
  smooth_smul_clm (originalHalfDensity_smooth x d n S anchor hn Q i)
    (originalTargetReadout_smooth x d n S hS hAb pos anchor hn Q hReduction i)

theorem originalPhysicalTargetInverse_smooth (i : (A).Chart) :
    ContDiffOn ℝ ∞ (originalPhysicalTargetInverse x d n S hS hAb pos anchor hn Q hReduction i)
      ((A).domain i) :=
  smooth_smul_clm (originalInverseHalfDensity_smooth x d n S anchor hn Q i)
    (originalTargetInverse_smooth x d n S hS hAb pos anchor hn Q hReduction i)

theorem originalPhysicalSource_finiteJetBound (i : (A).Chart)
    (K : Set E4) (hK : IsCompact K) (hKU : K ⊆ (A).domain i) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ m, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ k (originalPhysicalSource x d n S hS hAb pos anchor hn Q hReduction i) z‖ ≤ C :=
  smooth_compact_finiteJetBound ((A).domain_open i) hK hKU
    (originalPhysicalSource_smooth x d n S hS hAb pos anchor hn Q hReduction i) m

theorem originalPhysicalSourceInverse_finiteJetBound (i : (A).Chart)
    (K : Set E4) (hK : IsCompact K) (hKU : K ⊆ (A).domain i) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ m, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ k (originalPhysicalSourceInverse x d n S hS hAb pos anchor hn Q hReduction i) z‖ ≤ C :=
  smooth_compact_finiteJetBound ((A).domain_open i) hK hKU
    (originalPhysicalSourceInverse_smooth x d n S hS hAb pos anchor hn Q hReduction i) m

theorem originalPhysicalTarget_finiteJetBound (i : (A).Chart)
    (K : Set E4) (hK : IsCompact K) (hKU : K ⊆ (A).domain i) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ m, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ k (originalPhysicalTarget x d n S hS hAb pos anchor hn Q hReduction i) z‖ ≤ C :=
  smooth_compact_finiteJetBound ((A).domain_open i) hK hKU
    (originalPhysicalTarget_smooth x d n S hS hAb pos anchor hn Q hReduction i) m

theorem originalPhysicalTargetInverse_finiteJetBound (i : (A).Chart)
    (K : Set E4) (hK : IsCompact K) (hKU : K ⊆ (A).domain i) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ m, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ k (originalPhysicalTargetInverse x d n S hS hAb pos anchor hn Q hReduction i) z‖ ≤ C :=
  smooth_compact_finiteJetBound ((A).domain_open i) hK hKU
    (originalPhysicalTargetInverse_smooth x d n S hS hAb pos anchor hn Q hReduction i) m

theorem originalPhysicalSource_inverse_source (i : (A).Chart) (z : E4)
    (hz : z ∈ (A).domain i) (T : NativeOrdered 4 1 (F i)) :
    originalPhysicalSourceInverse x d n S hS hAb pos anchor hn Q hReduction i z
      (originalPhysicalSource x d n S hS hAb pos anchor hn Q hReduction i z T) = T := by
  change originalInverseHalfDensity x d n S anchor hn Q i z •
    (actualSourceFrame Q.D8.metric B i z).symm
      (originalHalfDensity x d n S anchor hn Q i z • actualSourceFrame Q.D8.metric B i z T) = T
  rw [map_smul, ContinuousLinearEquiv.symm_apply_apply, smul_smul]
  change (_⁻¹ * _) • T = T
  rw [inv_mul_cancel₀ (originalHalfDensity_pos x d n S anchor hn Q i z hz).ne', one_smul]

theorem originalPhysicalSource_source_inverse (i : (A).Chart) (z : E4)
    (hz : z ∈ (A).domain i) (w : EuclideanSpace ℝ (Fin 12)) :
    originalPhysicalSource x d n S hS hAb pos anchor hn Q hReduction i z
      (originalPhysicalSourceInverse x d n S hS hAb pos anchor hn Q hReduction i z w) = w := by
  change originalHalfDensity x d n S anchor hn Q i z •
    (actualSourceFrame Q.D8.metric B i z)
      (originalInverseHalfDensity x d n S anchor hn Q i z • (actualSourceFrame Q.D8.metric B i z).symm w) = w
  rw [map_smul, ContinuousLinearEquiv.apply_symm_apply, smul_smul,
    originalHalfDensity_mul_inverse x d n S anchor hn Q i z hz, one_smul]

theorem originalPhysicalSource_norm_sq (i : (A).Chart) (z : E4)
    (hz : z ∈ (A).domain i) (T : NativeOrdered 4 1 (F i)) :
    ‖originalPhysicalSource x d n S hS hAb pos anchor hn Q hReduction i z T‖ ^ 2 =
      Analytic.W04.originalDensity x d n S anchor hn Q i z *
        NativeFiniteJets.orderedCoefficientEnergy
          (Geometry.GG37.nativeMetricFrame A Q.D8.metric i z) T := by
  change ‖originalHalfDensity x d n S anchor hn Q i z • actualSourceFrame Q.D8.metric B i z T‖ ^ 2 = _
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    originalHalfDensity_sq x d n S anchor hn Q i z hz,
    actualSourceFrame_norm_sq Q.D8.metric B i z hz]

theorem originalPhysicalTarget_norm_sq (i : (A).Chart) (z : (A).domain i)
    (p : NativeChartLocalization.genuineTargetFibre H Q.D8.metric B i z) :
    ‖originalPhysicalTarget x d n S hS hAb pos anchor hn Q hReduction i z.val (p.1,p.2.val)‖ ^ 2 =
      Analytic.W04.originalDensity x d n S anchor hn Q i z.val * ‖p‖ ^ 2 := by
  change ‖originalHalfDensity x d n S anchor hn Q i z.val •
    originalTargetReadout x d n S hS hAb pos anchor hn Q hReduction i z.val (p.1,p.2.val)‖ ^ 2 = _
  rw [← originalTargetFrame_readout x d n S hS hAb pos anchor hn Q hReduction i z p,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    originalHalfDensity_sq x d n S anchor hn Q i z.val z.property,
    originalTargetFrame_norm_sq x d n S hS hAb pos anchor hn Q hReduction i z p]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
