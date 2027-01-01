import P043GlobalChannelEnergyAssembly
import P043GlobalOrdinaryMultiplier
import P043RotationOriginalSourceSmooth
import P043OriginalEnergyReadback
import P043GlobalFullCollarMeasure
import P043GlobalRemainingGeometryAssembly
import P043GlobalSeamMeasureTools
import P043GlobalAddedScalarBounds
import P043RotationPhysicalCutoffCover
import P043OrdinaryPhysicalCoverage
import P043GlobalRestrictedEnergyIntegration
import P043N01CompactReceiver
import P043RotationCompactOriginalLinear

/-! Preserved helper: P043GlobalNoncapMultiplier. -/
section P043GlobalRetainedEnergyAssemblyPart1


/-! The all-rank finite multiplier estimate applied to the actual original
normal/ordinary retained fields. The right hand side is the unchanged
original physical scalar energy, including the full normal axis. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalNoncapMultiplier
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open GG28Construction P026Connection P026Ordinary P043RetainedCovariantStep
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open NativeFiniteJets P043NativeTensorAlgebra
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (D7 : GG07Data x d n S hn)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local notation "F" => selectedFibre x d n S hS hAb anchor hn D7
local notation "e" => selectedCoordinates x d n S hS hAb anchor hn D7
local notation "J" => P026NoncapBundle.Index x d n S
variable {r : ℕ}
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) r) (s : OriginalCore S r R)

p043_channel_observe "retained_001_originalPoint" -- P043_CP496_ENERGY_OBSERVATION_ONLY
def originalPoint (j : J) (z : E4) : Completion.Ambient d.disk :=
  match j with
  | .inl ⟨p,a⟩ => (originalNativeAtlas S).projection (.inl p) (_root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.P026SelectedDerivative.retainedOriginalGauge x d S p a z)
  | .inr ⟨q,a⟩ => (ordinaryPoint x d S q a z).val

p043_channel_observe "retained_002_raw" -- P043_CP496_ENERGY_OBSERVATION_ONLY
def raw (i : D7.native.Chart) (j : J) (z : E4) : NativeOrdered 4 r (F i) :=
  (e i).symm.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
    (P043RotationNoncap.ordered x d n S R s j z)

p043_channel_observe "retained_003_raw_read" -- P043_CP496_ENERGY_OBSERVATION_ONLY
theorem raw_read (i : D7.native.Chart) (j : J) (z : E4) (v : Fin r→E4) :
    e i (raw x d n S hS hAb anchor hn D7 R s i j z v)=
      P043RotationNoncap.ordered x d n S R s j z v :=
  (e i).apply_symm_apply _

p043_channel_observe "retained_004_raw_smooth" -- P043_CP496_ENERGY_OBSERVATION_ONLY
theorem raw_smooth (i : D7.native.Chart) (j : J)
    (hi : D7.charts.finite.index i=.inr (.inr j)) :
    ContDiffOn ℝ ∞ (raw x d n S hS hAb anchor hn D7 R s i j) (D7.native.domain i) := by
  let post : NativeOrdered 4 r AdjointModel→L[ℝ]NativeOrdered 4 r (F i) :=
    ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin r=>E4) AdjointModel (F i)
      ((e i).symm.toContinuousLinearEquiv.toContinuousLinearMap)
  have hs := post.contDiff.comp_contDiffOn
    (P043RotationOriginalSource.noncap_ordered_smooth x d n S hn D7.charts.beta R s j)
  change ContDiffOn ℝ ∞ (raw x d n S hS hAb anchor hn D7 R s i j)
    (normalized809Family x d n S hn D7.charts.beta (D7.charts.finite.index i)).domain
  have hsRaw : ContDiffOn ℝ ∞ (raw x d n S hS hAb anchor hn D7 R s i j)
      (normalized809Family x d n S hn D7.charts.beta (.inr (.inr j))).domain := by
    apply hs.congr
    intro z hz
    rfl
  simpa only [hi] using hsRaw

p043_channel_observe "retained_005_raw_normal" -- P043_CP496_ENERGY_OBSERVATION_ONLY
theorem raw_normal (i : D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p) :
    raw x d n S hS hAb anchor hn D7 R s i (.inl ⟨p,a⟩)=
      copiedJet x d n S hS hAb anchor hn D7 i p a R s 0 := by
  funext z
  apply ContinuousMultilinearMap.ext
  intro v
  apply (e i).injective
  exact (raw_read x d n S hS hAb anchor hn D7 R s i (.inl ⟨p,a⟩) z v).trans
    (copiedJet_read x d n S hS hAb anchor hn D7 i p a R s 0 z v).symm

variable (gcap : ∀ _z : CapFilledCarrier x d n,E4→L[ℝ]E4→L[ℝ]ℝ)
  (D8 : GG08Data x d n S hn gcap D7) (M : ModelBundle x d S anchor hn D7)
  (D31 : GG31Data x d n S hS hAb anchor hn gcap D7 D8 M)
local notation "Conn" => D01NativeCore.originalCoefficients D7.native D8.metric F
  (selectedCoefficients x d S hS hAb anchor hn D7)

p043_channel_observe "retained_006_raw_energy" -- P043_CP496_ENERGY_OBSERVATION_ONLY
include D31 in
theorem raw_energy (i : D7.native.Chart) (j : J)
    (hi : D7.charts.finite.index i=.inr (.inr j))
    (m : ℕ) (z : E4) (hz : z∈D7.native.domain i) :
    jetEnergy ((Conn).christoffel i) ((Conn).coefficient i)
      (raw x d n S hS hAb anchor hn D7 R s i j) m
      (Geometry.GG37.nativeMetricFrame D7.native D8.metric i z) z=
        P043OriginalEnergyReadback.energy S hS R m s (originalPoint x d n S j z) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  cases j with
  | inl q =>
    rcases q with ⟨p,a⟩
    have H := P043GlobalRetainedMultiplier.raw_energy x d n S hS hAb anchor hn
      D7 gcap D8 M D31 i p a hi R s m z hz
    have he := (P043OriginalEnergyReadback.energy_spec S hS R m s).2.2.2 (.inl p)
      (_root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.P026SelectedDerivative.retainedOriginalGauge x d S p a z) (gauge_mapsTo x d n S hn D7 i p a hi hz)
    rw [←he] at H
    simpa only [raw_normal, originalPoint] using H
  | inr q =>
    rcases q with ⟨q,a⟩
    have H := P043GlobalOrdinaryMultiplier.raw_energy x d n S hS hAb anchor hn
      D7 gcap D8 M D31 i q a hi R s
      (raw x d n S hS hAb anchor hn D7 R s i (.inr ⟨q,a⟩))
      (D7.native.domain i) (D7.native.domain_open i) (Subset.refl _)
      (raw_smooth x d n S hS hAb anchor hn D7 R s i (.inr ⟨q,a⟩) hi)
      m z hz (by
        intro y hy v
        exact (raw_read x d n S hS hAb anchor hn D7 R s i (.inr ⟨q,a⟩) y v).trans
          (P043RotationOrdinary.ordered_slots x d n S R s q a y v))
    let p := ordinaryPoint x d S q a z
    have he := (P043OriginalEnergyReadback.energy_spec S hS R m s).2.2.2 (.inr p)
      (regularCenter S p) (regularCenter_mem S p)
    have hp : (originalNativeAtlas S).projection (.inr p) (regularCenter S p)=p.val :=
      congrArg Subtype.val (regularCenter_point S p)
    rw [hp] at he
    rw [←he] at H
    exact H

p043_channel_observe "retained_007_multiplied_energy" -- P043_CP496_ENERGY_OBSERVATION_ONLY
include D31 in
theorem multiplied_energy (i : D7.native.Chart) (j : J)
    (hi : D7.charts.finite.index i=.inr (.inr j))
    (rho : E4→ℝ) (hrho : ContDiffOn ℝ ∞ rho (D7.native.domain i))
    (m : ℕ) (z : E4) (hz : z∈D7.native.domain i) (B : ℝ) (hB : 0≤B)
    (hjets : ∀k≤m,coefficientL1 (Geometry.GG37.nativeMetricFrame D7.native D8.metric i z)
      (jet ((Conn).christoffel i) (0 : E4→E4→L[ℝ]ℝ→L[ℝ]ℝ) (scalarSeed rho) k z)≤B) :
    jetEnergy ((Conn).christoffel i) ((Conn).coefficient i)
      (fun y=>rho y • raw x d n S hS hAb anchor hn D7 R s i j y) m
      (Geometry.GG37.nativeMetricFrame D7.native D8.metric i z) z≤
      (multiplierBudget 4 r m B)^2 *
        P043OriginalEnergyReadback.energy S hS R m s (originalPoint x d n S j z) := by
  rw [←raw_energy x d n S hS hAb anchor hn D7 R s gcap D8 M D31 i j hi m z hz]
  exact scalar_mul_jet_energy_bound ((Conn).christoffel i) ((Conn).coefficient i)
    (D7.native.domain_open i) (P026LC.nativeLC_smooth D7.native D8.metric i)
    (selectedCoefficients_smooth x d S hS hAb anchor hn D7 i)
    rho (raw x d n S hS hAb anchor hn D7 R s i j) hrho
    (raw_smooth x d n S hS hAb anchor hn D7 R s i j hi)
    m z hz (Geometry.GG37.nativeMetricFrame D7.native D8.metric i z) B hB hjets

#print axioms multiplied_energy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalNoncapMultiplier

end
end P043GlobalRetainedEnergyAssemblyPart1

