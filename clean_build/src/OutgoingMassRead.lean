import P053KernelApplication
import P043GlobalOutgoingChartEnergyAssembly
import FrameTransfer
import NativePairNorm
import K036SourceInverse
import K036SourceAllOrders
import K036IncomingDeep
import K036IncomingField
import OriginalRestriction
import RetainedPairNorm

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false

open Set Function Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace Knot036.Neck.OutgoingMass
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre GG28Construction
open Geometry.GG02.OriginalWeight809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry1002
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary Geometry.GG41Original
open P037OriginalFlat P037ActualNative P037OutgoingOriginalCap P039FlatSignedSource
open P043NativeMultiplierEnergy P043NativeTensorAlgebra NativeFiniteJets P043GlobalOrderedChannelEnergy
open P043RotationNativeLocalField P043RotationNativeCoordinates P037NativeCapArrows
open P026Connection

private theorem zero_jet_smul {r k : ℕ} {E : Type*} {V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (A : E → E →L[ℝ] V →L[ℝ] V)
    (f : E → ContinuousMultilinearMap ℝ (fun _ : Fin r => E) V) (b : E → ℝ)
    (e : Fin k → E) (z : E) :
    jetEnergy Γ A (fun p => b p • f p) 0 e z =
      (b z)^2 * jetEnergy Γ A f 0 e z := by
  have hz (t : E → ContinuousMultilinearMap ℝ (fun _ : Fin r => E) V) :
      jetEnergy Γ A t 0 e z = coefficientEnergy e (t z) := by
    simp only [jetEnergy, Nat.zero_add, Finset.sum_range_one]
    rfl
  rw [hz (fun p => b p • f p), hz f]
  simp only [coefficientEnergy, smul_apply, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, Finset.mul_sum]

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) [NeZero n] (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
  {reducible : Bool → Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
  (mu : Bool → ℝ)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion

local notation "I" => nativeAuxCapInterior x d n
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local instance : MeasurableSpace I := borel _
local instance : BorelSpace I := ⟨rfl⟩
local instance : MeasurableSpace N := borel _
local instance : BorelSpace N := ⟨rfl⟩
local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local notation "V" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V := P043InitialFibreInstances.inner x d S hS hAb anchor

local notation "J" => Normalized809Index x d n S
local notation "D7" j => P037PairedNative.atlas x d n S hn anchor w j
local notation "D8" j => P043GlobalAddedChartData.D8 x d n S hn anchor w hS j
local notation "CC" => P043N01CompactReceiver.compactChannel x d n S hS hAb pos anchor hn w hphi mu hR
local notation "δ" side => KnotHolonomy.P043OriginalWeight.effectiveRate (reducible:=reducible) (delta:=S.delta) side
local notation "Qi" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor w.B D26 (δ false) (mu false)
local notation "Qo" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor w.B D26 (δ true) (mu true)
local notation "OCap" => P043N01CapWeights.Outgoing.channel x d n hn S hS hAb anchor w.B (δ true) (mu true)
local notation "old" => P043RotationOutgoingRefinementEnergy.oldCore x d n hn S hS hAb anchor w.B D26
local notation "gC" => P043RotationPhysicalCutoff.gC x d n S hn anchor w.B
local notation "gN" => P043RotationOutgoingCapCutoff.g x d n S hn anchor w.B hS
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS
local notation "cov" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS
local notation "param" => P043RotationOutgoingCapParameter.parameter x d n hn S anchor w.B hS
local notation "L" => leftInclusion (outgoingActualNativeOverlap x d n hn)
local notation "qphys" => outgoingNativeInteriorToPhysical x d n
local notation "postCap" => P043GlobalCompactOutgoingEnergy.inclusion x d n S
local notation "family" => P043GlobalCompactCapsSourceBound.family x d n S hn anchor w hS hAb pos hR D26 hphi mu
local notation "closed" => P043RotationCompactCaps.core x d n S hS hAb anchor hn w pos hR D26


local notation "Aq" => P037OutgoingOriented.nativeAtlas x d n hn S anchor w.B hS
local notation "gq" => P037OutgoingOriented.nativeMetric x d n hn S anchor w.B hS
local notation "Cq" => coefficients x d S hS hAb anchor Aq gq
local notation "F0" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "C0" => D01NativeCore.originalCoefficients w.Q.D7.native w.Q.D8.metric F0
  (selectedCoefficients x d S hS hAb anchor hn w.Q.D7)

-- Keep the chart computation independent of both physical channel dictionaries.
private theorem exact_chart
    (a : P043GlobalOutgoingChartJets.CapCore x d n hn S hS hAb anchor w 1)
    (s : J → E4 → NativeOrdered 4 1 AdjointModel)
    (hsm : ∀ j, ContDiffOn ℝ ∞ (s j) (normalized809Family x d n S hn w.Q.D7.charts.beta j).domain)
    (hcov : ∀ {i j} (A : P026FullBundle.Arrow x d n S hn w.Q.D7.charts.beta i j) z,
      z ∈ A.base.source → ∀ v : Fin 1 → E4,
        s j (A.base z) (fun k => fderiv ℝ A.base z (v k)) =
          (P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR).E A z (s i z v))
    (i : w.Q.D7.native.Chart) (z : E4) (hz : z ∈ w.Q.D7.native.domain i)
    (q : actual962FullPiece x d n) (j : (Aq).Chart) (y : E4)
    (hyU : y ∈ P043GlobalOutgoingChartMetric.copyDomain x d n hn S anchor w hS q j)
    (hp : w.Q.D7.native.projection i z =
      (D7 (.inl q)).native.projection (0 : Fin (w.Q.D7.charts.finite.size + 1)) y)
    (hfield : letI := CS
      ∀ u ∈ (normalized809Family x d n S hn w.Q.D7.charts.beta (.inl q)).domain,
        ∀ v : Fin 1 → E4, s (.inl q) u v =
          gC ((normalized809Family x d n S hn w.Q.D7.charts.beta (.inl q)).projection u) •
            (initialFrame S hS hAb anchor).symm
              (localField x d S hS hAb anchor (𝓡 4) C cov a (param q) u v)) :
    letI := CS
    nativeJetEnergy C0 w.Q.D8.metric
      (P043GlobalAddedChartEnergy.baseCore x d n S hn anchor w hS hAb pos hR 1 s hsm (@hcov)) 0 i z =
      (gC ((D7 (.inl q)).native.projection (0 : Fin (w.Q.D7.charts.finite.size + 1)) y))^2 *
        nativeJetEnergy Cq gq a 0 j (C j (param q y)) := by
  let cs := CS
  let jj : J := .inl q
  let k : Fin (w.Q.D7.charts.finite.size + 1) := 0
  let F := selectedFibre x d n S hS hAb anchor hn (D7 jj) k
  let : NormedAddCommGroup F :=
    selectedFibreNormed x d n S hS hAb anchor hn (D7 jj) k
  let : InnerProductSpace ℝ F :=
    selectedFibreInner x d n S hS hAb anchor hn (D7 jj) k
  let : NormedSpace ℝ F :=
    (selectedFibreInner x d n S hS hAb anchor hn (D7 jj) k).toNormedSpace
  let : Module ℝ F :=
    (selectedFibreInner x d n S hS hAb anchor hn (D7 jj) k).toNormedSpace.toModule
  let : AddCommMonoid (NativeOrdered 4 1 F) :=
    ContinuousMultilinearMap.addCommMonoid (R := ℝ)
      (M₁ := fun _ : Fin 1 => NativeE 4) (M₂ := F)
  let : TopologicalSpace (NativeOrdered 4 1 F) :=
    ContinuousMultilinearMap.instTopologicalSpace (𝕜 := ℝ)
      (E := fun _ : Fin 1 => NativeE 4) (F := F)
  let col := P043GlobalOutgoingChartJets.colour x d n hn S hS hAb anchor w q
  let frame := initialFrame S hS hAb anchor
  let coords := selectedCoordinates x d n S hS hAb anchor hn (D7 jj) k
  let post : NativeOrdered 4 1 V →L[ℝ] NativeOrdered 4 1 F :=
    ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin 1 => E4) V F
      col.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let field := localField x d S hS hAb anchor (𝓡 4) C cov a (param q)
  let raw : E4 → NativeOrdered 4 1 F := fun z => post (field z)
  let rho : E4 → ℝ := fun z => gC ((D7 jj).native.projection k z)
  let U := P043GlobalOutgoingChartMetric.copyDomain x d n hn S anchor w hS q j
  have hU : IsOpen U := P043GlobalOutgoingChartMetric.copyDomain_open x d n hn S anchor w hS q j
  have hraw : ContDiffOn ℝ ∞ raw U := post.contDiff.comp_contDiffOn
    ((localField_smooth x d S hS hAb anchor (𝓡 4) C cov a (param q)).mono
      (fun _ hz => hz.2.1))
  have hread (z : E4) (v : Fin 1 → E4) : col (raw z v) = field z v :=
    col.apply_symm_apply _
  have hscaled := P043OutgoingAbstractScalarRead.coordinates_read
    coords frame raw field (s jj) rho U hread (fun u hu v => hfield u hu.1 v)
  have hOld := P043GlobalOutgoingChartEnergy.raw_local_energy
    x d n hn S hS hAb anchor w q a j raw U hU (Subset.refl U)
    hraw (fun u _ v => hread u v) 0 y hyU
  let scaled := P043OutgoingAbstractScalarRead.scaledField raw rho
  have hLocal := P043GlobalAddedChartEnergy.added_energy_of_local
    x d n S hn anchor w hS hAb pos hR 1 s hsm (@hcov) jj 0 scaled U hU
    (fun _ hu => hu.1) hscaled y hyU
  let conn := D01NativeCore.originalCoefficients (D7 jj).native (D8 jj).metric
    (selectedFibre x d n S hS hAb anchor hn (D7 jj))
    (selectedCoefficients x d S hS hAb anchor hn (D7 jj))
  let metricFrame := Geometry.GG37.nativeMetricFrame (D7 jj).native (D8 jj).metric k y
  have hScale := zero_jet_smul (conn.christoffel k) (conn.coefficient k) raw rho metricFrame y
  have hOldWeighted := congrArg (fun e : ℝ => (rho y)^2 * e) hOld
  have hAtAdded := hLocal.trans (hScale.trans hOldWeighted)

  have hAdded := P043GlobalAddedChartEnergy.energy_at_added
    x d n S hn anchor w hS hAb pos hR 1 s hsm (@hcov) jj 0 i z y hz hyU.1 hp
  p053_kernel_application (hAdded.trans hAtAdded) []

theorem exact_interior_energy (nI : (Qi).SourceCore) (nO : (Qo).SourceCore) (p : I) :
    energy CC 1 0 (closed nI nO) (postCap (qphys p)) =
      (gN (L p))^2 * energy OCap 1 0 (old nO) (L p) := by
  let cs := CS
  let q : actual962FullPiece x d n := p
  let y := normalizedCenter x d n hn S q
  let jj : J := .inl q
  let k : Fin (w.Q.D7.charts.finite.size + 1) := 0
  let rho : E4 → ℝ := fun z => gC ((D7 jj).native.projection k z)
  have hCentre := P043GlobalCompactOutgoingEnergy.centre_read x d n S hn anchor w hS p
  have hy := hCentre.1
  have hcompact := hCentre.2.1
  have hcap := hCentre.2.2
  have hOldCover := cov (L p)
  let j := hOldCover.choose
  have hj := hOldCover.choose_spec
  let U := P043GlobalOutgoingChartMetric.copyDomain x d n hn S anchor w hS q j
  have hyU : y ∈ U := ⟨hy,
    P043RotationOutgoingCapParameter.parameter_source x d n hn S anchor w.B hS q y hy,
    Eq.mpr (congrArg (fun point => point ∈ (C j).source) hcap) hj⟩
  let t := family nI nO
  let src := t.value
  let srcSmooth := t.smooth
  let srcCov := fun {a b : J} (A : P026FullBundle.Arrow x d n S hn w.Q.D7.charts.beta a b) z hz v =>
    t.covariant A z hz v
  have hReceivingCover := w.Q.D7.native.covers (postCap (qphys p))
  let i := Classical.choose hReceivingCover
  have hReceivingPoint := Classical.choose_spec hReceivingCover
  let z := Classical.choose hReceivingPoint
  have hReceivingData := Classical.choose_spec hReceivingPoint
  have hz := hReceivingData.1
  have hp := hReceivingData.2
  let base := P043GlobalAddedChartEnergy.baseCore x d n S hn anchor w hS hAb pos hR
    1 src srcSmooth (@srcCov)
  have hChart : nativeJetEnergy (CC).connection (CC).metric base 0 i z =
      (rho y)^2 * nativeJetEnergy (OCap).connection (OCap).metric (old nO) 0 j (C j (param q y)) := by
    p053_kernel_application (exact_chart x d n S hn anchor w hS hAb pos hR)
      [old nO, src, srcSmooth, (@srcCov), i, z, hz, q, j, y, hyU, hp.trans hcompact.symm,
        P043GlobalCompactCapsSourceBound.family_outgoing
          x d n S hn anchor w hS hAb pos hR D26 hphi mu nI nO q]
  have hClosed : base = closed nI nO := by
    p053_kernel_application (P043GlobalCompactCapsSourceBound.core_eq x d n S hn anchor w hS hAb pos hR D26 hphi mu nI nO) []
  have hCoreRead := (congrArg (fun a : Core CC 1 => energy CC 1 0 a (postCap (qphys p))) hClosed).symm
  have hCompactRead := (congrArg (energy CC 1 0 base) hp).symm.trans
    (energy_read CC 1 0 base i z hz)
  have hOldRead := (energy_read OCap 1 0 (old nO) j (C j (L p)) ((C j).map_source hj)).symm.trans
    (congrArg (energy OCap 1 0 (old nO)) ((C j).left_inv hj))
  have hChange := congrArg
    (fun t : E4 => nativeJetEnergy (OCap).connection (OCap).metric (old nO) 0 j t)
    (congrArg (C j) hcap)
  have hRho : rho y = gN (L p) := by
    have hCutoff := P043RotationOutgoingCapCutoff.g_cap x d n S hn anchor w.B hS p
    p053_kernel_application ((congrArg gC hcompact).trans hCutoff.symm) []

  have hFinal := congrArg₂ (fun b e : ℝ => b^2 * e) hRho (hChange.trans hOldRead)
  p053_kernel_application (hCoreRead.trans (hCompactRead.trans (hChart.trans hFinal))) []

#print axioms exact_interior_energy
end Knot036.Neck.OutgoingMass
