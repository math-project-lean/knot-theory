import P053KernelApplication
import FrameTransfer
import NativePairNorm
import K036SourceInverse
import K036SourceAllOrders
import K036IncomingDeep
import K036IncomingField
import OriginalRestriction
import RetainedPairNorm

/-! The incoming native cap mass at order zero is the restriction of the
actual compact source energy to the incoming cap. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12288
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 240000
set_option linter.unusedSectionVars false

namespace Knot036.Neck
open Set Function Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold BigOperators ENNReal
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingBallNative001
open SourceActualIncomingPhysicalMeasure001 SourceActualTwoCapMeasurePartition
open KnotHolonomy.P043OriginalWeight
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG02.Incoming809 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre GG28Construction
open P037IncomingAuxiliary P037IncomingGeometry P037IncomingMeasure P037OriginalFlat P039FlatSignedSource
open P043NativeTensorAlgebra NativeFiniteJets P043GlobalOrderedChannelEnergy
open P043GlobalCompactCapsSourceBound

private theorem incoming_zero_jet_smul {r k : ℕ} {E : Type*} {V : Type*}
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
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  [NeZero n] (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (w : P037SameWitness.Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
    S (fun _ => True))

local instance capMassData1 : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance capMassData2 : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance capMassData3 : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance capMassData4 : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance capMassData5 : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion
local instance capMassData6 : MeasurableSpace incomingCapBall := borel _
local instance capMassData7 : BorelSpace incomingCapBall := ⟨rfl⟩
local instance capMassData8 : MeasurableSpace (ActualIncomingNativeCap x d) := borel _
local instance capMassData9 : BorelSpace (ActualIncomingNativeCap x d) := ⟨rfl⟩

local notation "rate" => effectiveRate (reducible := fun _ => True) (delta := S.delta)
local notation "μ₀" => (fun side : Bool => -rate side)
local notation "CC" => P043N01ActualChannels.compact (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w)
  (hphi:=hphi) (mu:=μ₀) (pos:=pos) (hReduction:=hR)
local notation "QI" => P043N01ActualChannels.caps (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=D26)
  (reducible:=fun _ => True) (mu:=μ₀) false
local notation "ON" => P043N01CapWeights.Incoming.channel x d n hn S hS hAb anchor w.B
  (rate false) (μ₀ false)
local notation "ICS" => P037IncomingShort.chartedSpace x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le
local notation "gN" => P043RotationIncomingCapCutoff.g x d n S hn anchor w.B
local notation "gC" => P043RotationPhysicalCutoff.gC x d n S hn anchor w.B
local notation "Inc" => P043GlobalCompactIncomingEnergy.inclusion x d n S
local notation "castBall" => incomingNativeBallMap n
local notation "capVol" =>
  ((n : ℝ≥0∞)⁻¹ • incomingActualMetricVolume x d S hn : Measure incomingCapBall)

variable (nI : (P043N01ActualChannels.caps (x:=x) (d:=d) (n:=n) (S:=S)
    (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=D26)
    (reducible:=fun _ => True)
    (mu:=fun side => -effectiveRate (reducible:=fun _ => True) (delta:=S.delta) side) false).SourceCore)
  (nO : (P043N01ActualChannels.caps (x:=x) (d:=d) (n:=n) (S:=S)
    (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=D26)
    (reducible:=fun _ => True)
    (mu:=fun side => -effectiveRate (reducible:=fun _ => True) (delta:=S.delta) side) true).SourceCore)

local notation "oldN" => P043RotationIncomingEnergy.oldCore x d n hn S hS hAb anchor w.B D26 nI
local notation "coreC" => P043RotationCompactCaps.core x d n S hS hAb anchor hn w pos hR D26 nI nO
local notation "N" => ActualIncomingNativeCap x d
local notation "F" => family x d n S hn anchor w hS hAb pos hR D26 hphi μ₀ nI nO
local notation "J" => Normalized809Index x d n S
local notation "D7" j => P037PairedNative.atlas x d n S hn anchor w j
local notation "D8" j => P043GlobalAddedChartData.D8 x d n S hn anchor w hS j
local notation "i0" => (0 : Fin (w.Q.D7.charts.finite.size + 1))


section IncomingChart
local instance capMassData10 : NormedAddCommGroup (InitialFibre x d S hS hAb anchor) :=
  P043InitialFibreInstances.normed x d S hS hAb anchor
local instance capMassData11 : InnerProductSpace ℝ (InitialFibre x d S hS hAb anchor) :=
  P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "Cbase" => D01NativeCore.originalCoefficients w.Q.D7.native w.Q.D8.metric
  (selectedFibre x d n S hS hAb anchor hn w.Q.D7)
  (P026Connection.selectedCoefficients x d S hS hAb anchor hn w.Q.D7)
local notation "Aphys" => P043IncomingPhysicalAtlas.atlas x d n
local notation "gphys" => P043IncomingPhysicalMetric.metric x d n hn S anchor w.B hS
local notation "Cphys" => coefficients x d S hS hAb anchor Aphys gphys

local notation "V" => InitialFibre x d S hS hAb anchor
theorem incoming_mass_chart (r : ℕ) (a : P043RotationQuotientAtlas.OrderedCore
    (P043IncomingPhysicalAtlas.cover x d n) (InitialFibre x d S hS hAb anchor)
    (P043QuotientCoefficients.adjoint x d S hS hAb anchor D26 (P043IncomingPhysicalAtlas.cover x d n))
    (P043QuotientCoefficients.ordered x d S hS hAb anchor D26 (P043IncomingPhysicalAtlas.cover x d n) r))
  (s : Normalized809Index x d n S→E4→NativeOrdered 4 r AdjointModel)
  (hsm : ∀i,ContDiffOn ℝ ∞ (s i) (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain)
  (hcov : ∀{i j}(A : P026FullBundle.Arrow x d n S hn w.Q.D7.charts.beta i j) z,
    z∈A.base.source→∀v:Fin r→E4,s j (A.base z) (fun k=>fderiv ℝ A.base z (v k))=(P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR).E A z (s i z v))
  (hread : ∀j : incomingCapBall,∀z,
    z∈(normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inl j))).domain→
    ∀v : Fin r→E4,s (.inr (.inl j)) z v=
      (P043RotationPhysicalCutoff.gC x d n S hn anchor w.B) ((normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inl j))).projection z) •
        (initialFrame S hS hAb anchor).symm (a.val () z v))
    (i : w.Q.D7.native.Chart) (z : E4) (hz : z∈w.Q.D7.native.domain i)
    (j : incomingCapBall) (y : E4) (hy : y∈(D7 (.inr (.inl j))).native.domain (0 : Fin (w.Q.D7.charts.finite.size + 1)))
    (hp : w.Q.D7.native.projection i z=(D7 (.inr (.inl j))).native.projection (0 : Fin (w.Q.D7.charts.finite.size + 1)) y) :
    nativeJetEnergy Cbase w.Q.D8.metric
      (P043GlobalAddedChartEnergy.baseCore x d n S hn anchor w hS hAb pos hR r s hsm (@hcov)) 0 i z =
      (gC ((D7 (.inr (.inl j))).native.projection i0 y)) ^ 2 *
        nativeJetEnergy Cphys gphys a 0 () y := by
  let jj : J := .inr (.inl j)
  letI := P043GlobalIncomingChartEnergy.selectedPointNormed x d n S hS hAb hn anchor w j
  letI := P043GlobalIncomingChartEnergy.selectedPointInner x d n S hS hAb hn anchor w j
  letI := P043GlobalIncomingChartEnergy.selectedPointSpace x d n S hS hAb hn anchor w j
  letI := P043GlobalIncomingChartEnergy.selectedPointModule x d n S hS hAb hn anchor w j
  letI := P043GlobalIncomingChartEnergy.selectedPointMulAction x d n S hS hAb hn anchor w j
  letI actualFibreTopologicalAddGroup : IsTopologicalAddGroup (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))) :=
    @SeminormedAddCommGroup.toIsTopologicalAddGroup (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1)))
      (GG28Construction.selectedFibreNormed x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))).toSeminormedAddCommGroup
  letI : ContinuousAdd (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))) :=
    actualFibreTopologicalAddGroup.toContinuousAdd
  letI : AddCommMonoid (NativeOrdered 4 r
      (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1)))) :=
    ContinuousMultilinearMap.addCommMonoid (R := ℝ)
      (M₁ := fun _ : Fin r => NativeE 4)
      (M₂ := selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1)))
  letI : TopologicalSpace (NativeOrdered 4 r
      (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1)))) :=
    ContinuousMultilinearMap.instTopologicalSpace (𝕜 := ℝ)
      (E := fun _ : Fin r => NativeE 4) («F» := selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1)))
  let col := P043GlobalIncomingChartEnergy.colour x d n S hS hAb hn anchor w j
  let post : NativeOrdered 4 r V→L[ℝ]NativeOrdered 4 r
      (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))) :=
    ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin r=>E4) V _
      col.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let raw := fun u=>post (a.val () u)
  let rho := fun u=>gC ((D7 jj).native.projection (0 : Fin (w.Q.D7.charts.finite.size + 1)) u)
  have ht : ContDiffOn ℝ ∞ raw ((D7 jj).native.domain (0 : Fin (w.Q.D7.charts.finite.size + 1))) :=
    post.contDiff.comp_contDiffOn ((NativeCompactCore.core_smooth a ()).mono (fun _ _=>mem_univ _))
  have hf : ∀u,∀v : Fin r→E4,col (raw u v)=a.val () u v := by
    intro u v
    exact col.apply_symm_apply _
  have hAdded := P043GlobalAddedChartEnergy.energy_at_added x d n S hn anchor w hS hAb pos hR
    r s hsm (@hcov) jj 0 i z y hz hy hp
  have hLocalRead := P043OutgoingAbstractScalarRead.coordinates_read
    (selectedCoordinates x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1)))
    (initialFrame S hS hAb anchor) raw (a.val ()) (s jj) rho
    ((D7 jj).native.domain (0 : Fin (w.Q.D7.charts.finite.size + 1)))
    hf (fun u hu v => hread j u hu v)
  have hLocalBase := P043GlobalAddedChartEnergy.added_energy_of_local
    x d n S hn anchor w hS hAb pos hR r s hsm (@hcov) jj 0
  let scaled := P043OutgoingAbstractScalarRead.scaledField raw rho
  have hLocal := hLocalBase scaled
    ((D7 jj).native.domain (0 : Fin (w.Q.D7.charts.finite.size + 1)))
    ((D7 jj).native.domain_open (0 : Fin (w.Q.D7.charts.finite.size + 1)))
    (Subset.refl _) hLocalRead y hy
  have hRaw := P043GlobalIncomingChartEnergy.raw_energy x d n S hS hAb hn anchor w D26 j a
    raw ((D7 jj).native.domain i0) ((D7 jj).native.domain_open i0) (Subset.refl _) ht
    (fun u _ v => hf u v) 0 y hy
  let conn := D01NativeCore.originalCoefficients (D7 jj).native (D8 jj).metric
    (selectedFibre x d n S hS hAb anchor hn (D7 jj))
    (P026Connection.selectedCoefficients x d S hS hAb anchor hn (D7 jj))
  let frame := Geometry.GG37.nativeMetricFrame (D7 jj).native (D8 jj).metric i0 y
  have hScale := incoming_zero_jet_smul (conn.christoffel i0) (conn.coefficient i0) raw rho frame y
  have hWeighted := congrArg (fun e : ℝ => (rho y)^2 * e) hRaw
  p053_kernel_application ((hAdded.trans hLocal).trans (hScale.trans hWeighted)) []

end IncomingChart

end Knot036.Neck
end
