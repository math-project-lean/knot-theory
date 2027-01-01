import P043RetainedCovariantEnergy
import P043NativeMultiplierEnergy
import P053E29OriginalQuotientCoefficients
import P043GlobalAddedChartData
import P043RotationIncomingSourceMetric
import P043GlobalMetricGerm
import P043CovariantLocalNaturality
import P043RotationQuotientCore
import P043InitialFibreInstances
import P043RotationOutgoingRefinementEnergy
import P043GlobalOrderedChannelEnergy
import P043GlobalAddedChartReadback
import P043RotationCompactFullData
import P043RotationCanonicalSourceReadbacks
import P043GlobalCylinderEnergy
import P043RotationIncomingEnergy

set_option linter.unusedSectionVars false

set_option maxErrors 1 -- P043_REPORT_FIRST_ACTUAL_ERROR

namespace P043ChannelDiagnosticObserver
open Lean Elab Command
syntax (name := p043ChannelObserve) "p043_channel_observe " str command : command
@[command_elab p043ChannelObserve]
def elabObserver : CommandElab := fun stx => do
  let label := stx[1].isStrLit?.getD "invalid_label"
  try
    elabCommand stx[2]
  finally
    let st : Lean.Elab.Command.State ← get
    let mut rows : Array Lean.Json := #[]
    let mut errors : Nat := 0
    let mut warnings : Nat := 0
    for msg in st.messages.toList do
      if msg.severity == .error then
        errors := errors + 1
        rows := rows.push (Lean.Json.mkObj [("severity", Lean.toJson "error"),
          ("text", Lean.toJson (← msg.toString))])
      else if msg.severity == .warning then
        warnings := warnings + 1
        rows := rows.push (Lean.Json.mkObj [("severity", Lean.toJson "warning"),
          ("text", Lean.toJson (← msg.toString))])
    pure ()
end P043ChannelDiagnosticObserver

/-! Preserved helper: P043GlobalRetainedMultiplier. -/
section P043GlobalChannelEnergyAssemblyPart1

/-! The actual retained copy before multiplication need only exist locally.
Its full jet is the original retained gauge copy; the multiplier estimate
therefore does not require an artificial global unweighted core. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalRetainedMultiplier
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG06.Rescue809
open Geometry.GG02.OriginalFrame809
open GG28Construction P026Connection P026SelectedDerivative
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open NativeFiniteJets P043RetainedCovariantStep P043NativeTensorAlgebra
open P026TensorAllSlots P043NativeMultiplierEnergy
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
local notation "C" => selectedCoefficients x d S hS hAb anchor hn D7
variable (gcap : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
  (D8 : GG08Data x d n S hn gcap D7) (M : ModelBundle x d S anchor hn D7)
  (D31 : GG31Data x d n S hS hAb anchor hn gcap D7 D8 M)
local notation "Conn" => D01NativeCore.originalCoefficients D7.native D8.metric F C
variable (i : D7.native.Chart) (p : Completion.Surface d.disk)
  (bp : retained949Domain x d n S p)
  (hi : D7.charts.finite.index i = .inr (.inr (.inl ⟨p,bp⟩)))
local notation "Q" => retainedOriginalGauge x d S p bp
variable {r : ℕ}
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) r) (s : OriginalCore S r R)
local notation "J" => copiedJet x d n S hS hAb anchor hn D7 i p bp R s

include D31 hi in
theorem raw_jet (m : ℕ) (z : E4) (hz : z∈D7.native.domain i) :
    jet ((Conn).christoffel i) ((Conn).coefficient i) (J 0) m z=J m z := by
  induction m generalizing z with
  | zero => rfl
  | succ m ih =>
    rw [jet_succ,←orderedCovariantTensor_eq_derivative Conn i]
    have hgerm : jet ((Conn).christoffel i) ((Conn).coefficient i) (J 0) m =ᶠ[𝓝 z] J m := by
      filter_upwards [(D7.native.domain_open i).mem_nhds hz] with y hy
      exact ih y hy
    exact (orderedCovariantTensor_congr_germ Conn i _ _ z (ih z hz) hgerm).trans
      (copiedJet_I02_step x d n S hS hAb anchor hn D7 i p bp hi R s
        gcap D8 M D31 m z hz)

include D31 hi in
theorem raw_energy (m : ℕ) (z : E4) (hz : z∈D7.native.domain i) :
    jetEnergy ((Conn).christoffel i) ((Conn).coefficient i) (J 0) m
      (Geometry.GG37.nativeMetricFrame D7.native D8.metric i z) z=
      nativeJetEnergy (originalNativeConnection S hS) (originalNativeMetric S hS)
        s m (.inl p) (Q z) := by
  letI := S.completion.ambientT2
  have hzq := gauge_mapsTo x d n S hn D7 i p bp hi hz
  rw [←nativeJetPairing_self_eq_energy (originalNativeConnection S hS)
    (originalNativeMetric S hS) s m (.inl p) (Q z) hzq]
  unfold jetEnergy nativeJetPairing
  apply Finset.sum_congr rfl
  intro j hj
  rw [raw_jet x d n S hS hAb anchor hn D7 gcap D8 M D31 i p bp hi R s j z hz]
  apply (nativeOrderedEnergy_eq_intrinsic D8.metric i z hz (J j z)).trans
  exact P043RetainedCovariantMetric.ordered_pairing_read x d n S hS hAb anchor hn
    gcap D7 D8 i p bp hi z hz _ _ _ _
    (copiedJet_read x d n S hS hAb anchor hn D7 i p bp R s j z)
    (copiedJet_read x d n S hS hAb anchor hn D7 i p bp R s j z)

include D31 hi in
theorem multiplied_raw_energy
    (rho : E4→ℝ) (U : Set E4) (hU : IsOpen U) (hUi : U⊆D7.native.domain i)
    (hrho : ContDiffOn ℝ ∞ rho U)
    (m : ℕ) (z : E4) (hz : z∈U) (B : ℝ) (hB : 0≤B)
    (hjets : ∀k≤m,coefficientL1 (Geometry.GG37.nativeMetricFrame D7.native D8.metric i z)
      (jet ((Conn).christoffel i) (0 : E4→E4→L[ℝ]ℝ→L[ℝ]ℝ)
        (scalarSeed rho) k z)≤B) :
    jetEnergy ((Conn).christoffel i) ((Conn).coefficient i) (fun y=>rho y • J 0 y) m
      (Geometry.GG37.nativeMetricFrame D7.native D8.metric i z) z ≤
      (multiplierBudget 4 r m B)^2 *
        nativeJetEnergy (originalNativeConnection S hS) (originalNativeMetric S hS)
          s m (.inl p) (Q z) := by
  rw [←raw_energy x d n S hS hAb anchor hn D7 gcap D8 M D31 i p bp hi R s m z (hUi hz)]
  exact scalar_mul_jet_energy_bound ((Conn).christoffel i) ((Conn).coefficient i)
    hU ((P026LC.nativeLC_smooth D7.native D8.metric i).mono hUi)
    ((selectedCoefficients_smooth x d S hS hAb anchor hn D7 i).mono hUi) rho (J 0) hrho
    ((copiedJet_smooth x d n S hS hAb anchor hn D7 i p bp hi R s 0).mono hUi)
    m z hz (Geometry.GG37.nativeMetricFrame D7.native D8.metric i z) B hB hjets

#print axioms raw_jet
#print axioms raw_energy
#print axioms multiplied_raw_energy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalRetainedMultiplier

end
end P043GlobalChannelEnergyAssemblyPart1

/-! Preserved helper: P043GlobalIncomingChartEnergy. -/
section P043GlobalChannelEnergyAssemblyPart2


/-! Actual incoming cap energy in the auxiliary selection with this
original incoming chart added. The underlying compact Q and physical cap
are unchanged. The metric and coefficient readbacks imply all-rank and
all-order energy equality, then the true scalar multiplier estimate. -/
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingChartEnergy
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualIncomingUnknotCollar001
open Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre GG28Construction
open P026Connection P026SelectedDerivative P037OriginalFlat P043RotationNativeCoordinates
open NativeFiniteJets P039FlatSignedSource P043NativeTensorAlgebra P043NativeMultiplierEnergy
universe u
private theorem metricTensor_congr {X : Type u} [TopologicalSpace X]
    (A : NativeAtlasData X) (g h : NativeMetricData A) (he : g=h)
    (i : A.Chart) (z : A.Model) : g.tensor i z=h.tensor i z :=
  congrArg (fun G : NativeMetricData A => G.tensor i z) he


/-! Normalize the identity-map and zero-source-coefficient specialization
in generic normed spaces before its unchanged physical selected-fibre use. -/
universe uE uV uW
p043_channel_observe "incoming_identity_jets_supplier"
private theorem constant_zero_identity_jets
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Γ Δ : E→E→L[ℝ]E→L[ℝ]E)
    (A : E→E→L[ℝ]V→L[ℝ]V) (hA : A=0) (T : V→L[ℝ]W)
    {r : ℕ} (s : E→P026TensorAllSlots.Tensor r E V)
    (t : E→P026TensorAllSlots.Tensor r E W)
    (U : Set E) (hU : IsOpen U)
    (hΓ : ContDiffOn ℝ ∞ Γ U) (hΔ : ContDiffOn ℝ ∞ Δ univ)
    (hs : ContDiffOn ℝ ∞ s U) (ht : ContDiffOn ℝ ∞ t univ)
    (hread : ∀y∈U,∀b : Fin r→E,t y b=T (s y b))
    (hmetric : ∀y∈U,Γ y=Δ y)
    (k : ℕ) (z : E) (hz : z∈U) (b : Fin (r+k)→E) :
    jet Δ (0 : E→E→L[ℝ]W→L[ℝ]W) t k z b=T (jet Γ A s k z b) := by
  subst A
  have hD : fderiv ℝ (id : E→E) = fun _ => ContinuousLinearMap.id ℝ E := by
    funext y
    exact fderiv_id
  have H := P043CovariantLocalNaturality.flat_all_jets Γ Δ id T s t U univ
    hU isOpen_univ (fun _ _=>mem_univ _) hΓ hΔ contDiffOn_id hs ht
    (by
      intro y hy a
      simpa only [id_eq,fderiv_id,ContinuousLinearMap.id_apply] using hread y hy a)
    (by
      intro y hy u v
      have hDD : fderiv ℝ (fderiv ℝ (id : E→E)) y = 0 := by
        rw [hD]
        exact fderiv_const_apply _
      simpa only [id_eq,hDD,fderiv_id,ContinuousLinearMap.id_apply,zero_apply,zero_add] using
        congrArg (fun L : E→L[ℝ]E→L[ℝ]E=>L u v) (hmetric y hy)) k z hz b
  simpa only [id_eq,fderiv_id,ContinuousLinearMap.id_apply] using H

#print axioms constant_zero_identity_jets
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (hn : 0<n) (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor) (a : incomingCapBall)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "idx" => (Sum.inr (Sum.inl a) : Normalized809Index x d n S)
local notation "D7" => P037PairedNative.atlas x d n S hn anchor w idx
local notation "i0" => (0 : Fin (w.Q.D7.charts.finite.size + 1))
local notation "g" => (P043GlobalAddedChartData.D8 x d n S hn anchor w hS idx).metric
local notation "Aq" => P043IncomingPhysicalAtlas.atlas x d n
local notation "gq" => P043IncomingPhysicalMetric.metric x d n hn S anchor w.B hS
local notation "Dq" => P043IncomingPhysicalAtlas.cover x d n
local notation "V" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "F" => selectedFibre x d n S hS hAb anchor hn D7
local instance selectedPointNormed : NormedAddCommGroup (F i0) :=
  selectedFibreNormed x d n S hS hAb anchor hn D7 i0
local instance selectedPointInner : InnerProductSpace ℝ (F i0) :=
  selectedFibreInner x d n S hS hAb anchor hn D7 i0
local instance selectedPointSpace : NormedSpace ℝ (F i0) :=
  (selectedFibreInner x d n S hS hAb anchor hn D7 i0).toNormedSpace
local instance selectedPointModule : Module ℝ (F i0) :=
  (selectedFibreInner x d n S hS hAb anchor hn D7 i0).toNormedSpace.toModule
local instance selectedPointMulAction : MulAction ℝ (F i0) :=
  (selectedFibreInner x d n S hS hAb anchor hn D7 i0).toNormedSpace.toModule.toDistribMulAction.toMulAction
local notation "e" => selectedCoordinates x d n S hS hAb anchor hn D7
local notation "C" => selectedCoefficients x d S hS hAb anchor hn D7
local notation "Conn" => D01NativeCore.originalCoefficients (D7).native g F C
local notation "ConnQ" => coefficients x d S hS hAb anchor Aq gq
local notation "Bq" => P043QuotientCoefficients.adjoint x d S hS hAb anchor D26 Dq
local notation "Rq" r => P043QuotientCoefficients.ordered x d S hS hAb anchor D26 Dq r


p043_channel_observe "incoming_colour"
def colour : F i0≃ₗᵢ[ℝ]V :=
  (e i0).trans (P043InitialFibreInstances.frame x d S hS hAb anchor)


theorem metric_read (z : E4) (hz : z∈(D7).native.domain i0) :
    (g).tensor i0 z=(gq).tensor () z := by
  exact (metricTensor_congr (D7).native _ _
    (P043GlobalAddedChartData.metric_read x d n S hn anchor w hS idx) i0 z).trans
    (P043RotationIncomingSourceMetric.metric_read x d n S hS hn anchor w a z hz)


theorem lc_read (z : E4) (hz : z∈(D7).native.domain i0) :
    P026LC.nativeLC (D7).native g i0 z=P026LC.nativeLC Aq gq () z := by
  have he : (g).tensor i0=ᶠ[𝓝 z](gq).tensor () := by
    filter_upwards [((D7).native.domain_open i0).mem_nhds hz] with y hy
    exact metric_read x d n S hS hn anchor w a y hy
  have hq : z∈(Aq).domain () := mem_univ z
  have hs : ∀ᶠ y in 𝓝 z,∀v t,(gq).tensor () y v t=(gq).tensor () y t v :=
    Eventually.of_forall (fun y=>(gq).symmetric () y (mem_univ y))
  exact P043GlobalMetricGerm.coefficient_eq ((g).tensor i0) ((gq).tensor ()) z
    (((g).smooth i0).contDiffAt (((D7).native.domain_open i0).mem_nhds hz))
    (((gq).smooth ()).contDiffAt (((Aq).domain_open ()).mem_nhds hq))
    ((g).symmetric i0 z hz) ((g).positive i0 z hz) hs ((gq).positive () z hq) he

variable {r : ℕ} (s : P043RotationQuotientAtlas.OrderedCore
    (P043IncomingPhysicalAtlas.cover x d n) (InitialFibre x d S hS hAb anchor)
    (P043QuotientCoefficients.adjoint x d S hS hAb anchor D26 (P043IncomingPhysicalAtlas.cover x d n))
    (P043QuotientCoefficients.ordered x d S hS hAb anchor D26 (P043IncomingPhysicalAtlas.cover x d n) r))


p043_channel_observe "incoming_raw_jets"
theorem raw_jets (t : E4→NativeOrdered 4 r (F i0))
    (U : Set E4) (hU : IsOpen U) (hUi : U⊆(D7).native.domain i0)
    (ht : ContDiffOn ℝ ∞ t U)
    (hread : ∀y∈U,∀v : Fin r→E4,colour x d n S hS hAb hn anchor w a (t y v)=s.val () y v)
    (k : ℕ) (z : E4) (hz : z∈U) (v : Fin (r+k)→E4) :
    orderedCovariantTensorJet ConnQ s k () z v=
      colour x d n S hS hAb hn anchor w a
        (jet ((Conn).christoffel i0) ((Conn).coefficient i0) t k z v) := by
  let T := (colour x d n S hS hAb hn anchor w a).toContinuousLinearEquiv.toContinuousLinearMap
  have hc := incoming_coefficient_zero x d S hS hAb anchor hn D7 i0 a rfl
  have hNative := congrArg
    (fun J : E4 → NativeOrdered 4 (r+k) V => J z v)
    (P043NativeMultiplierEnergy.orderedCovariantTensorJet_eq_jet
      (A := Aq) («V» := fun _ : (Aq).Chart => V) (q := r) ConnQ s k ())
  refine hNative.trans ?_
  have H := constant_zero_identity_jets (E := E4) («V» := F i0) (W := V)
    (P026LC.nativeLC (D7).native g i0) (P026LC.nativeLC Aq gq ())
    (C i0) hc T t (s.val ()) U hU
    ((P026LC.nativeLC_smooth (D7).native g i0).mono hUi)
    (P026LC.nativeLC_smooth Aq gq ()) ht (NativeCompactCore.core_smooth s ())
    (by
      intro y hy b
      simpa only [T,LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        ContinuousLinearEquiv.coe_coe] using (hread y hy b).symm)
    (fun y hy=>lc_read x d n S hS hn anchor w a y (hUi hy)) k z hz v
  exact H



#print axioms colour
#print axioms metric_read
#print axioms lc_read
#print axioms raw_jets
#print axioms metricTensor_congr
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingChartEnergy

end
end P043GlobalChannelEnergyAssemblyPart2
