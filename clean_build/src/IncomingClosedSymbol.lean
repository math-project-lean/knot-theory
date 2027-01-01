import K036ExplicitApplication
import CapCoefficients
import IncomingCentre
import OriginalProjection
import AddedCapsRead
import CapClosedIntegral
import AtlasRead
import IncomingReadPair
import PhysicalEscapes
import AddedFlat
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5020000
set_option synthInstance.maxHeartbeats 390000
set_option maxRecDepth 12500

open Set Filter Topology Manifold
open scoped Topology ContDiff Manifold

namespace Knot036.Added
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
  SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingBallNative001
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P043OriginalWeight
open Geometry.GG02.NormalizedFamily809 Geometry.GG02.Outgoing809 Geometry.GG26CanonicalFibre Geometry.GG41Original
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P036OriginalTargetDensity P037SameWitness P037OriginalFlat
open Knot036.Atlas

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True))

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion
local instance : T2Space (ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  outgoingNativeAuxiliary_hausdorff x d n hn
local instance : T2Space (ActualOutgoingAuxiliaryPhysicalCap x d) :=
  outgoingAuxiliary_hausdorff x d

local notation "rate" => effectiveRate (reducible := fun _ => True) (delta := S.delta)
local notation "μ₀" => (fun side : Bool => -rate side)
local notation "Cap" => P043N01ActualChannels.caps (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=D26)
  (reducible:=fun _ => True) (mu:=μ₀)
local notation "G" => P043RotationCompactCaps.linear x d n S hS hAb anchor hn w pos hR D26
local notation "G₀" => P043RotationCompactCapsTarget.linear x d n S hS hAb anchor hn w pos hR D26
  (rate false) (-rate false) (rate true) (-rate true)
local notation "Obs" => Knot036.SelectedOutput.observation x d n S hS hAb anchor hn w pos hR
local notation "full" => P043GlobalSelectedSourceEnergy.fullData x d n S hn anchor w hS hAb pos hR
local notation "ch" => normalized809Family x d n S hn w.Q.D7.charts.beta
local notation "g" => P043RotationPhysicalCutoff.gC x d n S hn anchor w.B
local notation "frame" => initialFrame S hS hAb anchor

open Geometry.GG02 GG28Construction P026Connection P030ExactHodge
open Knot036.Cutoff NativeFiniteJets P053N12OriginalChannelDifferential P043ChannelMeasureTransport
open P043RotationPhysicalCutoff
local notation "D7" j:arg => P037PairedNative.atlas x d n S hn anchor w j
local notation "D8" j:arg => P043GlobalAddedChartData.D8 x d n S hn anchor w hS j
local notation "FA" j:arg => selectedFibre x d n S hS hAb anchor hn (D7 j)
local notation "HA" j:arg => selectedHodgeTwo x d n S hn w.Q.g (D7 j) (D8 j) (FA j)
local notation "i₀" => (0 : Fin (w.Q.D7.charts.finite.size + 1))
local notation "enc" j:arg => selectedCoordinates x d n S hS hAb anchor hn (D7 j) i₀
local notation "g₁" j:arg => (D8 j).metric
local notation "π₁" j:arg => (D7 j).native.projection (i₀)
local notation "dom" j:arg => (D7 j).native.domain (i₀)
local notation "CC" => P043N01CompactReceiver.compactChannel x d n S hS hAb pos anchor hn w hphi μ₀ hR
local notation "BL" => P053N12OriginalActualDifferentials.closedLaws
  x d n S hS hAb pos anchor hn w hR hphi μ₀
local notation "CL" => P053N12OriginalActualDifferentials.capLaws
  x d n S hS hAb anchor hn w D26 (reducible := fun _ => True) μ₀
local notation "Col" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup Col := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ Col := P043InitialFibreInstances.inner x d S hS hAb anchor

local notation "NU" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor w.B D26 (rate false) (-rate false)
local notation "ng" => P043IncomingPhysicalMetric.metric x d n hn S anchor w.B hS
local notation "D" => nativeCore (NU) (CL false)
local notation "F" => (frame).symm

local notation "QF" => P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "readOne" => P043RotationFullOrderedSection.Data.value («D» := QF) (r := 1)

private theorem incoming_id_germ
    (a b : E4 → E4 →L[ℝ] E4 →L[ℝ] ℝ) (z : E4)
    (h : ∀ᶠ y in 𝓝 z, ∀ v u, b y v u = a y v u) :
    ∀ᶠ y in 𝓝 z, ∀ v u, b y (fderiv ℝ (@id E4) y v) (fderiv ℝ (@id E4) y u) = a y v u := by
  simp only [fderiv_id, ContinuousLinearMap.id_apply]
  exact h

private theorem incoming_eventually_read
    (z : E4) (U : Set E4)
    (A R : E4 → (Fin 1 → E4) → AdjointModel)
    (hU : U ∈ 𝓝 z)
    (h : ∀ y ∈ U, ∀ r : Fin 1 → E4, A y r = R y r) :
    ∀ᶠ y in 𝓝 z, ∀ v : E4, A y ![v] = R y ![fderiv ℝ (@id E4) y v] := by
  filter_upwards [hU] with y hy
  intro v
  simpa only [fderiv_id, ContinuousLinearMap.id_apply] using h y hy ![v]

private theorem incoming_pair_read (z : E4)
    (A R : (Fin 2 → E4) → AdjointModel × AdjointModel)
    (h : ∀ r : Fin 2 → E4, A r = R r) :
    ∀ v : Fin 2 → E4, A v = R (fun k => fderiv ℝ (@id E4) z (v k)) := by
  intro v
  simpa only [fderiv_id, ContinuousLinearMap.id_apply] using h v

private abbrev incomingSourceZero (M : OriginalNativeAnalyticChannel) : M.SourceCore := 0
private abbrev incomingTargetZero (M : OriginalNativeAnalyticChannel) : M.TargetCore := 0

-- Keep the two differentials, the two transports and the subtraction on abstract
-- channels until all their carriers and module instances have been fixed.
private abbrev incomingClosedAt
    (M : OriginalNativeAnalyticChannel)
    (N : OriginalNativeAnalyticChannel)
    (O : OriginalNativeAnalyticChannel)
    (bm : NativeAdjointLaws M.atlas M.atlasLaws M.colour M.adjoint)
    (bn : NativeAdjointLaws N.atlas N.atlasLaws N.colour N.adjoint)
    (P : N.SourceCore × O.SourceCore → M.SourceCore)
    (T : N.TargetCore × O.TargetCore → M.TargetCore)
    (s : N.SourceCore) (f : M.Base → ℝ) (p : M.Base)
    (l : N.atlas.Chart) (y : N.atlas.Model) : Prop :=
  SymbolAt M (nativeCore M bm (P (s,incomingSourceZero O)) -
    T (nativeCore N bn s,incomingTargetZero O)) f p
    (sourceEnergy N 0 s (N.atlas.projection l y))

theorem incoming_closed_symbol (s : (Cap false).SourceCore) (q : incomingCapBall) (z : E4)
    (hz : z ∈ (ch (.inr (.inl q))).domain) :
    k036_call (incomingClosedAt (CC) (NU) (Cap true))
      [BL,CL false,runLinear G,runLinear G₀,s,g,(ch (.inr (.inl q))).projection z,(),z] := by
  let j : Normalized809Index x d n S := .inr (.inl q)
  let t := k036_call (runLinear D) [s]
  let s₀ := incomingSourceZero (Cap true)
  let t₀ := incomingTargetZero (Cap true)
  let a := k036_call (@id ((CC).SourceCore)) [k036_call (runLinear G) [(s,s₀)]]
  let b := k036_call (@id ((CC).TargetCore)) [k036_call (runLinear G₀) [(t,t₀)]]
  let L := ContinuousLinearEquiv.refl ℝ E4
  let ψ : E4 → E4 := id
  have hT : fderiv ℝ ψ z = L.toContinuousLinearMap := fderiv_id
  have hψ : ContDiffAt ℝ ∞ ψ z := contDiffAt_id
  have ht : 0 < L.toLinearMap.det := by
    change 0 < LinearMap.det (LinearMap.id : E4 →ₗ[ℝ] E4)
    simp
  have hx : z ∈ dom j := by k036_done hz
  have hn' := incoming_cap_domain x d n hn S hS hAb anchor w D26 z
  have hy : ψ z ∈ (NU).atlas.domain () := by k036_done hn'
  have hg₀ := incoming_metric_germ x d n S hS anchor hn w q z hx
  have hmetric := hg₀.self_of_nhds
  have hg := k036_call (incoming_id_germ) [(g₁ j).tensor i₀,(ng).tensor (),z,hg₀]
  have hs := k036_call (added_star x d n S hS hAb anchor hn w j z (Y := Col) (b := ((ng).tensor () (ψ z))))
    [L,F,ht,hmetric]
  have hm := k036_call (flat_lc)
    [(g₁ j).tensor i₀,(ng).tensor (),z,ψ,L,hψ,hT,
      added_smooth x d n S hS anchor hn w j z hx,
      k036_call (smooth_metric NU) [(),ψ z,hy],hg]
  have ha := incoming_coefficient_zero x d n S hS hAb anchor hn w q z
  have hb : ∀ v u, (NU).connection.coefficient () z v u = 0 := by intros; rfl
  have hf := P043CompactCutoffCovariantBounds.paired_g_smooth x d n S hn anchor w
  have hpos : ∀ p, 0 ≤ g p := fun p => (Knot036.Quadrant.closed x d n S hn anchor w.B p).2.1
  have hU := ((D7 j).native.domain_open (i₀)).mem_nhds hx
  have hw : ∀ᶠ y in 𝓝 z, g ((π₁ j) y) ≠ 0 →
      (CC).weight.val ((π₁ j) y) = (NU).weight.val ((NU).atlas.projection () (ψ y)) := by
    filter_upwards [hU] with y hy'
    k036_done incoming_compact_weight x d n hn S hS hAb pos anchor w hR D26 hphi q y hy'
  let readAt := k036_call (readOne) [k036_call (full) [a],j]
  let lhsOne := fun (y : E4) (r : Fin 1 → E4) => readAt y r
  let rhsOne := fun (y : E4) (r : Fin 1 → E4) => g ((π₁ j) y) • F (s.val () y r)
  have hread := k036_call (full_caps_incoming x d n hn S hS hAb pos anchor w hR D26 hphi)
    [s,s₀,q]
  have he := k036_call (incoming_eventually_read) [z,dom j,lhsOne,rhsOne,hU,hread]
  let lhsPair := k036_call (Obs) [b,j,z]
  let rhsPair := fun r : Fin 2 → E4 => g ((π₁ j) z) •
    (F (t.1.val () z Fin.elim0),F (t.2.val.val () z r))
  have hpair := k036_call (incoming_pair x d n hn S hS hAb pos anchor w hR D26)
    [t,t₀,q,z,hz]
  have hp := k036_call (incoming_pair_read) [z,lhsPair,rhsPair,hpair]
  k036_bind (flat_local x d n S hS hAb pos anchor hn w hR hphi μ₀ (BL) a b (g) hf hpos j z hx (NU))
    from_slots [CL false,s,(),ψ,hy,L,F,Equiv.refl (Fin 4),
      hψ,hT,hmetric,hs,ha,hb,hm,hw,he,hp]

#print axioms incoming_closed_symbol
end Knot036.Added
end
