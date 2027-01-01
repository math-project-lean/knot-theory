import K036ExplicitApplication
import OutgoingWindow
import CapCoefficients
import OriginalProjection
import CapClosedIntegral
import OutgoingCentre
import AtlasRead
import OutgoingZone
import PhysicalEscapes
import OutgoingReadPair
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
local notation "full" => P043GlobalSelectedSourceEnergy.fullData x d n S hn anchor w hS hAb pos hR
local notation "ch" => normalized809Family x d n S hn w.Q.D7.charts.beta
local notation "g" => P043RotationPhysicalCutoff.gC x d n S hn anchor w.B
local notation "frame" => initialFrame S hS hAb anchor
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local notation "newC" => P043OutgoingPhysical.charts x d n hn S anchor w.B hS
local notation "I" => P043OutgoingPhysical.ChartIndex x d n hn S anchor w.B hS
local notation "φ[" q "," j "]" => P043GlobalOutgoingChartMetric.coordinateChange x d n hn S anchor w hS q j
local notation "U[" q "," j "]" => P043GlobalOutgoingChartMetric.copyDomain x d n hn S anchor w hS q j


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

local notation "NU" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor w.B D26 (rate true) (-rate true)
local notation "ng" => P043OutgoingPhysical.metric x d n hn S anchor w.B hS
local notation "D" => nativeCore (NU) (CL true)
local notation "F" => (frame).symm

local notation "QF" => P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "readOne" => P043RotationFullOrderedSection.Data.value («D» := QF) (r := 1)

private theorem outgoing_metric_at (a b : E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (P : E4 →L[ℝ] E4) (L : E4 ≃L[ℝ] E4) (hP : P = L.toContinuousLinearMap)
    (h : ∀ v u, b (P v) (P u) = a v u) : ∀ v u, b (L v) (L u) = a v u := by
  subst P
  exact h

private theorem outgoing_eventually_read
    (z : E4) (U V : Set E4) (ψ : E4 → E4)
    (A R : E4 → (Fin 1 → E4) → AdjointModel)
    (hU : U ∈ 𝓝 z) (hV : ∀ᶠ y in 𝓝 z, ψ y ∈ V)
    (h : ∀ y ∈ U, ψ y ∈ V → ∀ r : Fin 1 → E4,
      A y r = R y (fun k => fderiv ℝ ψ y (r k))) :
    ∀ᶠ y in 𝓝 z, ∀ v : E4, A y ![v] = R y ![fderiv ℝ ψ y v] := by
  filter_upwards [hU,hV] with y hy hv
  intro v
  apply (h y hy hv ![v]).trans
  apply congrArg (R y)
  funext k
  fin_cases k
  rfl

private abbrev outgoingSourceZero (M : OriginalNativeAnalyticChannel) : M.SourceCore := 0
private abbrev outgoingTargetZero (M : OriginalNativeAnalyticChannel) : M.TargetCore := 0

-- Keep the two differentials, the two transports and the subtraction on abstract
-- channels until all their carriers and module instances have been fixed.
private abbrev outgoingClosedAt
    (M : OriginalNativeAnalyticChannel)
    (N : OriginalNativeAnalyticChannel)
    (O : OriginalNativeAnalyticChannel)
    (bm : NativeAdjointLaws M.atlas M.atlasLaws M.colour M.adjoint)
    (bn : NativeAdjointLaws N.atlas N.atlasLaws N.colour N.adjoint)
    (P : O.SourceCore × N.SourceCore → M.SourceCore)
    (T : O.TargetCore × N.TargetCore → M.TargetCore)
    (s : N.SourceCore) (f : M.Base → ℝ) (p : M.Base)
    (l : N.atlas.Chart) (y : N.atlas.Model) : Prop :=
  SymbolAt M (nativeCore M bm (P (outgoingSourceZero O,s)) -
    T (outgoingTargetZero O,nativeCore N bn s)) f p
    (sourceEnergy N 0 s (N.atlas.projection l y))

theorem outgoing_closed_symbol (s : (Cap true).SourceCore) (q : actual962FullPiece x d n)
    (i : I) (z : E4) (hz : z ∈ U[q,i.1]) (hi : φ[q,i.1] z ∈ (newC i).target)
    (L : E4 ≃L[ℝ] E4) (ht : 0 < L.toLinearMap.det)
    (hT : fderiv ℝ φ[q,i.1] z = L.toContinuousLinearMap) :
    k036_call (outgoingClosedAt (CC) (NU) (Cap false))
      [BL,CL true,runLinear G,runLinear G₀,s,g,(ch (.inl q)).projection z,i,φ[q,i.1] z] := by
  letI := CS
  let j : Normalized809Index x d n S := .inl q
  let t := k036_call (runLinear D) [s]
  let s₀ := outgoingSourceZero (Cap false)
  let t₀ := outgoingTargetZero (Cap false)
  let a := k036_call (@id ((CC).SourceCore)) [k036_call (runLinear G) [(s₀,s)]]
  let b := k036_call (@id ((CC).TargetCore)) [k036_call (runLinear G₀) [(t₀,t)]]
  let ψ := φ[q,i.1]
  have hψ : ContDiffAt ℝ ∞ ψ z :=
    ψ.contMDiffOn_toFun.contDiffOn.contDiffAt (ψ.open_source.mem_nhds hz.2)
  have hx : z ∈ dom j := by k036_done hz.1
  have hy : ψ z ∈ (NU).atlas.domain i := by k036_done hi
  have hg := outgoing_metric_germ x d n hn S hS anchor w q i z hz
  have hmetric := k036_call (outgoing_metric_at)
    [(g₁ j).tensor i₀ z,(ng).tensor i (ψ z),fderiv ℝ (fun y : E4 => ψ y) z,L,hT,hg.self_of_nhds]
  have hs := k036_call (added_star x d n S hS hAb anchor hn w j z (Y := Col) (b := ((ng).tensor i (ψ z))))
    [L,F,ht,hmetric]
  have hm := k036_call (flat_lc)
    [(g₁ j).tensor i₀,(ng).tensor i,z,(fun y : E4 => ψ y),L,hψ,hT,
      added_smooth x d n S hS anchor hn w j z hx,
      k036_call (smooth_metric NU) [i,ψ z,hy],hg]
  have ha := outgoing_coefficient_zero x d n S hS hAb anchor hn w q z
  have hb : ∀ v u, (NU).connection.coefficient i (ψ z) v u = 0 := by intros; rfl
  have hf := P043CompactCutoffCovariantBounds.paired_g_smooth x d n S hn anchor w
  have hpos : ∀ p, 0 ≤ g p := fun p => (Knot036.Quadrant.closed x d n S hn anchor w.B p).2.1
  have hU := (P043GlobalOutgoingChartMetric.copyDomain_open x d n hn S anchor w hS q i.1).mem_nhds hz
  have hV : ∀ᶠ y in 𝓝 z, ψ y ∈ (newC i).target :=
    hψ.continuousAt.eventually ((newC i).open_target.mem_nhds hi)
  have hw : ∀ᶠ y in 𝓝 z, g ((π₁ j) y) ≠ 0 →
      (CC).weight.val ((π₁ j) y) = (NU).weight.val ((NU).atlas.projection i (ψ y)) := by
    filter_upwards [hU,hV] with y hy' hv
    k036_done outgoing_compact_weight x d n hn S hS hAb pos anchor w hR D26 hphi q i y hy' hv
  let readAt := k036_call (readOne) [k036_call (full) [a],j]
  let lhsOne := fun (y : E4) (r : Fin 1 → E4) => readAt y r
  let rhsOne := fun (y : E4) (r : Fin 1 → E4) => g ((π₁ j) y) • F (s.val i (ψ y) r)
  have hread := k036_call (outgoing_source x d n hn S hS hAb pos anchor w hR D26 hphi)
    [s₀,s,q,i]
  have he := k036_call (outgoing_eventually_read)
    [z,U[q,i.1],(newC i).target,(fun y : E4 => ψ y),lhsOne,rhsOne,hU,hV,hread]
  have hp := k036_call (outgoing_pair x d n hn S hS hAb pos anchor w hR D26)
    [t₀,t,q,i,z,hz,hi]
  k036_bind (flat_local x d n S hS hAb pos anchor hn w hR hphi μ₀ (BL) a b (g) hf hpos j z hx (NU))
    from_slots [CL true,s,i,(fun z : E4 => ψ z),hy,L,F,Equiv.refl (Fin 4),
      hψ,hT,hmetric,hs,ha,hb,hm,hw,he,hp]

#print axioms outgoing_closed_symbol
end Knot036.Added
end
