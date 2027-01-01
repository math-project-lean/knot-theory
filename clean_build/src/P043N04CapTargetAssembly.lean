import P043N04CapTargetHodgePrefixAssembly
set_option maxErrors 1


/-! Preserved helper module: P043RotationOutgoingTargetSelfDual. -/
section P043N04CapTargetAssemblyPart8


/-! The actual outgoing physical target produces a genuine self-dual
two-form in every normalized original cap chart, including branch axes. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingTargetSelfDual
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.NormalizedFamily809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry1002 Geometry.GG26CanonicalFibre
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037OriginalFlat P037Hodge P037BandFields P037Matching P037PairedSourceMetric
open P037OutgoingOriginalCap P037OrientedCharts
open P043RotationOutgoingPhysicalTargetSource P043RotationOutgoingPositiveSelfDual
open P043RotationOutgoingPositiveParameter P043RotationNativeLocalField
open ASDNormalConventions ASDCharacteristicNumbers
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (hn : 0<n) (w : P037SameWitness.Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor) (delta mu : ℝ)
  (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local instance : TopologicalSpace
    (SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS
local notation "cover" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS
local notation "param" => P043RotationOutgoingCapParameter.parameter x d n hn S anchor w.B hS
local notation "g" => P037OutgoingOriented.nativeMetric x d n hn S anchor w.B hS
local notation "Chan" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor w.B D26 delta mu
local notation "V" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "F" => initialFrame S hS hAb anchor

p043_cap_observe "two_selfDual_private"
set_option maxHeartbeats 800000 in
private def p043OriginalCapTwoSelfDualProof (s : (Chan).TargetCore) (q : actual962FullPiece x d n) (z : E4)
    (hz : z∈(normalized809Family x d n S hn w.Q.D7.charts.beta (.inl q)).domain) := show (_ : Prop) from by
  letI := CS
  obtain ⟨b,hb⟩ := sign_exists x d n hn S q z
  let j : ((nativeAuxCapInterior x d n) ⊕
      (Geometry.GG41Original.OutgoingChartIndex x d n hn × ℝ)) × Bool :=
    (Sum.inl (capIndex x d n q),b)
  let L := coordinates x d n hn S q b
  have hp := chart_source x d n hn S anchor w hS q b z hz hb
  have hs : z∈(chart (𝓡 4) C (param q) j).source :=
    ⟨P043RotationOutgoingCapParameter.parameter_source x d n hn S anchor w.B hS q z hz,hp⟩
  have hv := chart_value x d n hn S anchor w hS q b z hz
  have hd := chart_derivative x d n hn S anchor w hS q b z hz
  have hj : L z∈(C j).target :=
    Eq.mp (congrArg (fun y : E4 => y∈(C j).target) hv) ((C j).map_source hp)
  let A := P043AlternatingTwoProjection.project
    ((oldTwo x d n S hS hAb anchor hn w D26 delta mu s).val j (L z))
  have hA : calibratedHodge nativeBasis ((g).tensor j (L z)) 1 A=A :=
    old_selfDual x d n S hS hAb anchor hn w D26 delta mu s j (L z) hj
  have hpoint := fun (v : Fin 2 → E4) => show (_ : Prop) from by
    have hslots := P043RotationOutgoingPhysicalTargetSource.two_all_slots
      x d n S hS hAb anchor hn w D26 delta mu pos hR s q z v
    have hordered := P043RotationOutgoingTensorSource.ordered_apply
      x d n S hS hAb anchor hn w
      (oldTwo x d n S hS hAb anchor hn w D26 delta mu s) q z v
    have hlocal := localField_chart x d S hS hAb anchor (𝓡 4) C cover
      (oldTwo x d n S hS hAb anchor hn w D26 delta mu s) (param q) j z hs v
    have hread := hslots.trans (hordered.trans (congrArg (F).symm hlocal))
    have hright : (F).symm
        ((oldTwo x d n S hS hAb anchor hn w D26 delta mu s).val j
          ((param q).trans (C j) z)
          (fun k=>fderiv ℝ ((param q).trans (C j)) z (v k)))=
        (F).symm (A (fun k=>L (v k))) := by
      have hcoord := congrArg
        (fun y : NativeE 4 =>
          (oldTwo x d n S hS hAb anchor hn w D26 delta mu s).val j y
            (fun k=>fderiv ℝ ((param q).trans (C j)) z (v k))) hv
      have hderivative := congrArg
        (fun T : E4 →L[ℝ] NativeE 4 =>
          (oldTwo x d n S hS hAb anchor hn w D26 delta mu s).val j (L z)
            (fun k=>T (v k))) hd
      have hproject := (old_project_apply x d n S hS hAb anchor hn w D26 delta mu s j (L z) hj
        (fun k=>L (v k))).symm
      have hvalue := hcoord.trans (hderivative.trans hproject)
      exact congrArg (F).symm hvalue
    have hpullback := P030GG42Retained.alternatingPullbackEquiv_apply 2 L (F).symm A v
    exact hread.trans (hright.trans hpullback.symm)
  have hr := ContinuousAlternatingMap.ext
    (f := (sourceSection x d n S hS hAb anchor hn w D26 delta mu pos hR s).two q z)
    («g» := P030GG42Retained.alternatingPullbackEquiv 2 L (F).symm A)
    hpoint
  have htransport := calibratedHodge_pullback nativeBasis
    (sourceTensor x d n S hn anchor w hS (.inl q) z) ((g).tensor j (L z))
    L (F).symm 1 1 (by norm_num) (by norm_num)
    (by simpa only [one_mul,mul_one] using positive x d n hn S q b z hz hb)
    (metric x d n hn S anchor w hS q b z hz) A
  have hfixed := congrArg
    (fun T : NativeE 4 [⋀^Fin 2]→L[ℝ]V => P030GG42Retained.alternatingPullbackEquiv 2 L (F).symm T) hA
  have hstart := congrArg
    (fun T : E4 [⋀^Fin 2]→L[ℝ]AdjointModel =>
      calibratedHodge nativeBasis (sourceTensor x d n S hn anchor w hS (.inl q) z) 1 T) hr
  exact hstart.trans (htransport.trans (hfixed.trans hr.symm))

p043_cap_observe "two_selfDual"
theorem two_selfDual :
    p043_cap_two_slots_whole_type% (@p043OriginalCapTwoSelfDualProof.{u}) :=
  @p043OriginalCapTwoSelfDualProof.{u}

p043_cap_observe "two_selfDual_whole_alias_guard"
run_cmd do
  let privateInfo ← Lean.getConstInfo ``p043OriginalCapTwoSelfDualProof
  let publicInfo ← Lean.getConstInfo ``two_selfDual
  let publicValue ← match publicInfo with
    | .thmInfo info => pure info.value
    | _ => throwError "Original cap self-duality must remain an ordinary theorem"
  unless publicInfo.type == privateInfo.type && publicInfo.levelParams == privateInfo.levelParams do
    throwError "Cap self-duality alias changed its full type or universe parameters"
  unless publicValue.consumeMData == Lean.Expr.const privateInfo.name
      (privateInfo.levelParams.map Lean.Level.param) do
    throwError "Cap self-duality alias is not the unapplied whole private proof constant"
  let expectedNames : Array String :=
    #["x", "d", "n", "", "S", "hS", "hAb", "anchor", "hn", "w", "D26", "delta", "mu", "pos", "hR", "s", "q", "z", "hz"]
  let mut rest := publicInfo.type
  for idx in List.range expectedNames.size do
    let .forallE name _ body info := rest.consumeMData |
      throwError "Cap self-duality is missing an original argument"
    unless info == (if idx == 3 then Lean.BinderInfo.instImplicit else Lean.BinderInfo.default) do
      throwError "Cap self-duality changed original argument explicitness"
    if idx != 3 then
      unless name == Lean.Name.mkSimple expectedNames[idx]! do
        throwError "Cap self-duality changed original argument name or order"
    rest := body
  let mut result := rest.consumeMData
  for _ in List.range 32 do
    match result with
    | .letE _ _ value body _ => result := (body.instantiate1 value).consumeMData
    | _ => pure ()
  unless result.getAppFn.isConstOf ``Eq && result.getAppArgs.size == 3 do
    throwError "Cap self-duality lost the original complete equality"
  pure ()

p043_cap_observe "two_selfDual_literal_original_api"
#check (fun (s : (Chan).TargetCore) (q : actual962FullPiece x d n) (z : E4)
    (hz : z∈(normalized809Family x d n S hn w.Q.D7.charts.beta (.inl q)).domain) =>
  (two_selfDual x d n S hS hAb anchor hn w D26 delta mu pos hR s q z hz :
    calibratedHodge nativeBasis (sourceTensor x d n S hn anchor w hS (.inl q) z) 1
      ((sourceSection x d n S hS hAb anchor hn w D26 delta mu pos hR s).two q z)=
      (sourceSection x d n S hS hAb anchor hn w D26 delta mu pos hR s).two q z))


#print axioms p043OriginalCapTwoSelfDualProof
#print axioms two_selfDual
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingTargetSelfDual

end
end P043N04CapTargetAssemblyPart8
