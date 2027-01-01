import P043GlobalAddedChartReadback
import P043GlobalAddedScalarBounds
import P043GlobalChannelEnergyAssembly
import P043GlobalOutgoingChartEnergyAssembly
import P043GlobalDominatedEnergyIntegration
import P043OutgoingPhysicalMeasurePieces
import P043RotationOutgoingInteriorAtlas
import P043N01CompactReceiver
import P043IncomingPhysicalMeasurePieces
import P043OutgoingPhysicalCapRestriction
import P043IncomingPhysicalCapRestriction
import P043RotationPhysicalCutoffCover
set_option linter.unusedSectionVars false

set_option maxErrors 1 -- Diagnostic-only first cold check; errors still fail.

/-! Preserved helper: P043GlobalIncomingColumnEnergy. -/
section P043GlobalCompactCapEnergyAssemblyPart1


/-! The actual incoming g-column estimate at every same-Q compact point.
Only its literal zeroth-order physical core reading is used; all higher
jets and the intrinsic metric comparison are derived. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
set_option maxRecDepth 8192
open Set Function Filter
open scoped Topology ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingColumnEnergy
open Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre GG28Construction
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open SourceActualIncomingUnknotCollar001
open P043NativeMultiplierEnergy P043NativeTensorAlgebra NativeFiniteJets P037OriginalFlat P039FlatSignedSource
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) [NeZero n] (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion
local notation "J" => Normalized809Index x d n S
local notation "QF" => P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "D7" j => P037PairedNative.atlas x d n S hn anchor w j
local notation "D8" j => P043GlobalAddedChartData.D8 x d n S hn anchor w hS j
local notation "F0" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "C0" => D01NativeCore.originalCoefficients w.Q.D7.native w.Q.D8.metric F0
  (P026Connection.selectedCoefficients x d S hS hAb anchor hn w.Q.D7)
local notation "V" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "Dq" => P043IncomingPhysicalAtlas.cover x d n
local notation "Aq" => P043IncomingPhysicalAtlas.atlas x d n
local notation "gq" => P043IncomingPhysicalMetric.metric x d n hn S anchor w.B hS
local notation "Bq" => P043QuotientCoefficients.adjoint x d S hS hAb anchor D26 Dq
local notation "Rq" r => P043QuotientCoefficients.ordered x d S hS hAb anchor D26 Dq r
local notation "Cq" => coefficients x d S hS hAb anchor Aq gq
local notation "g" => P043RotationPhysicalCutoff.gC x d n S hn anchor w.B
variable (r : ℕ) (a : P043RotationQuotientAtlas.OrderedCore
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

p043_channel_observe "compact_cap_001_at_incoming_chart" -- P043_CP496_ENERGY_OBSERVATION_ONLY
include hread in
theorem at_incoming_chart (m : ℕ) (B : ℝ) (hB : 0≤B)
    (hb : ∀j k,k≤m→∀i z,z∈(D7 j).native.domain i→
      coefficientL1 (Geometry.GG37.nativeMetricFrame (D7 j).native (D8 j).metric i z)
        (P043NativeScalarJets.field (D7 j).native (D8 j).metric g k i z)≤B)
    (i : w.Q.D7.native.Chart) (z : E4) (hz : z∈w.Q.D7.native.domain i)
    (j : incomingCapBall) (y : E4) (hy : y∈(D7 (.inr (.inl j))).native.domain (0 : Fin (w.Q.D7.charts.finite.size + 1)))
    (hp : w.Q.D7.native.projection i z=(D7 (.inr (.inl j))).native.projection (0 : Fin (w.Q.D7.charts.finite.size + 1)) y) :
    nativeJetEnergy C0 w.Q.D8.metric
      (P043GlobalAddedChartEnergy.baseCore x d n S hn anchor w hS hAb pos hR r s hsm hcov) m i z≤
      (multiplierBudget 4 r m B)^2*nativeJetEnergy Cq gq a m () y := by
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
      (E := fun _ : Fin r => NativeE 4) (F := selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1)))
  let F := P043GlobalIncomingChartEnergy.colour x d n S hS hAb hn anchor w j
  let post : NativeOrdered 4 r V→L[ℝ]NativeOrdered 4 r
      (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))) :=
    ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin r=>E4) V _
      F.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let raw := fun u=>post (a.val () u)
  let rho := fun u=>g ((D7 jj).native.projection (0 : Fin (w.Q.D7.charts.finite.size + 1)) u)
  have ht : ContDiffOn ℝ ∞ raw ((D7 jj).native.domain (0 : Fin (w.Q.D7.charts.finite.size + 1))) :=
    post.contDiff.comp_contDiffOn ((NativeCompactCore.core_smooth a ()).mono (fun _ _=>mem_univ _))
  have hf : ∀u,∀v : Fin r→E4,F (raw u v)=a.val () u v := by
    intro u v
    exact F.apply_symm_apply _
  have hrho : ContDiffOn ℝ ∞ rho ((D7 jj).native.domain (0 : Fin (w.Q.D7.charts.finite.size + 1))) := by
    have hbeta : w.Q.D7.charts.beta=w.B.D.charts.beta :=
      congrArg (fun D : GG07Data x d n S hn=>D.charts.beta) w.chart_eq
    have hsNormalized : ContDiffOn ℝ ∞
        (fun u : E4 => g ((normalized809Family x d n S hn w.Q.D7.charts.beta jj).projection u))
        (normalized809Family x d n S hn w.Q.D7.charts.beta jj).domain := by
      simpa only [hbeta,Function.comp_def] using
        P043RotationPhysicalCutoff.compact_g_smooth x d n S hn anchor w.B jj
    exact hsNormalized
  have hAdded := P043GlobalAddedChartEnergy.energy_at_added x d n S hn anchor w hS hAb pos hR
    r s hsm hcov jj m i z y hz hy hp
  have hLocalRead := P043OutgoingAbstractScalarRead.coordinates_read
    (selectedCoordinates x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1)))
    (initialFrame S hS hAb anchor) raw (a.val ()) (s jj) rho
    ((D7 jj).native.domain (0 : Fin (w.Q.D7.charts.finite.size + 1)))
    hf (fun u hu v => hread j u hu v)
  have hLocalBase := P043GlobalAddedChartEnergy.added_energy_of_local
    x d n S hn anchor w hS hAb pos hR r s hsm (@hcov) jj m
  let scaled := P043OutgoingAbstractScalarRead.scaledField raw rho
  have hLocal := hLocalBase scaled
    ((D7 jj).native.domain (0 : Fin (w.Q.D7.charts.finite.size + 1)))
    ((D7 jj).native.domain_open (0 : Fin (w.Q.D7.charts.finite.size + 1)))
    (Subset.refl _) hLocalRead y hy
  have hBound := P043GlobalIncomingChartEnergy.multiplied_energy x d n S hS hAb hn anchor w D26 j a
    raw ((D7 jj).native.domain (0 : Fin (w.Q.D7.charts.finite.size + 1))) ((D7 jj).native.domain_open (0 : Fin (w.Q.D7.charts.finite.size + 1))) (Subset.refl _) ht
    (fun u _ v=>hf u v) rho hrho m y hy B hB (fun k hk=>hb jj k hk (0 : Fin (w.Q.D7.charts.finite.size + 1)) y hy)
  -- Observation only: read the raw tactic goal-list snapshot without pruning it.
  run_tac do
    let rawGoals ← Lean.Elab.Tactic.getGoals
    let outline := fun (e : Lean.Expr) => Lean.Json.mkObj [
      ("head_constant", Lean.toJson (e.getAppFn.constName?.map Lean.Name.toString)),
      ("top_level_application_arguments", Lean.toJson e.getAppArgs.size),
      ("raw_has_expr_mvar_nodes", Lean.toJson e.hasExprMVar),
      ("raw_has_level_mvar_nodes", Lean.toJson e.hasLevelMVar),
      ("raw_has_fvar_nodes", Lean.toJson e.hasFVar),
      ("raw_has_loose_bvars", Lean.toJson e.hasLooseBVars)]
    let mut goalRows : Array Lean.Json := #[]
    for goal in rawGoals do
      let goalDeclaration ← goal.getDecl
      let mut localRows : Array Lean.Json := #[]
      for declaration in goalDeclaration.lctx do
        localRows := localRows.push (Lean.Json.mkObj [
          ("user_name", Lean.toJson declaration.userName.toString),
          ("fvar_id_display", Lean.toJson declaration.fvarId.name.toString),
          ("raw_type", outline declaration.type),
          ("raw_let_value", ((declaration.value? true).map outline).getD Lean.Json.null)])
      goalRows := goalRows.push (Lean.Json.mkObj [
        ("goal_id_display", Lean.toJson goal.name.toString),
        ("raw_goal_type", outline goalDeclaration.type),
        ("raw_goal_declaration_local_context", Lean.Json.arr localRows)])
    pure ()
  exact le_of_eq_of_le (hAdded.trans hLocal) hBound
  -- Observation only: the tactic goal list after the unchanged exact and existing marker.
  run_tac do
    let remainingGoals ← Lean.Elab.Tactic.getGoals
    pure ()

#print axioms at_incoming_chart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingColumnEnergy

end
end P043GlobalCompactCapEnergyAssemblyPart1

