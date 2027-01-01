import P043GlobalCompactCapIndependentEnergyPrefix
set_option linter.unusedSectionVars false

set_option maxErrors 1 -- Diagnostic-only first cold check; errors still fail.

/-! Preserved helper: P043GlobalIncomingInverseColumnEnergy. -/
section P043GlobalCompactCapEnergyAssemblyPart2


/-! The reversed actual incoming g-column energy in the unchanged
physical quotient cap. The input is the same compact normalized family;
only the actual inverse zeroth field reading is required. -/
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingInverseColumnEnergyChecked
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

local notation "FA" j => selectedFibre x d n S hS hAb anchor hn (D7 j)
local notation "CA" j => D01NativeCore.originalCoefficients (D7 j).native (D8 j).metric (FA j)
  (P026Connection.selectedCoefficients x d S hS hAb anchor hn (D7 j))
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
    ∀v : Fin r→E4,a.val () z v=
      (P043RotationPhysicalCutoff.gC x d n S hn anchor w.B) ((normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inl j))).projection z) •
        (initialFrame S hS hAb anchor) (s (.inr (.inl j)) z v))

open private colour_trans_smul_of_coordinates from P043GlobalOutgoingChartEnergyAssembly
open private P043OutgoingArgumentTypeDiagnostic.compareRaw
  P043OutgoingArgumentTypeDiagnostic.brief
  P043OutgoingArgumentTypeDiagnostic.boundedSpine
  P043OutgoingArgumentTypeDiagnostic.Difference.path
  P043OutgoingArgumentTypeDiagnostic.Difference.expected
  P043OutgoingArgumentTypeDiagnostic.Difference.actual
  P043OutgoingArgumentTypeDiagnostic.Comparison.difference
  P043OutgoingArgumentTypeDiagnostic.Comparison.popped
  P043OutgoingArgumentTypeDiagnostic.Comparison.uniquePairs
  P043OutgoingArgumentTypeDiagnostic.Comparison.capped
  P043OutgoingArgumentTypeDiagnostic.BoundedSpine.head
  P043OutgoingArgumentTypeDiagnostic.BoundedSpine.args
  P043OutgoingArgumentTypeDiagnostic.BoundedSpine.complete
  from P043GlobalOutgoingChartEnergyAssembly
p043_channel_observe "compact_cap_002_helper_at_incoming_chart" -- P043_CP496_ENERGY_OBSERVATION_ONLY
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 1000000 in
include hread in
theorem at_incoming_chart (m : ℕ) (B : ℝ) (hB : 0≤B)
    (hb : ∀j k,k≤m→∀i z,z∈(D7 j).native.domain i→
      coefficientL1 (Geometry.GG37.nativeMetricFrame (D7 j).native (D8 j).metric i z)
        (P043NativeScalarJets.field (D7 j).native (D8 j).metric g k i z)≤B)
    (i : w.Q.D7.native.Chart) (z : E4) (hz : z∈w.Q.D7.native.domain i)
    (j : incomingCapBall) (y : E4) (hy : y∈(D7 (.inr (.inl j))).native.domain (0 : Fin (w.Q.D7.charts.finite.size + 1)))
    (hp : w.Q.D7.native.projection i z=(D7 (.inr (.inl j))).native.projection (0 : Fin (w.Q.D7.charts.finite.size + 1)) y) :
    nativeJetEnergy Cq gq a m () y≤(multiplierBudget 4 r m B)^2*
      nativeJetEnergy C0 w.Q.D8.metric
        (P043GlobalAddedChartEnergy.baseCore x d n S hn anchor w hS hAb pos hR r s hsm hcov) m i z := by
  run_tac do
    let actualOptions ← Lean.getOptions
    let actualContext ← readThe Lean.Core.Context
    let actualState ← getThe Lean.Core.State
    let actualHeartbeats ← IO.getNumHeartbeats
    let actualGoals ← Lean.Elab.Tactic.getGoals
    let errorCount := actualState.messages.toList.foldl
      (fun (n : Nat) message => if message.severity == .error then n + 1 else n) 0
    pure ()
  let jj : J := .inr (.inl j)
  letI := P043GlobalIncomingChartEnergy.selectedPointNormed x d n S hS hAb hn anchor w j
  letI := P043GlobalIncomingChartEnergy.selectedPointInner x d n S hS hAb hn anchor w j
  letI := P043GlobalIncomingChartEnergy.selectedPointSpace x d n S hS hAb hn anchor w j
  letI := P043GlobalIncomingChartEnergy.selectedPointModule x d n S hS hAb hn anchor w j
  letI := P043GlobalIncomingChartEnergy.selectedPointMulAction x d n S hS hAb hn anchor w j
  letI := P043GlobalIncomingChartEnergy.selectedPointOrderedHSMul
    x d n S hS hAb hn anchor w j (r := r)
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
  letI actualFibreIsBoundedSMul : IsBoundedSMul ℝ (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))) :=
    @NormedSpace.toIsBoundedSMul ℝ (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))) inferInstance
      (selectedFibreNormed x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))).toSeminormedAddCommGroup
      (selectedFibreInner x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))).toNormedSpace
  letI actualFibreContinuousSMul : ContinuousSMul ℝ (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))) :=
    @IsBoundedSMul.continuousSMul ℝ (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1)))
      inferInstance inferInstance inferInstance inferInstance inferInstance actualFibreIsBoundedSMul
  letI actualFibreContinuousConstSMul : ContinuousConstSMul ℝ (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))) :=
    @ContinuousSMul.continuousConstSMul ℝ (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1)))
      inferInstance inferInstance inferInstance actualFibreContinuousSMul
  letI : SMul ℝ (NativeOrdered 4 r
      (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1)))) :=
    ContinuousMultilinearMap.instSMul (R' := ℝ) (A := ℝ)
      (M₁ := fun _ : Fin r => NativeE 4)
      (M₂ := selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1)))
  let t := P043GlobalAddedChartEnergy.addedCore x d n S hn anchor w hS hAb pos hR r s hsm hcov jj
  let raw := t.val (0 : Fin (w.Q.D7.charts.finite.size + 1))
  let rho := fun u=>g ((D7 jj).native.projection (0 : Fin (w.Q.D7.charts.finite.size + 1)) u)
  let U := (D7 jj).native.domain (0 : Fin (w.Q.D7.charts.finite.size + 1))
  have hU : IsOpen U := (D7 jj).native.domain_open (0 : Fin (w.Q.D7.charts.finite.size + 1))
  have ht : ContDiffOn ℝ ∞ raw U := NativeCompactCore.core_smooth t (0 : Fin (w.Q.D7.charts.finite.size + 1))
  have hrho : ContDiffOn ℝ ∞ rho U := by
    have hbeta : w.Q.D7.charts.beta=w.B.D.charts.beta :=
      congrArg (fun D : GG07Data x d n S hn=>D.charts.beta) w.chart_eq
    have hsNormalized : ContDiffOn ℝ ∞
        (fun u : E4 => g ((normalized809Family x d n S hn w.Q.D7.charts.beta jj).projection u))
        (normalized809Family x d n S hn w.Q.D7.charts.beta jj).domain := by
      simpa only [hbeta,Function.comp_def] using
        P043RotationPhysicalCutoff.compact_g_smooth x d n S hn anchor w.B jj
    exact hsNormalized
  run_tac do
    let actualOptions ← Lean.getOptions
    let actualContext ← readThe Lean.Core.Context
    let actualState ← getThe Lean.Core.State
    let actualHeartbeats ← IO.getNumHeartbeats
    let actualGoals ← Lean.Elab.Tactic.getGoals
    let errorCount := actualState.messages.toList.foldl
      (fun (n : Nat) message => if message.severity == .error then n + 1 else n) 0
    pure ()
  have hAddedRead := p043_outgoing_term% "cp600_compact002_added_value_fixed" (
    P043GlobalAddedChartEnergy.added_core_value
      x d n S hn anchor w hS hAb pos hR r s hsm (@hcov) jj)
  have hfield (u : E4) (hu : u ∈ U) (v : Fin r → E4) :
      P043GlobalIncomingChartEnergy.colour x d n S hS hAb hn anchor w j
        ((rho u • raw u) v) = a.val () u v := by
    have H := p043_outgoing_argument_types% "cp602_compact002_hraw_pointwise_type" (hAddedRead u hu v)
    have hColourRead :
        P043GlobalIncomingChartEnergy.colour x d n S hS hAb hn anchor w j (raw u v) =
          (P043InitialFibreInstances.frame x d S hS hAb anchor) (s jj u v) := by
      have hFrameRead := p043_outgoing_term% "cp625_compact002_frame_congr_inferred" (
        congrArg (P043InitialFibreInstances.frame x d S hS hAb anchor) H)
      have hColourApply :
          P043GlobalIncomingChartEnergy.colour x d n S hS hAb hn anchor w j (raw u v) =
            (P043InitialFibreInstances.frame x d S hS hAb anchor)
              ((selectedCoordinates x d n S hS hAb anchor hn (D7 jj)
                (0 : Fin (w.Q.D7.charts.finite.size + 1))) (raw u v)) :=
        p043_outgoing_term% "cp628_compact002_exact_colour_definition" (by rfl)
      dsimp only [raw, t] at hColourApply
      have hColourResult := p043_outgoing_term% "cp631_compact002_colour_trans_inferred" (
        hColourApply.trans
          (p043_outgoing_argument_types% "cp631_compact002_frame_read_middle" hFrameRead))
      dsimp only [raw, t]
      exact p043_outgoing_term% "cp631_compact002_colour_result_expected" (
        p043_outgoing_argument_types% "cp631_compact002_colour_result_goal" hColourResult)
    have hApply := p043_outgoing_term% "cp623_compact002_exact_tensor_smul_apply" (
      ContinuousMultilinearMap.smul_apply (raw u) (rho u) v)
    have hMapped := congrArg
      (P043GlobalIncomingChartEnergy.colour x d n S hS hAb hn anchor w j) hApply
    have hScalar := p043_outgoing_term% "cp623_compact002_exact_named_colour_smul" (
      LinearIsometryEquiv.map_smul
        (e := P043GlobalIncomingChartEnergy.colour x d n S hS hAb hn anchor w j)
        (rho u) (raw u v))
    have hBase := congrArg
      (fun value : InitialFibre x d S hS hAb anchor => rho u • value) hColourRead
    exact hMapped.trans (hScalar.trans (hBase.trans (hread j u hu v).symm))
  run_tac do
    let actualOptions ← Lean.getOptions
    let actualContext ← readThe Lean.Core.Context
    let actualState ← getThe Lean.Core.State
    let actualHeartbeats ← IO.getNumHeartbeats
    let actualGoals ← Lean.Elab.Tactic.getGoals
    let errorCount := actualState.messages.toList.foldl
      (fun (n : Nat) message => if message.severity == .error then n + 1 else n) 0
    pure ()
  have hSmooth := p043_outgoing_term% "cp622_compact002_product_smoothness" (hrho.smul ht)
  have hRaw := p043_outgoing_term% "cp622_compact002_raw_energy" (
    P043GlobalIncomingChartEnergy.raw_energy (r := (p043_outgoing_term% "cp623_compact002_raw_arg_r" (r))) (p043_outgoing_term% "cp623_compact002_raw_arg_x" (x)) (p043_outgoing_term% "cp623_compact002_raw_arg_d" (d)) (p043_outgoing_term% "cp623_compact002_raw_arg_n" (n)) (p043_outgoing_term% "cp623_compact002_raw_arg_S" (S)) (p043_outgoing_term% "cp623_compact002_raw_arg_hS" (hS)) (p043_outgoing_term% "cp623_compact002_raw_arg_hAb" (hAb)) (p043_outgoing_term% "cp623_compact002_raw_arg_hn" (hn)) (p043_outgoing_term% "cp623_compact002_raw_arg_anchor" (anchor)) (p043_outgoing_term% "cp623_compact002_raw_arg_w" (w)) (p043_outgoing_term% "cp623_compact002_raw_arg_D26" (D26)) (p043_outgoing_term% "cp623_compact002_raw_arg_j" (j)) (p043_outgoing_term% "cp623_compact002_raw_arg_a" (p043_outgoing_argument_types% "cp623_compact002_raw_arg_a_types" (a)))
      (p043_outgoing_term% "cp623_compact002_raw_arg_weighted_field" (((fun u=>rho u • raw u) :
        E4 → NativeOrdered 4 r
          (selectedFibre x d n S hS hAb anchor hn (D7 jj)
            (0 : Fin (w.Q.D7.charts.finite.size + 1))))))
      (p043_outgoing_term% "cp623_compact002_raw_arg_U" (U)) (p043_outgoing_term% "cp623_compact002_raw_arg_hU" (hU)) (p043_outgoing_term% "cp623_compact002_raw_arg_hUi" ((Subset.refl _))) (p043_outgoing_term% "cp623_compact002_raw_arg_hSmooth" (p043_outgoing_argument_types% "cp623_compact002_raw_arg_hSmooth_types" (hSmooth))) (p043_outgoing_term% "cp623_compact002_raw_arg_hfield" (
        fun u hu v =>
          p043_outgoing_term% "cp623_compact002_raw_hfield_pointwise" (
            p043_outgoing_argument_types% "cp623_compact002_raw_hfield_pointwise_types" (hfield u hu v)))) (p043_outgoing_term% "cp623_compact002_raw_arg_m" (m)) (p043_outgoing_term% "cp623_compact002_raw_arg_y" (y)) (p043_outgoing_term% "cp623_compact002_raw_arg_hy" (hy)))
  run_tac do
    let actualOptions ← Lean.getOptions
    let actualContext ← readThe Lean.Core.Context
    let actualState ← getThe Lean.Core.State
    let actualHeartbeats ← IO.getNumHeartbeats
    let actualGoals ← Lean.Elab.Tactic.getGoals
    let errorCount := actualState.messages.toList.foldl
      (fun (n : Nat) message => if message.severity == .error then n + 1 else n) 0
    pure ()
  have hAdded := P043GlobalAddedChartEnergy.energy_at_added x d n S hn anchor w hS hAb pos hR
    r s hsm hcov jj m i z y hz hy hp
  have hNative := nativeJetEnergy_eq_jetEnergy (q := r) (CA jj) (D8 jj).metric
    t m (0 : Fin (w.Q.D7.charts.finite.size + 1)) y
  run_tac do
    let actualOptions ← Lean.getOptions
    let actualContext ← readThe Lean.Core.Context
    let actualState ← getThe Lean.Core.State
    let actualHeartbeats ← IO.getNumHeartbeats
    let actualGoals ← Lean.Elab.Tactic.getGoals
    let errorCount := actualState.messages.toList.foldl
      (fun (n : Nat) message => if message.severity == .error then n + 1 else n) 0
    pure ()
  have hBound := scalar_mul_jet_energy_bound ((CA jj).christoffel (0 : Fin (w.Q.D7.charts.finite.size + 1))) ((CA jj).coefficient (0 : Fin (w.Q.D7.charts.finite.size + 1)))
    hU (P026LC.nativeLC_smooth (D7 jj).native (D8 jj).metric (0 : Fin (w.Q.D7.charts.finite.size + 1)))
    (P026Connection.selectedCoefficients_smooth x d S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1)))
    rho raw hrho ht m y hy (Geometry.GG37.nativeMetricFrame (D7 jj).native (D8 jj).metric (0 : Fin (w.Q.D7.charts.finite.size + 1)) y)
    B hB (fun k hk=>hb jj k hk (0 : Fin (w.Q.D7.charts.finite.size + 1)) y hy)
  run_tac do
    let recordMiddle (stage : String) : Lean.Elab.Tactic.TacticM Unit := do
      Lean.Elab.Tactic.withMainContext do
        let goalsBefore ← Lean.Elab.Tactic.getGoals
        let ioBefore ← IO.getNumHeartbeats
        let context ← readThe Lean.Core.Context
        let addedDecl ← Lean.Meta.getLocalDeclFromUserName `hAdded
        let nativeDecl ← Lean.Meta.getLocalDeclFromUserName `hNative
        let tDecl ← Lean.Meta.getLocalDeclFromUserName `t
        let jjDecl ← Lean.Meta.getLocalDeclFromUserName `jj
        let originalMCtx ← Lean.MonadMCtx.getMCtx
        let addedType := (Lean.instantiateMVarsCore originalMCtx addedDecl.type).1
        let nativeType := (Lean.instantiateMVarsCore originalMCtx nativeDecl.type).1
        let tValue? := (tDecl.value? (allowNondep := true)).map
          (fun value => (Lean.instantiateMVarsCore originalMCtx value).1)
        let jjValue? := (jjDecl.value? (allowNondep := true)).map
          (fun value => (Lean.instantiateMVarsCore originalMCtx value).1)
        let addedEq := P043OutgoingArgumentTypeDiagnostic.boundedSpine addedType
        let nativeEq := P043OutgoingArgumentTypeDiagnostic.boundedSpine nativeType
        let rawComparison (lhs rhs : Lean.Expr) : Lean.Json := Id.run do
          let comparison := P043OutgoingArgumentTypeDiagnostic.compareRaw lhs rhs 4096
          let difference := match (P043OutgoingArgumentTypeDiagnostic.Comparison.difference comparison) with
            | none => Lean.Json.null
            | some item => Lean.Json.mkObj [
                ("path", Lean.toJson (P043OutgoingArgumentTypeDiagnostic.Difference.path item)),
                ("left", P043OutgoingArgumentTypeDiagnostic.brief (P043OutgoingArgumentTypeDiagnostic.Difference.expected item)),
                ("right", P043OutgoingArgumentTypeDiagnostic.brief (P043OutgoingArgumentTypeDiagnostic.Difference.actual item))]
          return Lean.Json.mkObj [
            ("left", P043OutgoingArgumentTypeDiagnostic.brief lhs),
            ("right", P043OutgoingArgumentTypeDiagnostic.brief rhs),
            ("work_limit", Lean.toJson (4096 : Nat)),
            ("work_items_popped", Lean.toJson (P043OutgoingArgumentTypeDiagnostic.Comparison.popped comparison)),
            ("unique_pairs", Lean.toJson (P043OutgoingArgumentTypeDiagnostic.Comparison.uniquePairs comparison)),
            ("comparison_capped", Lean.toJson (P043OutgoingArgumentTypeDiagnostic.Comparison.capped comparison)),
            ("first_raw_difference_ignoring_metadata", difference),
            ("raw_agreement_observed", Lean.toJson ((P043OutgoingArgumentTypeDiagnostic.Comparison.difference comparison).isNone && !(P043OutgoingArgumentTypeDiagnostic.Comparison.capped comparison))),
            ("definitional_equality_decided", Lean.toJson false)]
        let eqRecognized := (P043OutgoingArgumentTypeDiagnostic.BoundedSpine.complete addedEq) && (P043OutgoingArgumentTypeDiagnostic.BoundedSpine.complete nativeEq) &&
          (P043OutgoingArgumentTypeDiagnostic.BoundedSpine.head addedEq).isConstOf ``Eq && (P043OutgoingArgumentTypeDiagnostic.BoundedSpine.head nativeEq).isConstOf ``Eq &&
          (P043OutgoingArgumentTypeDiagnostic.BoundedSpine.args addedEq).size == 3 && (P043OutgoingArgumentTypeDiagnostic.BoundedSpine.args nativeEq).size == 3
        let detail := if eqRecognized then (Id.run do
          let middleAdded := (P043OutgoingArgumentTypeDiagnostic.BoundedSpine.args addedEq)[2]!
          let middleNative := (P043OutgoingArgumentTypeDiagnostic.BoundedSpine.args nativeEq)[1]!
          let addedSpine := P043OutgoingArgumentTypeDiagnostic.boundedSpine middleAdded
          let nativeSpine := P043OutgoingArgumentTypeDiagnostic.boundedSpine middleNative
          let mut arguments : Array Lean.Json := #[]
          if (P043OutgoingArgumentTypeDiagnostic.BoundedSpine.complete addedSpine) && (P043OutgoingArgumentTypeDiagnostic.BoundedSpine.complete nativeSpine) &&
              (P043OutgoingArgumentTypeDiagnostic.BoundedSpine.args addedSpine).size == (P043OutgoingArgumentTypeDiagnostic.BoundedSpine.args nativeSpine).size then
            for index in [:(P043OutgoingArgumentTypeDiagnostic.BoundedSpine.args addedSpine).size] do
              arguments := arguments.push (Lean.Json.mkObj [
                ("index", Lean.toJson index),
                ("added_rhs", P043OutgoingArgumentTypeDiagnostic.brief (P043OutgoingArgumentTypeDiagnostic.BoundedSpine.args addedSpine)[index]!),
                ("native_lhs", P043OutgoingArgumentTypeDiagnostic.brief (P043OutgoingArgumentTypeDiagnostic.BoundedSpine.args nativeSpine)[index]!)])
          let copied := match tValue?, jjValue? with
            | some tValue, some jjValue =>
              let jjVariable := Lean.mkFVar jjDecl.fvarId
              let tVariable := Lean.mkFVar tDecl.fvarId
              let tExpanded := tValue.replaceFVars #[jjVariable] #[jjValue]
              let oldVariables := #[tVariable, jjVariable]
              let exactValues := #[tExpanded, jjValue]
              Lean.Json.mkObj [
                ("only_original_local_t_and_jj_copied_values_substituted", Lean.toJson true),
                ("t_value", P043OutgoingArgumentTypeDiagnostic.brief tValue),
                ("jj_value", P043OutgoingArgumentTypeDiagnostic.brief jjValue),
                ("comparison", rawComparison
                  (middleAdded.replaceFVars oldVariables exactValues)
                  (middleNative.replaceFVars oldVariables exactValues))]
            | _, _ => Lean.Json.mkObj [
                ("both_original_local_let_values_present", Lean.toJson false),
                ("no_placeholder_or_substitution_performed", Lean.toJson true)]
          return Lean.Json.mkObj [
            ("unmodified_middle_comparison", rawComparison middleAdded middleNative),
            ("copied_local_let_comparison", copied),
            ("added_rhs_head", P043OutgoingArgumentTypeDiagnostic.brief (P043OutgoingArgumentTypeDiagnostic.BoundedSpine.head addedSpine)),
            ("native_lhs_head", P043OutgoingArgumentTypeDiagnostic.brief (P043OutgoingArgumentTypeDiagnostic.BoundedSpine.head nativeSpine)),
            ("both_native_energy_heads", Lean.toJson (
              (P043OutgoingArgumentTypeDiagnostic.BoundedSpine.head addedSpine).isConstOf ``KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteJets.nativeJetEnergy &&
              (P043OutgoingArgumentTypeDiagnostic.BoundedSpine.head nativeSpine).isConstOf ``KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteJets.nativeJetEnergy)),
            ("added_spine_complete", Lean.toJson (P043OutgoingArgumentTypeDiagnostic.BoundedSpine.complete addedSpine)),
            ("native_spine_complete", Lean.toJson (P043OutgoingArgumentTypeDiagnostic.BoundedSpine.complete nativeSpine)),
            ("added_argument_count", Lean.toJson (P043OutgoingArgumentTypeDiagnostic.BoundedSpine.args addedSpine).size),
            ("native_argument_count", Lean.toJson (P043OutgoingArgumentTypeDiagnostic.BoundedSpine.args nativeSpine).size),
            ("all_observed_argument_shapes", Lean.Json.arr arguments)])
          else Lean.Json.null
        let goalsAfter ← Lean.Elab.Tactic.getGoals
        let ioAfter ← IO.getNumHeartbeats
        pure ()
    recordMiddle "BEFORE_ORIGINAL_LOCAL_T_EXPOSURE"
    let tIdent := Lean.mkIdent `t
    let hNativeIdent := Lean.mkIdent `hNative
    Lean.Elab.Tactic.evalTactic (← `(tactic| dsimp only [$tIdent:ident] at $hNativeIdent:ident))
    recordMiddle "AFTER_ORIGINAL_LOCAL_T_EXPOSURE"
  have hAddedNative := p043_outgoing_term% "cp641_compact002_added_native_equality_inferred" (
    hAdded.trans hNative)
  have hWeightedTarget := p043_outgoing_term% "cp641_compact002_weighted_target_equality_inferred" (
    congrArg (fun E : ℝ => (multiplierBudget 4 r m B)^2 * E) hAddedNative.symm)
  have hBoundTarget := p043_outgoing_term% "cp641_compact002_bounded_original_target_inferred" (
    le_of_le_of_eq hBound hWeightedTarget)
  have hFinal := p043_outgoing_term% "cp625_compact002_final_bound_inferred" (
    le_of_eq_of_le hRaw.symm hBoundTarget)
  exact p043_outgoing_term% "cp625_compact002_final_bound_expected" (
    p043_outgoing_argument_types% "cp625_compact002_final_bound_types" (hFinal))
  run_tac do
    let actualOptions ← Lean.getOptions
    let actualContext ← readThe Lean.Core.Context
    let actualState ← getThe Lean.Core.State
    let actualHeartbeats ← IO.getNumHeartbeats
    let actualGoals ← Lean.Elab.Tactic.getGoals
    let errorCount := actualState.messages.toList.foldl
      (fun (n : Nat) message => if message.severity == .error then n + 1 else n) 0
    pure ()

#print axioms at_incoming_chart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingInverseColumnEnergyChecked

end
end P043GlobalCompactCapEnergyAssemblyPart2
