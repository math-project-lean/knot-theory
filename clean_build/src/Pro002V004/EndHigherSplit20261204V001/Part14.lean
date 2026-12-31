import Pro002V004.OriginalActualBodyHigherAssembly
import Pro002V004.OriginalEndNativeTimeReferenceAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualReferenceTargetAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002CompactSmoothNativeReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeakEquationBridge
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeLimitTools
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeTupleBound
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrderedTensorProducts
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactBodyWeightHasAllItsNormalizedPhysicalJetBounds
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Geometry.Manifold.BumpFunction
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisWeakDensityTransport
import Pro002V004.OriginalCompactLocalReferenceAssembly
import Pro002V004.OriginalReferenceRealizedRowsWithoutTargetFrame
import Mathlib.Order.Interval.Finset.Nat
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceEndSlabsHaveLiteralCompactFullAxisPlateaus
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientTensorTimeTransport
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeScalarCutoffs
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherCompletedBodyAdmission
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002JetMeasurabilityAndDensity
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Pro002V004.OriginalEndFiniteOverlapEnergy
import Pro002V004.OriginalEndNativeSourceAndLocalSlot
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002GivenEndNonempty
import Pro002V004.EndHigherSplit20261204V001.Part13

/- Exact current V004 provider body; ordinary full-kernel validation required. -/
section EndHigherProofUnit14

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDMeasuredPRO002JetMeasurabilityAndDensity
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationOrderedScalarProducts
open OriginalASDRegularSourcePRO002RealizationHigherWeightCore
open OriginalASDRegularSourcePRO002RealizationScalarCoreExtension
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open scoped Topology ContDiff Manifold ENNReal BigOperators InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

open private jet_local_energy_of_pointwise supported_strip_bound_of_dense_core
  sum_sq_le_of_leibniz_slot_bound from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy

namespace Pro002V004.OriginalEndMeasuredSupportedScalarMultipliers
universe u v

/-- The actual source frames measure each literal scalar-product jet. The
original core is admitted by its original smoothness, orbifold condition and
the finite Leibniz bound; no target equivalence enters this admission. -/
theorem actual_source_frames_admit_each_bounded_scalar_product_core
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    ∀ (k : ℕ) (phi : P → ℝ)
      (hphi : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ phi),
      ASDDomains.OrbifoldScalar S.bundle S.atlas phi →
      let Jphi := OriginalASDDataToCoulombQuotient.originalRealScalarJet
        S.metricData.metric phi hphi
      ∀ C : ℝ, 0 ≤ C →
        (∀ n, n ≤ k → ∀ (q : P)
          (alpha : Fin (CovariantSobolev.tensorRank 0 n) → Fin 4),
          ‖Jphi n q (fun i => CovariantSobolev.metricFrame S.metricData.metric q (alpha i))‖ ≤ C) →
      ∀ b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint 1 k,
        ∃ c : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint 1 k,
          c.val.val = (fun q => phi q • b.val.val q) := by
  classical
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro k phi hphi hOrb Jphi C hC hCoeff b
  let cb : ASDAdjoint.CovariantTensor S.bundle 1 := fun q => phi q • b.val.val q
  have hSmooth : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel cb :=
    actual_original_native_smooth_tensor_scalar_mul S 1 phi b.val.val hphi b.val.property.1
  have hOrbCb : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 1 cb :=
    actual_original_orbifold_smooth_tensor_scalar_mul S 1 phi hOrb b.val.val b.property
  let d (j : Fin (k+1)) : ℝ :=
    (Fintype.card (CovariantSobolev.JetIndex (n := 4)
      (r := ASDDomains.coefficientDimension) 1 j.val) : ℝ) *
      (orderedParts (List.finRange j.val)).length * C
  have hLp : ∀ j : Fin (k+1), MemLp
      (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) cb j) 2 S.measure := by
    have hSum : MemLp (fun q => ∑ l : Fin (k+1),
        ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b.val.val l q‖)
        2 S.measure :=
      memLp_finsetSum Finset.univ (fun l _ => (b.val.property.2 l).norm)
    intro j
    have hMeasured : AEStronglyMeasurable
        (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) cb j) S.measure :=
      (actual_source_frames_measure_the_same_smooth_weighted_jet S hFrame
        (fun _ => 1) measurable_const 1 j.val cb hSmooth).aestronglyMeasurable
    refine hSum.of_le_mul (c := d j) hMeasured (Eventually.of_forall ?_)
    intro q
    have h := same_literal_scalar_product_jets_have_the_actual_uniform_pointwise_bound
      S hGeom phi (fun _ => 1) b.val.val hphi b.val.property.1 k
        C hC (by simpa only [one_mul] using hCoeff) j q
    have hNonneg : 0 ≤ ∑ l : Fin (k+1),
        ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b.val.val l q‖ :=
      Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    simpa only [cb,d,one_smul,Real.norm_eq_abs,abs_of_nonneg hNonneg] using h
  exact ⟨⟨⟨cb,hSmooth,hLp⟩,hOrbCb⟩,rfl⟩

/-- The admitted actual core multiplication extends on the unchanged
original source closure, retaining the literal zeroth-slot read. -/
theorem actual_source_frames_extend_each_bounded_scalar_to_the_original_source
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    ∀ (k : ℕ)
      (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure k))
      (hSX : (SX : Set (ASDLinearization.SourceSpace S.measure k)) =
        ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint k)
      (phi : P → ℝ) (hphi : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ phi),
      ASDDomains.OrbifoldScalar S.bundle S.atlas phi →
      let Jphi := OriginalASDDataToCoulombQuotient.originalRealScalarJet
        S.metricData.metric phi hphi
      ∀ (B C : ℝ), (∀ q, ‖phi q‖ ≤ B) → 0 ≤ C →
        (∀ n, n ≤ k → ∀ (q : P)
          (alpha : Fin (CovariantSobolev.tensorRank 0 n) → Fin 4),
          ‖Jphi n q (fun i => CovariantSobolev.metricFrame S.metricData.metric q (alpha i))‖ ≤ C) →
      ∃ M : SX →L[ℝ] SX,
        (∀ b : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference S.nativeAdjoint k,
          ∃ c : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
              S.measure S.reference S.nativeAdjoint k,
            c.val.val = (fun q => phi q • b.val.val q) ∧
            M (actualOriginalCoreInSourceSubmodule S k SX hSX b) =
              actualOriginalCoreInSourceSubmodule S k SX hSX c) ∧
        (∀ x : SX, (fun q => (M x : ASDLinearization.SourceSpace S.measure k)
            (0 : Fin (k+1)) q) =ᵐ[S.measure]
          fun q => phi q • (x : ASDLinearization.SourceSpace S.measure k)
            (0 : Fin (k+1)) q) := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro k SX hSX phi hphi hOrb Jphi B C hB hC hCoeff
  have endHigherPacketP14L183 := same_literal_scalar_core_images_have_a_uniform_native_bound
    S hGeom k SX hSX phi hphi C hC hCoeff
  let Cb : ℝ := endHigherPacketP14L183.choose
  have _hCb : 0 ≤ Cb := endHigherPacketP14L183.choose_spec.1
  have hNorm := endHigherPacketP14L183.choose_spec.2
  apply same_literal_scalar_core_action_extends_on_the_original_source
    S k SX hSX phi hphi B Cb hB
  intro b
  have endHigherPacketP14L188 := actual_source_frames_admit_each_bounded_scalar_product_core
    S hFrame hGeom k phi hphi hOrb C hC hCoeff b
  run_tac do
    let names : Array Lean.Name := #[`c, `hc]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP14L188).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"endhigher_tail_P14L188_{i}"
        let h := Lean.mkFVar cursor
        let ty ← Lean.Meta.whnf (← Lean.Meta.inferType h)
        if i + 1 == names.size then
          let (hid, g1) ← goal.note name h (some ty)
          pure (g1, hid)
        else if ty.isAppOfArity ``_root_.Exists 2 then
          let a := ty.getAppArgs[0]!
          let pred := ty.getAppArgs[1]!
          let u ← Lean.Meta.getLevel a
          let val := Lean.mkAppN (Lean.mkConst ``Classical.choose [u]) #[a, pred, h]
          let (xid, g1) ← (← goal.define name a val).intro1P
          g1.withContext do
            let tail := (Lean.mkApp pred (Lean.mkFVar xid)).headBeta
            let spec := Lean.mkAppN (Lean.mkConst ``Classical.choose_spec [u]) #[a, pred, h]
            let (hid, g2) ← g1.note tailName spec (some tail)
            pure (g2, hid)
        else if ty.isAppOfArity ``And 2 then
          let a := ty.getAppArgs[0]!
          let c := ty.getAppArgs[1]!
          let left := Lean.mkAppN (Lean.mkConst ``And.left) #[a, c, h]
          let right := Lean.mkAppN (Lean.mkConst ``And.right) #[a, c, h]
          let (_, g1) ← goal.note name left (some a)
          let (hid, g2) ← g1.note tailName right (some c)
          pure (g2, hid)
        else
          Lean.throwError "Unexpected same-packet output at {name}: {ty}"
      goal := nextGoal
      cursor := nextCursor
    Lean.Elab.Tactic.replaceMainGoal [goal]
  exact ⟨c,hc,hNorm b c hc⟩

/-- A family bound on the actual scalar jets gives one supported native
multiplier bound before the family index is chosen. The operator acts on the
unchanged original SourceSet. Its all-order support and local energy estimate
come from the actual scalar-product cores and their dense completion. -/
theorem same_uniform_actual_scalar_jets_supply_supported_original_source_multipliers
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    ∀ (k : ℕ) (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure k))
      (hSX : (SX : Set (ASDLinearization.SourceSpace S.measure k)) =
        ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint k)
      (A : Type v) (phi : A → P → ℝ)
      (hphi : ∀ a, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (phi a))
      (hOrb : ∀ a, ASDDomains.OrbifoldScalar S.bundle S.atlas (phi a))
      (closedStrip openStrip : A → Set P)
      (hClosed : ∀ a, IsClosed (closedStrip a))
      (hOpen : ∀ a, MeasurableSet (openStrip a))
      (hInside : ∀ a, closedStrip a ⊆ openStrip a)
      (hZero : ∀ a q, q ∉ closedStrip a → phi a q = 0)
      (hValue : ∀ a q, ‖phi a q‖ ≤ 1)
      (C : ℝ) (hC : 0 ≤ C),
      (∀ a n, n ≤ k → ∀ (q : P)
        (alpha : Fin (CovariantSobolev.tensorRank 0 n) → Fin 4),
        ‖OriginalASDDataToCoulombQuotient.originalRealScalarJet S.metricData.metric
          (phi a) (hphi a) n q
            (fun i => CovariantSobolev.metricFrame S.metricData.metric q (alpha i))‖ ≤ C) →
    ∃ D : ℝ, 0 < D ∧ ∀ a : A, ∃ M : SX →L[ℝ] SX,
      ‖M‖ ≤ D ∧
      (∀ b : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint k,
        ∃ c : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference S.nativeAdjoint k,
          c.val.val = (fun q => phi a q • b.val.val q) ∧
          M (actualOriginalCoreInSourceSubmodule S k SX hSX b) =
            actualOriginalCoreInSourceSubmodule S k SX hSX c) ∧
      ∀ x : SX,
        ((fun q => (M x : ASDLinearization.SourceSpace S.measure k) 0 q) =ᵐ[S.measure]
          fun q => phi a q • (x : ASDLinearization.SourceSpace S.measure k) 0 q) ∧
        (∀ j : Fin (k+1), ∀ᵐ q ∂S.measure, q ∉ openStrip a →
          (M x : ASDLinearization.SourceSpace S.measure k) j q = 0) ∧
        ‖M x‖ ^ 2 ≤ D ^ 2 * ∑ j : Fin (k+1),
          ∫ q in openStrip a, ‖(x : ASDLinearization.SourceSpace S.measure k) j q‖ ^ 2
            ∂S.measure := by
  classical
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro k SX hSX A phi hphi hOrb
    closedStrip openStrip hClosed hOpen hInside hZero hValue C hC hCoeff
  let up := actualOriginalCoreInSourceSubmodule S k SX hSX
  let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference S.nativeAdjoint k
  let d (j : Fin (k+1)) : ℝ :=
    (Fintype.card (CovariantSobolev.JetIndex (n := 4)
      (r := ASDDomains.coefficientDimension) 1 j.val) : ℝ) *
      (orderedParts (List.finRange j.val)).length * C
  have hd (j : Fin (k+1)) : 0 ≤ d j :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hC
  let B : ℝ := 1 + ∑ j, d j
  have hB : 0 < B := by
    dsimp [B]
    linarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => hd j)]
  have hdB (j : Fin (k+1)) : d j ≤ B := by
    have hj : d j ≤ ∑ l, d l :=
      Finset.single_le_sum (fun l (_ : l ∈ Finset.univ) => hd l) (Finset.mem_univ j)
    dsimp [B]
    linarith
  let D : ℝ := (k+1 : ℕ) * B
  have hD : 0 < D := mul_pos (by exact_mod_cast Nat.succ_pos k) hB
  refine ⟨D,hD,?_⟩
  intro a
  have endHigherPacketP14L277 :=
    actual_source_frames_extend_each_bounded_scalar_to_the_original_source
      S hFrame hGeom k SX hSX (phi a) (hphi a) (hOrb a)
      1 C (hValue a) hC (hCoeff a)
  run_tac do
    let names : Array Lean.Name := #[`M, `hCore, `hReadM]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP14L277).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"endhigher_tail_P14L277_{i}"
        let h := Lean.mkFVar cursor
        let ty ← Lean.Meta.whnf (← Lean.Meta.inferType h)
        if i + 1 == names.size then
          let (hid, g1) ← goal.note name h (some ty)
          pure (g1, hid)
        else if ty.isAppOfArity ``_root_.Exists 2 then
          let a := ty.getAppArgs[0]!
          let pred := ty.getAppArgs[1]!
          let u ← Lean.Meta.getLevel a
          let val := Lean.mkAppN (Lean.mkConst ``Classical.choose [u]) #[a, pred, h]
          let (xid, g1) ← (← goal.define name a val).intro1P
          g1.withContext do
            let tail := (Lean.mkApp pred (Lean.mkFVar xid)).headBeta
            let spec := Lean.mkAppN (Lean.mkConst ``Classical.choose_spec [u]) #[a, pred, h]
            let (hid, g2) ← g1.note tailName spec (some tail)
            pure (g2, hid)
        else if ty.isAppOfArity ``And 2 then
          let a := ty.getAppArgs[0]!
          let c := ty.getAppArgs[1]!
          let left := Lean.mkAppN (Lean.mkConst ``And.left) #[a, c, h]
          let right := Lean.mkAppN (Lean.mkConst ``And.right) #[a, c, h]
          let (_, g1) ← goal.note name left (some a)
          let (hid, g2) ← g1.note tailName right (some c)
          pure (g2, hid)
        else
          Lean.throwError "Unexpected same-packet output at {name}: {ty}"
      goal := nextGoal
      cursor := nextCursor
    Lean.Elab.Tactic.replaceMainGoal [goal]
  have hCoreSupport (b c : Core) (hc : c.val.val = (fun q => phi a q • b.val.val q))
      (j : Fin (k+1)) : ∀ᵐ q ∂S.measure, q ∉ openStrip a →
        (up c : ASDLinearization.SourceSpace S.measure k) j q = 0 := by
    filter_upwards [(c.val.property.2 j).coeFn_toLp] with q hq hqOut
    change (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k c) j q = _
    change (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k c) j q = _ at hq
    rw [hq]
    apply actual_native_weighted_jet_zero_off_closed_support ASDAdjoint.AdjointModel
      S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1)
      c.val.val (closedStrip a) (hClosed a)
    · intro z hz
      rw [hc]
      change phi a z • b.val.val z = 0
      rw [hZero a z hz]
      exact zero_smul ℝ (b.val.val z)
    · exact fun hqIn => hqOut (hInside a hqIn)
  have hCoreEnergy (b c : Core) (hc : c.val.val = (fun q => phi a q • b.val.val q)) :
      ‖up c‖ ^ 2 ≤ D ^ 2 * ∑ j : Fin (k+1),
        ∫ q in openStrip a, ‖(up b : ASDLinearization.SourceSpace S.measure k) j q‖ ^ 2
          ∂S.measure := by
    refine jet_local_energy_of_pointwise (μ := S.measure) (s := openStrip a) (ι := Fin (k+1)) (F := fun j : Fin (k+1) => CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 j.val) (hOpen a)
      (up b).val (up c).val D ?_ ?_
    · have hbRead : ∀ᵐ q ∂S.measure, ∀ j : Fin (k+1),
          (up b : ASDLinearization.SourceSpace S.measure k) j q =
            CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
              S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b.val.val j q :=
        ae_all_iff.mpr (fun j => (b.val.property.2 j).coeFn_toLp)
      have hcRead : ∀ᵐ q ∂S.measure, ∀ j : Fin (k+1),
          (up c : ASDLinearization.SourceSpace S.measure k) j q =
            CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
              S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) c.val.val j q :=
        ae_all_iff.mpr (fun j => (c.val.property.2 j).coeFn_toLp)
      apply ae_restrict_of_ae
      filter_upwards [hbRead,hcRead] with q hbq hcq
      have hSlots (j : Fin (k+1)) :
          ‖(up c : ASDLinearization.SourceSpace S.measure k) j q‖ ≤
            B * ∑ l : Fin (k+1), ‖(up b : ASDLinearization.SourceSpace S.measure k) l q‖ := by
        have h := same_literal_scalar_product_jets_have_the_actual_uniform_pointwise_bound
          S hGeom (phi a) (fun _ => 1) b.val.val (hphi a) b.val.property.1 k
          C hC (by simpa only [one_mul] using hCoeff a) j q
        simp only [one_smul] at h
        rw [hcq j,hc]
        refine h.trans ?_
        have hSum : (∑ l : Fin (k+1), ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
            S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
            (fun _ => 1) b.val.val l q‖) =
            ∑ l : Fin (k+1), ‖(up b : ASDLinearization.SourceSpace S.measure k) l q‖ :=
          Finset.sum_congr rfl (fun l _ => congrArg norm (hbq l).symm)
        rw [hSum]
        exact mul_le_mul_of_nonneg_right (hdB j) (Finset.sum_nonneg (fun l _ => norm_nonneg _))
      simpa only [Fintype.card_fin] using sum_sq_le_of_leibniz_slot_bound
        (fun j : Fin (k+1) => ‖(up b : ASDLinearization.SourceSpace S.measure k) j q‖)
        (fun j : Fin (k+1) => ‖(up c : ASDLinearization.SourceSpace S.measure k) j q‖)
        B (fun j => norm_nonneg _) (fun j => norm_nonneg _) hB.le hSlots
    · intro j
      have h := hCoreSupport b c hc j
      filter_upwards [ae_restrict_of_ae h,ae_restrict_mem (hOpen a).compl] with q hq hqOut
      exact hq hqOut
  have hEnergyM (b : Core) :
      ‖M (up b)‖ ^ 2 ≤ D ^ 2 * ∑ j : Fin (k+1),
        ∫ q in openStrip a, ‖(up b : ASDLinearization.SourceSpace S.measure k) j q‖ ^ 2
          ∂S.measure := by
    have endHigherPacketP14L345 := hCore b
    run_tac do
      let names : Array Lean.Name := #[`c, `hc, `hM]
      let mut goal ← Lean.Elab.Tactic.getMainGoal
      let mut cursor ← goal.withContext do
        return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP14L345).fvarId
      for i in [:names.size] do
        let (nextGoal, nextCursor) ← goal.withContext do
          let name := names[i]!
          let tailName := Lean.Name.mkSimple s!"endhigher_tail_P14L345_{i}"
          let h := Lean.mkFVar cursor
          let ty ← Lean.Meta.whnf (← Lean.Meta.inferType h)
          if i + 1 == names.size then
            let (hid, g1) ← goal.note name h (some ty)
            pure (g1, hid)
          else if ty.isAppOfArity ``_root_.Exists 2 then
            let a := ty.getAppArgs[0]!
            let pred := ty.getAppArgs[1]!
            let u ← Lean.Meta.getLevel a
            let val := Lean.mkAppN (Lean.mkConst ``Classical.choose [u]) #[a, pred, h]
            let (xid, g1) ← (← goal.define name a val).intro1P
            g1.withContext do
              let tail := (Lean.mkApp pred (Lean.mkFVar xid)).headBeta
              let spec := Lean.mkAppN (Lean.mkConst ``Classical.choose_spec [u]) #[a, pred, h]
              let (hid, g2) ← g1.note tailName spec (some tail)
              pure (g2, hid)
          else if ty.isAppOfArity ``And 2 then
            let a := ty.getAppArgs[0]!
            let c := ty.getAppArgs[1]!
            let left := Lean.mkAppN (Lean.mkConst ``And.left) #[a, c, h]
            let right := Lean.mkAppN (Lean.mkConst ``And.right) #[a, c, h]
            let (_, g1) ← goal.note name left (some a)
            let (hid, g2) ← g1.note tailName right (some c)
            pure (g2, hid)
          else
            Lean.throwError "Unexpected same-packet output at {name}: {ty}"
        goal := nextGoal
        cursor := nextCursor
      Lean.Elab.Tactic.replaceMainGoal [goal]
    rw [hM]
    exact hCoreEnergy b c hc
  have hSupportM (b : Core) (j : Fin (k+1)) :
      ∀ᵐ q ∂S.measure, q ∉ openStrip a →
        (M (up b) : ASDLinearization.SourceSpace S.measure k) j q = 0 := by
    have endHigherPacketP14L351 := hCore b
    run_tac do
      let names : Array Lean.Name := #[`c, `hc, `hM]
      let mut goal ← Lean.Elab.Tactic.getMainGoal
      let mut cursor ← goal.withContext do
        return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP14L351).fvarId
      for i in [:names.size] do
        let (nextGoal, nextCursor) ← goal.withContext do
          let name := names[i]!
          let tailName := Lean.Name.mkSimple s!"endhigher_tail_P14L351_{i}"
          let h := Lean.mkFVar cursor
          let ty ← Lean.Meta.whnf (← Lean.Meta.inferType h)
          if i + 1 == names.size then
            let (hid, g1) ← goal.note name h (some ty)
            pure (g1, hid)
          else if ty.isAppOfArity ``_root_.Exists 2 then
            let a := ty.getAppArgs[0]!
            let pred := ty.getAppArgs[1]!
            let u ← Lean.Meta.getLevel a
            let val := Lean.mkAppN (Lean.mkConst ``Classical.choose [u]) #[a, pred, h]
            let (xid, g1) ← (← goal.define name a val).intro1P
            g1.withContext do
              let tail := (Lean.mkApp pred (Lean.mkFVar xid)).headBeta
              let spec := Lean.mkAppN (Lean.mkConst ``Classical.choose_spec [u]) #[a, pred, h]
              let (hid, g2) ← g1.note tailName spec (some tail)
              pure (g2, hid)
          else if ty.isAppOfArity ``And 2 then
            let a := ty.getAppArgs[0]!
            let c := ty.getAppArgs[1]!
            let left := Lean.mkAppN (Lean.mkConst ``And.left) #[a, c, h]
            let right := Lean.mkAppN (Lean.mkConst ``And.right) #[a, c, h]
            let (_, g1) ← goal.note name left (some a)
            let (hid, g2) ← g1.note tailName right (some c)
            pure (g2, hid)
          else
            Lean.throwError "Unexpected same-packet output at {name}: {ty}"
        goal := nextGoal
        cursor := nextCursor
      Lean.Elab.Tactic.replaceMainGoal [goal]
    rw [hM]
    exact hCoreSupport b c hc j
  have endHigherAndPacketP14L509 := supported_strip_bound_of_dense_core (μ := S.measure) (s := openStrip a) (ι := Fin (k+1)) (F := fun j : Fin (k+1) => CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 j.val) (Core := Core)
    (hOpen a) SX up (actual_original_core_in_source_submodule_denseRange S k SX hSX)
    M D hD.le hEnergyM hSupportM
  have hNorm := endHigherAndPacketP14L509.1
  have hAll := endHigherAndPacketP14L509.2
  exact ⟨M,hNorm,hCore,fun x => ⟨hReadM x,(hAll x).1,(hAll x).2⟩⟩

/-- The same bound stated on physical unit vectors supplies the actual CFC coefficients. -/
theorem same_uniform_physical_scalar_jet_bounds_supply_supported_original_source_multipliers
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    ∀ (k : ℕ) (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure k))
      (hSX : (SX : Set (ASDLinearization.SourceSpace S.measure k)) =
        ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint k)
      (A : Type v) (phi : A → P → ℝ)
      (hphi : ∀ a, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (phi a))
      (hOrb : ∀ a, ASDDomains.OrbifoldScalar S.bundle S.atlas (phi a))
      (closedStrip openStrip : A → Set P)
      (hClosed : ∀ a, IsClosed (closedStrip a))
      (hOpen : ∀ a, MeasurableSet (openStrip a))
      (hInside : ∀ a, closedStrip a ⊆ openStrip a)
      (hZero : ∀ a q, q ∉ closedStrip a → phi a q = 0)
      (hValue : ∀ a q, ‖phi a q‖ ≤ 1)
      (C : ℝ) (hC : 0 ≤ C),
      (∀ a n, n ≤ k → ∀ (q : P)
        (v : Fin (CovariantSobolev.tensorRank 0 n) → TangentSpace (𝓡 4) q),
        (∀ i, S.metricData.metric.tensor q (v i) (v i) ≤ 1) →
        ‖OriginalASDDataToCoulombQuotient.originalRealScalarJet S.metricData.metric
          (phi a) (hphi a) n q v‖ ≤ C) →
    ∃ D : ℝ, 0 < D ∧ ∀ a : A, ∃ M : SX →L[ℝ] SX,
      ‖M‖ ≤ D ∧
      (∀ b : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint k,
        ∃ c : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference S.nativeAdjoint k,
          c.val.val = (fun q => phi a q • b.val.val q) ∧
          M (actualOriginalCoreInSourceSubmodule S k SX hSX b) =
            actualOriginalCoreInSourceSubmodule S k SX hSX c) ∧
      ∀ x : SX,
        ((fun q => (M x : ASDLinearization.SourceSpace S.measure k) 0 q) =ᵐ[S.measure]
          fun q => phi a q • (x : ASDLinearization.SourceSpace S.measure k) 0 q) ∧
        (∀ j : Fin (k+1), ∀ᵐ q ∂S.measure, q ∉ openStrip a →
          (M x : ASDLinearization.SourceSpace S.measure k) j q = 0) ∧
        ‖M x‖ ^ 2 ≤ D ^ 2 * ∑ j : Fin (k+1),
          ∫ q in openStrip a, ‖(x : ASDLinearization.SourceSpace S.measure k) j q‖ ^ 2
            ∂S.measure := by
  classical
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro k SX hSX A phi hphi hOrb
    closedStrip openStrip hClosed hOpen hInside hZero hValue C hC hCoeff
  have hUnit (q : P) (i : Fin 4) :
      S.metricData.metric.tensor q (CovariantSobolev.metricFrame S.metricData.metric q i)
        (CovariantSobolev.metricFrame S.metricData.metric q i) = 1 := by
    let b := CFCMetricReadout.originalMetricONB S.metricData.metric q
    let tn := PhysicalTangentMetric.PhysicalTangent.toNative S.metricData.metric q
    have hb (l : Fin 4) : tn (b l) = CovariantSobolev.metricFrame S.metricData.metric q l := by
      simp [b,tn,CFCMetricReadout.originalMetricONB_full_value]
    rw [← hb i]
    change ⟪b i,b i⟫_ℝ = 1
    simpa using b.inner_eq_ite i i
  exact same_uniform_actual_scalar_jets_supply_supported_original_source_multipliers
    S hFrame hGeom k SX hSX A phi hphi hOrb
      closedStrip openStrip hClosed hOpen hInside hZero hValue C hC
      (fun a n hn q alpha => hCoeff a n hn q
        (fun i => CovariantSobolev.metricFrame S.metricData.metric q (alpha i))
        (fun i => (hUnit q (alpha i)).le))


#print axioms actual_source_frames_admit_each_bounded_scalar_product_core
#print axioms actual_source_frames_extend_each_bounded_scalar_to_the_original_source
#print axioms same_uniform_actual_scalar_jets_supply_supported_original_source_multipliers
#print axioms same_uniform_physical_scalar_jet_bounds_supply_supported_original_source_multipliers

end Pro002V004.OriginalEndMeasuredSupportedScalarMultipliers
end
end EndHigherProofUnit14
