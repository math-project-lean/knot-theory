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
import Pro002V004.EndHigherSplit20261204V001.Part08

/- Exact current V004 provider body; ordinary full-kernel validation required. -/
section EndHigherProofUnit9

noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle ContinuousLinearMap
open scoped Topology ContDiff Manifold ENNReal BigOperators
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open Pro002V004.OriginalHigherNativeClosedGraph
open Pro002V004.OriginalCompactPlateauLocalNativeGain
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace Pro002V004.OriginalCompactPlateauScalarBoundedNativeReturn
universe u

/-- The closed relation of actual original reference data has one bounded
native high return. Its zero map is the literal bounded scalar multiplier
on L2, so no separate native source cutoff operator is required. -/
theorem same_original_local_reference_equation_has_one_bounded_native_cutoff_return_from_its_actual_scalar
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ∀ (k : ℕ) (hk : 1 ≤ k)
      (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
      (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1)),
      (SX : Set (ASDLinearization.SourceSpace S.measure 1)) =
        ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1 →
    ∀ (Pref : SX →L[ℝ] TY) (W : Set P) (chi : P → ℝ),
      Measurable chi → (∀ q : P, ‖chi q‖ ≤ 1) →
    let N1 := originalNativeSobolevSubmodule S 1 k
    let N0 := originalNativeSobolevSubmodule S 0 k
    let N2 := originalNativeSobolevSubmodule S 2 k
    let High := originalNativeSobolevSubmodule S 1 (k+1)
    let Data := N1 × (N0 × N2)
    (∀ (old : N1) (f0 : N0) (f2 : N2) (x : SX),
      x.val = actualOriginalJetRestriction S 1 1 k hk old.val →
      ((fun q => WithLp.toLp 2 ((WithLp.ofLp (Pref x).val).1 0 q,
          (WithLp.ofLp (Pref x).val).2 0 q)) =ᵐ[S.measure.restrict W]
        fun q => WithLp.toLp 2 (f0.val 0 q,f2.val 0 q)) →
      ∃ high : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint 1 (k+1),
        (fun q => high.val 0 q) =ᵐ[S.measure] fun q => ((chi q : ℝ) ^ (2 : ℕ)) • old.val 0 q) →
    ∃ (D : Submodule ℝ Data) (R : D →L[ℝ] High) (C : ℝ),
      IsClosed (D : Set Data) ∧ 0 < C ∧
      (∀ z : Data, z ∈ D ↔
        ∃ x : SX, x.val = actualOriginalJetRestriction S 1 1 k hk z.1.val ∧
          ((fun q => WithLp.toLp 2 ((WithLp.ofLp (Pref x).val).1 0 q,
              (WithLp.ofLp (Pref x).val).2 0 q)) =ᵐ[S.measure.restrict W]
            fun q => WithLp.toLp 2 (z.2.1.val 0 q,z.2.2.val 0 q))) ∧
      (∀ z : D, (fun q => (R z).val 0 q) =ᵐ[S.measure]
        fun q => ((chi q : ℝ) ^ (2 : ℕ)) • z.val.1.val 0 q) ∧
      (∀ z : D, ‖R z‖ ≤ C * ‖z.val‖) ∧
      (∀ z : D, ‖R z‖ ≤ C *
        (‖z.val.1‖ + ‖z.val.2.1‖ + ‖z.val.2.2‖)) ∧
      ∀ (z : D) (high : High),
        ((fun q => high.val 0 q) =ᵐ[S.measure]
          fun q => ((chi q : ℝ) ^ (2 : ℕ)) • z.val.1.val 0 q) → high = R z := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  intro k hk SX TY hSX Pref W chi hChi hChiBound N1 N0 N2 High Data hNative
  letI dataNormed : NormedAddCommGroup Data := inferInstanceAs
    (NormedAddCommGroup (N1 × (N0 × N2)))
  letI : SeminormedAddCommGroup Data :=
    @NormedAddCommGroup.toSeminormedAddCommGroup Data dataNormed
  letI : NormedSpace ℝ Data := inferInstanceAs
    (NormedSpace ℝ (N1 × (N0 × N2)))
  letI : CompleteSpace N1 := inferInstanceAs
    (CompleteSpace (originalCoreJetRangeSubmodule S 1 k).topologicalClosure)
  letI : CompleteSpace N0 := inferInstanceAs
    (CompleteSpace (originalCoreJetRangeSubmodule S 0 k).topologicalClosure)
  letI : CompleteSpace N2 := inferInstanceAs
    (CompleteSpace (originalCoreJetRangeSubmodule S 2 k).topologicalClosure)
  letI : CompleteSpace High := inferInstanceAs
    (CompleteSpace (originalCoreJetRangeSubmodule S 1 (k+1)).topologicalClosure)
  let down : N1 →L[ℝ] SX :=
    ((actualOriginalJetRestriction S 1 1 k hk).comp N1.subtypeL).codRestrict SX
      (fun old => by
        change actualOriginalJetRestriction S 1 1 k hk old.val ∈ (SX : Set _)
        apply Eq.mpr (congrArg (fun A : Set (ASDLinearization.SourceSpace S.measure 1) =>
          actualOriginalJetRestriction S 1 1 k hk old.val ∈ A) hSX)
        apply actual_original_jet_restriction_maps_sobolev_set S 1 1 k hk
        exact Eq.mp (congrArg (fun A : Set (ASDDomains.JetSpace S.measure 1 k) =>
          old.val ∈ A)
          (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 k))
          old.property)
  let oldRead : Data →L[ℝ] N1 := ContinuousLinearMap.fst ℝ N1 (N0 × N2)
  let forceRead : Data →L[ℝ] N0 × N2 := ContinuousLinearMap.snd ℝ N1 (N0 × N2)
  let f0Read : Data →L[ℝ] N0 := (ContinuousLinearMap.fst ℝ N0 N2).comp forceRead
  let f2Read : Data →L[ℝ] N2 := (ContinuousLinearMap.snd ℝ N0 N2).comp forceRead
  let Jzero := fun p => CovariantSobolev.JetValue (n := 4)
    (r := ASDDomains.coefficientDimension) p 0
  let project (p ell : ℕ) : ASDDomains.JetSpace S.measure p ell →L[ℝ]
      Lp (Jzero p) 2 S.measure :=
    PiLp.proj (p := 2) (𝕜 := ℝ)
      (β := fun j : Fin (ell+1) => Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) p j.val) 2 S.measure) 0
  let nativePa := TY.subtypeL.comp (Pref.comp (down.comp oldRead))
  let low0 : Data →L[ℝ] Lp (Jzero 0) 2 S.measure :=
    (project 0 0).comp ((actualOriginalTargetScalarJetProjection S 1).comp nativePa)
  let low2 : Data →L[ℝ] Lp (Jzero 2) 2 S.measure :=
    (project 2 0).comp ((actualOriginalTargetTwoFormJetProjection S 1).comp nativePa)
  let force0 : Data →L[ℝ] Lp (Jzero 0) 2 S.measure :=
    (project 0 k).comp (N0.subtypeL.comp f0Read)
  let force2 : Data →L[ℝ] Lp (Jzero 2) 2 S.measure :=
    (project 2 k).comp (N2.subtypeL.comp f2Read)
  have hDom : S.measure.restrict W ≤ (1 : ℝ≥0∞) • S.measure := by
    simpa only [one_smul] using Measure.restrict_le_self (μ := S.measure) (s := W)
  let restrict (p : ℕ) : Lp (Jzero p) 2 S.measure →L[ℝ]
      Lp (Jzero p) 2 (S.measure.restrict W) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) hDom
  have hRestrict (p : ℕ) (f : Lp (Jzero p) 2 S.measure) :
      (fun q => restrict p f q) =ᵐ[S.measure.restrict W] fun q => f q :=
    Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) (by simp) hDom f
  have hRestrictEq (p : ℕ) (f g : Lp (Jzero p) 2 S.measure) :
      restrict p f = restrict p g ↔
        (fun q => f q) =ᵐ[S.measure.restrict W] fun q => g q := by
    constructor
    · intro h
      filter_upwards [Lp.ext_iff.mp h,hRestrict p f,hRestrict p g] with q he hf hg
      exact hf.symm.trans (he.trans hg)
    · intro h
      apply Lp.ext
      filter_upwards [h,hRestrict p f,hRestrict p g] with q he hf hg
      exact hf.trans (he.trans hg.symm)
  let residual := ((restrict 0).comp low0-(restrict 0).comp force0).prod
    ((restrict 2).comp low2-(restrict 2).comp force2)
  let D : Submodule ℝ Data := residual.ker
  have hD : IsClosed (D : Set Data) := residual.isClosed_ker
  have hEquation (z : Data) : z ∈ D ↔
      ((fun q => WithLp.toLp 2 ((WithLp.ofLp (Pref (down z.1)).val).1 0 q,
          (WithLp.ofLp (Pref (down z.1)).val).2 0 q)) =ᵐ[S.measure.restrict W]
        fun q => WithLp.toLp 2 (z.2.1.val 0 q,z.2.2.val 0 q)) := by
    have hPair : z ∈ D ↔
        restrict 0 (low0 z) = restrict 0 (force0 z) ∧
          restrict 2 (low2 z) = restrict 2 (force2 z) := by
      change ((restrict 0 (low0 z)-restrict 0 (force0 z),
        restrict 2 (low2 z)-restrict 2 (force2 z)) = (0,0)) ↔ _
      simp only [Prod.mk.injEq,sub_eq_zero]
    rw [hPair,hRestrictEq,hRestrictEq]
    constructor
    · rintro ⟨h0,h2⟩
      filter_upwards [h0,h2] with q h0q h2q
      change (WithLp.ofLp (Pref (down z.1)).val).1 0 q = z.2.1.val 0 q at h0q
      change (WithLp.ofLp (Pref (down z.1)).val).2 0 q = z.2.2.val 0 q at h2q
      rw [h0q,h2q]
    · intro h
      constructor
      · filter_upwards [h] with q hq
        exact congrArg (fun v => (WithLp.ofLp v).1) hq
      · filter_upwards [h] with q hq
        exact congrArg (fun v => (WithLp.ofLp v).2) hq
  have hMembership (z : Data) : z ∈ D ↔
      ∃ x : SX, x.val = actualOriginalJetRestriction S 1 1 k hk z.1.val ∧
        ((fun q => WithLp.toLp 2 ((WithLp.ofLp (Pref x).val).1 0 q,
            (WithLp.ofLp (Pref x).val).2 0 q)) =ᵐ[S.measure.restrict W]
          fun q => WithLp.toLp 2 (z.2.1.val 0 q,z.2.2.val 0 q)) := by
    rw [hEquation]
    constructor
    · intro hz
      exact ⟨down z.1,rfl,hz⟩
    · rintro ⟨x,hx,hEq⟩
      have hSame : down z.1 = x := Subtype.ext hx.symm
      rw [hSame]
      exact hEq
  let Zero := Lp (CovariantSobolev.JetValue (n := 4)
    (r := ASDDomains.coefficientDimension) 1 0) 2 S.measure
  let highZero : High →L[ℝ] Zero :=
    (PiLp.proj (p := 2) (𝕜 := ℝ)
      (β := fun j : Fin (k+1+1) => Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 1 j.val) 2 S.measure) 0).comp High.subtypeL
  have hFaithful : Injective highZero := by
    intro x y hxy
    let nx : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 (k+1) :=
      ⟨x.val,by
        exact Eq.mp (congrArg (fun A : Set (ASDDomains.JetSpace S.measure 1 (k+1)) =>
          x.val ∈ A)
          (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 (k+1)))
          x.property⟩
    let ny : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 (k+1) :=
      ⟨y.val,by
        exact Eq.mp (congrArg (fun A : Set (ASDDomains.JetSpace S.measure 1 (k+1)) =>
          y.val ∈ A)
          (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 (k+1)))
          y.property⟩
    have hSame : nx = ny := AdjointZeroJetFaithfulness.zeroJet_injective S.bundle S.adjoint
      S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint
        1 (k+1) hGeom.volume hxy
    exact Subtype.ext (congrArg Subtype.val hSame)
  have hChiSquareBound : ∀ᵐ q ∂S.measure, ‖chi q ^ 2‖ ≤ 1 := by
    apply Eventually.of_forall
    intro q
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg (chi q)) (hChiBound q)
  have endHigherPacketP09L242 :=
    Pro002V004.OriginalHalfLineContinuousGraphReads.same_bounded_scalar_has_its_literal_L2_multiplier
      (E := Jzero 1) S.measure (fun q => chi q ^ 2)
        (hChi.pow_const 2).aestronglyMeasurable 1 hChiSquareBound
  run_tac do
    let names : Array Lean.Name := #[`Mzero, `hMzero]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP09L242).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"endhigher_tail_P09L242_{i}"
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
  let cutoffZero : Data →L[ℝ] Zero :=
    Mzero.comp ((project 1 k).comp (N1.subtypeL.comp oldRead))
  have hCutoff (z : Data) : (fun q => cutoffZero z q) =ᵐ[S.measure]
      fun q => ((chi q : ℝ) ^ (2 : ℕ)) • z.1.val 0 q := by
    change (fun q => Mzero ((project 1 k) z.1.val) q) =ᵐ[S.measure]
      fun q => chi q ^ 2 • ((project 1 k) z.1.val) q
    exact hMzero _
  have hAdmission (z : D) : ∃ high : High, highZero high = cutoffZero z.val := by
    have endHigherPacketP09L254 := hNative z.val.1 z.val.2.1 z.val.2.2 (down z.val.1)
      rfl ((hEquation z.val).mp z.property)
    let high : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 (k+1) := endHigherPacketP09L254.choose
    have hHigh : (fun q : P => high.val 0 q) =ᵐ[S.measure]
        fun q : P => ((chi q : ℝ) ^ (2 : ℕ)) • z.val.1.val 0 q := endHigherPacketP09L254.choose_spec
    let high' : High := ⟨high.val,by
      exact Eq.mpr (congrArg (fun A : Set (ASDDomains.JetSpace S.measure 1 (k+1)) =>
        high.val ∈ A)
        (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 (k+1)))
        high.property⟩
    refine ⟨high',?_⟩
    apply Lp.ext
    exact hHigh.trans (hCutoff z.val).symm
  have endHigherPacketP09L264 :=
    same_closed_solution_relation_has_one_native_high_return_bound
      D hD highZero hFaithful cutoffZero hAdmission
  let R : D →L[ℝ] High := endHigherPacketP09L264.choose
  have hRead : highZero.comp R = cutoffZero.comp D.subtypeL := endHigherPacketP09L264.choose_spec.1
  have _hUnique : ∀ R' : D →L[ℝ] High,
      highZero.comp R' = cutoffZero.comp D.subtypeL → R' = R := endHigherPacketP09L264.choose_spec.2.1
  have hNorm : ∀ (z : D) (high : High), highZero high = cutoffZero z.val →
      high = R z ∧ ‖high‖ ≤ ‖R‖ * ‖z‖ := endHigherPacketP09L264.choose_spec.2.2
  let C : ℝ := max 1 ‖R‖
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hReadAt (z : D) : highZero (R z) = cutoffZero z.val :=
    congrArg (fun L : D →L[ℝ] Zero => L z) hRead
  have hBound (z : D) : ‖R z‖ ≤ C * ‖z.val‖ :=
    le_trans (R.le_opNorm z)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg z))
  refine ⟨D,R,C,hD,hC,hMembership,?_,hBound,?_,?_⟩
  · intro z
    exact (Lp.ext_iff.mp (hReadAt z)).trans (hCutoff z.val)
  · intro z
    refine le_trans (hBound z) ?_
    apply mul_le_mul_of_nonneg_left _ hC.le
    change max ‖z.val.1‖ (max ‖z.val.2.1‖ ‖z.val.2.2‖) ≤ _
    have h1 := norm_nonneg z.val.1
    have h0 := norm_nonneg z.val.2.1
    have h2 := norm_nonneg z.val.2.2
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  · intro z high hHigh
    apply hFaithful
    exact (Lp.ext (hHigh.trans (hCutoff z.val).symm)).trans (hReadAt z).symm


#print axioms same_original_local_reference_equation_has_one_bounded_native_cutoff_return_from_its_actual_scalar

/-- The actual smooth compact plateau supplies its own scalar zero map,
and actual local native admission supplies the bounded return. All source,
reference, forcing, and high carriers remain those of the original setup. -/
theorem same_original_compact_plateau_has_one_bounded_native_local_reference_return_from_its_actual_scalar
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hFrame : ActualSourceFrameReads S)
    (hNu : 0 < nu) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight → (∀ p : P,0 < S.weight p) →
    ∀ (A W : Set (Completion.Ambient disk)),IsCompact A → IsOpen W → A ⊆ W →
    ∀ (beta : P → ℝ),ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ beta →
      (∀ p : P,0 ≤ beta p ∧ beta p ≤ 1) →
      (∀ p : P,p.val ∉ A → beta p=0) →
      (∀ s : Completion.Surface disk,
        let C := S.atlas.charts s
        let U := ASDGeometry.uniformizingSource G nu C.chart
        let F := ASDGeometry.uniformizingMap G nu C.chart
        ∃ b : Model 4 → ℝ,
          ContDiffOn ℝ ∞ b U ∧
          (∀ (d : ℤ) (z : Model 4),z ∈ U → b (ASDAdjoint.deckCoordinates nu d z)=b z) ∧
          (∀ z : ASDAdjoint.OffAxisSource nu C.chart,
            b z.val=beta (ASDAdjoint.coverPoint nu C.chart z)) ∧
          (∀ z ∈ U,F z ∉ A → b z=0)) →
    ∀ (k : ℕ) (hk : 1 ≤ k)
      (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
      (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1)),
      (SX : Set (ASDLinearization.SourceSpace S.measure 1)) =
        ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1 →
    ∀ (Pref : SX →L[ℝ] TY),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint 1 S.weight 0 SX TY Pref →
    let N1 := originalNativeSobolevSubmodule S 1 k
    let N0 := originalNativeSobolevSubmodule S 0 k
    let N2 := originalNativeSobolevSubmodule S 2 k
    let High := originalNativeSobolevSubmodule S 1 (k+1)
    let Data := N1 × (N0 × N2)
    ∃ (D : Submodule ℝ Data) (R : D →L[ℝ] High) (C : ℝ),
      IsClosed (D : Set Data) ∧ 0 < C ∧
      (∀ z : Data,z ∈ D ↔
        ∃ x : SX,x.val=actualOriginalJetRestriction S 1 1 k hk z.1.val ∧
          ((fun p => WithLp.toLp 2 ((WithLp.ofLp (Pref x).val).1 0 p,
              (WithLp.ofLp (Pref x).val).2 0 p)) =ᵐ[S.measure.restrict ((fun p : P => p.val) ⁻¹' W)]
            fun p => WithLp.toLp 2 (z.2.1.val 0 p,z.2.2.val 0 p))) ∧
      (∀ z : D,(fun p => (R z).val 0 p) =ᵐ[S.measure]
        fun p => ((beta p : ℝ) ^ (2 : ℕ)) • z.val.1.val 0 p) ∧
      (∀ z : D,‖R z‖ ≤ C * ‖z.val‖) ∧
      (∀ z : D,‖R z‖ ≤ C *
        (‖z.val.1‖+‖z.val.2.1‖+‖z.val.2.2‖)) ∧
      ∀ (z : D) (high : High),
        ((fun p => high.val 0 p) =ᵐ[S.measure]
          fun p => ((beta p : ℝ) ^ (2 : ℕ)) • z.val.1.val 0 p) → high=R z := by
  classical
  intro G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro isR hRegular hWeight hPositive A W hA hW hAW beta hBeta hRange hZero hLift
    k hk SX TY hSX Pref hPref N1 N0 N2 High Data
  apply same_original_local_reference_equation_has_one_bounded_native_cutoff_return_from_its_actual_scalar
    S hGeom k hk SX TY hSX Pref ((fun p : P => p.val) ⁻¹' W) beta
      hBeta.continuous.measurable (fun p => by
        rw [Real.norm_eq_abs,abs_of_nonneg (hRange p).1]
        exact (hRange p).2)
  intro old f0 f2 x hLow hForcing
  let oldN : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 1 k := ⟨old.val,by
    exact Eq.mp (congrArg (fun A : Set (ASDDomains.JetSpace S.measure 1 k) => old.val ∈ A)
      (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 k)) old.property⟩
  let f0N : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 0 k := ⟨f0.val,by
    exact Eq.mp (congrArg (fun A : Set (ASDDomains.JetSpace S.measure 0 k) => f0.val ∈ A)
      (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 0 k)) f0.property⟩
  let f2N : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 2 k := ⟨f2.val,by
    exact Eq.mp (congrArg (fun A : Set (ASDDomains.JetSpace S.measure 2 k) => f2.val ∈ A)
      (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 2 k)) f2.property⟩
  exact same_original_compact_plateau_lifts_its_local_reference_equation
    S hFrame hNu hGeom hP isR hRegular hWeight hPositive A W hA hW hAW
    beta hBeta hRange hZero hLift k hk SX TY Pref hPref oldN x hLow f0N f2N hForcing


#print axioms same_original_compact_plateau_has_one_bounded_native_local_reference_return_from_its_actual_scalar

end Pro002V004.OriginalCompactPlateauScalarBoundedNativeReturn
end
end EndHigherProofUnit9
