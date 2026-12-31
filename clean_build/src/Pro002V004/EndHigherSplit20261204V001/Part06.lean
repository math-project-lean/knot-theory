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
import Pro002V004.EndHigherSplit20261204V001.Part05

/- Exact current V004 provider body; ordinary full-kernel validation required. -/
section EndHigherProofUnit6

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDMeasuredPRO002AllRankNativePointTimeRead
open Pro002V004.OriginalNeighborhoodNativeCells
open Pro002V004.OriginalEndFixedAxisTimeCarrier
open Pro002V004.OriginalRegularEndNativeCarriers
open scoped Topology ContDiff Manifold ENNReal BigOperators
open private restrictLp restrictLp_read from
  KnotHolonomy.ProofExecution20261113.OriginalASDTimeShiftPreservesLocalCompletedCovariantJetNorms
open private l2_energy from
  KnotHolonomy.ProofExecution20261113.OriginalASDTranslatedEndStripsHaveTheirSameNativeJetEnergyBound
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 250000

namespace Pro002V004.OriginalEndFiniteWindowNativeCarrier
universe u

/-- The fixed-window tuple norm is exactly the energy of its original
native slots, with the original measure. -/
theorem same_original_window_native_tuple_norm_is_its_slot_energy
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) :
    letI := S.completion.ambientCharts
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ∀ (p k : ℕ) (U : Set P) (x : ASDDomains.JetSpace S.measure p k),
      ‖sameOriginalWindowNativeJetRestriction S p k U x‖ ^ 2 =
        ∑ j : Fin (k+1),∫ q in U,‖x j q‖ ^ 2 ∂S.measure := by
  letI := S.completion.ambientCharts
  intro P
  letI : MeasurableSpace P := borel P
  intro p k U x
  rw [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro j _
  change ‖restrictLp S.measure U (x j)‖ ^ 2 = _
  rw [l2_energy]
  apply integral_congr_ae
  filter_upwards [restrictLp_read U (x j)] with q hq
  rw [hq]

/-- Restricting the same original native energy to a smaller window can
only decrease it.  No measurable-frame replacement is used. -/
theorem same_original_native_window_energy_is_monotone
    {P : Type*} [MeasurableSpace P]
    {J : Type*} [Fintype J] {E : J → Type*}
    [∀ j,NormedAddCommGroup (E j)] [∀ j,NormedSpace ℝ (E j)]
    (mu : Measure P) (A B : Set P) (hAB : A ⊆ B)
    (x : ∀ j,Lp (E j) 2 mu) :
    (∑ j,∫ q in A,‖x j q‖ ^ 2 ∂mu) ≤
      ∑ j,∫ q in B,‖x j q‖ ^ 2 ∂mu := by
  apply Finset.sum_le_sum
  intro j _
  have hInt := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (x j))).mp (Lp.memLp (x j))
  have h := setIntegral_le_integral (s := A)
    (hInt.mono_measure (Measure.restrict_le_self (s := B)))
    (Eventually.of_forall fun q => sq_nonneg ‖x j q‖)
  simpa only [Measure.restrict_restrict_of_subset hAB] using h

/-- Finite actual native returns add in the same original closed native
space. Their exact zero slots, all-slot support, and energy bounds all
survive this sum. -/
theorem same_finite_original_native_returns_keep_their_zero_support_and_energy
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ∀ (p k count : ℕ) (region : Set P)
      (theta : Fin count → P → ℝ)
      (v : P → CovariantSobolev.JetValue
        (n := 4) (r := ASDDomains.coefficientDimension) p 0)
      (pieces : Fin count → ASDDomains.Sobolev S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k)
      (C : Fin count → ℝ) (E : ℝ),
      (∀ i,0 ≤ C i) → 0 ≤ E →
      (∀ i,(fun q => (pieces i).val 0 q) =ᵐ[S.measure] fun q => theta i q • v q) →
      (∀ i j,∀ᵐ q ∂S.measure,q ∉ region → (pieces i).val j q=0) →
      (∀ i,‖(pieces i).val‖ ^ 2 ≤ C i ^ 2 * E) →
    ∃ high : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k,
      ((fun q => high.val 0 q) =ᵐ[S.measure] fun q => (∑ i,theta i q) • v q) ∧
      (∀ j,∀ᵐ q ∂S.measure,q ∉ region → high.val j q=0) ∧
      ‖high.val‖ ^ 2 ≤ (∑ i,C i)^2*E := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  intro p k count region theta v pieces C E hC hE hZero hSupport hEnergy
  let Z := originalNativeSobolevSubmodule S p k
  let total : ASDDomains.JetSpace S.measure p k := ∑ i : Fin count,(pieces i).val
  have hTotal : total ∈ Z := by
    apply Z.sum_mem
    intro i _
    exact Eq.mpr (congrArg
      (fun A : Set (ASDDomains.JetSpace S.measure p k) => (pieces i).val ∈ A)
      (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p k))
      (pieces i).property
  let high : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k := ⟨total,by
    exact Eq.mp (congrArg
      (fun A : Set (ASDDomains.JetSpace S.measure p k) => total ∈ A)
      (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p k)) hTotal⟩
  have hSlots (j : Fin (k+1)) :
      (fun q => high.val j q) =ᵐ[S.measure] fun q => ∑ i : Fin count,(pieces i).val j q := by
    let slot := PiLp.proj (p := 2) (𝕜 := ℝ)
      (β := fun l : Fin (k+1) => Lp (CovariantSobolev.JetValue
        (n := 4) (r := ASDDomains.coefficientDimension) p l.val) 2 S.measure) j
    have hSlot : slot total = ∑ i : Fin count,slot (pieces i).val := by
      dsimp only [total]
      rw [map_sum]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ
      (fun i : Fin count => slot (pieces i).val)] with q hq
    change slot total q=_
    rw [hSlot]
    simpa only [slot,PiLp.proj_apply,Finset.sum_apply] using hq
  refine ⟨high,?_,?_,?_⟩
  · filter_upwards [hSlots 0,ae_all_iff.mpr hZero] with q hq hAll
    rw [hq]
    simp only [hAll,Finset.sum_smul]
  · intro j
    filter_upwards [hSlots j,ae_all_iff.mpr (fun i => hSupport i j)] with q hq hAll
    intro hOutside
    rw [hq]
    exact Finset.sum_eq_zero (fun i _ => hAll i hOutside)
  · have hEach (i : Fin count) : ‖(pieces i).val‖ ≤ C i*Real.sqrt E := by
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hC i) (Real.sqrt_nonneg E))).mp
      simpa only [mul_pow,Real.sq_sqrt hE] using hEnergy i
    have hBound : ‖high.val‖ ≤ (∑ i,C i)*Real.sqrt E := by
      calc
        ‖high.val‖ ≤ ∑ i : Fin count,‖(pieces i).val‖ := by
          change ‖∑ i : Fin count,(pieces i).val‖ ≤ ∑ i : Fin count,‖(pieces i).val‖
          exact norm_sum_le Finset.univ (fun i : Fin count => (pieces i).val)
        _ ≤ ∑ i : Fin count,C i*Real.sqrt E := Finset.sum_le_sum (fun i _ => hEach i)
        _ = _ := by rw [Finset.sum_mul]
    have hSquare := (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (Finset.sum_nonneg fun i _ => hC i) (Real.sqrt_nonneg E))).mpr hBound
    simpa only [mul_pow,Real.sq_sqrt hE] using hSquare

/-- The finite actual axis/regular partition of a fixed end neighborhood
returns every shifted native tensor to the original native space. The bound
is selected before the shift and the input, and uses only their translated
window energy. -/
theorem same_finite_actual_end_cells_have_one_native_time_return_bound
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
    ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ side,IsOpen (region side)) →
      (∀ side q,q ∈ region side ↔
        ∃ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G side z hz=q) →
      (∀ side (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → readTime side (ASDGeometry.endPoint G side z hz)=z.2.val) →
    ∀ (side : Bool) (W : Set (Completion.Ambient disk)),IsOpen W →
      (Subtype.val ⁻¹' W : Set P) ⊆ region side →
    ∀ (psi : P → ℝ),ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ psi →
      tsupport psi ⊆ region side → (∀ q : P,q.val ∈ W → psi q=1) →
    ∀ (delta : ℝ) (count : ℕ) (chi : Fin count → P → ℝ) (beta : P → ℝ),
      (∀ i,ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (chi i)) →
      (∀ q,∑ i,(chi i q)^2=(beta q)^2) →
      (∀ i,ActualAxisLocalCell S delta W (chi i) ∨
        (HasCompactSupport (chi i) ∧ tsupport (chi i) ⊆ (Subtype.val ⁻¹' W : Set P))) →
    ∀ p k : ℕ,
      ∃ Cbound : ℝ,0 < Cbound ∧
      ∀ (shift : ℝ) (hShift : 0 ≤ shift) (f : OpenPartialHomeomorph P P),
        f.source=region side → MapsTo f (region side) (region side) →
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target →
        (∀ q ∈ region side,∀ v w : TangentSpace (𝓡 4) q,
          S.metricData.metric.tensor q v w = S.metricData.metric.tensor (f q)
            (mfderiv (𝓡 4) (𝓡 4) f q v) (mfderiv (𝓡 4) (𝓡 4) f q w)) →
        (∀ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
          (ht : 1 < z.2.val)
          (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          f (ASDGeometry.endPoint G side z hz)=ASDGeometry.endPoint G side
            (originalCylinderTimeShift shift hShift z)
            (original_actual_end_time_shift_preserves_complement G side z hz shift hShift)) →
      ∀ old : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p k,
        ∃ high : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint p k,
          ((fun q => high.val 0 q) =ᵐ[S.measure] fun q => ((beta q : ℝ) ^ (2 : ℕ)) •
            sameActualNativePointTimeRead S side f p q (old.val 0 (f q))) ∧
          (∀ j : Fin (k+1),∀ᵐ q ∂S.measure,q.val ∉ W → high.val j q=0) ∧
          ‖high.val‖ ^ 2 ≤ Cbound ^ 2 * ∑ j : Fin (k+1),
            ∫ q in f '' (Subtype.val ⁻¹' W : Set P),‖old.val j q‖ ^ 2 ∂S.measure := by
  classical
  intro G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientSecondCountable
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro isR hRegular region readTime hOpen hRegion hRead side W hW hWRegion
    psi hPsi hPsiSupport hPsiOne delta count chi beta hChi hSquare hCell p k
  let N : Set P := Subtype.val ⁻¹' W
  have hN : IsOpen N := hW.preimage continuous_subtype_val
  let Native := ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint p k
  let Energy := fun (f : P → P) (old : Native) =>
    ∑ j : Fin (k+1),∫ q in f '' N,‖old.val j q‖ ^ 2 ∂S.measure
  have hEach (i : Fin count) : ∃ C : ℝ,0 < C ∧
      ∀ (shift : ℝ) (hShift : 0 ≤ shift) (f : OpenPartialHomeomorph P P),
        f.source=region side → MapsTo f (region side) (region side) →
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target →
        (∀ q ∈ region side,∀ v w : TangentSpace (𝓡 4) q,
          S.metricData.metric.tensor q v w = S.metricData.metric.tensor (f q)
            (mfderiv (𝓡 4) (𝓡 4) f q v) (mfderiv (𝓡 4) (𝓡 4) f q w)) →
        (∀ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
          (ht : 1 < z.2.val)
          (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          f (ASDGeometry.endPoint G side z hz)=ASDGeometry.endPoint G side
            (originalCylinderTimeShift shift hShift z)
            (original_actual_end_time_shift_preserves_complement G side z hz shift hShift)) →
      ∀ old : Native,∃ high : Native,
        ((fun q => high.val 0 q) =ᵐ[S.measure] fun q => ((chi i q : ℝ) ^ (2 : ℕ)) •
          sameActualNativePointTimeRead S side f p q (old.val 0 (f q))) ∧
        (∀ j,∀ᵐ q ∂S.measure,q ∉ N → high.val j q=0) ∧
        ‖high.val‖ ^ 2 ≤ C ^ (2 : ℕ) * Energy f old := by
    rcases hCell i with hAxis | ⟨hCompact,hSupport⟩
    · have endHigherPacketP06L292 := hAxis
      run_tac do
        let names : Array Lean.Name := #[`s, `gc, `L, `Vsmall, `_hNormalization, `R, `hR, `hRU, `_hBack, `hImage, `ci, `hCi, `hCiCompact, `hCiSupport, `hDeck, `hPhysical, `hSupport]
        let mut goal ← Lean.Elab.Tactic.getMainGoal
        let mut cursor ← goal.withContext do
          return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP06L292).fvarId
        for i in [:names.size] do
          let (nextGoal, nextCursor) ← goal.withContext do
            let name := names[i]!
            let tailName := Lean.Name.mkSimple s!"endhigher_tail_P06L292_{i}"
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
      let q0 : P := Classical.choice hP
      let C := S.atlas.charts s
      let ec := originalComplementAdaptedChart G C.chart q0
      let O : Set P := N ∩ ec.target
      have hO : IsOpen O := hN.inter ec.open_target
      have hOInside : O ⊆ region side ∩ ec.target := fun _ h => ⟨hWRegion h.1,h.2⟩
      have hCoverO (z : ASDAdjoint.OffAxisSource (G := G) nu C.chart)
          (hz : z.val ∈ Metric.closedBall
            (C.chart.chart.symm (Completion.surfaceMap disk s)) R) :
          ASDAdjoint.coverPoint nu C.chart z ∈ O := by
        refine ⟨hImage ⟨z.val,hz,rfl⟩,?_⟩
        rw [original_complement_adapted_chart_target]
        change ASDGeometry.uniformizingMap G nu C.chart z.val ∈ C.chart.chart.target
        exact C.chart.chart.map_source z.property.1
      have endHigherPacketP06L308 :=
        same_fixed_axis_cutoff_returns_each_actual_time_pullback_to_its_original_native_space
          S hFrame hNu hGeom hP isR hRegular region readTime hOpen hRegion hRead
            side s q0 O hO hOInside R hR hRU hCoverO
              psi hPsi hPsiSupport (fun q hq => hPsiOne q hq.1)
                (chi i) (hChi i).continuous hSupport
                  ci hCi hCiCompact hCiSupport hDeck hPhysical p k
      let D : ℝ := endHigherPacketP06L308.choose
      have hD : 0 < D := endHigherPacketP06L308.choose_spec.1
      have hReturn := endHigherPacketP06L308.choose_spec.2
      refine ⟨D,hD,?_⟩
      intro shift hShift f hSource hMap hf hfinv hMetric hTime old
      have endHigherPacketP06L317 :=
        hReturn shift hShift f hSource hMap hf hfinv hMetric hTime old
      run_tac do
        let names : Array Lean.Name := #[`high, `hZero, `hOutside, `hBound]
        let mut goal ← Lean.Elab.Tactic.getMainGoal
        let mut cursor ← goal.withContext do
          return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP06L317).fvarId
        for i in [:names.size] do
          let (nextGoal, nextCursor) ← goal.withContext do
            let name := names[i]!
            let tailName := Lean.Name.mkSimple s!"endhigher_tail_P06L317_{i}"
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
      refine ⟨high,hZero,?_,?_⟩
      · intro j
        filter_upwards [hOutside j] with q hq hqOut
        exact hq (fun h => hqOut (hImage h))
      · apply le_trans hBound
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg D)
        exact same_original_native_window_energy_is_monotone S.measure
          (f '' O) (f '' N) (Set.image_mono Set.inter_subset_left) (fun j => old.val j)
    · let square := fun q : P => (chi i q)^2
      have hSquareSupport : tsupport square ⊆ tsupport (chi i) := by
        apply closure_mono
        intro q hq
        change (chi i q)^2 ≠ 0 at hq
        exact fun h => hq (by rw [h,zero_pow (by decide : 2 ≠ 0)])
      have hSquareCompact : HasCompactSupport square :=
        hCompact.of_isClosed_subset (isClosed_tsupport square) hSquareSupport
      have endHigherPacketP06L335 :=
        same_fixed_compact_regular_cutoff_returns_each_actual_time_pullback_to_its_original_native_space
          S hFrame hGeom (Nat.ne_of_gt hNu) side (region side) (hOpen side) (hRegion side)
            N hN hWRegion square ((hChi i).pow 2) hSquareCompact
              (hSquareSupport.trans hSupport) p k
      let D : ℝ := endHigherPacketP06L335.choose
      have hD : 0 < D := endHigherPacketP06L335.choose_spec.1
      have hReturn := endHigherPacketP06L335.choose_spec.2
      refine ⟨D,hD,?_⟩
      intro shift hShift f hSource hMap hf hfinv hMetric hTime old
      have hMetricSource : ∀ q ∈ f.source,∀ v w : TangentSpace (𝓡 4) q,
          S.metricData.metric.tensor q v w = S.metricData.metric.tensor (f q)
            (mfderiv (𝓡 4) (𝓡 4) f q v) (mfderiv (𝓡 4) (𝓡 4) f q w) := by
        simpa only [hSource] using hMetric
      have endHigherPacketP06L346 :=
        hReturn shift hShift f hSource hMap hf hfinv hMetricSource hTime old
      run_tac do
        let names : Array Lean.Name := #[`high, `hZero, `hOutside, `hBound]
        let mut goal ← Lean.Elab.Tactic.getMainGoal
        let mut cursor ← goal.withContext do
          return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP06L346).fvarId
        for i in [:names.size] do
          let (nextGoal, nextCursor) ← goal.withContext do
            let name := names[i]!
            let tailName := Lean.Name.mkSimple s!"endhigher_tail_P06L346_{i}"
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
      refine ⟨high,hZero,?_,?_⟩
      · intro j
        filter_upwards [hOutside j] with q hq hqOut
        exact hq (fun h => hqOut (hSupport (hSquareSupport h)))
      · have h := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hD.le (norm_nonneg _))).mpr hBound
        simpa only [mul_pow,same_original_window_native_tuple_norm_is_its_slot_energy,
          Energy] using h
  choose C hC hReturns using hEach
  let Cbound : ℝ := 1+∑ i : Fin count,C i
  have hSumC : 0 ≤ ∑ i : Fin count,C i := Finset.sum_nonneg (fun i _ => (hC i).le)
  refine ⟨Cbound,by dsimp only [Cbound]; linarith,?_⟩
  intro shift hShift f hSource hMap hf hfinv hMetric hTime old
  choose pieces hZero hSupport hBound using fun i : Fin count =>
    hReturns i shift hShift f hSource hMap hf hfinv hMetric hTime old
  have hEnergy : 0 ≤ Energy f old :=
    Finset.sum_nonneg (fun _ _ => integral_nonneg (fun _ => sq_nonneg _))
  have endHigherPacketP06L364 :=
    same_finite_original_native_returns_keep_their_zero_support_and_energy S p k count N
      (fun i q => (chi i q)^2)
      (fun q => sameActualNativePointTimeRead S side f p q (old.val 0 (f q)))
      pieces C (Energy f old) (fun i => (hC i).le) hEnergy hZero hSupport hBound
  run_tac do
    let names : Array Lean.Name := #[`high, `hHigh, `hOutside, `hNorm]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP06L364).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"endhigher_tail_P06L364_{i}"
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
  refine ⟨high,?_,hOutside,?_⟩
  · simpa only [hSquare] using hHigh
  · apply le_trans hNorm
    apply mul_le_mul_of_nonneg_right _ hEnergy
    dsimp only [Cbound]
    nlinarith


/-- A compact ambient end plateau supplies the finite actual cells itself,
so the same all-rank native time return needs no cell or carrier premise. -/
theorem same_fixed_compact_end_plateau_returns_each_actual_time_pullback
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
    ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ side,IsOpen (region side)) →
      (∀ side q,q ∈ region side ↔
        ∃ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G side z hz=q) →
      (∀ side (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → readTime side (ASDGeometry.endPoint G side z hz)=z.2.val) →
    ∀ (side : Bool) (A W : Set (Completion.Ambient disk)),
      IsCompact A → IsOpen W → A ⊆ W →
      (Subtype.val ⁻¹' W : Set P) ⊆ region side →
    ∀ (psi : P → ℝ),ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ psi →
      tsupport psi ⊆ region side → (∀ q : P,q.val ∈ W → psi q=1) →
    ∀ (beta : P → ℝ),ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ beta →
      (∀ q : P,0 ≤ beta q ∧ beta q ≤ 1) →
      (∀ q : P,q.val ∉ A → beta q=0) →
      (∀ s : Completion.Surface disk,
        let C := S.atlas.charts s
        let U := ASDGeometry.uniformizingSource G nu C.chart
        let F := ASDGeometry.uniformizingMap G nu C.chart
        ∃ b : Model 4 → ℝ,
          ContDiffOn ℝ ∞ b U ∧
          (∀ (j : ℤ) (z : Model 4),z ∈ U → b (ASDAdjoint.deckCoordinates nu j z)=b z) ∧
          (∀ z : ASDAdjoint.OffAxisSource nu C.chart,
            b z.val=beta (ASDAdjoint.coverPoint nu C.chart z)) ∧
          (∀ z ∈ U,F z ∉ A → b z=0)) →
    ∀ p k : ℕ,
      ∃ Cbound : ℝ,0 < Cbound ∧
      ∀ (shift : ℝ) (hShift : 0 ≤ shift) (f : OpenPartialHomeomorph P P),
        f.source=region side → MapsTo f (region side) (region side) →
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target →
        (∀ q ∈ region side,∀ v w : TangentSpace (𝓡 4) q,
          S.metricData.metric.tensor q v w = S.metricData.metric.tensor (f q)
            (mfderiv (𝓡 4) (𝓡 4) f q v) (mfderiv (𝓡 4) (𝓡 4) f q w)) →
        (∀ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
          (ht : 1 < z.2.val)
          (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          f (ASDGeometry.endPoint G side z hz)=ASDGeometry.endPoint G side
            (originalCylinderTimeShift shift hShift z)
            (original_actual_end_time_shift_preserves_complement G side z hz shift hShift)) →
      ∀ old : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p k,
        ∃ high : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint p k,
          ((fun q => high.val 0 q) =ᵐ[S.measure] fun q => ((beta q : ℝ) ^ (2 : ℕ)) •
            sameActualNativePointTimeRead S side f p q (old.val 0 (f q))) ∧
          (∀ j : Fin (k+1),∀ᵐ q ∂S.measure,q.val ∉ W → high.val j q=0) ∧
          ‖high.val‖ ^ 2 ≤ Cbound ^ 2 * ∑ j : Fin (k+1),
            ∫ q in f '' (Subtype.val ⁻¹' W : Set P),‖old.val j q‖ ^ 2 ∂S.measure := by
  classical
  intro G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro isR hRegular region readTime hOpen hRegion hRead side A W hA hW hAW hWRegion
    psi hPsi hPsiSupport hPsiOne beta hBeta hRange hZero hLift p k
  have endHigherPacketP06L457 :=
    Pro002V004.OriginalEndNeighborhoodNativePartition.same_original_compact_plateau_has_its_actual_native_cells_in_the_given_neighborhood
      S hGeom (1/32) (by norm_num) (by norm_num)
        A W hA hW hAW beta hBeta hRange hZero hLift
  run_tac do
    let names : Array Lean.Name := #[`count, `chi, `hChi, `hSquare, `_hSupport, `_hOrb, `hCells]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP06L457).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"endhigher_tail_P06L457_{i}"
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
  exact same_finite_actual_end_cells_have_one_native_time_return_bound
    S hFrame hNu hGeom hP isR hRegular region readTime hOpen hRegion hRead
      side W hW hWRegion psi hPsi hPsiSupport hPsiOne
        (1/32) count chi beta (fun i => (hChi i).1) hSquare hCells p k

end Pro002V004.OriginalEndFiniteWindowNativeCarrier
end
end EndHigherProofUnit6
