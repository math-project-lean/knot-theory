import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeVanishingJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationIntrinsicPairings
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002LowRealizations
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002CompactIndicatorSupport
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Topology.Metrizable.Urysohn

noncomputable section


section SameOriginalSourceSupportPart1

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeVanishingJets
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationIntrinsicPairings
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherClosedFibers
open scoped Topology ContDiff Manifold ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherSupportGeometry

universe u

/-- The set on which every actual admitted source core has its original
zero row equal to zero. The same preferred readout is kept literally. -/
def actualSourceCoreCommonZeroSet
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (m : ℕ) :
    Set (ASDGeometry.Complement S.completion) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  exact {q | ∀ b : ASDLinearization.InputCore S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference S.nativeAdjoint m,
    originalZeroRead S 1 b.val.val q = 0}

/-- The common original core-zero set is closed because each original read
has a continuous intrinsic norm. Its vector coordinates need not be continuous. -/
theorem same_actual_source_core_common_zero_set_is_closed
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (m : ℕ) :
    IsClosed (actualSourceCoreCommonZeroSet S m) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference S.nativeAdjoint m
  have hConst : Continuous (fun _ : ASDGeometry.Complement S.completion => (0 : ℝ)) :=
    continuous_const
  have hClosed (b : Core) : IsClosed {q | originalZeroRead S 1 b.val.val q = 0} := by
    simpa only [norm_eq_zero] using isClosed_eq
      (originalZeroRead_norm_continuous S 1 b.val.val b.val.property.1) hConst
  have hEq : actualSourceCoreCommonZeroSet S m =
      ⋂ b : Core, {q | originalZeroRead S 1 b.val.val q = 0} := by
    ext q
    simp only [actualSourceCoreCommonZeroSet, Set.mem_setOf_eq, Set.mem_iInter, Core]
  rw [hEq]
  exact isClosed_iInter hClosed

/-- A countable family of the same admitted cores covers precisely the
complement of their common zero set. It does not claim that this complement
has full measure. -/
theorem same_actual_source_support_has_a_countable_core_cover
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (m : ℕ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint m
    ∃ s : Set Core, s.Countable ∧
      (actualSourceCoreCommonZeroSet S m)ᶜ =
        ⋃ b : s, {q | originalZeroRead S 1 b.val.val.val q ≠ 0} := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientSecondCountable
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro Core
  classical
  let O (b : Core) := {q | originalZeroRead S 1 b.val.val q ≠ 0}
  have hConst : Continuous (fun _ : ASDGeometry.Complement S.completion => (0 : ℝ)) :=
    continuous_const
  have hO (b : Core) : IsOpen (O b) := by
    simpa only [O, Set.compl_setOf, norm_eq_zero] using
      (isClosed_eq (originalZeroRead_norm_continuous S 1 b.val.val b.val.property.1)
        hConst).isOpen_compl
  obtain ⟨s, hs, hcover⟩ := TopologicalSpace.isOpen_iUnion_countable O hO
  refine ⟨s, hs, ?_⟩
  have hAll : (actualSourceCoreCommonZeroSet S m)ᶜ = ⋃ b : Core, O b := by
    ext q
    simp only [actualSourceCoreCommonZeroSet, Set.mem_compl_iff, Set.mem_setOf_eq,
      Set.mem_iUnion, O, not_forall, Core]
  rw [hAll, Set.iUnion_subtype]
  exact hcover.symm

/-- Every completed source row retains the same common support of the actual
source cores. The proof closes the original L2 rows and their actual zero-set
identities; it asserts no new tensor admission. -/
theorem same_completed_source_slots_vanish_on_the_common_core_zero_set
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) (m : ℕ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ x : ASDLinearization.SourceSpace S.measure m,
      x ∈ ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint m →
      ∀ᵐ q ∂S.measure, q ∈ actualSourceCoreCommonZeroSet S m →
        ∀ j : Fin (m + 1), x.ofLp j q = 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro x hx
  classical
  let P := ASDGeometry.Complement S.completion
  let X := ASDLinearization.SourceSpace S.measure m
  let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference S.nativeAdjoint m
  let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint 1 m
  let A := actualSourceCoreCommonZeroSet S m
  have hSlot (j : Fin (m + 1)) : ∀ᵐ q ∂S.measure, q ∈ A → x.ofLp j q = 0 := by
    let V := CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) 1 j.val
    let zj : X →L[ℝ] Lp V 2 S.measure := PiLp.proj (p := 2) (𝕜 := ℝ)
      (β := fun l : Fin (m + 1) => Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 1 l.val) 2 S.measure) j
    let C (q : P) : Set V := if q ∈ A then {0} else Set.univ
    have hC (q : P) : IsClosed (C q) := by
      by_cases hq : q ∈ A
      · simpa only [C, if_pos hq] using (isClosed_singleton : IsClosed ({0} : Set V))
      · simpa only [C, if_neg hq] using (isClosed_univ : IsClosed (Set.univ : Set V))
    have hClosed : IsClosed {z : X | ∀ᵐ q ∂S.measure, zj z q ∈ C q} :=
      (isClosed_L2_sections_of_closed_fibers S.measure C hC).preimage zj.continuous
    have hCore (b : Core) : ∀ᵐ q ∂S.measure, zj (jet b) q ∈ C q := by
      have hrep := (b.val.property.2 j).coeFn_toLp
      have hzero := same_original_weighted_jets_vanish_ae_on_original_zero_jet_set
        S hGeom 1 b.val.val b.val.property.1 (fun _ => 1)
      filter_upwards [hrep, hzero] with q hq hz
      by_cases hA : q ∈ A
      · have hb : originalZeroRead S 1 b.val.val q = 0 := hA b
        have h0 : CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
            S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
              (fun _ => 1) b.val.val 0 q = 0 :=
          (originalZeroRead_eq_zero_weightedJet S 1 b.val.val q).symm.trans hb
        have hval : zj (jet b) q = 0 := hq.trans (hz h0 j)
        simpa only [C, if_pos hA, Set.mem_singleton_iff] using hval
      · simp only [C, if_neg hA, Set.mem_univ]
    have hx' : x ∈ closure (Set.range jet) := hx
    have hmem : ∀ᵐ q ∂S.measure, zj x q ∈ C q := by
      apply closure_minimal (t := {z : X | ∀ᵐ q ∂S.measure, zj z q ∈ C q}) ?_ hClosed hx'
      rintro _ ⟨b, rfl⟩
      exact hCore b
    filter_upwards [hmem] with q hq
    intro hA
    change x.ofLp j q ∈ C q at hq
    simpa only [C, if_pos hA, Set.mem_singleton_iff] using hq
  filter_upwards [ae_all_iff.2 hSlot] with q hq
  intro hA j
  exact hq j hA

/-- The same physical volume gives every singleton measure zero. This uses
the original anchored volume equation, without any new measurability claim
about the preferred chart selection. -/
theorem same_actual_physical_volume_has_null_singletons
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    NullSingletonClass S.measure := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  refine ⟨fun a => ?_⟩
  let c := extChartAt (𝓡 4) a
  have hpull := same_original_chart_pulls_back_volume_ae S hGeom a
    (fun z => z ≠ c a) (Measure.ae_ne volume (c a))
  have hzero : (S.measure.restrict c.source) {a} = 0 := by
    apply measure_mono_null ?_ (ae_iff.mp hpull)
    intro q hq
    rcases Set.mem_singleton_iff.mp hq with rfl
    exact fun h => h rfl
  rw [Measure.restrict_apply (measurableSet_singleton a),
    Set.singleton_inter_of_mem (mem_extChartAt_source a)] at hzero
  exact hzero

/-- A bounded annihilator of the same low row is compact once that same row,
with its actual compact perturbation, has an actual right parametrix. This
algebraic step does not supply the parametrix or assume source saturation. -/
theorem same_low_row_annihilator_is_compact_of_its_right_defect
    {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (P C : X →L[ℝ] Y) (R : Y →L[ℝ] X) (A : Y →L[ℝ] Z)
    (hKill : A.comp P = 0)
    (hC : IsCompactOperator (C : X → Y))
    (hDefect : IsCompactOperator
      ((ContinuousLinearMap.id ℝ Y - (P + C).comp R) : Y → Y)) :
    IsCompactOperator (A : Y → Z) := by
  have heq : A = (A.comp C).comp R +
      A.comp (ContinuousLinearMap.id ℝ Y - (P + C).comp R) := by
    rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.add_comp,
      ContinuousLinearMap.comp_add, ← ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc, hKill]
    simp only [ContinuousLinearMap.zero_comp, zero_add,
      ContinuousLinearMap.comp_id]
    abel
  rw [heq]
  exact ((hC.clm_comp A).comp_clm R).add (hDefect.clm_comp A)

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherSupportGeometry
end SameOriginalSourceSupportPart1


section SameOriginalSourceSupportPart2

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherClosedFibers
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherSupportGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationDifferentialRows
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationConnectionSpan
open scoped Topology ContDiff Manifold ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherLowAnnihilator

universe u v

/-- The bounded L2 map is precisely multiplication by the indicated measurable
set. Its fixed and zero fields are recorded with their original representatives. -/
theorem same_measurable_set_has_its_literal_L2_indicator
    {P E : Type*} [MeasurableSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure P) (A : Set P) (hA : MeasurableSet A) :
    ∃ M : Lp E 2 μ →L[ℝ] Lp E 2 μ,
      (∀ f : Lp E 2 μ, (fun q => M f q) =ᵐ[μ] A.indicator (fun q => f q)) ∧
      (∀ f : Lp E 2 μ, (∀ᵐ q ∂μ, q ∉ A → f q = 0) → M f = f) ∧
      (∀ f : Lp E 2 μ, (∀ᵐ q ∂μ, q ∈ A → f q = 0) → M f = 0) := by
  classical
  letI : ENNReal.HolderTriple ∞ 2 2 := ⟨by simp⟩
  let c : P → ℝ := A.indicator (fun _ => 1)
  have hc : MemLp c ∞ μ := (memLp_top_const (1 : ℝ)).indicator hA
  let mul : ℝ →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℝ
  let M : Lp E 2 μ →L[ℝ] Lp E 2 μ := mul.holderL μ ∞ 2 2 (hc.toLp c)
  have hRead (f : Lp E 2 μ) : (fun q => M f q) =ᵐ[μ] A.indicator (fun q => f q) := by
    filter_upwards [mul.coeFn_holder (r := 2) (hc.toLp c) f, hc.coeFn_toLp]
      with q hq hcq
    change mul.holder 2 (hc.toLp c) f q = A.indicator (fun q => f q) q
    rw [hq, hcq]
    by_cases h : q ∈ A
    · simp only [c, mul, Set.indicator_of_mem h, ContinuousLinearMap.lsmul_apply, one_smul]
    · simp only [c, mul, Set.indicator_of_notMem h, ContinuousLinearMap.lsmul_apply, zero_smul]
  refine ⟨M, hRead, ?_, ?_⟩
  · intro f hf
    apply Lp.ext
    filter_upwards [hRead f, hf] with q hq hfq
    by_cases h : q ∈ A
    · simpa only [Set.indicator_of_mem h] using hq
    · simpa only [Set.indicator_of_notMem h, hfq h] using hq
  · intro f hf
    apply Lp.ext
    filter_upwards [hRead f, hf, Lp.coeFn_zero E 2 μ] with q hq hfq h0
    trans (0 : E)
    · by_cases h : q ∈ A
      · simpa only [Set.indicator_of_mem h, hfq h] using hq
      · simpa only [Set.indicator_of_notMem h] using hq
    · simpa only [Pi.zero_apply] using h0.symm

/-- The exact original low differential row vanishes on the common zero set
of its admitted source cores. The formula on the actual CoreGraph is supplied
by the unchanged regular SOURCE parent and closed in the original L2 rows.
The given IY and original target frame then recover the same Y-valued output. -/
theorem same_original_realized_low_row_vanishes_on_its_core_zero_set
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let μ := S.measure
    let XT := ASDLinearization.SourceSpace μ 1
    let YT := ASDLinearization.TargetSpace μ 1
    let Y := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (endRegion : Bool → Set P),
        (∀ e, IsOpen (endRegion e)) →
        (∀ e p, p ∈ endRegion e ↔
          ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
            (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
            1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
    ∀ (SX : Submodule ℝ XT) (TY : Submodule ℝ YT)
      (hSX : (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric μ S.reference S.nativeAdjoint 1)
      (hTY : (TY : Set YT) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric μ S.reference S.nativeAdjoint 1)
      (IY : Y ≃L[ℝ] TY)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Y,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : YT)).1 0 q, (WithLp.ofLp (IY f : YT)).2 0 q))
          =ᵐ[μ] fun q => targetFrame q (f q)) →
    ∀ (a : ASDAdjoint.CovariantTensor S.bundle 1) (L : SX →L[ℝ] TY),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        μ S.reference S.nativeAdjoint 1 S.weight a SX TY L →
      ∀ x : SX, ∀ᵐ q ∂μ, q ∈ actualSourceCoreCommonZeroSet S 1 →
        IY.symm (L x) q = 0 := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro μ XT YT Y isR hRegular endRegion hOpen hRegion SX TY hSX hTY
    IY targetFrame hRead a L hL x
  classical
  let CG := ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas S.metricData.metric
    μ S.reference S.nativeAdjoint 1 S.weight a
  let A := actualSourceCoreCommonZeroSet S 1
  let V0 := NativeCoordinate 0
  let V2 := NativeCoordinate 2
  let R0 : YT →L[ℝ] Lp V0 2 μ :=
    (PiLp.proj 2 (fun j : Fin 1 => Lp (CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) 0 j.val) 2 μ) 0).comp (WithLp.fstL 2 ℝ _ _)
  let R2 : YT →L[ℝ] Lp V2 2 μ :=
    (PiLp.proj 2 (fun j : Fin 1 => Lp (CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) 2 j.val) 2 μ) 0).comp (WithLp.sndL 2 ℝ _ _)
  let R (y : YT) (q : P) : NativePointRows := WithLp.toLp 2 (R0 y q, R2 y q)
  let C (q : P) : Set (V0 × V2) := if q ∈ A then {0} else Set.univ
  have hC (q : P) : IsClosed (C q) := by
    by_cases h : q ∈ A
    · simpa only [C, if_pos h] using (isClosed_singleton : IsClosed ({0} : Set (V0 × V2)))
    · simpa only [C, if_neg h] using (isClosed_univ : IsClosed (Set.univ : Set (V0 × V2)))
  have hClosed : IsClosed {w : XT × YT | ∀ᵐ q ∂μ, (R0 w.2 q, R2 w.2 q) ∈ C q} :=
    (isClosed_L2_row_pairs_of_closed_fibers μ C hC).preimage
      ((R0.continuous.comp continuous_snd).prodMk (R2.continuous.comp continuous_snd))
  have hGraph : Set.range (fun z : SX => ((z : XT), (L z : YT))) = closure CG :=
    hL.2.2.2.2
  have hFormula := same_original_connection_two_jet_formula_holds_on_its_graph_span
    S hGeom isR hRegular endRegion hOpen hRegion TY hTY IY targetFrame hRead a
  have hCore (w : XT × YT) (hw : w ∈ CG) :
      ∀ᵐ q ∂μ, (R0 w.2 q, R2 w.2 q) ∈ C q := by
    have hIn : w ∈ Set.range (fun z : SX => ((z : XT), (L z : YT))) := by
      rw [hGraph]
      exact subset_closure hw
    have hSource : w.1 ∈ ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric μ S.reference S.nativeAdjoint 1 := by
      obtain ⟨z, rfl⟩ := hIn
      rw [← hSX]
      exact z.property
    have hZero := same_completed_source_slots_vanish_on_the_common_core_zero_set
      S hGeom 1 w.1 hSource
    have hF := hFormula w (Submodule.subset_span hw)
    filter_upwards [hZero, hF] with q hz hf
    by_cases hA : q ∈ A
    · have hz0 : w.1.ofLp (0 : Fin 2) q = 0 := hz hA 0
      have hz1 : w.1.ofLp (1 : Fin 2) q = 0 := hz hA 1
      have hrow : R w.2 q = 0 := by
        change R w.2 q = _ at hf
        simpa only [hz0, hz1, map_zero, zero_add] using hf
      have hpair : (R0 w.2 q, R2 w.2 q) = (0 : V0 × V2) :=
        congrArg (WithLp.ofLp (p := 2)) hrow
      simpa only [C, if_pos hA, Set.mem_singleton_iff] using hpair
    · simp only [C, if_neg hA, Set.mem_univ]
  have hxGraph : ((x : XT), (L x : YT)) ∈ closure CG := by
    rw [← hGraph]
    exact ⟨x, rfl⟩
  have hxRows : ∀ᵐ q ∂μ, (R0 (L x) q, R2 (L x) q) ∈ C q :=
    closure_minimal hCore hClosed hxGraph
  have hReadx : (fun q => R (L x) q) =ᵐ[μ]
      fun q => targetFrame q (IY.symm (L x) q) := by
    change (fun q => WithLp.toLp 2
      ((WithLp.ofLp (L x : YT)).1 0 q, (WithLp.ofLp (L x : YT)).2 0 q)) =ᵐ[μ] _
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hRead (IY.symm (L x))
  filter_upwards [hxRows, hReadx] with q hq hr
  intro hA
  have hpair : (R0 (L x) q, R2 (L x) q) = (0 : V0 × V2) := by
    change (R0 (L x) q, R2 (L x) q) ∈ C q at hq
    change q ∈ A at hA
    simpa only [C, if_pos hA, Set.mem_singleton_iff] using hq
  have hrow : R (L x) q = 0 := congrArg (WithLp.toLp 2) hpair
  apply (targetFrame q).injective
  rw [map_zero]
  exact hr.symm.trans hrow

/-- The indicator on the same original source-core zero set annihilates the
same operator transported through IX and IY. This gives the actual annihilator
needed before the right-parametrix compactness argument, without using any
parametrix, full-support assertion, or high target density in its construction. -/
theorem same_original_low_row_has_its_actual_core_zero_set_annihilator
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let μ := S.measure
    let XT := ASDLinearization.SourceSpace μ 1
    let YT := ASDLinearization.TargetSpace μ 1
    let Y := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (endRegion : Bool → Set P),
        (∀ e, IsOpen (endRegion e)) →
        (∀ e p, p ∈ endRegion e ↔
          ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
            (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
            1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
    ∀ (SX : Submodule ℝ XT) (TY : Submodule ℝ YT)
      (hSX : (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric μ S.reference S.nativeAdjoint 1)
      (hTY : (TY : Set YT) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric μ S.reference S.nativeAdjoint 1)
      (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (IX : X ≃L[ℝ] SX) (IY : Y ≃L[ℝ] TY)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Y,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : YT)).1 0 q, (WithLp.ofLp (IY f : YT)).2 0 q))
          =ᵐ[μ] fun q => targetFrame q (f q)) →
    ∀ (a : ASDAdjoint.CovariantTensor S.bundle 1) (P₀ : X →L[ℝ] Y),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        μ S.reference S.nativeAdjoint 1 S.weight a SX TY
        (IY.toContinuousLinearMap.comp (P₀.comp IX.symm.toContinuousLinearMap)) →
      ∃ M : Y →L[ℝ] Y,
        (∀ f : Y, (fun q => M f q) =ᵐ[μ]
          (actualSourceCoreCommonZeroSet S 1).indicator (fun q => f q)) ∧
        (∀ f : Y, (∀ᵐ q ∂μ, q ∉ actualSourceCoreCommonZeroSet S 1 → f q = 0) → M f = f) ∧
        M.comp P₀ = 0 := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro μ XT YT Y isR hRegular endRegion hOpen hRegion SX TY hSX hTY X _ _
    IX IY targetFrame hRead a P₀ hP₀
  obtain ⟨M, hM, hFix, hKill⟩ := same_measurable_set_has_its_literal_L2_indicator
    (E := EuclideanSpace ℝ (Fin 12)) μ (actualSourceCoreCommonZeroSet S 1)
      (same_actual_source_core_common_zero_set_is_closed S 1).measurableSet
  refine ⟨M, hM, hFix, ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  change M (P₀ x) = 0
  apply hKill (P₀ x)
  have hz := same_original_realized_low_row_vanishes_on_its_core_zero_set S hGeom
    isR hRegular endRegion hOpen hRegion SX TY hSX hTY IY targetFrame hRead a
      (IY.toContinuousLinearMap.comp (P₀.comp IX.symm.toContinuousLinearMap)) hP₀ (IX x)
  change (∀ᵐ q ∂μ, q ∈ actualSourceCoreCommonZeroSet S 1 →
    IY.symm (IY (P₀ (IX.symm (IX x)))) q = 0) at hz
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using hz

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherLowAnnihilator
end SameOriginalSourceSupportPart2


section SameOriginalSourceSupportPart3

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherSupportGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherLowAnnihilator
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002CompactIndicatorSupport
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationDifferentialRows
open scoped Topology ContDiff Manifold ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullSupportConditional

universe u v

/-- The original source cores have full physical support after an independently
supplied genuine right parametrix for the same Q. The exact compact difference
Q − P₀ is used. This theorem constructs no parametrix and uses no high target
density or arbitrary physical inverse-return premise. -/
theorem same_genuine_right_parametrix_forces_full_actual_source_support
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let μ := S.measure
    let XT := ASDLinearization.SourceSpace μ 1
    let YT := ASDLinearization.TargetSpace μ 1
    let Y := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (endRegion : Bool → Set P),
        (∀ e, IsOpen (endRegion e)) →
        (∀ e p, p ∈ endRegion e ↔
          ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
            (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
            1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
    ∀ (SX : Submodule ℝ XT) (TY : Submodule ℝ YT)
      (hSX : (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric μ S.reference S.nativeAdjoint 1)
      (hTY : (TY : Set YT) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric μ S.reference S.nativeAdjoint 1)
      (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (IX : X ≃L[ℝ] SX) (IY : Y ≃L[ℝ] TY)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Y,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : YT)).1 0 q, (WithLp.ofLp (IY f : YT)).2 0 q))
          =ᵐ[μ] fun q => targetFrame q (f q)) →
    ∀ (a : ASDAdjoint.CovariantTensor S.bundle 1) (P₀ Q C : X →L[ℝ] Y),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        μ S.reference S.nativeAdjoint 1 S.weight a SX TY
        (IY.toContinuousLinearMap.comp (P₀.comp IX.symm.toContinuousLinearMap)) →
      Q - P₀ = C →
      IsCompactOperator (C : X → Y) →
      ∀ (R : Y →L[ℝ] X),
        IsCompactOperator ((ContinuousLinearMap.id ℝ Y - Q.comp R) : Y → Y) →
        μ (actualSourceCoreCommonZeroSet S 1) = 0 := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro μ XT YT Y isR hRegular endRegion hOpen hRegion SX TY hSX hTY X _ _
    IX IY targetFrame hRead a P₀ Q C hP₀ hDifference hC R hDR
  obtain ⟨M, _hMRead, hMFix, hMKill⟩ :=
    same_original_low_row_has_its_actual_core_zero_set_annihilator S hGeom
      isR hRegular endRegion hOpen hRegion SX TY hSX hTY X IX IY
      targetFrame hRead a P₀ hP₀
  have hQ : Q = P₀ + C := by
    calc
      Q = (Q - P₀) + P₀ := (sub_add_cancel Q P₀).symm
      _ = C + P₀ := by rw [hDifference]
      _ = P₀ + C := add_comm _ _
  have hCompactM : IsCompactOperator (M : Y → Y) :=
    same_low_row_annihilator_is_compact_of_its_right_defect P₀ C R M hMKill hC
      (by simpa only [← hQ] using hDR)
  letI : SigmaFinite μ := pro002_same_original_measure_is_sigmaFinite S hGeom
  letI : NullSingletonClass μ := same_actual_physical_volume_has_null_singletons S hGeom
  letI : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace (Model 4) P
  letI : TopologicalSpace.MetrizableSpace P :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable P
  letI : MetricSpace P := TopologicalSpace.metrizableSpaceMetric P
  exact compact_operator_fixing_supported_fields_forces_null_set μ
    (actualSourceCoreCommonZeroSet S 1)
    (same_actual_source_core_common_zero_set_is_closed S 1).measurableSet M hCompactM hMFix

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullSupportConditional
end SameOriginalSourceSupportPart3
