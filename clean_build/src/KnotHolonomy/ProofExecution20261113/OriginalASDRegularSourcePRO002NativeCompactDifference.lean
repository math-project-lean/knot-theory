import KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002OriginalWeightL4
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002L4Domination
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeFreezeNorm
import KnotHolonomy.ProofExecution20261113.OriginalASDCoreEstimatesConstructTheActualClosedLinearization
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCompactSetsGiveTheSameNativeOrderOneRellich
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientGlobalH1L4
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndSquareWeightsHaveTheSameExactTimeProfiles
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularFrameRecoversEveryOrderedCoordinateJet
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel

open private source_four_bound original_body_eventually_mem dense_core_map nativeTargetEquiv targetRead_compact from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 3000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCompactDifference
universe u

def SameNativeCoreDifferenceCompactExpected : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let μ := S.measure;
  let D := S.nativeAdjoint;
  let φ := S.weight;
  let ad := ASDAdjoint.AdjointModel;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let Z := fun p : ℕ => CovariantSobolev.JetValue (n := 4)
    (r := ASDDomains.coefficientDimension) p 0;
  let val := fun (p : ℕ) (b : Tensor p) (q : P) =>
    (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q
      ASDDomains.coefficientBasis (b q) : Z p);
  let SX₀ := ASDLinearization.SourceSpace μ 1;
  let TY₀ := ASDLinearization.TargetSpace μ 1;
  let Y := WithLp 2 (Lp (Z 0) 2 μ × Lp (Z 2) 2 μ);
  let ZY := WithLp 2 (Z 0 × Z 2);
  let Core := ASDLinearization.InputCore E J S.atlas g μ S.reference D 1;
  let jet := ASDDomains.jetMap E J S.atlas g μ S.reference.val.val D 1 1;
  let CG := ASDLinearization.CoreGraph E J S.atlas g μ S.reference D 1 φ;
  0 < ν → S.GeometryConditions → 1 ≤ S.order →
  ∀ (isR : Bool → Prop), S.EndWeightConditions isR →
  ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ φ → (∀ q : P, 0 < φ q) →
  ∀ (a : Tensor 1) (aH : ASDDomains.Sobolev E J S.atlas g μ S.reference.val.val D 1 S.order),
    ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D 1 S.order φ aH a →
    ∀ (freeze : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ freeze →
      (∀ q : P, 0 ≤ freeze q ∧ freeze q ≤ 1) →
      let a₀ : Tensor 1 := fun q => freeze q • a q;
      let diff : Tensor 1 := fun q => a q - a₀ q;
      ∀ (SX : Submodule ℝ SX₀) (TY : Submodule ℝ TY₀)
        (Pa P₀ : SX →L[ℝ] TY),
        ASDLinearization.Realizes E J S.atlas g μ S.reference D 1 φ a SX TY Pa →
        ASDLinearization.Realizes E J S.atlas g μ S.reference D 1 φ a₀ SX TY P₀ →
        (∀ b : Core, ∃ ya y₀ : TY₀, (jet b, ya) ∈ CG a ∧ (jet b, y₀) ∈ CG a₀) →
        IsCompactOperator ((Pa - P₀) : SX → TY)

theorem the_same_actual_core_difference_is_compact_without_frame_measurability :
    SameNativeCoreDifferenceCompactExpected.{u} := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  intro E J g μ D φ ad Tensor Z val SX₀ TY₀ Y ZY Core jet CG hν hGeom hOrd isR hWt
    hφ hpos a aH ha freeze hfreeze hFreeze a₀ diff SX TY Pa P₀ hPa hP₀ hCore
  obtain ⟨bracket, hBracket, _, _⟩ :=
    OriginalASDLinearizationHasItsActualPointwiseNativeRows.the_original_weighted_variation_has_actual_trace_and_exterior_rows_on_its_core S
  obtain ⟨C, hC, hBound⟩ :=
    OriginalASDLinearizationToNativeFredholmPRO002OriginalWeightL4.same_original_weighted_physical_tensor_has_global_L4_for_its_actual_end_predicate
      S hGeom isR hWt 1
  have hAlp : MemLp (val 1 a) 4 μ := (hBound S.order hOrd aH a ha).2
  have hDiffEq : val 1 diff = fun q => (1 - freeze q) • val 1 a q := by
    funext q
    change CFCMetricReadout.originalTensorReadout ad g q ASDDomains.coefficientBasis
      (a q - freeze q • a q) = _
    simp only [map_sub, map_smul, sub_smul, one_smul, val]
    rfl
  have hDiff : MemLp (val 1 diff) 4 μ := by
    rw [hDiffEq]
    apply hAlp.mono
      ((continuous_const.sub hfreeze.continuous).aestronglyMeasurable.smul hAlp.aestronglyMeasurable)
    apply Eventually.of_forall
    intro q
    change ‖(1 - freeze q) • val 1 a q‖ ≤ ‖val 1 a q‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hFreeze q).2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self 1 (hFreeze q).1)
  obtain ⟨C0, hC0, hCoreNorm⟩ :=
    OriginalASDRegularSourcePRO002NativeFreezeNorm.actual_core_pair_has_the_same_uniform_norm_majorant
      S hpos hφ bracket hBracket
  let c : P → ℝ := fun q => C0 * ‖val 1 diff q‖
  have hc : MemLp c 4 μ := hDiff.norm.const_mul C0
  let Dfreeze : SX →L[ℝ] TY := Pa - P₀
  let Jx := (PiLp.proj (p := 2) (𝕜 := ℝ)
    (β := fun j : Fin 2 => Lp (CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) 1 j.val) 2 μ)
    (0 : Fin 2)).comp SX.subtypeL
  obtain ⟨J₄, hJ₄⟩ := source_four_bound S hGeom SX hPa.1
  let A := fun n : ℕ => originalCompletionCompactBody disk ((n : ℝ) + 3)
  let B := fun n : ℕ => (fun q : P => q.val) ⁻¹' A n
  have hA (n : ℕ) : IsCompact (A n) := original_completion_compact_body_isCompact disk _
  have hB (n : ℕ) : MeasurableSet (B n) := by
    have hclosed : IsClosed (B n) := (hA n).isClosed.preimage continuous_subtype_val
    exact hclosed.measurableSet
  have hEx (q : P) : ∀ᶠ n in atTop, q ∈ B n := original_body_eventually_mem disk q.val
  have hJK (n : ℕ) :=
    OriginalASDPhysicalCompactSetsGiveTheSameNativeOrderOneRellich.the_same_original_order_one_source_has_compact_native_zero_read_on_every_physical_compact
      S hν hGeom SX hPa.1 (A n) (hA n)
  choose jK _hjNorm hjComp hjRead using hJK
  obtain ⟨out, hOutCompact, hOut⟩ :=
    OriginalASDRegularSourcePRO002L4Domination.same_read_has_compact_scalar_L4_multiplier
      μ c hc Jx J₄ hJ₄ B hB hEx jK hjComp hjRead
  have hSX : (SX : Set SX₀) = closure (range jet) := hPa.1
  let lift (b : Core) : SX := ⟨jet b, by
    change jet b ∈ (SX : Set SX₀)
    rw [hSX]
    exact subset_closure (mem_range_self b)⟩
  have hDense : DenseRange lift := dense_core_map jet SX hSX
  let I := nativeTargetEquiv μ
  let read : SX →L[ℝ] Y :=
    I.toContinuousLinearEquiv.toContinuousLinearMap.comp (TY.subtypeL.comp Dfreeze)
  let R := fun (y : TY) (q : P) => WithLp.toLp 2
    (y.val.ofLp.1.ofLp (0 : Fin 1) q, y.val.ofLp.2.ofLp (0 : Fin 1) q)
  have hread (x : SX) : (fun q => WithLp.toLp 2 ((read x).ofLp.1 q, (read x).ofLp.2 q)) =
      R (Dfreeze x) := rfl
  have hOn (b : Core) : ‖read (lift b)‖ ≤ 2 * ‖out (lift b)‖ := by
    obtain ⟨ya, y₀, ha, h₀⟩ := hCore b
    have hYa : (Pa (lift b)).val = ya := by
      have h : (jet b, ya) ∈ ASDLinearization.ClosedGraph E J S.atlas g μ S.reference D 1 φ a :=
        subset_closure ha
      rw [← hPa.2.2.2.2] at h
      rcases h with ⟨x, hx⟩
      have hx' : x = lift b := Subtype.ext (congrArg Prod.fst hx)
      simpa only [hx'] using congrArg Prod.snd hx
    have hY₀ : (P₀ (lift b)).val = y₀ := by
      have h : (jet b, y₀) ∈ ASDLinearization.ClosedGraph E J S.atlas g μ S.reference D 1 φ a₀ :=
        subset_closure h₀
      rw [← hP₀.2.2.2.2] at h
      rcases h with ⟨x, hx⟩
      have hx' : x = lift b := Subtype.ext (congrArg Prod.fst hx)
      simpa only [hx'] using congrArg Prod.snd hx
    have eq₀ (q : P) : R (Dfreeze (lift b)) q = WithLp.toLp 2
        ((ya - y₀).ofLp.1.ofLp (0 : Fin 1) q, (ya - y₀).ofLp.2.ofLp (0 : Fin 1) q) := by
      change WithLp.toLp 2
        ((((Pa (lift b)).val - (P₀ (lift b)).val).ofLp.1.ofLp (0 : Fin 1)) q,
         (((Pa (lift b)).val - (P₀ (lift b)).val).ofLp.2.ofLp (0 : Fin 1)) q) = _
      rw [hYa, hY₀]
    have hnorm := hCoreNorm a a₀ b ya y₀ ha h₀
    have hp : ∀ᵐ q ∂μ,
        ‖(WithLp.toLp 2 ((read (lift b)).ofLp.1 q, (read (lift b)).ofLp.2 q) : ZY)‖ ≤
          ‖out (lift b) q‖ := by
      filter_upwards [hnorm, hOut (lift b)] with q hn ho
      change ‖R (Dfreeze (lift b)) q‖ ≤ _
      rw [eq₀, ho, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (show 0 ≤ c q from mul_nonneg hC0.le (norm_nonneg _))]
      exact hn
    have h0 : ‖(read (lift b)).ofLp.1‖ ≤ ‖out (lift b)‖ :=
      Lp.norm_le_norm_of_ae_le (hp.mono fun q hq =>
        (WithLp.norm_fst_le _ (WithLp.toLp 2 ((read (lift b)).ofLp.1 q, (read (lift b)).ofLp.2 q))).trans hq)
    have h2 : ‖(read (lift b)).ofLp.2‖ ≤ ‖out (lift b)‖ :=
      Lp.norm_le_norm_of_ae_le (hp.mono fun q hq =>
        (WithLp.norm_snd_le _ (WithLp.toLp 2 ((read (lift b)).ofLp.1 q, (read (lift b)).ofLp.2 q))).trans hq)
    have hs := WithLp.prod_norm_sq_eq_of_L2 (read (lift b))
    change ‖read (lift b)‖ ^ 2 = ‖(read (lift b)).ofLp.1‖ ^ 2 +
      ‖(read (lift b)).ofLp.2‖ ^ 2 at hs
    have hn0 := norm_nonneg (read (lift b)).ofLp.1
    have hn2 := norm_nonneg (read (lift b)).ofLp.2
    have hno := norm_nonneg (out (lift b))
    have hnr := norm_nonneg (read (lift b))
    have h0sq := (sq_le_sq₀ hn0 hno).mpr h0
    have h2sq := (sq_le_sq₀ hn2 hno).mpr h2
    apply (sq_le_sq₀ hnr (mul_nonneg (by norm_num) hno)).mp
    nlinarith [sq_nonneg ‖out (lift b)‖]
  have hbound (x : SX) : ‖read x‖ ≤ 2 * ‖out x‖ := by
    have hclosed : IsClosed {x | ‖read x‖ ≤ 2 * ‖out x‖} :=
      isClosed_le read.continuous.norm (continuous_const.mul out.continuous.norm)
    exact closure_minimal (range_subset_iff.mpr hOn) hclosed (hDense x)
  have hCompact : IsCompactOperator (read : SX → Y) := by
    apply OriginalASDRegularSourcePRO002CompactDomination.compact_of_arbitrarily_small_remainder
      (H := Lp (Z 1) 2 μ) read
    intro ε hε
    refine ⟨out, 2, hOutCompact, by norm_num, fun x => ?_⟩
    exact (hbound x).trans (le_add_of_nonneg_right (mul_nonneg hε.le (norm_nonneg x)))
  exact targetRead_compact I TY hPa.2.2.2.1 Dfreeze read rfl hCompact

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCompactDifference
