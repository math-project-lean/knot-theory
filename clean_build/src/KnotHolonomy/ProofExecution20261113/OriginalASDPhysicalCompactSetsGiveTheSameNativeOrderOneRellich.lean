import KnotHolonomy.ProofExecution20261113.OriginalASDOffAxisCoverReadsTheSameNativeVolumeAndAllCompactL2Values
import KnotHolonomy.ProofExecution20261113.OriginalASDCompletedNativeTensorsHaveTheirActualFiniteFullCoverWeakCoordinateJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularCovariantJetsAreTheActualFiniteCoordinateOperators
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeOrderAndCompactCutoff
import KnotHolonomy.FullContracts20261013.ASDSetup
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularFrameRecoversEveryOrderedCoordinateJet

noncomputable section
open Set Function MeasureTheory Manifold KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.FullContracts20261013
open scoped _root_.Topology Manifold
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCompactSetsGiveTheSameNativeOrderOneRellich
universe u

private def the_same_original_order_one_source_has_compact_native_zero_read_on_every_physical_compactExpected : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := S.completion.ambientCharts;
  letI := S.completion.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let F := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 0;
  let L := Lp F 2 S.measure;
  0 < ν → S.GeometryConditions →
  ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1)),
    (SX : Set (ASDLinearization.SourceSpace S.measure 1)) =
      ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1 →
    ∀ (A : Set (Completion.Ambient disk)), IsCompact A →
      let B : Set P := (fun q : P => q.val) ⁻¹' A;
      ∃ JK : SX →L[ℝ] L,
        ‖JK‖ ≤ (1 : ℝ) ∧ IsCompactOperator (JK : SX → L) ∧
        ∀ x : SX, (fun q : P => JK x q) =ᵐ[S.measure]
          B.indicator (fun q : P => x.val.ofLp (0 : Fin 2) q)


open Filter Bundle Metric
open scoped BigOperators ContDiff ENNReal NNReal MeasureTheory InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000

section Indicator
variable {P F : Type*} [MeasurableSpace P] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (μ : Measure P) (B : Set P) (hB : MeasurableSet B)

private def restrictLp : Lp F 2 μ →L[ℝ] Lp F 2 (μ.restrict B) :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp)
    (by simpa only [one_smul] using (Measure.restrict_le_self : μ.restrict B ≤ μ))

private def cutLp : Lp F 2 μ →L[ℝ] Lp F 2 μ :=
  (actualL2RestrictionZeroExtend (F := F) μ B hB).comp (restrictLp μ B)

private theorem cutLp_value (f : Lp F 2 μ) :
    (fun q => cutLp μ B hB f q) =ᵐ[μ] B.indicator (fun q => f q) := by
  have h : (fun q => restrictLp μ B f q) =ᵐ[μ.restrict B] f :=
    Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) (by simp)
      (by simpa only [one_smul] using (Measure.restrict_le_self : μ.restrict B ≤ μ)) f
  apply (actual_L2_restriction_zero_extend_value μ B hB (restrictLp μ B f)).trans
  filter_upwards [(ae_restrict_iff' hB).mp h] with q hq
  by_cases hb : q ∈ B
  · simpa only [Set.indicator_of_mem hb] using hq hb
  · simp only [Set.indicator_of_notMem hb]

private theorem cutLp_norm_le : ‖(cutLp μ B hB : Lp F 2 μ →L[ℝ] Lp F 2 μ)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  have hr : ‖(restrictLp μ B : Lp F 2 μ →L[ℝ] Lp F 2 (μ.restrict B))‖ ≤ 1 := by
    simpa [restrictLp] using (Lp.norm_LpToLpOfMeasureLeSMul_le
      (p := 2) (E := F) (μ := μ.restrict B) (ν := μ) (c := 1) (by simp)
        (by simpa only [one_smul] using (Measure.restrict_le_self : μ.restrict B ≤ μ)))
  change ‖actualL2RestrictionZeroExtend μ B hB (restrictLp μ B f)‖ ≤ 1 * ‖f‖
  rw [actual_L2_restriction_zero_extend_norm]
  exact ((restrictLp μ B).le_opNorm f).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))

private theorem cutLp_of_subset {V : Set P} (hV : MeasurableSet V) (hBV : B ⊆ V) :
    cutLp μ B hB = (cutLp μ B hB : Lp F 2 μ →L[ℝ] Lp F 2 μ).comp (cutLp μ V hV) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [cutLp_value μ B hB f, cutLp_value μ V hV f,
    cutLp_value μ B hB (cutLp μ V hV f)] with q h1 h2 h3
  change cutLp μ B hB f q = cutLp μ B hB (cutLp μ V hV f) q
  rw [h1, h3]
  by_cases hq : q ∈ B
  · rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq, h2, Set.indicator_of_mem (hBV hq)]
  · simp only [Set.indicator_of_notMem hq]

private theorem cutLp_union {V : Set P} (hV : MeasurableSet V) :
    (cutLp μ (B ∪ V) (hB.union hV) : Lp F 2 μ →L[ℝ] Lp F 2 μ) =
      cutLp μ B hB + (cutLp μ (V \ B) (hV.diff hB)).comp (cutLp μ V hV) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [cutLp_value μ (B ∪ V) (hB.union hV) f, cutLp_value μ B hB f,
    cutLp_value μ V hV f, cutLp_value μ (V \ B) (hV.diff hB) (cutLp μ V hV f),
    Lp.coeFn_add (cutLp μ B hB f) (cutLp μ (V \ B) (hV.diff hB) (cutLp μ V hV f))]
    with q h1 h2 h3 h4 h5
  change cutLp μ (B ∪ V) (hB.union hV) f q =
    (cutLp μ B hB f + cutLp μ (V \ B) (hV.diff hB) (cutLp μ V hV f)) q
  rw [h1, h5]
  simp only [Pi.add_apply, h2, h4]
  by_cases hb : q ∈ B
  · simp [Set.indicator_of_mem, Set.indicator_of_notMem, hb]
  · by_cases hv : q ∈ V
    · simp [Set.indicator_of_mem, Set.indicator_of_notMem, hb, hv, h3]
    · simp [Set.indicator_of_notMem, hb, hv]

private theorem compact_cutLp_finite_cover {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (J : X →L[ℝ] Lp F 2 μ)
    {I : Type*} (O : I → Set P) (hO : ∀ i, MeasurableSet (O i))
    (hcomp : ∀ i, IsCompactOperator ((cutLp μ (O i) (hO i)).comp J : X → Lp F 2 μ))
    (i : Finset I) (hsub : B ⊆ ⋃ j ∈ i, O j) :
    IsCompactOperator ((cutLp μ B hB).comp J : X → Lp F 2 μ) := by
  classical
  have hm (t : Finset I) : MeasurableSet (⋃ j ∈ t, O j) :=
    t.measurableSet_biUnion fun j _ => hO j
  have hc (t : Finset I) :
      IsCompactOperator ((cutLp μ (⋃ j ∈ t, O j) (hm t)).comp J : X → Lp F 2 μ) := by
    induction t using Finset.induction_on with
    | empty =>
        have hzero : (cutLp μ (⋃ j ∈ (∅ : Finset I), O j) (hm ∅)).comp J = 0 := by
          apply ContinuousLinearMap.ext
          intro x
          apply Lp.ext
          filter_upwards [cutLp_value μ (⋃ j ∈ (∅ : Finset I), O j) (hm ∅) (J x),
            Lp.coeFn_zero (E := F) (p := 2) (μ := μ)] with q hq hz
          simpa using hq.trans (by simpa using hz.symm)
        rw [hzero]
        exact isCompactOperator_zero
    | @insert j t hj ht =>
        have hu : IsCompactOperator
            ((cutLp μ (O j ∪ ⋃ k ∈ t, O k) ((hO j).union (hm t))).comp J : X → Lp F 2 μ) := by
          rw [cutLp_union μ (O j) (hO j) (hm t), ContinuousLinearMap.add_comp,
            ContinuousLinearMap.comp_assoc]
          let C : Lp F 2 μ →L[ℝ] Lp F 2 μ :=
            cutLp μ ((⋃ k ∈ t, O k) \ O j) ((hm t).diff (hO j))
          change IsCompactOperator (fun x => cutLp μ (O j) (hO j) (J x) +
            C (cutLp μ (⋃ j ∈ t, O j) (hm t) (J x)))
          exact (hcomp j).add (ht.clm_comp C)
        simpa only [Finset.set_biUnion_insert] using hu
  rw [cutLp_of_subset μ B hB (hm i) hsub, ContinuousLinearMap.comp_assoc]
  exact (hc i).clm_comp (cutLp μ B hB)

end Indicator

private theorem compact_of_dense_coordinate_comparison
    {A X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [MetricSpace Z]
    (e : A → X) (he : DenseRange e) (J : X →L[ℝ] Y)
    (r : A → Z) (C : ℝ) (hC : 0 ≤ C)
    (hr : TotallyBounded (r '' {a | ‖e a‖ ≤ 2}))
    (hbound : ∀ a b, dist (J (e a)) (J (e b)) ≤ C * dist (r a) (r b)) :
    IsCompactOperator (J : X → Y) := by
  classical
  let B : Set A := {a | ‖e a‖ ≤ 2}
  let D := r '' B
  let Q := (J ∘ e) '' B
  let s (z : D) : A := Classical.choose z.property
  have hs (z : D) : r (s z) = z := (Classical.choose_spec z.property).2
  let f (z : D) : Y := J (e (s z))
  have hf : LipschitzWith (Real.toNNReal C) f := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    simpa only [f, Real.coe_toNNReal _ hC, hs, Subtype.dist_eq] using hbound (s z) (s w)
  have hD : TotallyBounded (Set.univ : Set D) := by
    have h := totallyBounded_preimage
      (isUniformEmbedding_subtype_val.isUniformInducing : IsUniformInducing (Subtype.val : D → Z)) hr
    exact h.subset fun z _ => z.property
  have hQ : TotallyBounded Q := by
    apply (hD.image hf.uniformContinuous).subset
    rintro _ ⟨a, ha, rfl⟩
    let z : D := ⟨r a, ⟨a, ha, rfl⟩⟩
    refine ⟨z, Set.mem_univ _, ?_⟩
    apply dist_eq_zero.mp
    refine le_antisymm ?_ dist_nonneg
    simpa only [f, Function.comp_apply, hs z, z, dist_self, mul_zero] using hbound (s z) a
  apply actual_compact_operator_of_dense_generator_bounded_images e he J (closure Q)
    (hQ.closure.isCompact_of_isComplete isClosed_closure.isComplete)
  intro a ha
  exact subset_closure ⟨a, ha, rfl⟩


private theorem compact_plateau {Q U : Set (Model 4)} (hQ : IsCompact Q)
    (hU : IsOpen U) (hQU : Q ⊆ U) :
    ∃ L : Set (Model 4), IsCompact L ∧ L ⊆ U ∧ Q ⊆ L ∧
      ∃ ψ : Model 4 → ℝ, ContDiff ℝ ∞ ψ ∧ tsupport ψ ⊆ L ∧ ∀ z ∈ Q, ψ z = 1 := by
  obtain ⟨V, hV, hQV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hQ hU hQU
  obtain ⟨ψ, hψ, _, hsupp, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hV hQ.isClosed hQV
  exact ⟨closure V, hVc, hVU, hQV.trans subset_closure, ψ, hψ,
    closure_mono hsupp.subset, fun z hz => (hone z).mp hz⟩

private theorem compact_density_upper {L : Set (Model 4)} (hL : IsCompact L)
    {ρ : Model 4 → ℝ} (hρ : ContinuousOn ρ L) :
    ∃ D : ℝ≥0, ((volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal (ρ z))).restrict L
      ≤ (D : ℝ≥0∞) • ((volume : Measure (Model 4)).restrict L) := by
  obtain ⟨b, hb⟩ := (hL.image_of_continuousOn hρ).bddAbove
  refine ⟨Real.toNNReal b, ?_⟩
  rw [restrict_withDensity hL.measurableSet, ← withDensity_const]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem hL.measurableSet] with z hz
  change ENNReal.ofReal (ρ z) ≤ ENNReal.ofReal b
  exact ENNReal.ofReal_le_ofReal (hb ⟨z, hz, rfl⟩)


private theorem compact_supported_euclidean_reads
    {ι A : Type*} [Fintype ι]
    (L : Set (Model 4)) (hL : IsCompact L) (f : A → Model 4 → EuclideanSpace ℝ ι)
    (hfs : ∀ a, ContDiff ℝ ∞ (f a)) (hfL : ∀ a, tsupport (f a) ⊆ L)
    (B : Set A) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ a ∈ B,
      (eLpNorm (f a) 2 volume).toReal ≤ M ∧
      ∀ i : Fin 4, (eLpNorm (fun z => fderiv ℝ (f a) z
        (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 volume).toReal ≤ M) :
    let m (a : A) : MemLp (f a) 2 (volume : Measure (Model 4)) :=
      (hfs a).continuous.memLp_of_hasCompactSupport
        (hL.of_isClosed_subset (isClosed_tsupport _) (hfL a))
    TotallyBounded ((fun a => (m a).toLp (f a)) '' B) := by
  classical
  intro m
  let V := EuclideanSpace ℝ ι
  let W := FullCoverMatrix
  let v : W := EuclideanSpace.single (0, 0) 1
  have hv : ‖v‖ = 1 := by simp [v, W, FullCoverMatrix]
  let I (i : ι) : V →L[ℝ] W := (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : ι => ℝ) i).smulRight v
  let R (i : ι) : W →L[ℝ] V := (innerSL ℝ v).smulRight (EuclideanSpace.basisFun ι ℝ i)
  let Rlp (i : ι) := (R i).compLpL 2 (volume : Measure (Model 4))
  let H := Lp W 2 (volume : Measure (Model 4))
  let K (i : ι) :=
    { w : H | ∃ (g : Model 4 → W) (hg : MemLp g 2 (volume : Measure (Model 4))),
      ContDiff ℝ ∞ g ∧ Function.support g ⊆ L ∧
      ‖hg.toLp g‖ ≤ ‖I i‖ * M ∧
      Real.sqrt (∫ z : Model 4, ‖fderiv ℝ g z‖ ^ 2 ∂volume) ≤
        ∑ j : Fin 4, ‖I i‖ * M ∧ w = hg.toLp g }
  have hK (i : ι) : IsCompact (closure (K i)) :=
    (S4FourCoordinateLocalSmoothRellich.actual_four_coordinate_supported_smooth_rellich
      L (‖I i‖ * M) (∑ j : Fin 4, ‖I i‖ * M) hL (mul_nonneg (norm_nonneg _) hM)
      (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) hM)).2
  let Smap (w : ι → H) := ∑ i, Rlp i (w i)
  have hSmap : Continuous Smap := continuous_finsetSum _ fun i _ => (Rlp i).continuous.comp
    (continuous_apply i)
  apply (((isCompact_univ_pi hK).image hSmap).totallyBounded).subset
  rintro _ ⟨a, ha, rfl⟩
  let g (i : ι) : Model 4 → W := (I i) ∘ f a
  have hgc (i : ι) : ContDiff ℝ ∞ (g i) := (I i).contDiff.comp (hfs a)
  have hgL (i : ι) : Function.support (g i) ⊆ L := by
    intro z hz
    apply hfL a
    apply subset_closure
    intro hz'
    exact hz (by simp only [g, Function.comp_apply, hz', map_zero])
  have hg (i : ι) : MemLp (g i) 2 (volume : Measure (Model 4)) :=
    (hgc i).continuous.memLp_of_hasCompactSupport
      (hL.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (hgL i) hL.isClosed))
  let w (i : ι) := (hg i).toLp (g i)
  have heLp (T : V →L[ℝ] W) (u : Model 4 → V) (hu : MemLp u 2 (volume : Measure (Model 4))) :
      (eLpNorm (T ∘ u) 2 volume).toReal ≤ ‖T‖ * (eLpNorm u 2 volume).toReal := by
    have hTA := T.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable
    have hle := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hTA
      (Eventually.of_forall fun z => T.le_opNorm (u z)) 2
    have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu.eLpNorm_ne_top) hle
    simpa only [Function.comp_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg T)] using hr
  have hw (i : ι) : w i ∈ K i := by
    refine ⟨g i, hg i, hgc i, hgL i, ?_, ?_, rfl⟩
    · rw [Lp.norm_toLp]
      exact (heLp (I i) (f a) (m a)).trans
        (mul_le_mul_of_nonneg_left (hbound a ha).1 (norm_nonneg _))
    · apply (actual_smooth_compact_direction_norm_sum (g i) (hgc i)
        (hL.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (hgL i) hL.isClosed))).trans
      apply Finset.sum_le_sum
      intro j _
      let d (z : Model 4) := fderiv ℝ (f a) z (EuclideanSpace.basisFun (Fin 4) ℝ j)
      have hd : ∀ z, fderiv ℝ (g i) z (EuclideanSpace.basisFun (Fin 4) ℝ j) = I i (d z) := by
        intro z
        have hf := ((I i).hasFDerivAt.comp z
          ((hfs a).differentiable (by simp) z).hasFDerivAt).fderiv
        rw [hf]
        rfl
      have hdc : Continuous d := ((hfs a).continuous_fderiv (by simp)).clm_apply continuous_const
      have hdL : Function.support d ⊆ L := by
        intro z hz
        by_contra hn
        have hout : z ∉ tsupport (f a) := fun h => hn (hfL a h)
        exact hz (by simp [d, fderiv_of_notMem_tsupport ℝ hout])
      have hdm : MemLp d 2 (volume : Measure (Model 4)) := hdc.memLp_of_hasCompactSupport
        (hL.of_isClosed_subset (isClosed_tsupport _) (closure_minimal hdL hL.isClosed))
      rw [show (fun z => fderiv ℝ (g i) z (EuclideanSpace.basisFun (Fin 4) ℝ j)) =
        I i ∘ d from funext hd]
      exact (heLp (I i) d hdm).trans
        (mul_le_mul_of_nonneg_left ((hbound a ha).2 j) (norm_nonneg _))
  refine ⟨w, fun i _ => subset_closure (hw i), ?_⟩
  apply Lp.ext
  have hvv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have hterm (i : ι) : (fun z => Rlp i (w i) z) =ᵐ[volume]
      fun z => (f a z i) • EuclideanSpace.basisFun ι ℝ i := by
    apply ((R i).coeFn_compLpL (w i)).trans
    filter_upwards [(hg i).coeFn_toLp] with z hz
    change R i ((w i) z) = _
    rw [show w i z = g i z from hz]
    simp [g, I, R, hv]
    rfl
  apply (Lp.coeFn_fun_finsetSum Finset.univ (fun i => Rlp i (w i))).trans
  filter_upwards [eventuallyEq_sum (s := Finset.univ) fun i _ => hterm i, (m a).coeFn_toLp]
    with z hsum hz
  rw [hz]
  simp only [Finset.sum_apply] at hsum ⊢
  exact hsum.trans (by simpa only [EuclideanSpace.basisFun_repr] using
    (EuclideanSpace.basisFun ι ℝ).sum_repr (f a z))

set_option linter.style.haveILetI false

section OriginalSource

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} disk ν omega)
local notation "P" => ASDGeometry.Complement S.completion
local notation "E4" => Model 4
local notation "Ad" => ASDAdjoint.AdjointModel

local instance : MeasurableSpace P := borel P
local instance : BorelSpace P := ⟨rfl⟩

local notation "F₀" => CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 0
local notation "L₀" => Lp F₀ 2 S.measure
local notation "NativeCore" => ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
  S.measure S.reference S.nativeAdjoint 1

private theorem open_phys_preimage_measurable {O : Set (Completion.Ambient disk)}
    (hO : IsOpen O) : @MeasurableSet P (borel P) ((fun q : P => q.val) ⁻¹' O) := by
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  exact (hO.preimage (show Continuous (fun q : P => q.val) from continuous_subtype_val)).measurableSet

variable (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
variable (hSX : (SX : Set (ASDLinearization.SourceSpace S.measure 1)) =
  ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference S.nativeAdjoint 1)

private def zeroSlot : SX →L[ℝ] L₀ :=
  (PiLp.proj (p := 2) (𝕜 := ℝ)
    (β := fun j : Fin 2 => Lp
      (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 j.val)
      2 S.measure) (0 : Fin 2)).comp SX.subtypeL

private theorem zeroSlot_value (x : SX) :
    zeroSlot S SX x = x.val.ofLp (0 : Fin 2) := rfl

private theorem zeroSlot_norm_le : ‖zeroSlot S SX‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [zeroSlot_value, one_mul]
  exact PiLp.norm_apply_le x.val (0 : Fin 2)

include hSX in
private def coreMap : (NativeCore →₀ ℝ) →ₗ[ℝ] SX :=
  actualOriginalSourceCoefficientMap S 1 SX hSX SX (ContinuousLinearEquiv.refl ℝ SX)

private theorem coreMap_dense : DenseRange (coreMap S SX hSX) :=
  actual_original_source_coefficient_denseRange S 1 SX hSX SX (ContinuousLinearEquiv.refl ℝ SX)

private theorem cutSlot_norm_eq {V : Set P} (hV : MeasurableSet V) (x : SX) :
    ‖cutLp S.measure V hV (zeroSlot S SX x)‖ =
      (eLpNorm (fun q => zeroSlot S SX x q) 2 (S.measure.restrict V)).toReal := by
  rw [Lp.norm_def, eLpNorm_congr_ae (cutLp_value S.measure V hV _),
    eLpNorm_indicator_eq_eLpNorm_restrict hV]

include hSX in
private theorem axis_window_has_compact_cut
    (hGeom : S.GeometryConditions) (hP : Nonempty P) (s : Completion.Surface disk)
    (Q : Set E4) (hQ : IsCompact Q)
    (hQC : Q ⊆ (S.atlas.charts s).chart.chart.source)
    (V : Set P) (hV : MeasurableSet V)
    (hVQ : ∀ q ∈ V, q.val ∈ (S.atlas.charts s).chart.chart.target ∧
      (S.atlas.charts s).chart.chart.symm q.val ∈ Q) :
    IsCompactOperator ((cutLp S.measure V hV).comp (zeroSlot S SX) : SX → L₀) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let C := (S.atlas.charts s).chart
  let N := ASDGeometry.normalUniformizingCoordinates ν
  let U := ASDGeometry.uniformizingSource S.completion ν C
  let D := ASDAdjoint.OffAxisSource (G := S.completion) ν C
  let ι : D → E4 := Subtype.val
  let φ : D → P := ASDAdjoint.coverPoint ν C
  let e := actualNativeNormalCoordinates S.completion C hP
  let ρ := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s)
  let μc := (volume : Measure E4).withDensity (fun z => ENNReal.ofReal (ρ z))
  let μd := Measure.comap ι μc
  have hZ : IsCompact (N ⁻¹' Q) :=
    actual_normal_uniformizing_coordinates_preimage_isCompact ν Q hQ
  obtain ⟨L, hL, hLU, hQL, ψ, hψ, hψL, hψQ⟩ :=
    compact_plateau hZ (ASDGeometry.uniformizingSource_isOpen S.completion ν C)
      (Set.preimage_mono hQC)
  let W := ContinuousMultilinearMap ℝ (fun _ : Fin (CovariantSobolev.tensorRank 1 0) => E4) Ad
  letI : NormedAddCommGroup W := ContinuousMultilinearMap.normedAddCommGroup
  letI : NormedSpace ℝ W := ContinuousMultilinearMap.normedSpace
  let R : SX →L[ℝ] Lp W 2 (volume : Measure E4) :=
    actualOriginalSourceHigherCompactTensorRead S 1 SX hSX hGeom hP 0 (by decide)
    s L hL hLU SX (ContinuousLinearEquiv.refl ℝ SX) ψ hψ hψL
  let J := (cutLp S.measure V hV).comp (zeroSlot S SX)
  have hR := actual_original_source_higher_compact_tensor_read_isCompactOperator
    S 1 SX hSX hGeom hP 0 (by decide) s L hL hLU SX (ContinuousLinearEquiv.refl ℝ SX) ψ hψ hψL
  have hVsrc : V ⊆ e.source := by
    rw [actual_native_normal_coordinates_source]
    exact fun q hq => (hVQ q hq).1
  have hVpre (z : D) (hz : φ z ∈ V) : z.val ∈ N ⁻¹' Q := by
    have hx := z.property.1
    change N z.val ∈ C.chart.source at hx
    have h := (hVQ (φ z) hz).2
    change C.chart.symm (C.chart (N z.val)) ∈ Q at h
    change N z.val ∈ Q
    simpa only [C.chart.left_inv hx] using h
  have hmp : MeasurePreserving φ μd (S.measure.restrict e.source) :=
    actual_raw_original_cover_point_measurePreserving S hGeom hP s
  have hφ : MeasurePreserving φ (μd.restrict (φ ⁻¹' V)) (S.measure.restrict V) := by
    rw [← Measure.restrict_restrict_of_subset hVsrc]
    exact hmp.restrict_preimage hV
  have hD : MeasurableSet D := (actual_original_off_axis_source_open S.completion ν C).measurableSet
  have hι : MeasurePreserving ι μd (μc.restrict D) :=
    ⟨measurable_subtype_coe, map_comap_subtype_coe hD μc⟩
  have hρ : Continuous ρ := (actual_normalized_cover_density_smooth ν _ _
    (hGeom.metric.2.1.2.1 s)).continuous
  obtain ⟨a, ha⟩ := compact_density_upper hL hρ.continuousOn
  obtain ⟨b, c, hb, hc, hcmp⟩ := actual_raw_original_tensor_lift_two_sided_compact_bound S hGeom s L hL
  let B := ENNReal.ofReal c * (a : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞)).toReal
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top)
  have hbound (d : NativeCore →₀ ℝ) : ‖J (coreMap S SX hSX d)‖ ≤ B.toReal * ‖R (coreMap S SX hSX d)‖ := by
    let x := coreMap S SX hSX d
    let H := actualOriginalCoreCoefficientHigherChartTensor S 1 1 hGeom hP 0 s d
    let f : P → F₀ := fun q => zeroSlot S SX x q
    let r := R x
    have hslot : f =ᵐ[S.measure] CovariantSobolev.weightedJet Ad S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) H.val 0 := by
      have he := actual_original_source_coefficient_jet_value S 1 SX hSX SX
        (ContinuousLinearEquiv.refl ℝ SX) d
      change x.val = _ at he
      change (fun q => x.val.ofLp (0 : Fin 2) q) =ᵐ[S.measure] _
      rw [he]
      have hv : H.val = (actualOriginalCoreCoefficientChartTensor S s 1 1 d).val := by
        rw [actual_original_core_coefficient_higher_chart_tensor_value]
        exact actual_original_core_coefficient_native_smooth_tensor_value S 1 1 s d
      rw [hv]
      exact actual_original_core_coefficient_chart_higher_jet_ae S 1 1 s (0 : Fin 2) d
    have hr : (fun z => r z) =ᵐ[volume] fun z => ψ z •
        originalOrbifoldTensorLift S.bundle (S.atlas.charts s) (CovariantSobolev.tensorRank 1 0) H.val H.property z :=
      actual_original_source_higher_compact_tensor_read_coeff_value S 1 SX hSX hGeom hP 0
        (by decide) s L hL hLU SX (ContinuousLinearEquiv.refl ℝ SX) ψ hψ hψL d
    have hfA : AEStronglyMeasurable f (S.measure.restrict V) :=
      (Lp.memLp (zeroSlot S SX x)).aestronglyMeasurable.restrict
    have hrL : ∀ᵐ z ∂μd.restrict (φ ⁻¹' V), r z.val = ψ z.val •
        originalOrbifoldTensorLift S.bundle (S.atlas.charts s) (CovariantSobolev.tensorRank 1 0) H.val H.property z.val := by
      have hrr := hr.filter_mono
        ((withDensity_absolutelyContinuous (volume : Measure E4) (fun z => ENNReal.ofReal (ρ z))).ae_le)
      exact ae_restrict_of_ae (hι.quasiMeasurePreserving.ae_eq_comp (ae_restrict_of_ae hrr))
    have hfL := hφ.quasiMeasurePreserving.ae_eq_comp (ae_restrict_of_ae (s := V) hslot)
    have hp : ∀ᵐ z ∂μd.restrict (φ ⁻¹' V), ‖(f ∘ φ) z‖ ≤
        c * ‖(L.indicator (fun z => r z) ∘ ι) z‖ := by
      filter_upwards [hrL,hfL,ae_restrict_mem (hmp.measurable hV)] with z hz hzf hzV
      have hzQ := hVpre z hzV
      have hzL := hQL hzQ
      change ‖f (φ z)‖ ≤ c * ‖L.indicator (fun z => r z) z.val‖
      rw [Set.indicator_of_mem hzL, hz, hψQ _ hzQ, one_smul]
      have hzF : f (φ z) = CovariantSobolev.weightedJet Ad S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) H.val 0 (φ z) := hzf
      rw [hzF, actual_original_native_zero_jet_readout S _ H.val (φ z)]
      simpa only [CovariantSobolev.tensorRank, pow_one] using (hcmp (CovariantSobolev.tensorRank 1 0) H.val H.property
        ASDDomains.coefficientDimension ASDDomains.coefficientBasis z hzL).2
    have hI := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (g := L.indicator (fun z => r z) ∘ ι) (c := c) (hfA.comp_measurePreserving hφ) hp 2
    have hRmeas : AEStronglyMeasurable (L.indicator (fun z => r z)) (μc.restrict D) :=
      (((Lp.memLp r).indicator hL.measurableSet).aestronglyMeasurable.mono_ac
        (withDensity_absolutelyContinuous _ _)).restrict
    have hII : eLpNorm (L.indicator (fun z => r z) ∘ ι) 2 (μd.restrict (φ ⁻¹' V)) ≤
        (a : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞)).toReal * eLpNorm (fun z => r z) 2 volume := by
      calc
        _ ≤ eLpNorm (L.indicator (fun z => r z) ∘ ι) 2 μd :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
        _ = eLpNorm (L.indicator (fun z => r z)) 2 (μc.restrict D) :=
          eLpNorm_comp_measurePreserving hRmeas hι
        _ ≤ eLpNorm (L.indicator (fun z => r z)) 2 μc :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
        _ = eLpNorm (fun z => r z) 2 (μc.restrict L) :=
          eLpNorm_indicator_eq_eLpNorm_restrict hL.measurableSet
        _ ≤ (a : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞)).toReal *
            eLpNorm (fun z => r z) 2 (volume.restrict L) := eLpNorm_le_of_measure_le_smul ha
        _ ≤ _ := mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _
    have hIII : eLpNorm f 2 (S.measure.restrict V) ≤ B * eLpNorm (fun z => r z) 2 volume := by
      rw [← eLpNorm_comp_measurePreserving hfA hφ]
      exact hI.trans (by simpa only [B, mul_assoc] using mul_le_mul_right hII (ENNReal.ofReal c))
    change ‖cutLp S.measure V hV (zeroSlot S SX x)‖ ≤ B.toReal * ‖r‖
    rw [cutSlot_norm_eq, Lp.norm_def, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hB (Lp.memLp r).eLpNorm_ne_top) hIII
  apply compact_of_dense_coordinate_comparison (coreMap S SX hSX) (coreMap_dense S SX hSX)
    J (fun d => R (coreMap S SX hSX d)) B.toReal ENNReal.toReal_nonneg
  · apply ((show IsCompactOperator (R.toLinearMap : SX → _) from hR).isCompact_closure_image_closedBall 2).totallyBounded.subset
    rintro _ ⟨d, hd, rfl⟩
    exact subset_closure ⟨coreMap S SX hSX d, by simpa [Metric.mem_closedBall] using hd, rfl⟩
  · intro a b
    simpa only [dist_eq_norm, map_sub] using hbound (a - b)

include hSX in
private theorem axis_point_has_open_compact_cut
    (hGeom : S.GeometryConditions) (hP : Nonempty P) (s : Completion.Surface disk) :
    ∃ O : Set (Completion.Ambient disk), ∃ hO : IsOpen O, Completion.surfaceMap disk s ∈ O ∧
      IsCompactOperator ((cutLp S.measure ((fun q : P => q.val) ⁻¹' O)
        (open_phys_preimage_measurable S hO)).comp (zeroSlot S SX) : SX → L₀) := by
  let C := (S.atlas.charts s).chart.chart
  let q := Completion.surfaceMap disk s
  have hq : q ∈ C.target := by
    change q ∈ (S.atlas.charts s).chart.chart.target
    rw [hGeom.atlasReduction.1 s]
    exact hGeom.metric.2.1.1 s
  have hq' : C.symm q ∈ C.source := C.map_target hq
  obtain ⟨ε, he, hball⟩ : ∃ ε > 0, Metric.closedBall (C.symm q) ε ⊆ C.source :=
    Metric.nhds_basis_closedBall.mem_iff.mp (C.open_source.mem_nhds hq')
  let Q := Metric.closedBall (C.symm q) ε
  let O := C.target ∩ C.symm ⁻¹' Metric.ball (C.symm q) ε
  have hO : IsOpen O := C.isOpen_inter_preimage_symm Metric.isOpen_ball
  refine ⟨O, hO, ⟨hq, Metric.mem_ball_self he⟩, ?_⟩
  exact axis_window_has_compact_cut S SX hSX hGeom hP s Q (isCompact_closedBall _ _) hball _
    (open_phys_preimage_measurable S hO)
    (fun q hq => ⟨hq.1, Metric.ball_subset_closedBall hq.2⟩)


include hSX in
private theorem regular_point_has_open_compact_cut
    (hGeom : S.GeometryConditions) (a : P) :
    ∃ O : Set (Completion.Ambient disk), ∃ hO : IsOpen O, a.val ∈ O ∧
      IsCompactOperator ((cutLp S.measure ((fun q : P => q.val) ⁻¹' O)
        (open_phys_preimage_measurable S hO)).comp (zeroSlot S SX) : SX → L₀) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let S₁ : ASDSetup.Raw disk ν omega := { S with weight := fun _ => 1 }
  have hGeom₁ : S₁.GeometryConditions := ⟨hGeom.order_admissible, hGeom.metric, hGeom.volume,
    hGeom.ambient_smooth, hGeom.ambient_su2, hGeom.parallelReduction, hGeom.angular,
    hGeom.normalReference, hGeom.ends, hGeom.atlasReduction, hGeom.coverConnection⟩
  let e := extChartAt (𝓡 4) a
  let U := AdjointTensorChartReadout.chartDomain S.bundle S.adjoint a
  obtain ⟨hU, hCtr, hInv, D, Rec, hDS, hDef, hDv, _⟩ :=
    OriginalASDRegularFrameRecoversEveryOrderedCoordinateJet.the_same_original_regular_frame_recovers_all_ordered_reads_from_its_covariant_slots
        S₁ hGeom₁ contMDiff_const (fun _ => zero_lt_one) a
  have hUt : U ⊆ e.target := Set.inter_subset_left
  obtain ⟨ε, hε, hεU⟩ : ∃ ε > 0, Metric.closedBall (e a) ε ⊆ U :=
    Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hCtr)
  let Q := Metric.closedBall (e a) ε
  have hQ : IsCompact Q := isCompact_closedBall _ _
  obtain ⟨L, hL, hLU, hQL, ψ, hψ, hψL, hψQ⟩ := compact_plateau hQ hU hεU
  let W := e.source ∩ e ⁻¹' Metric.ball (e a) ε
  let V := e.source ∩ e ⁻¹' Q
  let V' := e.source ∩ e ⁻¹' L
  let ι : P → Completion.Ambient disk := Subtype.val
  let O := ι '' W
  have hW : IsOpen W := (continuousOn_extChartAt a).isOpen_inter_preimage (isOpen_extChartAt_source a) Metric.isOpen_ball
  have hO : IsOpen O := S.completion.complementOpen.isOpen.isOpenMap_subtype_val W hW
  have hVr {Q' : Set E4} (hq : IsCompact Q') (hqt : Q' ⊆ e.target) :
      MeasurableSet (e.source ∩ e ⁻¹' Q') := by
    have hEq : e.source ∩ e ⁻¹' Q' = e.symm '' Q' := by
      ext q
      constructor
      · intro h
        exact ⟨e q, h.2, e.left_inv h.1⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨e.map_target (hqt hy), by simpa only [Set.mem_preimage, e.right_inv (hqt hy)] using hy⟩
    rw [hEq]
    exact (hq.image_of_continuousOn ((continuousOn_extChartAt_symm a).mono hqt)).isClosed.measurableSet
  have hV := hVr hQ (hεU.trans hUt)
  have hV' := hVr hL (hLU.trans hUt)
  refine ⟨O, hO, ⟨a, ⟨mem_extChartAt_source a, Metric.mem_ball_self hε⟩, rfl⟩, ?_⟩
  have hOV : ι ⁻¹' O ⊆ V := by
    intro q hq
    rcases hq with ⟨y, hy, hyq⟩
    have h : y = q := Subtype.val_injective hyq
    exact ⟨h ▸ hy.1, h ▸ Metric.ball_subset_closedBall hy.2⟩
  let J := (cutLp S.measure V hV).comp (zeroSlot S SX)
  let I : L₀ →L[ℝ] L₀ := cutLp S.measure (ι ⁻¹' O) (open_phys_preimage_measurable S hO)
  change IsCompactOperator (I.comp (zeroSlot S SX) : SX → L₀)
  have hI : I = I.comp (cutLp S.measure V hV) :=
    cutLp_of_subset S.measure (ι ⁻¹' O) (open_phys_preimage_measurable S hO) hV hOV
  have hJ : I.comp (zeroSlot S SX) = I.comp J := by
    conv_lhs => rw [hI]
    exact ContinuousLinearMap.comp_assoc _ _ _
  rw [hJ]
  apply IsCompactOperator.clm_comp _ I
  let g := S.metricData.metric
  let B := stdOrthonormalBasis ℝ Ad
  let T (d : NativeCore →₀ ℝ) := actualOriginalCoreCoefficientNativeSmoothTensor S 1 1 d
  let T' (d : NativeCore →₀ ℝ) := actualOriginalNativeSmoothFirstJet S 1 (T d)
  let θ (d : NativeCore →₀ ℝ) :=
    AdjointTensorChartReadout.localReadout S.bundle S.adjoint g a B (T d).val
  let θ' (d : NativeCore →₀ ℝ) :=
    AdjointTensorChartReadout.localReadout S.bundle S.adjoint g a B (T' d)
  let f (d : NativeCore →₀ ℝ) (z : E4) := ψ z • θ d z
  let dir (i : Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ i
  let df (d : NativeCore →₀ ℝ) (i : Fin 4) (z : E4) := fderiv ℝ (f d) z (dir i)
  have hθ (d : NativeCore →₀ ℝ) : ContDiffOn ℝ ∞ (θ d) U :=
    AdjointTensorChartReadout.localReadout_smooth S.bundle S.adjoint g a B _ (T d).property
  have hψc : HasCompactSupport ψ := hL.of_isClosed_subset (isClosed_tsupport _) hψL
  have hsmooth (d : NativeCore →₀ ℝ) :=
    full_cover_compact_cutoff_product_smooth U hU (θ d) (hθ d) ψ hψ hψc (hψL.trans hLU)
  have hf (d : NativeCore →₀ ℝ) : ContDiff ℝ ∞ (f d) := (hsmooth d).1
  have hfL (d : NativeCore →₀ ℝ) : tsupport (f d) ⊆ L := (hsmooth d).2.2.1.trans hψL
  have hdfL (d : NativeCore →₀ ℝ) (i : Fin 4) : Function.support (df d i) ⊆ L :=
    ((hsmooth d).2.2.2.2 i).trans hψL
  have hd (d : NativeCore →₀ ℝ) (i : Fin 4) (z : E4) (hz : z ∈ U) :
      df d i z = ψ z • D 1 i z (θ d z, θ' d z) + (fderiv ℝ ψ z (dir i)) • θ d z := by
    have hOp : AdjointTensorLocalOperator.tensorOperator S.bundle S.adjoint g S.reference.val.val
        S.nativeAdjoint a B 1 (θ d) z = θ' d z :=
      AdjointTensorLocalOperator.tensorOperator_eq_firstTensor_readout S.bundle S.adjoint g
        S.reference.val.val S.nativeAdjoint a B 1 (T d).val (T d).property z hz
    have hD := hDv 1 i (θ d) (hθ d) z hz
    change D 1 i z (θ d z, AdjointTensorLocalOperator.tensorOperator S.bundle S.adjoint g
      S.reference.val.val S.nativeAdjoint a B 1 (θ d) z) = _ at hD
    rw [hOp] at hD
    have hD' : D 1 i z (θ d z, θ' d z) = fderiv ℝ (θ d) z (dir i) := by
      simpa only [dir, EuclideanSpace.basisFun_apply] using hD
    have h := congrArg (fun m => m (dir i)) ((hsmooth d).2.2.2.1 z hz)
    simpa only [df, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, ← hD'] using h
  let sf := Completion.outerSurfaceEnd disk ((1 : Circle), ⟨0, show (0 : ℝ) ≤ 0 from le_rfl⟩)
  have hslots (d : NativeCore →₀ ℝ) (j : Fin 2) :
      (fun q => (coreMap S SX hSX d).val.ofLp j q) =ᵐ[S.measure]
        CovariantSobolev.weightedJet Ad g S.nativeAdjoint.val ASDDomains.coefficientBasis
          (fun _ => 1) (T d).val j.val := by
    have hx := actual_original_source_coefficient_jet_value S 1 SX hSX SX
      (ContinuousLinearEquiv.refl ℝ SX) d
    change (coreMap S SX hSX d).val = _ at hx
    rw [hx, actual_original_core_coefficient_native_smooth_tensor_value S 1 1 sf d]
    exact actual_original_core_coefficient_chart_higher_jet_ae S 1 1 sf j d
  have hnorm0 (d : NativeCore →₀ ℝ) (z : E4) (hz : z ∈ U) :
      ‖θ d z‖ = ‖CovariantSobolev.weightedJet Ad g S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) (T d).val 0 (e.symm z)‖ := by
    rw [actual_original_native_zero_jet_readout]
    exact AdjointTensorChartReadout.localReadout_norm_oldCFC S.bundle S.adjoint g a B
      ASDDomains.coefficientBasis (T d).val z hz
  have hnorm1 (d : NativeCore →₀ ℝ) (z : E4) (hz : z ∈ U) :
      ‖θ' d z‖ = ‖CovariantSobolev.weightedJet Ad g S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) (T d).val 1 (e.symm z)‖ := by
    rw [actual_original_native_first_jet_linear_readout S 1 (T d)]
    exact AdjointTensorChartReadout.localReadout_norm_oldCFC S.bundle S.adjoint g a B
      ASDDomains.coefficientBasis (T' d) z hz
  obtain ⟨A, hA⟩ := hL.exists_bound_of_continuousOn hψ.continuous.continuousOn
  obtain ⟨A', hA'⟩ := hL.exists_bound_of_continuousOn
    (hψ.continuous_fderiv (by simp)).continuousOn
  choose M hM using (fun i : Fin 4 =>
    hL.exists_bound_of_continuousOn ((hDS 1 i).continuousOn.mono hLU))
  let C := 1 + |A| + |A'| + (∑ i, |M i|) * |A|
  have hC : 0 ≤ C := by positivity
  have hframe (d : NativeCore →₀ ℝ) (z : E4) (hz : z ∈ L) :
      ‖f d z‖ ≤ C * (‖θ d z‖ + ‖θ' d z‖) ∧
      ∀ i : Fin 4, ‖df d i z‖ ≤ C * (‖θ d z‖ + ‖θ' d z‖) := by
    have ha := (hA z hz).trans (le_abs_self A)
    constructor
    · rw [show f d z = ψ z • θ d z from rfl, norm_smul]
      have haC : |A| ≤ C := by
        have hP : 0 ≤ (∑ i, |M i|) * |A| :=
          mul_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg (M i)) (abs_nonneg A)
        dsimp [C]
        linarith [abs_nonneg A']
      exact (mul_le_mul_of_nonneg_right (ha.trans haC) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hC)
    · intro i
      have hAi : ‖fderiv ℝ ψ z (dir i)‖ ≤ |A'| := by
        apply ((fderiv ℝ ψ z).le_opNorm (dir i)).trans
        simpa only [dir, (EuclideanSpace.basisFun (Fin 4) ℝ).norm_eq_one i, mul_one] using
          (hA' z hz).trans (le_abs_self A')
      have hMi : ‖D 1 i z‖ ≤ ∑ j, |M j| :=
        ((hM i z hz).trans (le_abs_self (M i))).trans
          (Finset.single_le_sum (f := fun j : Fin 4 => |M j|)
            (fun j _ => abs_nonneg (M j)) (Finset.mem_univ i))
      have hpair : ‖(θ d z, θ' d z)‖ ≤ ‖θ d z‖ + ‖θ' d z‖ := by
        rw [Prod.norm_def]
        exact max_le_iff.mpr
          ⟨le_add_of_nonneg_right (norm_nonneg _), le_add_of_nonneg_left (norm_nonneg _)⟩
      have hOp : ‖D 1 i z (θ d z, θ' d z)‖ ≤ (∑ j, |M j|) * (‖θ d z‖ + ‖θ' d z‖) :=
        ((D 1 i z).le_opNorm _).trans (mul_le_mul hMi hpair
          (norm_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
      rw [hd d i z (hLU hz)]
      apply (norm_add_le _ _).trans
      rw [norm_smul, norm_smul]
      calc
        _ ≤ |A| * ((∑ j, |M j|) * (‖θ d z‖ + ‖θ' d z‖)) +
            |A'| * (‖θ d z‖ + ‖θ' d z‖) :=
          add_le_add (mul_le_mul ha hOp (norm_nonneg _) (abs_nonneg _))
            (mul_le_mul hAi (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _) (abs_nonneg _))
        _ ≤ _ := by
          rw [← mul_assoc, ← add_mul]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          dsimp [C]
          linarith [abs_nonneg A, abs_nonneg A']
  let μL := PhysicalChartL2Comparison.chartWeighted S.completion g a L
  let μQ := PhysicalChartL2Comparison.chartWeighted S.completion g a Q
  have heA {B : Set P} (hB : B ⊆ e.source) : AEMeasurable e (S.measure.restrict B) :=
    (MetricVolumeChartRestriction.chart_aemeasurable_restrict_source a S.measure).mono_measure
      (Measure.restrict_mono hB le_rfl)
  have hmapL : Measure.map e (S.measure.restrict V') = μL :=
    PhysicalChartL2Comparison.metricVolume_map_restrict_compact g a S.measure hGeom.volume L hL (hLU.trans hUt)
  have hmapQ : Measure.map e (S.measure.restrict V) = μQ :=
    PhysicalChartL2Comparison.metricVolume_map_restrict_compact g a S.measure hGeom.volume Q hQ (hεU.trans hUt)
  obtain ⟨lo, hi, hlo, hhi, _, hLow, _⟩ :=
    PhysicalChartL2Comparison.compact_measure_bounds g a L hL (hLU.trans hUt)
  obtain ⟨lo', hi', hlo', hhi', _, _, hUp⟩ :=
    PhysicalChartL2Comparison.compact_measure_bounds g a Q hQ (hεU.trans hUt)
  let w := ENNReal.ofReal lo
  have hw : w ≠ 0 := (ENNReal.ofReal_pos.mpr hlo).ne'
  have hLdom : (volume : Measure E4).restrict L ≤ w⁻¹ • μL := by
    have hLow' : w • (volume : Measure E4).restrict L ≤ μL := hLow
    have h := IsOrderedSMul.smul_le_smul_left _ _ hLow' w⁻¹
    have hc : w⁻¹ * w = 1 := ENNReal.inv_mul_cancel hw ENNReal.ofReal_ne_top
    rw [← smul_assoc, smul_eq_mul, hc, one_smul] at h
    exact h
  let p₂ := (1 / (2 : ℝ≥0∞)).toReal
  let K₀ := w⁻¹ ^ p₂ * ENNReal.ofReal C
  have hK₀ : K₀ ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.inv_ne_top.mpr hw)) ENNReal.ofReal_ne_top
  have hboundGlobal (d : NativeCore →₀ ℝ)
      (v : E4 → EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDDomains.coefficientDimension 1))
      (hv : Continuous v)
      (hsupp : Function.support v ⊆ L)
      (hvz : ∀ z ∈ L, ‖v z‖ ≤ C * (‖θ d z‖ + ‖θ' d z‖)) :
      (eLpNorm v 2 volume).toReal ≤ (2 * K₀.toReal) * ‖coreMap S SX hSX d‖ := by
    let x := coreMap S SX hSX d
    let x₀ := x.val.ofLp (0 : Fin 2)
    let x₁ := x.val.ofLp (1 : Fin 2)
    let N : P → ℝ := fun q => ‖x₀ q‖ + ‖x₁ q‖
    have hvcomp : AEStronglyMeasurable (v ∘ e) (S.measure.restrict V') :=
      hv.stronglyMeasurable.aestronglyMeasurable.comp_aemeasurable (heA Set.inter_subset_left)
    have hN : MemLp N 2 S.measure := (Lp.memLp x₀).norm.add (Lp.memLp x₁).norm
    have hpoint : ∀ᵐ q ∂S.measure.restrict V', ‖(v ∘ e) q‖ ≤ C * ‖N q‖ := by
      filter_upwards [ae_restrict_mem hV', ae_restrict_of_ae (s := V') (hslots d 0),
        ae_restrict_of_ae (s := V') (hslots d 1)] with q hq h0 h1
      have hz : e q ∈ U := hLU hq.2
      change x₀ q = CovariantSobolev.weightedJet Ad g S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) (T d).val 0 q at h0
      change x₁ q = CovariantSobolev.weightedJet Ad g S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) (T d).val 1 q at h1
      have hpos : 0 ≤ N q := add_nonneg (norm_nonneg _) (norm_nonneg _)
      rw [Real.norm_of_nonneg hpos]
      simpa only [Function.comp_apply, hnorm0 d (e q) hz, hnorm1 d (e q) hz,
        e.left_inv hq.1, ← h0, ← h1, N] using hvz (e q) hq.2
    have heq : eLpNorm v 2 (volume : Measure E4) = eLpNorm v 2 ((volume : Measure E4).restrict L) := by
      rw [← eLpNorm_indicator_eq_eLpNorm_restrict hL.measurableSet,
        Set.indicator_eq_self.mpr hsupp]
    have hsum : eLpNorm N 2 S.measure ≤ eLpNorm (fun q => x₀ q) 2 S.measure +
        eLpNorm (fun q => x₁ q) 2 S.measure := by
      have h := eLpNorm_add_le (μ := S.measure) (p := (2 : ℝ≥0∞))
        (f := fun q => ‖x₀ q‖) (g := fun q => ‖x₁ q‖) (by norm_num)
      rw [eLpNorm_norm _ (Lp.memLp x₀).aestronglyMeasurable,
        eLpNorm_norm _ (Lp.memLp x₁).aestronglyMeasurable] at h
      exact h
    have hall : eLpNorm v 2 volume ≤ K₀ * (eLpNorm (fun q => x₀ q) 2 S.measure +
        eLpNorm (fun q => x₁ q) 2 S.measure) := calc
      _ = eLpNorm v 2 ((volume : Measure E4).restrict L) := heq
      _ ≤ w⁻¹ ^ p₂ * eLpNorm v 2 μL := eLpNorm_le_of_measure_le_smul hLdom
      _ = w⁻¹ ^ p₂ * eLpNorm (v ∘ e) 2 (S.measure.restrict V') := by
        rw [← hmapL, eLpNorm_map_measure hv.stronglyMeasurable.aestronglyMeasurable (heA Set.inter_subset_left)]
      _ ≤ K₀ * eLpNorm N 2 (S.measure.restrict V') := by
        simpa only [K₀, mul_assoc] using mul_le_mul_right
          (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hvcomp hpoint 2) (w⁻¹ ^ p₂)
      _ ≤ K₀ * eLpNorm N 2 S.measure :=
        mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _
      _ ≤ _ := mul_le_mul_right hsum _
    have hall' := ENNReal.toReal_mono
      (ENNReal.mul_ne_top hK₀ (ENNReal.add_ne_top.mpr
        ⟨(Lp.memLp x₀).eLpNorm_ne_top, (Lp.memLp x₁).eLpNorm_ne_top⟩)) hall
    rw [ENNReal.toReal_mul, ENNReal.toReal_add (Lp.memLp x₀).eLpNorm_ne_top
      (Lp.memLp x₁).eLpNorm_ne_top] at hall'
    apply hall'.trans
    change K₀.toReal * (‖x₀‖ + ‖x₁‖) ≤ (2 * K₀.toReal) * ‖x‖
    rw [show 2 * K₀.toReal * ‖x‖ = K₀.toReal * (‖x‖ + ‖x‖) by ring]
    exact mul_le_mul_of_nonneg_left (add_le_add (PiLp.norm_apply_le x.val (0 : Fin 2))
      (PiLp.norm_apply_le x.val (1 : Fin 2))) ENNReal.toReal_nonneg
  let fm (d : NativeCore →₀ ℝ) : MemLp (f d) 2 (volume : Measure E4) :=
    (hf d).continuous.memLp_of_hasCompactSupport (hsmooth d).2.1
  let r (d : NativeCore →₀ ℝ) := (fm d).toLp (f d)
  have htot : TotallyBounded (r '' {d | ‖coreMap S SX hSX d‖ ≤ 2}) := by
    apply compact_supported_euclidean_reads L hL f hf hfL _ ((2 * K₀.toReal) * 2) (by positivity)
    intro d hdB
    constructor
    · exact (hboundGlobal d _ (hf d).continuous (subset_closure.trans (hfL d)) fun z hz =>
        (hframe d z hz).1).trans (mul_le_mul_of_nonneg_left hdB (by positivity))
    · intro i
      exact (hboundGlobal d _ (((hf d).continuous_fderiv (by simp)).clm_apply continuous_const)
        (hdfL d i) fun z hz => (hframe d z hz).2 i).trans
          (mul_le_mul_of_nonneg_left hdB (by positivity))
  let CV := ENNReal.ofReal hi' ^ p₂
  have hCV : CV ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have hj (d : NativeCore →₀ ℝ) : ‖J (coreMap S SX hSX d)‖ ≤ CV.toReal * ‖r d‖ := by
    let x := coreMap S SX hSX d
    let n : P → F₀ := fun q => zeroSlot S SX x q
    have hna : AEStronglyMeasurable n (S.measure.restrict V) :=
      (Lp.memLp (zeroSlot S SX x)).aestronglyMeasurable.restrict
    have hfa : AEStronglyMeasurable (f d ∘ e) (S.measure.restrict V) :=
      (hf d).continuous.stronglyMeasurable.aestronglyMeasurable.comp_aemeasurable (heA Set.inter_subset_left)
    have heq : eLpNorm n 2 (S.measure.restrict V) = eLpNorm (f d ∘ e) 2 (S.measure.restrict V) := by
      apply eLpNorm_congr_norm_ae hna hfa
      filter_upwards [ae_restrict_mem hV, ae_restrict_of_ae (s := V) (hslots d 0)] with q hq h0
      change n q = CovariantSobolev.weightedJet Ad g S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) (T d).val 0 q at h0
      simp only [Function.comp_apply, f, hψQ _ hq.2, one_smul, h0,
        hnorm0 d (e q) (hεU hq.2), e.left_inv hq.1]
    have hv : eLpNorm n 2 (S.measure.restrict V) ≤ CV * eLpNorm (f d) 2 volume := calc
      _ = eLpNorm (f d) 2 μQ := by
        rw [heq, ← hmapQ, eLpNorm_map_measure
          (hf d).continuous.stronglyMeasurable.aestronglyMeasurable (heA Set.inter_subset_left)]
      _ ≤ CV * eLpNorm (f d) 2 ((volume : Measure E4).restrict Q) := eLpNorm_le_of_measure_le_smul hUp
      _ ≤ _ := mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _
    change ‖cutLp S.measure V hV (zeroSlot S SX x)‖ ≤ CV.toReal * ‖r d‖
    rw [cutSlot_norm_eq, Lp.norm_toLp, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hCV (fm d).eLpNorm_ne_top) hv
  apply compact_of_dense_coordinate_comparison (coreMap S SX hSX) (coreMap_dense S SX hSX)
    J r CV.toReal ENNReal.toReal_nonneg htot
  intro d d'
  have hr : r (d - d') = r d - r d' := by
    apply Lp.ext
    filter_upwards [(fm (d - d')).coeFn_toLp, (fm d).coeFn_toLp, (fm d').coeFn_toLp,
      Lp.coeFn_sub (r d) (r d')] with z hz hd hd' hdd
    simp only [Pi.sub_apply] at hdd
    change r (d - d') z = (r d - r d') z
    rw [hdd, show r (d - d') z = f (d - d') z from hz, show r d z = f d z from hd,
      show r d' z = f d' z from hd']
    simp only [f, θ, T, map_sub, Submodule.coe_sub, Pi.sub_apply, smul_sub]
  simpa only [dist_eq_norm, map_sub, hr] using hj (d - d')

include hSX in
private theorem every_ambient_point_has_open_compact_cut
    (hGeom : S.GeometryConditions) (hP : Nonempty P) (q : Completion.Ambient disk) :
    ∃ O : Set (Completion.Ambient disk), ∃ hO : IsOpen O, q ∈ O ∧
      IsCompactOperator ((cutLp S.measure ((fun p : P => p.val) ⁻¹' O)
        (open_phys_preimage_measurable S hO)).comp
          (zeroSlot S SX) : SX → L₀) := by
  classical
  by_cases hq : q ∈ range (Completion.surfaceMap disk)
  · obtain ⟨s, rfl⟩ := hq
    exact axis_point_has_open_compact_cut S SX hSX hGeom hP s
  · exact regular_point_has_open_compact_cut S SX hSX hGeom ⟨q, hq⟩

end OriginalSource

theorem the_same_original_order_one_source_has_compact_native_zero_read_on_every_physical_compact :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let F := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 0;
  let L := Lp F 2 S.measure;
  0 < ν → S.GeometryConditions →
  ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1)),
    (SX : Set (ASDLinearization.SourceSpace S.measure 1)) =
      ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1 →
    ∀ (A : Set (Completion.Ambient disk)), IsCompact A →
      let B : Set P := (fun q : P => q.val) ⁻¹' A;
      ∃ JK : SX →L[ℝ] L,
        ‖JK‖ ≤ (1 : ℝ) ∧ IsCompactOperator (JK : SX → L) ∧
        ∀ x : SX, (fun q : P => JK x q) =ᵐ[S.measure]
          B.indicator (fun q : P => x.val.ofLp (0 : Fin 2) q) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro F L _hν hGeom SX hSX A hA B
  have hi : Continuous (fun q : P => q.val) := continuous_subtype_val
  have hB : MeasurableSet B := (hA.isClosed.preimage hi).measurableSet
  let J := zeroSlot S SX
  let JK := (cutLp S.measure B hB).comp J
  refine ⟨JK, ?_, ?_, fun x => cutLp_value S.measure B hB (J x)⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    change ‖cutLp S.measure B hB (J x)‖ ≤ ‖x‖
    rw [cutSlot_norm_eq]
    calc
      _ ≤ ‖J x‖ := ENNReal.toReal_mono (Lp.memLp (J x)).eLpNorm_ne_top
        (eLpNorm_mono_measure _ Measure.restrict_le_self)
      _ ≤ ‖x‖ := PiLp.norm_apply_le x.val (0 : Fin 2)
  · by_cases hP : Nonempty P
    · choose O hO hmem hcomp using (every_ambient_point_has_open_compact_cut S SX hSX hGeom hP)
      obtain ⟨i, hiU⟩ := hA.elim_finite_subcover O hO (fun q _ => Set.mem_iUnion.mpr ⟨q, hmem q⟩)
      let V (q : Completion.Ambient disk) := (fun p : P => p.val) ⁻¹' O q
      have hV (q : Completion.Ambient disk) : MeasurableSet (V q) := ((hO q).preimage hi).measurableSet
      apply compact_cutLp_finite_cover S.measure B hB J V hV hcomp i
      intro q hq
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hiU hq)
      obtain ⟨hjI, hjO⟩ := Set.mem_iUnion.mp hj
      exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hjI, hjO⟩⟩
    · have hzero : (JK : SX → L) = 0 := by
        funext x
        apply Lp.ext
        exact Filter.Eventually.of_forall fun q => (hP ⟨q⟩).elim
      rw [hzero]
      exact isCompactOperator_zero

end KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCompactSetsGiveTheSameNativeOrderOneRellich








