import KnotHolonomy.ProofExecution20261113.OriginalOneOffAxisInverseRealizesEveryLocalSmoothSectionAndTheMeasurableGaugeReadout
import KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactSmoothEndTensorEntersItsActualL2
import KnotHolonomy.ProofExecution20261113.OriginalASDEndCoverHasItsActualNativeFrobeniusConnection
import KnotHolonomy.ProofExecution20261113.EndHigherCovariantJets
import KnotHolonomy.ProofExecution20261113.EndPositiveJetLimitRecovery
import KnotHolonomy.ProofExecution20261113.EndTensorBorelInverse
import KnotHolonomy.ProofExecution20261113.EndTensorBorelReadout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import KnotHolonomy.ProofExecution20261113.GaugeZeroJetCompactLimit
import KnotHolonomy.ProofExecution20261113.EndHigherJetReadout
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical
set_option maxHeartbeats 890000000
set_option maxRecDepth 85000
set_option synthInstance.maxHeartbeats 3500000
set_option synthInstance.maxSize 6800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open EndPositiveJetLimitRecovery EndTensorBorelReadout EndTensorBorelInverse
open EndHigherCovariantJets

set_option maxHeartbeats 1450000000
set_option maxRecDepth 160000
open GaugeZeroJetCompactLimit EndHigherJetReadout
open OriginalOneOffAxisInverseRealizesEveryLocalSmoothSectionAndTheMeasurableGaugeReadout
open private originalMetricVolume_hasFinitePositiveNeighborhoods from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryOpenAgreementWithAnActualGaugeDeterminesAllItsNativeWeakJetsOnThatSameOpenSet

universe u

set_option maxHeartbeats 2200000 in
private theorem unit_limit {X B : Type*} [MeasurableSpace X] [NormedAddCommGroup B]
    (μ : Measure X) [IsFiniteMeasure μ] (f : ℕ → X → B) (b : X → B)
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hb : AEStronglyMeasurable b μ)
    (hu : ∀ n x, ‖f n x‖ = 1) (hv : ∀ x, ‖b x‖ = 1)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (b x))) :
    (∀ n, MemLp (f n) 2 μ) ∧ MemLp b 2 μ ∧
    Tendsto (fun n => eLpNorm (fun x => f n x - b x) 2 μ) atTop (𝓝 0) := by
  have h₀ : MemLp b 2 μ :=
    MemLp.of_bound hb 1 (Eventually.of_forall fun x => (hv x).le)
  refine ⟨fun n => MemLp.of_bound (hf n) 1
    (Eventually.of_forall fun x => (hu n x).le), h₀, ?_⟩
  have hconst : UnifIntegrable (fun _ : ℕ => b) 2 μ :=
    unifIntegrable_const (g := b) (p := 2) (μ := μ) (by norm_num) (by norm_num) h₀
  have hui : UnifIntegrable f 2 μ := by
    refine UnifIntegrable.ae_mono (f := f) (g := fun _ : ℕ => b) hconst hf ?_
    intro n
    refine Eventually.of_forall fun x => ?_
    change ‖f n x‖ₑ ≤ ‖b x‖ₑ
    simp only [← ofReal_norm, hu n x, hv x, le_refl]
  exact tendsto_Lp_finite_of_tendsto_ae (by norm_num) (by norm_num) hf h₀ hui ht

set_option maxHeartbeats 2200000 in
private theorem local_cauchy {X B : Type*} [MeasurableSpace X] [NormedAddCommGroup B]
    (μ : Measure X) (f : ℕ → X → B) (hf : ∀ n, MemLp (f n) 2 μ)
    (L : Lp B 2 μ) (ht : Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 L))
    (W : Set X) :
    (∀ n, MemLp (f n) 2 (μ.restrict W)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      eLpNorm (fun x => f m x - f n x) 2 (μ.restrict W) < ENNReal.ofReal ε) ∧
    Tendsto (fun n => eLpNorm (fun x => f n x - L x) 2 (μ.restrict W))
      atTop (𝓝 0) := by
  refine ⟨fun n => (hf n).restrict W, ?_, ?_⟩
  · intro ε hε
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.mp ht.cauchySeq
      (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h := hN m hm n hn
    rw [Lp.edist_toLp_toLp] at h
    exact lt_of_le_of_lt (eLpNorm_mono_measure (f m - f n) Measure.restrict_le_self) h
  · have hg : Tendsto (fun n => eLpNorm (f n - ⇑L) 2 μ) atTop (𝓝 0) := by
      refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun n => (hf n).toLp (f n)) L).mp ht).congr'
        (Eventually.of_forall fun n => eLpNorm_congr_ae ?_)
      exact (hf n).coeFn_toLp.sub (EventuallyEq.refl (ae μ) (⇑L))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg
      (fun _ => bot_le) (fun n => eLpNorm_mono_measure (f n - ⇑L) Measure.restrict_le_self)

set_option maxHeartbeats 2200000 in
private theorem unique_limit {X B : Type*} [MeasurableSpace X] [NormedAddCommGroup B]
    (μ : Measure X) (f : ℕ → X → B) (a b : X → B)
    (ha : Tendsto (fun n => eLpNorm (fun x => f n x - a x) 2 μ) atTop (𝓝 0))
    (hb : Tendsto (fun n => eLpNorm (fun x => f n x - b x) 2 μ) atTop (𝓝 0)) :
    a =ᵐ[μ] b := by
  obtain ⟨σ, hs, h₁⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (μ := μ) (p := 2)
    (f := f) (g := a) (by norm_num) ha).exists_seq_tendsto_ae
  obtain ⟨τ, ht, h₂⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (μ := μ) (p := 2)
    (f := fun n => f (σ n)) (g := b) (by norm_num)
    (hb.comp hs.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [h₁, h₂] with x hx hy
  exact tendsto_nhds_unique (hx.comp ht.tendsto_atTop) hy

set_option maxHeartbeats 2200000 in
private theorem finite_patches {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsLocallyFiniteMeasure μ] (O : Set X) (ho : IsOpen O)
    (p : X → Prop)
    (h : ∀ W : Set X, IsOpen W → W ⊆ O → μ W < ⊤ → ∀ᵐ x ∂μ.restrict W, p x) :
    ∀ᵐ x ∂μ.restrict O, p x := by
  let I := {W : Set X // IsOpen W ∧ W ⊆ O ∧ μ W < ⊤}
  let U : I → Set X := Subtype.val
  have hU : ∀ i, IsOpen (U i) := fun i => i.property.1
  obtain ⟨t, ht, he⟩ := TopologicalSpace.isOpen_iUnion_countable U hU
  have hc : O = ⋃ i, U i := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨D, hs, hd, hm⟩ := (isCompact_singleton (x := x)).exists_open_superset_measure_lt_top μ
      exact Set.mem_iUnion.mpr ⟨⟨O ∩ D, ho.inter hd, inter_subset_left,
        lt_of_le_of_lt (measure_mono inter_subset_right) hm⟩, hx, hs (mem_singleton x)⟩
    · exact Set.iUnion_subset fun i => i.property.2.1
  rw [hc, ← he, ae_restrict_biUnion_iff U ht p]
  exact fun i _ => h (U i) i.property.1 i.property.2.1 i.property.2.2

set_option maxHeartbeats 2200000 in
theorem a_local_agreement_with_a_true_gauge_recovers_every_positive_slot_on_the_whole_open_region :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let E := S.bundle
    let H := S.endGeometry
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let P := ASDGeometry.Complement G
    let F := ASDWeightedGauge.EndModel
    let V := ASDWeightedGauge.EndFiber E
    let T := fun p : ℕ => CovariantSobolev.Tensor (n := 4) (V := V) p
    letI : MeasurableSpace P := borel _
    let g := S.metricData.metric
    let μ := S.measure
    let rank := fun j : ℕ => CovariantSobolev.tensorRank 0 j
    let R := fun (p : ℕ) (A : T p) => globalReadout E H g standardEndBasis A
    let Approx := fun (p : ℕ) (W : Set P) (A : ℕ → T p) (a : T p) =>
        (∀ n, Measurable (R p (A n))) ∧ Measurable (R p a) ∧
        (∀ n, MemLp (R p (A n)) 2 (μ.restrict W)) ∧ MemLp (R p a) 2 (μ.restrict W) ∧
        Tendsto (fun n => eLpNorm (fun y => R p (A n) y - R p a y) 2 (μ.restrict W))
          atTop (𝓝 0)
    let Jet := ASDWeightedGauge.WeakJets E S.order
    S.GeometryConditions →
    ∀ γ : ASDWeightedGauge.ContinuousGauge E,
      let a₀ := ASDWeightedGauge.gaugeTensor E γ
      let Good := fun (W : Set P) (a : ℕ → T 0)
          (ha : ∀ n, CovariantSobolev.SmoothTensor F (a n)) =>
        IsOpen W ∧ Approx 0 W a a₀ ∧
        ∀ j : Fin S.order,
          let f := fun n => R (rank j.succ.val)
            (smoothEndJetTensor E H g S.reference.val.val S.nativeEnd (a n) (ha n) j.succ.val)
          (∀ n, MemLp (f n) 2 (μ.restrict W)) ∧
          ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
            eLpNorm (fun p => f m p - f n p) 2 (μ.restrict W) < ENNReal.ofReal ε
      let Fits := fun (J : Jet) =>
        ∀ (W : Set P) (a : ℕ → T 0) (ha : ∀ n, CovariantSobolev.SmoothTensor F (a n)),
          Good W a ha → ∀ j : Fin (S.order+1), Approx (rank j.val) W
            (fun n => smoothEndJetTensor E H g S.reference.val.val S.nativeEnd (a n) (ha n) j.val) (J j)
      ∀ J : Jet, Fits J →
        ∀ (u : S.Gauge) (O : Set P), IsOpen O →
        (∀ p ∈ O, γ.map p = u.val.1.map p) →
        ∀ j : Fin S.order,
          let a := J j.succ
          MemLp (R (rank j.succ.val) a) 2 (μ.restrict O) ∧
          CovariantWeakSobolev.weightedTensor F g ASDWeightedGauge.endCoefficientBasis
            (fun _ => 1) a =ᵐ[μ.restrict O] u.val.2 j := by
  intro Knot disk ν omega S G E H
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  intro P F V T
  let _ : MeasurableSpace P := borel _
  let _ : BorelSpace P := ⟨rfl⟩
  let _ : SecondCountableTopology P := ASDGeometry.complementSecondCountable G
  intro g μ rank R Approx Jet hgeom γ a₀ Good Fits J hfit u O ho he
  let _ : IsLocallyFiniteMeasure (μ : Measure P) :=
    (originalMetricVolume_hasFinitePositiveNeighborhoods S hgeom).1
  let d := ASDWeightedGauge.endCoefficientDimension
  let B := fun (j : Fin S.order) => CovariantSobolev.JetValue (n := 4) (r := d) 0 (j.val + 1)
  obtain ⟨v, L, hv, hL⟩ := gauge_positive_limit_recovery E H S.atlas g μ
    S.reference.val.val S.nativeEnd S.order d standardEndBasis u
  let c := fun n => ASDWeightedGauge.ContinuousGauge.ofSmooth E (v n).val
  let a : ℕ → T 0 := fun n => ASDWeightedGauge.gaugeTensor E (c n)
  have ha : ∀ n, CovariantSobolev.SmoothTensor F (a n) := fun n => (v n).property.2.1
  let f : ∀ j : Fin S.order, ℕ → P → B j := fun j n =>
    jetReadout E H g S.reference.val.val S.nativeEnd (p := 0) (r := d)
      standardEndBasis (a n) (ha n) (j.val + 1)
  have hf (j : Fin S.order) (n : ℕ) : MemLp (f j n) 2 μ :=
    smoothCore_jetReadout_memLp E H S.atlas g μ S.reference.val.val S.nativeEnd
      S.order d standardEndBasis (v n) j
  have hconv (j : Fin S.order) :
      Tendsto (fun n => (hf j n).toLp (f j n)) atTop (𝓝 (L j)) := by
    have ht := (hL j).1
    rw [coreNativeLp_full_value E H S.atlas g μ S.reference.val.val S.nativeEnd
      S.order d standardEndBasis] at ht
    exact ht
  let read : ∀ j : Fin S.order, ℕ → P → B j := fun j n => R (rank j.succ.val)
    (smoothEndJetTensor E H g S.reference.val.val S.nativeEnd (a n) (ha n) j.succ.val)
  have hread (j : Fin S.order) : f j = read j := by
    funext n
    exact jetReadout_full_value E H g S.reference.val.val S.nativeEnd (p := 0)
      (r := d) standardEndBasis (a n) (ha n) (j.val + 1)
  have hpos (W : Set P) (j : Fin S.order) :
      (∀ n, MemLp (read j n) 2 (μ.restrict W)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
        eLpNorm (fun x => read j m x - read j n x) 2 (μ.restrict W) < ENNReal.ofReal ε) ∧
      Tendsto (fun n => eLpNorm (fun x => read j n x - L j x) 2 (μ.restrict W))
        atTop (𝓝 0) := by
    rw [← hread j]
    exact local_cauchy (X := P) (B := B j) μ (f j) (hf j) (L j) (hconv j) W
  have hm :=
    (the_preferred_zero_tensor_is_measurable_and_all_smooth_functions_on_a_lift_extend_on_one_shared_patch S).1
  let val₀ := fun (b : ASDWeightedGauge.ContinuousGauge E) (q : P) =>
    (show V q from (b.map q).toContinuousLinearMap)
  let nilVec := fun q : P => fun i : Fin 0 => (Fin.elim0 i : TangentSpace (𝓡 4) q)
  have eval₀ (b : ASDWeightedGauge.ContinuousGauge E) (q : P) :
      ASDWeightedGauge.gaugeTensor E b q (nilVec q) = val₀ b q := by
    simp only [ASDWeightedGauge.gaugeTensor, ContinuousMultilinearMap.constOfIsEmpty_apply, val₀]
  have hnorm (b : T 0) (q : P) :
      ‖R 0 b q‖ = ‖b q (nilVec q)‖ := by
    have hsq : ‖R 0 b q‖ ^ 2 = ‖b q (nilVec q)‖ ^ 2 := by
      have hn := globalReadout_norm_oldCFC E H (p := 0) (r := d) (s := d) g standardEndBasis standardEndBasis.toBasis b q
      refine (congrArg (fun r : ℝ => r ^ 2) hn).trans ?_
      refine (CFCMetricReadout.originalTensorReadout_norm_sq (n := 4) (p := 0) (V := ASDWeightedGauge.EndFiber E)
        ASDWeightedGauge.EndModel g q standardEndBasis.toBasis
          (PhysicalTensorReadout.physicalONB g q) (b q)).trans ?_
      rw [Finset.sum_eq_single (fun i : Fin 0 => (Fin.elim0 i : Fin 4))]
      · let w : Fin 0 → TangentSpace (𝓡 4) q := fun i =>
          (PhysicalTensorReadout.physicalONB g q (Fin.elim0 i)).val
        change ‖b q w‖ ^ 2 = ‖b q (nilVec q)‖ ^ 2
        have hw : w = nilVec q := funext fun i => Fin.elim0 i
        rw [hw]
      · intro i _ hi
        exact (hi (funext fun j => Fin.elim0 j)).elim
      · intro hnot
        exact (hnot (Finset.mem_univ _)).elim
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hu (b : ASDWeightedGauge.ContinuousGauge E) (q : P) :
      ‖R 0 (ASDWeightedGauge.gaugeTensor E b) q‖ = 1 :=
    by
      rw [hnorm, eval₀]
      exact gauge_frobenius_norm_one E H b q
  have hpoint (q : P) (hq : q ∈ O) :
      Tendsto (fun n => R 0 (a n) q) atTop (𝓝 (R 0 a₀ q)) := by
    have ht : Tendsto (fun n => val₀ (c n) q) atTop (𝓝 (val₀ γ q)) := by
      have hq' : val₀ γ q = val₀ u.val.1 q := by
        dsimp only [val₀]
        rw [he q hq]
      rw [hq']
      exact core_frobenius_evaluation E H S.atlas g μ S.reference.val.val S.nativeEnd
        S.order u v hv q
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine (tendsto_iff_norm_sub_tendsto_zero.mp ht).congr' (Eventually.of_forall fun n => ?_)
    have hs : R 0 (a n - a₀) q = R 0 (a n) q - R 0 a₀ q :=
      congrFun ((globalReadout E H g standardEndBasis).map_sub (a n) a₀) q
    change ‖val₀ (c n) q - val₀ γ q‖ = ‖R 0 (a n) q - R 0 a₀ q‖
    rw [← hs, hnorm]
    change ‖val₀ (c n) q - val₀ γ q‖ =
      ‖ASDWeightedGauge.gaugeTensor E (c n) q (nilVec q) -
        ASDWeightedGauge.gaugeTensor E γ q (nilVec q)‖
    rw [eval₀, eval₀]
  have good (W : Set P) (hw : IsOpen W) (hs : W ⊆ O) (hfin : μ W < ⊤) :
      Good W a ha := by
    let _ : IsFiniteMeasure (μ.restrict W) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
    refine ⟨hw, ⟨fun n => hm (c n), hm γ, ?_⟩, ?_⟩
    · refine unit_limit (X := P) (B := EuclideanSpace ℝ ((Fin 0 → Fin 4) × Fin d)) (μ.restrict W) (fun n => R 0 (a n)) (R 0 a₀)
        (fun n => (hm (c n)).aestronglyMeasurable) (hm γ).aestronglyMeasurable
        (fun n => hu (c n)) (hu γ) ?_
      filter_upwards [ae_restrict_mem hw.measurableSet] with q hq
      exact hpoint q (hs hq)
    · intro j
      have h := hpos W j
      exact ⟨h.1, h.2.1⟩
  intro j A
  have heq : R (rank j.succ.val) A =ᵐ[μ.restrict O] ⇑(L j) := by
    refine finite_patches μ O ho (fun q => R (rank j.succ.val) A q = L j q) ?_
    intro W hw hs hfin
    have h₁ := hfit W a ha (good W hw hs hfin) j.succ
    have h₂ := (hpos W j).2.2
    exact unique_limit (X := P) (B := B j) (μ.restrict W) (read j) (R (rank j.succ.val) A) (L j)
      h₁.2.2.2.2 h₂
  refine ⟨(memLp_congr_ae heq).mpr ((Lp.memLp (L j)).restrict O), ?_⟩
  let C : T (rank j.succ.val) := fun q =>
    pointInverse E H (p := rank j.succ.val) (r := d) g standardEndBasis q (L j q)
  have hstored : CovariantWeakSobolev.weightedTensor F g ASDWeightedGauge.endCoefficientBasis
      (fun _ => 1) C =ᵐ[μ] u.val.2 j := (hL j).2.1
  refine EventuallyEq.trans ?_ (hstored.filter_mono (ae_mono Measure.restrict_le_self))
  filter_upwards [heq] with q hq
  have hA : A q = C q := by
    have hpt : pointReadout E H (p := rank j.succ.val) (r := d)
        g standardEndBasis q (A q) = L j q :=
      (global_pointReadout E H (p := rank j.succ.val) g standardEndBasis A q).symm.trans hq
    exact (pointInverse_readout E H (p := rank j.succ.val) g standardEndBasis q (A q)).symm.trans
      (congrArg (pointInverse E H (p := rank j.succ.val) g standardEndBasis q) hpt)
  unfold CovariantWeakSobolev.weightedTensor
  rw [hA]

end KnotHolonomy.ProofExecution20261113.OriginalEveryOpenAgreementWithAnActualGaugeDeterminesAllItsNativeWeakJetsOnThatSameOpenSet
