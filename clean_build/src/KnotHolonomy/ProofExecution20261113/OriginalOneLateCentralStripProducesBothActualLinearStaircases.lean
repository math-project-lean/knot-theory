import KnotHolonomy.ProofExecution20261113.OriginalTwoRealStaircasesGiveTheSameHighCauchyReturn
import KnotHolonomy.ProofExecution20261113.OriginalEveryActualEndTimeWordIsControlledByOneRealDerivative
import KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndWeightExists
import KnotHolonomy.ProofExecution20261113.OriginalASDEndProductMeasureReadsItsActualRestrictedRealTime

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32768
set_option synthInstance.maxHeartbeats 6700000
set_option maxHeartbeats 1510000000
set_option synthInstance.maxSize 8100

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113 Module
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open ASDWeightedGauge CovariantSobolev
open private Smooth0 R from
  KnotHolonomy.ProofExecution20261113.OriginalOrderedProductsRecoverTheFourthJetWithFiveOddPowers
open private gauge smooth_scale from
  KnotHolonomy.ProofExecution20261113.OriginalTheFiveOddProductsRecoverAllFourGaugeJetLimits
open private unit0 from
  KnotHolonomy.ProofExecution20261113.OriginalTheActualReferenceCutFollowsFromTwoUnnormalizedBands
open private scalar limits_unit from
  KnotHolonomy.ProofExecution20261113.OriginalTwoRealStaircasesGiveTheSameHighCauchyReturn
open private measured_limit from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits
open private SmoothReferenceCut from
  KnotHolonomy.ProofExecution20261113.OriginalOneSmoothReferenceCutGivesActualCauchyRelabelling
open private same_smoothed_time_native smoothed_native_time_is_parallel_where_high
  timeProfile timeProfile_eq_time derivative_bound_between_plateaus original_point_in_high_end from
  KnotHolonomy.ProofExecution20261113.OriginalASDAdjointWeakJetsCutToTheirActualCompactSupports
open private construct_end_time AmbientOrbifoldScalar openEnd_isOpenEmbedding from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndWeightExists

open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofExecution20261113.OriginalEveryActualEndTimeWordIsControlledByOneRealDerivative
open private wordCount wordCount_nonneg locally_constant_has_zero_positive_read actual_read_measurable from
  KnotHolonomy.ProofExecution20261113.OriginalEveryActualEndTimeWordIsControlledByOneRealDerivative

namespace KnotHolonomy.ProofExecution20261113.OriginalOneLateCentralStripProducesBothActualLinearStaircases

universe u

section

private def ramp (N L t : ℝ) := Real.smoothTransition (L⁻¹ * (t - N))

private theorem ramp_smooth (N L : ℝ) : ContDiff ℝ ∞ (ramp N L) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const))

private theorem ramp_range (N L t : ℝ) : ramp N L t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

private theorem ramp_low {N L t : ℝ} (hL : 1 ≤ L) (ht : t ≤ N) : ramp N L t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (zero_le_one.trans hL)) (sub_nonpos.mpr ht))

private theorem ramp_high {N L t : ℝ} (hL : 1 ≤ L) (ht : N+L ≤ t) : ramp N L t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  exact (le_inv_mul_iff₀ (zero_lt_one.trans_le hL)).mpr (by linarith)

/-- The bound is independent of both the starting height and the sign.
No differentiation of a discontinuous choice of end or sign occurs. -/
private theorem derivative_ramp (j : ℕ) (hj : 0 < j) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N L a c t : ℝ), 1 ≤ L → |c| = 1 →
      ‖iteratedDeriv j (fun s => a + c * ramp N L s) t‖ ≤ C / L := by
  obtain ⟨C,hC,h⟩ := derivative_bound_between_plateaus Real.smoothTransition.contDiff
    0 1 0 1 (fun t ht => Real.smoothTransition.zero_of_nonpos ht.le)
    (fun t ht => Real.smoothTransition.one_of_one_le ht.le) j
  refine ⟨C,hC,?_⟩
  intro N L a c t hL hc
  let f := fun s : ℝ => Real.smoothTransition (L⁻¹ * s)
  have hs : ContDiff ℝ j Real.smoothTransition :=
    (Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition).of_le (by simp)
  have hi : 0 ≤ L⁻¹ := inv_nonneg.mpr (zero_le_one.trans hL)
  have hi' : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
  rw [iteratedDeriv_const_add hj,iteratedDeriv_const_mul_field,norm_mul,Real.norm_eq_abs,
    hc,one_mul]
  change ‖iteratedDeriv j (fun s => f (s-N)) t‖ ≤ C/L
  rw [iteratedDeriv_comp_sub_const j f N]
  dsimp only [f]
  rw [iteratedDeriv_comp_const_mul hs,norm_mul,norm_pow,Real.norm_of_nonneg hi]
  refine (mul_le_mul (pow_le_of_le_one hi hi' hj.ne') (h _) (norm_nonneg _) hi).trans ?_
  exact le_of_eq (by rw [div_eq_mul_inv,mul_comm])

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk ν omega)

private abbrev altitude (q : ASDGeometry.Complement S.completion) := actualCompletedHeight disk q.val

private def highEnd (e : Bool) : Set (ASDGeometry.Complement S.completion) :=
  {q | q.val ∈ Set.range (ASDGeometry.openEndMap (d := disk) e) ∧ 1 < altitude S q}

private theorem altitude_continuous : Continuous (altitude S) :=
  (actualCompletedHeight_continuous disk).comp continuous_subtype_val

private theorem highEnd_open (e : Bool) : IsOpen (highEnd S e) :=
  ((openEnd_isOpenEmbedding S.completion e).isOpen_range.preimage continuous_subtype_val).inter
    (isOpen_lt continuous_const (altitude_continuous S))

private theorem highEnd_spec (e : Bool) (q : ASDGeometry.Complement S.completion) :
    q ∈ highEnd S e ↔ ∃ z : UnitS3 × Completion.PositiveTime,
      ∃ hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk),
      1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = q := by
  constructor
  · rintro ⟨⟨z,hz⟩,ht⟩
    have hreg : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk) :=
      by rw [hz]; exact q.property
    refine ⟨z,hreg,?_,Subtype.ext hz⟩
    unfold altitude at ht
    rwa [← hz,actualCompletedHeight_openEnd] at ht
  · rintro ⟨z,hz,ht,rfl⟩
    refine ⟨⟨z,rfl⟩,?_⟩
    change 1 < actualCompletedHeight disk (ASDGeometry.openEndMap e z)
    rwa [actualCompletedHeight_openEnd]

private theorem highEnd_cover (q : ASDGeometry.Complement S.completion) (hq : 1 < altitude S q) :
    ∃ e, q ∈ highEnd S e := by
  obtain ⟨e,z,_,hz⟩ := original_point_in_high_end S.completion q 1 zero_le_one hq
  exact ⟨e,⟨z,hz⟩,hq⟩

/-- The two functions are allowed to vary arbitrarily on the core, subject
only to the full chart condition and to one common upper bound there. -/
private structure Clocks where
  time : Bool → Completion.Ambient disk → ℝ
  regular : ∀ e, AmbientOrbifoldScalar S (time e)
  own : ∀ e q, q ∈ highEnd S e → time e q.val = altitude S q
  other : ∀ e q, q ∈ highEnd S e → time (!e) q.val = 0
  cap : ℝ
  cap_ge : 4 ≤ cap
  small : ∀ e q, altitude S q ≤ 3 → time e q.val ≤ cap

private theorem have_clocks (hν : 0 < ν) (hG : S.GeometryConditions) : Nonempty (Clocks S) := by
  classical
  let G := S.completion
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  choose τ hr _ho ht hz using construct_end_time S hν hG
  let B := {x : Completion.Ambient disk | actualCompletedHeight disk x ≤ 3}
  have hB : IsCompact B := actualCompletedHeight_sublevel_isCompact disk 3 (by norm_num)
  choose C hC using fun e => hB.bddAbove_image (hr e).1.continuous.continuousOn
  refine ⟨⟨τ,hr,?_,?_,max 4 (max (C false) (C true)),le_max_left _ _,?_⟩⟩
  · intro e q hq
    obtain ⟨z,hs,htz,rfl⟩ := (highEnd_spec S e q).mp hq
    change τ e (ASDGeometry.openEndMap e z) = actualCompletedHeight disk (ASDGeometry.openEndMap e z)
    rw [ht e z htz,actualCompletedHeight_openEnd]
  · intro e q hq
    obtain ⟨z,hs,htz,rfl⟩ := (highEnd_spec S e q).mp hq
    change τ (!e) (ASDGeometry.openEndMap e z) = 0
    simpa only [Bool.not_not] using hz (!e) z htz
  · intro e q hq
    have h : τ e q.val ≤ C e := hC e ⟨q.val,hq,rfl⟩
    refine h.trans ((?_ : C e ≤ max (C false) (C true)).trans (le_max_right _ _))
    cases e
    · exact le_max_left _ _
    · exact le_max_right _ _

section

variable (T : Clocks S)

private def blend (N L a : ℝ) (c : Bool → ℝ) (q : ASDGeometry.Complement S.completion) :=
  a + (c false * ramp N L (T.time false q.val) + c true * ramp N L (T.time true q.val))

private theorem blend_regular (N L a : ℝ) (c : Bool → ℝ) :
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (blend S T N L a c) ∧
    ASDDomains.OrbifoldScalar S.bundle S.atlas (blend S T N L a c) := by
  intro G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let f := fun x : Completion.Ambient disk =>
    a + (c false * ramp N L (T.time false x) + c true * ramp N L (T.time true x))
  have hR := ramp_smooth N L
  have hf : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f := contMDiff_const.add
    ((contMDiff_const.mul (hR.contMDiff.comp (T.regular false).1)).add
      (contMDiff_const.mul (hR.contMDiff.comp (T.regular true).1)))
  refine ⟨hf.comp (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen)),?_⟩
  intro s
  let C := S.atlas.charts s
  let F := ASDGeometry.uniformizingMap G ν C.chart
  refine ⟨f ∘ F,?_,fun _ => rfl,?_⟩
  · exact contDiffOn_const.add
      ((contDiffOn_const.mul (hR.comp_contDiffOn ((T.regular false).2 s))).add
        (contDiffOn_const.mul (hR.comp_contDiffOn ((T.regular true).2 s))))
  · intro k z hz
    exact congrArg f (C.deck_base k z hz)

private theorem blend_high {N L : ℝ} (hN : T.cap ≤ N) (hL : 1 ≤ L) (a : ℝ) (c : Bool → ℝ)
    (e : Bool) (q : ASDGeometry.Complement S.completion) (hq : q ∈ highEnd S e) :
    blend S T N L a c q = a + c e * ramp N L (altitude S q) := by
  have hz := ramp_low hL (show (0 : ℝ) ≤ N by linarith [T.cap_ge])
  have ho := T.other e q hq
  have ht := T.own e q hq
  cases e <;> simp only [Bool.not_false,Bool.not_true] at ho <;>
    simp only [blend,ht,ho,hz,mul_zero,add_zero,zero_add]

private theorem blend_low {N L : ℝ} (hN : T.cap ≤ N) (hL : 1 ≤ L) (a : ℝ) (c : Bool → ℝ)
    (q : ASDGeometry.Complement S.completion) (hq : altitude S q ≤ N) :
    blend S T N L a c q = a := by
  by_cases h : altitude S q ≤ 3
  · simp only [blend,ramp_low hL ((T.small false q h).trans hN),
      ramp_low hL ((T.small true q h).trans hN),mul_zero,add_zero]
  obtain ⟨e,he⟩ := highEnd_cover S q (by linarith)
  rw [blend_high S T hN hL a c e q he,ramp_low hL hq,mul_zero,add_zero]

private theorem blend_end {N L : ℝ} (hN : T.cap ≤ N) (hL : 1 ≤ L) (a : ℝ) (c : Bool → ℝ)
    (e : Bool) (q : ASDGeometry.Complement S.completion)
    (hq : q ∈ highEnd S e) (ht : N+L < altitude S q) :
    ∀ᶠ p in 𝓝 q, blend S T N L a c p = a + c e := by
  have hOp : IsOpen {p | N+L < altitude S p} := isOpen_lt continuous_const (altitude_continuous S)
  filter_upwards [(highEnd_open S e).mem_nhds hq,hOp.mem_nhds ht] with p hp htp
  change N+L < altitude S p at htp
  rw [blend_high S T hN hL a c e p hp,ramp_high hL htp.le,mul_one]

private def strip (N L : ℝ) : Set (ASDGeometry.Complement S.completion) :=
  altitude S ⁻¹' Icc N (N+L)

private theorem blend_const_outside {N L : ℝ} (hN : T.cap ≤ N) (hL : 1 ≤ L) (a : ℝ) (c : Bool → ℝ)
    (q : ASDGeometry.Complement S.completion) (hq : q ∉ strip S N L) :
    ∃ b : ℝ, ∀ᶠ p in 𝓝 q, blend S T N L a c p = b := by
  by_cases ht : altitude S q < N
  · refine ⟨a,?_⟩
    have hOp : IsOpen {p | altitude S p < N} := isOpen_lt (altitude_continuous S) continuous_const
    filter_upwards [hOp.mem_nhds ht] with p hp
    exact blend_low S T hN hL a c p (le_of_lt hp)
  have hh : N + L < altitude S q := lt_of_not_ge fun h => hq ⟨le_of_not_gt ht,h⟩
  obtain ⟨e,he⟩ := highEnd_cover S q (by linarith [T.cap_ge])
  exact ⟨a + c e,blend_end S T hN hL a c e q he hh⟩

private theorem blend_jet_bound (hG : S.GeometryConditions) (hI : Smooth0 S (unit0 S))
    (j : ℕ) (hj : 0 < j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N L a : ℝ) (c : Bool → ℝ), T.cap ≤ N → 1 ≤ L →
      (∀ e, |c e| = 1) → ∀ q, ‖R S (scalar S (blend S T N L a c)) j q‖ ≤
        (strip S N L).indicator (fun _ => C / L) q := by
  classical
  let G := S.completion
  let P := ASDGeometry.Complement G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let τ := fun q : P => timeProfile (altitude S q)
  have hτ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ τ := same_smoothed_time_native G
  let g := S.metricData.metric
  obtain ⟨C,hC,hder⟩ := derivative_ramp j hj
  refine ⟨wordCount j * C,mul_nonneg (wordCount_nonneg j) (zero_le_one.trans hC),?_⟩
  intro N L a c hN hL hc q
  let b := blend S T N L a c
  have hb := (blend_regular S T N L a c).1
  by_cases hq : q ∈ strip S N L
  · rw [Set.indicator_of_mem hq]
    have hqt : (5 / 4 : ℝ) < altitude S q := by
      have hq' : N ≤ altitude S q := hq.1
      linarith [T.cap_ge]
    obtain ⟨e,he⟩ := highEnd_cover S q (by linarith)
    let U := highEnd S e ∩ {p | 5/4 < altitude S p}
    have hopen : IsOpen U := (highEnd_open S e).inter
      (isOpen_lt continuous_const (altitude_continuous S))
    have hess (p : P) (hp : p ∈ U) : originalRealScalarJet g τ hτ 2 p = 0 :=
      (smoothed_native_time_is_parallel_where_high S hG p hp.2).1
    have hunit (i : Fin 4) : ‖mvfderiv (𝓡 4) τ q (metricFrame g q i)‖ ≤ 1 :=
      (smoothed_native_time_is_parallel_where_high S hG q hqt).2 _
        (original_preferred_metric_frame_has_native_unit_length g q i).le
    let η := fun t : ℝ => a + c e * ramp N L t
    have hη : ContDiff ℝ ∞ η := contDiff_const.add (contDiff_const.mul (ramp_smooth N L))
    have eq : EqOn b (η ∘ τ) U := by
      intro p hp
      change b p = a + c e * ramp N L (timeProfile (altitude S p))
      rw [timeProfile_eq_time (le_of_lt hp.2)]
      exact blend_high S T hN hL a c e p hp.1
    rw [mul_div_assoc]
    exact (scalar_read_bound S hI U hopen τ hτ hess b η (smooth_scale S _ hI _ hb)
      hη eq j q ⟨he,hqt⟩ hunit).trans
      (mul_le_mul_of_nonneg_left (hder N L a (c e) (τ q) hL (hc e)) (wordCount_nonneg j))
  · obtain ⟨v,hv⟩ := blend_const_outside S T hN hL a c q hq
    rw [Set.indicator_of_notMem hq,
      locally_constant_has_zero_positive_read S hI _ hb j hj q v hv,norm_zero]

end

private theorem physical_strip_measure (hν : 0 < ν) (hG : S.GeometryConditions) :
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ∃ B : ℝ, 0 ≤ B ∧ ∀ N L : ℝ, 1 < N → 1 ≤ L →
      MeasurableSet (strip S N L) ∧ S.measure (strip S N L) ≠ ⊤ ∧
      S.measure.real (strip S N L) ≤ B * L := by
  intro P
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  let Y := fun e : Bool => ASDGeometry.endKnot (K := K) e
  let V := fun e : Bool => patchedConeMeasure (Y e) (ν : ℝ) univ
  have hv (e : Bool) : V e ≠ ⊤ := by
    letI : IsFiniteMeasure (patchedConeMeasure (Y e) (ν : ℝ)) :=
      patchedConeMeasure_isFinite _ (show 0 < (ν : ℝ) by exact_mod_cast hν)
    exact measure_ne_top _ _
  let B := V false + V true
  have hB : B ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hv false,hv true⟩
  obtain ⟨_,_,_,_,_,hvol,_⟩ :=
    OriginalASDEndProductMeasureReadsItsActualRestrictedRealTime.the_same_original_end_product_measure_reads_its_actual_restricted_real_time.{u,0}
      S hG (highEnd S) (fun _ => altitude S) (highEnd_open S) (highEnd_spec S)
      (fun e z _ _ => actualCompletedHeight_openEnd disk e z)
  refine ⟨B.toReal, ENNReal.toReal_nonneg,?_⟩
  intro N L hN hL
  let A (e : Bool) := {q | q ∈ highEnd S e ∧ altitude S q ∈ Icc N (N+L)}
  have hv' (e : Bool) : S.measure (A e) = V e * ENNReal.ofReal L := by
    have h := hvol e N (N+L) hN (by linarith)
    rw [Real.volume_Icc,add_sub_cancel_left] at h
    exact h
  have cover : strip S N L ⊆ A false ∪ A true := by
    intro q hq
    obtain ⟨e,he⟩ := highEnd_cover S q (hN.trans_le hq.1)
    cases e
    · exact Or.inl ⟨he,hq⟩
    · exact Or.inr ⟨he,hq⟩
  have hbound : S.measure (strip S N L) ≤ B * ENNReal.ofReal L := by
    refine (measure_mono cover).trans ((measure_union_le _ _).trans ?_)
    change S.measure (A false) + S.measure (A true) ≤ (V false + V true) * _
    exact le_of_eq (by rw [hv',hv',← add_mul])
  have hfin := ENNReal.mul_ne_top hB (show ENNReal.ofReal L ≠ ⊤ by finiteness)
  refine ⟨measurableSet_Icc.preimage (altitude_continuous S).measurable,
    (lt_of_le_of_lt hbound (lt_top_iff_ne_top.mpr hfin)).ne,?_⟩
  simpa only [Measure.real,ENNReal.toReal_mul,ENNReal.toReal_ofReal (zero_le_one.trans hL)]
    using ENNReal.toReal_mono hfin hbound

private theorem small_on_expanding_sets.{v,w}
    {P : Type v} {X : Type w} [MeasurableSpace P] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (μ : Measure P) (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n) (hlim : Tendsto L atTop atTop)
    (Z : ℕ → Set P) (B C : ℝ)
    (hZ : ∀ n, MeasurableSet (Z n) ∧ μ (Z n) ≠ ⊤ ∧ μ.real (Z n) ≤ B * L n)
    (f : ℕ → P → X) (hm : ∀ n, AEStronglyMeasurable (f n) μ)
    (hb : ∀ n q, ‖f n q‖ ≤ (Z n).indicator (fun _ => C / L n) q) :
    measured_limit μ 2 f := by
  have hp (n : ℕ) : MemLp (f n) 2 μ := by
    have h := memLp_indicator_const (μ := μ) 2 (hZ n).1 (C / L n) (Or.inr (hZ n).2.1)
    apply h.of_le (hm n)
    exact Eventually.of_forall fun p => (hb n p).trans (le_abs_self _)
  let v := fun n => (hp n).toLp (f n)
  refine ⟨v,0,?_,fun n => (hp n).coeFn_toLp⟩
  have bound (n : ℕ) : ‖v n‖ ^ 2 ≤ B * (C : ℝ) ^ 2 / L n := by
    obtain ⟨hs,hf,hr⟩ := hZ n
    have hv : Integrable (fun p => ‖v n p‖^2) μ := by
      have h := Lp.memLp (v n)
      exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
    let G := (Z n).indicator (fun _ => (C/L n)^2)
    have hG : Integrable G μ :=
      (integrable_indicator_iff hs).mpr (integrableOn_const hf)
    have he : (fun p => ‖v n p‖^2) ≤ᵐ[μ] G := by
      filter_upwards [(hp n).coeFn_toLp] with p he
      change v n p = f n p at he
      rw [he]
      refine (pow_le_pow_left₀ (norm_nonneg _) (hb n p) 2).trans ?_
      by_cases h : p ∈ Z n <;> simp [G,h]
    have hl : 0 < L n := zero_lt_one.trans_le (hL n)
    calc
      ‖v n‖^2 = ∫ p, ‖v n p‖^2 ∂μ := by
        rw [← real_inner_self_eq_norm_sq,L2.inner_def]
        simp_rw [real_inner_self_eq_norm_sq]
      _ ≤ ∫ p, G p ∂μ := integral_mono_ae hv hG he
      _ = μ.real (Z n) * (C/L n)^2 := integral_indicator_const _ hs
      _ ≤ B * L n * (C/L n)^2 := mul_le_mul_of_nonneg_right hr (sq_nonneg _)
      _ = B * (C : ℝ) ^ 2 / L n := by field_simp
  have hsq : Tendsto (fun n => ‖v n‖^2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_nhds.div_atTop hlim) (fun n => sq_nonneg _) bound
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [sub_zero,Function.comp_def,Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

private theorem blend_limits (hν : 0 < ν) (hG : S.GeometryConditions) (hM : Measured S)
    (hI : Smooth0 S (unit0 S)) (T : Clocks S) (N L : ℕ → ℝ)
    (hN : ∀ n, T.cap ≤ N n) (hL : ∀ n, 1 ≤ L n) (ht : Tendsto L atTop atTop)
    (a : ℝ) (c : ℕ → Bool → ℝ) (hc : ∀ n e, |c n e| = 1) (j : ℕ) (hj : 0 < j) :
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    measured_limit S.measure 2 (fun n => R S (scalar S (blend S T (N n) (L n) a (c n))) j) := by
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  obtain ⟨B,_,hB⟩ := physical_strip_measure S hν hG
  obtain ⟨C,_,hC⟩ := blend_jet_bound S T hG hI j hj
  exact small_on_expanding_sets S.measure L hL ht (fun n => strip S (N n) (L n)) B C
    (fun n => hB (N n) (L n) (by linarith [T.cap_ge,hN n]) (hL n))
    (fun n => R S (scalar S (blend S T (N n) (L n) a (c n))) j)
    (fun n => actual_read_measurable S hM _
      (smooth_scale S _ hI _ (blend_regular S T (N n) (L n) a (c n)).1) j)
    (fun n => hC (N n) (L n) a (c n) (hN n) (hL n) (hc n))

/-- On each selected strip, one sign works for all ordinary points of that
end. Neither the signs nor the beginning height are fixed across strips. -/
private def CentralStrip (k : ArrowCore S) : Prop :=
  ∀ L : ℝ, 1 ≤ L → ∀ A : ℝ, 4 ≤ A →
    ∃ N : ℝ, A ≤ N ∧ ∃ δ : Bool → ℝ, (∀ e, |δ e| = 1) ∧
      ∀ e q, q ∈ highEnd S e → altitude S q ∈ Icc N (N+L) →
        ‖gauge S k.val q 0 - δ e • unit0 S q 0‖ ^ 2 ≤ 3

end

theorem signed_linear_staircases :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    letI : MeasurableSpace P := borel P
    let g := S.metricData.metric
    0 < ν → S.GeometryConditions → Measured S → S.order = 4 →
    (∀ k : ArrowCore S, ∀ L : ℝ, 1 ≤ L → ∀ A : ℝ, 4 ≤ A →
      ∃ N : ℝ, A ≤ N ∧ ∃ δ : Bool → ℝ, (∀ e, |δ e| = 1) ∧
        ∀ (e : Bool) (q : P),
          (q.val ∈ Set.range (ASDGeometry.openEndMap (d := disk) e) ∧
            1 < actualCompletedHeight disk q.val) →
          actualCompletedHeight disk q.val ∈ Set.Icc N (N+L) →
          ‖gauge S k.val q 0 - δ e • unit0 S q 0‖ ^ 2 ≤ 3) →
    SmoothReferenceCut S ∧
    let H := S.endGeometry
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let compactDerivative := fun l : ArrowCore S =>
      let T := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E l.val)
      let DT := EndHigherCovariantJets.endFirstTensor E H g S.nativeEnd.val T l.property.2.1
      ∃ Q : Set (Completion.Ambient disk), IsCompact Q ∧
        ∀ q : P, q.val ∉ Q → ∀ v : TangentSpace (𝓡 4) q, ∀ w : E.Fiber q,
          ASDAdjoint.FrobeniusEnd.toEnd _ (DT q (fun _ => v)) w = 0
    (∀ z : ConnCore S, z.val.val = 0 →
      ∀ (k : ArrowCore S) (b : ConnCore S), coreArrow S k z b →
        ∀ ε : ℝ, 0 < ε → ∃ (l : ArrowCore S) (c : ConnCore S),
          coreArrow S l z c ∧ compactDerivative l ∧ dist (connRead S b) (connRead S c) < ε) := by
  classical
  intro K disk ν omega S G P E g hν hG hM hk hsel
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  have hs : ∀ k : ArrowCore S, CentralStrip S k := hsel
  obtain ⟨T⟩ := have_clocks S hν hG
  let L (n : ℕ) := (n : ℝ) + 1
  have hL (n : ℕ) : 1 ≤ L n := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hl : Tendsto L atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  refine OriginalTwoRealStaircasesGiveTheSameHighCauchyReturn.two_real_staircases
    S hG hM hk ?_
  intro k
  choose N hN δ hd hseg using fun n =>
    hs k (L n) (hL n) (max T.cap (L n)) (T.cap_ge.trans (le_max_left _ _))
  have hc (n : ℕ) := (le_max_left T.cap (L n)).trans (hN n)
  have ht : Tendsto N atTop atTop :=
    tendsto_atTop_mono (fun n => (le_max_right T.cap (L n)).trans (hN n)) hl
  have hI : Smooth0 S (unit0 S) := (limits_unit S hG hM k).1 0
  let m := fun _ : Bool => (-1 : ℝ)
  let x := fun n => blend S T (N n) (L n) 1 m
  let y := fun n => blend S T (N n) (L n) 0 (δ n)
  have low (n : ℕ) (q : P) (hq : altitude S q ≤ N n) : x n q = 1 ∧ y n q = 0 :=
    ⟨blend_low S T (hc n) (hL n) _ _ q hq,blend_low S T (hc n) (hL n) _ _ q hq⟩
  have seg (n : ℕ) (q : P) :
      ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ d : ℝ, |d| = 1 ∧
        x n q = 1 - t ∧ y n q = d * t ∧
        (0 < t → t < 1 → ‖gauge S k.val q 0 - d • unit0 S q 0‖ ^ 2 ≤ 3) := by
    by_cases hq : altitude S q ≤ N n
    · obtain ⟨hx,hy⟩ := low n q hq
      exact ⟨0,⟨le_rfl,zero_le_one⟩,1,abs_one,by simpa using hx,by simpa using hy,
        fun h => (lt_irrefl _ h).elim⟩
    obtain ⟨e,he⟩ := highEnd_cover S q (by linarith [hc n,T.cap_ge])
    let t := ramp (N n) (L n) (altitude S q)
    refine ⟨t,ramp_range _ _ _,δ n e,hd n e,?_,?_,?_⟩
    · change blend S T _ _ 1 m q = 1 - t
      rw [blend_high S T (hc n) (hL n) 1 m e q he]
      simp only [m,t,neg_one_mul,sub_eq_add_neg]
    · change blend S T _ _ 0 (δ n) q = δ n e * t
      rw [blend_high S T (hc n) (hL n) 0 (δ n) e q he,zero_add]
    · intro _ hu
      refine hseg n e q he ⟨le_of_not_ge hq,?_⟩
      exact le_of_not_gt fun h => (ne_of_lt hu) (ramp_high (hL n) h.le)
  refine ⟨x,y,fun n => (blend_regular S T (N n) (L n) 1 m).2,
    fun n => (blend_regular S T (N n) (L n) 0 (δ n)).2,?_,?_,
    fun n => (blend_regular S T (N n) (L n) 1 m).1,
    fun n => (blend_regular S T (N n) (L n) 0 (δ n)).1,?_,?_,?_,?_,seg⟩
  · intro Q hQ
    obtain ⟨M,hM'⟩ := hQ.bddAbove_image (altitude_continuous S).continuousOn
    filter_upwards [ht.eventually (eventually_ge_atTop M)] with n hn
    exact fun q hq => low n q ((hM' ⟨q,hq,rfl⟩).trans hn)
  · intro n
    let R := N n + L n
    have hR : 1 < R := by unfold R; linarith [hc n,hL n,T.cap_ge]
    refine ⟨{p | actualCompletedHeight disk p ≤ R},
      actualCompletedHeight_sublevel_isCompact disk R (zero_le_one.trans hR.le),?_⟩
    intro q hq
    have hr : R < altitude S q := lt_of_not_ge hq
    obtain ⟨e,he⟩ := highEnd_cover S q (hR.trans hr)
    refine ⟨δ n e,hd n e,?_⟩
    filter_upwards [blend_end S T (hc n) (hL n) 1 m e q he hr,
      blend_end S T (hc n) (hL n) 0 (δ n) e q he hr] with p hp hp'
    exact ⟨hp.trans (add_neg_cancel _),hp'.trans (zero_add _)⟩
  · intro n q
    obtain ⟨t,⟨ht0,ht1⟩,_,_,hx,_,_⟩ := seg n q
    rw [hx,abs_of_nonneg (sub_nonneg.mpr ht1)]
    linarith
  · intro n q
    obtain ⟨t,⟨ht0,ht1⟩,d,hd',_,hy,_⟩ := seg n q
    rw [hy,abs_mul,hd',one_mul,abs_of_nonneg ht0]
    exact ht1
  · intro j hj _
    exact blend_limits S hν hG hM hI T N L hc hL hl 1 (fun _ => m)
      (fun _ _ => by simp [m]) j hj
  · intro j hj _
    exact blend_limits S hν hG hM hI T N L hc hL hl 0 δ hd j hj

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    letI : MeasurableSpace P := borel P
    let g := S.metricData.metric
    0 < ν → S.GeometryConditions → Measured S → S.order = 4 →
    (∀ k : ArrowCore S, ∀ L : ℝ, 1 ≤ L → ∀ A : ℝ, 4 ≤ A →
      ∃ N : ℝ, A ≤ N ∧ ∃ δ : Bool → ℝ, (∀ e, |δ e| = 1) ∧
        ∀ (e : Bool) (q : P),
          (q.val ∈ Set.range (ASDGeometry.openEndMap (d := disk) e) ∧
            1 < actualCompletedHeight disk q.val) →
          actualCompletedHeight disk q.val ∈ Set.Icc N (N+L) →
          ‖gauge S k.val q 0 - δ e • unit0 S q 0‖ ^ 2 ≤ 3) →
    SmoothReferenceCut S ∧
    let H := S.endGeometry
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let compactDerivative := fun l : ArrowCore S =>
      let T := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E l.val)
      let DT := EndHigherCovariantJets.endFirstTensor E H g S.nativeEnd.val T l.property.2.1
      ∃ Q : Set (Completion.Ambient disk), IsCompact Q ∧
        ∀ q : P, q.val ∉ Q → ∀ v : TangentSpace (𝓡 4) q, ∀ w : E.Fiber q,
          ASDAdjoint.FrobeniusEnd.toEnd _ (DT q (fun _ => v)) w = 0
    (∀ z : ConnCore S, z.val.val = 0 →
      ∀ (k : ArrowCore S) (b : ConnCore S), coreArrow S k z b →
        ∀ ε : ℝ, 0 < ε → ∃ (l : ArrowCore S) (c : ConnCore S),
          coreArrow S l z c ∧ compactDerivative l ∧ dist (connRead S b) (connRead S c) < ε) := signed_linear_staircases.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneLateCentralStripProducesBothActualLinearStaircases
