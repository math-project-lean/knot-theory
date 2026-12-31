import KnotHolonomy.ProofExecution20261113.OriginalSmoothFourDimensionalOverlapTransfersAllActualCompactTests
import KnotHolonomy.ProofExecution20261113.OriginalAllTwelveOrderedPhysicalSlotsShareOneSupportedSmoothApproximationAndLocalBound

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Function
open scoped _root_.Topology ContDiff ENNReal InnerProductSpace BigOperators Classical
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
set_option maxHeartbeats 580000000
set_option maxRecDepth 134000
set_option synthInstance.maxHeartbeats 4700000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalSmoothFourDimensionalOverlapTransfersAllActualCompactTests OriginalAllTwelveOrderedPhysicalSlotsShareOneSupportedSmoothApproximationAndLocalBound
open private pullback_difference_limit from KnotHolonomy.ProofExecution20261113.OriginalSmoothFourDimensionalOverlapTransfersAllActualCompactTests
set_option maxHeartbeats 896000000
set_option maxRecDepth 152000

namespace KnotHolonomy.ProofExecution20261113.OriginalACompactSmoothOverlapTransfersTheActualFirstTestOfEveryOrderedColorSlotAtOnce

private theorem transfer
    {μ ν : Measure V} {T : V → V} (hm : AEMeasurable T ν)
    {c : ENNReal} (hc : c ≠ ⊤) (hmap : Measure.map T ν ≤ c • μ)
    (hmem : ∀ f : V → C, MemLp f 2 μ → MemLp (fun x => f (T x)) 2 ν)
    (a : V → ℝ) (ha : MemLp a ⊤ ν) :
    ∃ A : Lp C 2 μ → Lp C 2 ν,
      (∀ u, (fun x => A u x) =ᵐ[ν] fun x => a x • u (T x)) ∧
      ∀ (u : ℕ → Lp C 2 μ) (v : Lp C 2 μ), Tendsto u atTop (𝓝 v) →
        Tendsto (fun n => A (u n)) atTop (𝓝 (A v)) := by
  let f := fun (u : Lp C 2 μ) (x : V) => a x • u (T x)
  have hf (u : Lp C 2 μ) : MemLp (f u) 2 ν := ha.smul (hmem u (Lp.memLp u))
  refine ⟨fun u => (hf u).toLp (f u), fun u => (hf u).coeFn_toLp, ?_⟩
  intro u v hu
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => f (u n))
    (fun n => hf (u n)) (f v) (hf v)).mpr
  let d := fun n => ⇑(u n) - ⇑v
  have hd (n : ℕ) : MemLp (d n) 2 μ := (Lp.memLp (u n)).sub (Lp.memLp v)
  have hlim := pullback_difference_limit hm hc hmap d hd
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' u v).mp hu)
  have hb : Tendsto (fun n => eLpNorm a ⊤ ν * eLpNorm (d n ∘ T) 2 ν)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (ENNReal.Tendsto.const_mul hlim (Or.inr ha.eLpNorm_lt_top.ne))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun _ => bot_le) ?_
  intro n
  have he : f (u n) - f v = a • (d n ∘ T) := by
    funext x
    exact (smul_sub (a x) (u n (T x)) (v (T x))).symm
  change eLpNorm (f (u n) - f v) 2 ν ≤ _
  rw [he]
  exact eLpNorm_smul_le_mul_eLpNorm (p := ⊤) (q := 2) (r := 2)
    ha.aestronglyMeasurable (hmem _ (hd n)).aestronglyMeasurable

private theorem compactMem {E : Type} [NormedAddCommGroup E]
    {O : Set V} (ho : IsOpen O) (hk : IsCompact (closure O))
    (f : V → E) (hf : ContinuousOn f (closure O)) (p : ENNReal) :
    MemLp f p (volume.restrict O) := by
  let : IsFiniteMeasure ((volume : Measure V).restrict O) :=
    isFiniteMeasure_restrict.mpr ((measure_mono subset_closure).trans_lt hk.measure_lt_top).ne
  obtain ⟨R,hR⟩ := hk.exists_bound_of_continuousOn hf
  apply MemLp.of_bound ((hf.mono subset_closure).aestronglyMeasurable ho.measurableSet) R
  filter_upwards [ae_restrict_mem ho.measurableSet] with z hz using hR z (subset_closure hz)

private theorem pairing {ν : Measure V} (ψ : V → C) (hp : MemLp ψ 2 ν)
    (U : ℕ → Lp C 2 ν) (u : Lp C 2 ν) (hu : Tendsto U atTop (𝓝 u))
    (g : ℕ → V → C) (f : V → C) (hg : ∀ n, ⇑(U n) =ᵐ[ν] g n) (hf : ⇑u =ᵐ[ν] f) :
    Tendsto (fun n => ∫ z, inner ℝ (g n z) (ψ z) ∂ν) atTop
      (𝓝 (∫ z, inner ℝ (f z) (ψ z) ∂ν)) := by
  have he (v : Lp C 2 ν) (r : V → C) (h : ⇑v =ᵐ[ν] r) :
      inner ℝ v (hp.toLp ψ) = ∫ z, inner ℝ (r z) (ψ z) ∂ν := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h, hp.coeFn_toLp] with z hz hw using congrArg₂ (inner ℝ) hz hw
  rw [← he u f hf]
  exact (show Tendsto (fun n => inner ℝ (U n) (hp.toLp ψ)) atTop
    (𝓝 (inner ℝ u (hp.toLp ψ))) from hu.inner tendsto_const_nhds).congr
      (fun n => he _ _ (hg n))

private abbrev word (l : List (Fin 4)) (f : V → C) : V → C :=
  l.foldr (fun i g x => fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ))) f

private theorem smoothWord (l : List (Fin 4)) (f : V → C) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (word l f) := by
  induction l with
  | nil => exact hf
  | cons i l ih => exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

private theorem chain (F : OpenPartialHomeomorph V V) (hF : ContDiffOn ℝ ∞ F F.source)
    (a : V → ℝ) (ha : ContDiffOn ℝ ∞ a F.source)
    (g : V → C) (hg : ContDiff ℝ ∞ g) (e x : V) (hx : x ∈ F.source) :
    fderiv ℝ (a • (g ∘ F)) x e =
      fderiv ℝ a x e • g (F x) +
      ∑ j : Fin 4, (a x * (fderiv ℝ (fun z => F z) x e).ofLp j) •
        fderiv ℝ g (F x) (EuclideanSpace.single j (1 : ℝ)) := by
  have hi := (hF.differentiableOn (by simp) x hx).differentiableAt (F.open_source.mem_nhds hx)
  have hw := (ha.differentiableOn (by simp) x hx).differentiableAt (F.open_source.mem_nhds hx)
  have he := hg.differentiable (by simp) (F x)
  rw [fderiv_smul hw (he.comp x hi), fderiv_comp x he hi]
  let v := fderiv ℝ (fun z => F z) x e
  let L := fderiv ℝ g (F x)
  change a x • L v + fderiv ℝ a x e • g (F x) = _
  rw [add_comm]
  apply congrArg (fun t => fderiv ℝ a x e • g (F x) + t)
  have hv : (∑ j : Fin 4, v.ofLp j • EuclideanSpace.single j (1 : ℝ)) = v := by
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v
  calc
    _ = a x • L (∑ j : Fin 4, v.ofLp j • EuclideanSpace.single j (1 : ℝ)) :=
      congrArg (fun w => a x • L w) hv.symm
    _ = _ := by
      rw [map_sum, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, smul_smul]

private theorem sumRead {ν : Measure V} (r : Lp C 2 ν) (s : Fin 4 → Lp C 2 ν)
    (f : V → C) (g : Fin 4 → V → C) (hr : ⇑r =ᵐ[ν] f) (hs : ∀ i, ⇑(s i) =ᵐ[ν] g i) :
    ⇑(r + ∑ j, s j) =ᵐ[ν] fun z => f z + ∑ j, g j z := by
  filter_upwards [Lp.coeFn_add r (∑ j, s j), Lp.coeFn_finsetSum Finset.univ s,
    hr, ae_all_iff.mpr hs] with z ha hb hc hd
  rw [ha, Pi.add_apply, hb, Finset.sum_apply, hc]
  exact congrArg (fun t => f z + t) (Finset.sum_congr rfl fun j _ => hd j)

private theorem weightedRead {ν : Measure V} (a : V → ℝ) {f g : V → C}
    (h : f =ᵐ[ν] g) : (fun x => a x • f x) =ᵐ[ν] fun x => a x • g x := by
  filter_upwards [h] with x hx using congrArg (fun y => a x • y) hx


private theorem testIdentity (O D : Set V) (hO : IsOpen O) (hDO : D ⊆ O)
    (f φ : V → C) (e : V) (hf : ContDiffOn ℝ 1 f O)
    (hp : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ D) :
    (∫ z in D, inner ℝ (fderiv ℝ f z e) (φ z)) =
      -(∫ z in D, inner ℝ (f z) (fderiv ℝ φ z e)) := by
  have hsO := hs.trans hDO
  have ht : ContinuousOn (fun z => fderiv ℝ f z e) O :=
    (hf.continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply continuousOn_const
  have hp' : Continuous (fun z => fderiv ℝ φ z e) :=
    (hp.continuous_fderiv (by simp)).clm_apply continuous_const
  have hint {r s : V → C} (hr : ContinuousOn r O) (hts : Continuous s)
      (hz : ∀ z ∉ tsupport φ, s z = 0) :
      Integrable (fun z => inner ℝ (r z) (s z)) (volume : Measure V) := by
    have hsub : support (fun z => inner ℝ (r z) (s z)) ⊆ tsupport φ := by
      intro z h
      by_contra h'
      exact h (by simp [hz z h'])
    exact (integrableOn_iff_integrable_of_support_subset hsub).mp
      (((hr.mono hsO).inner hts.continuousOn).integrableOn_compact hc)
  have hz : ∀ z ∉ tsupport φ, φ z = 0 := fun _ h => image_eq_zero_of_notMem_tsupport h
  have hz' : ∀ z ∉ tsupport φ, fderiv ℝ φ z e = 0 := fun z h => by
    rw [fderiv_of_notMem_tsupport ℝ h]; rfl
  have hparts := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := innerSL ℝ) (v := e) (f := f) (g := φ)
    (hint ht hp.continuous hz) (hint hf.continuousOn hp' hz')
    (hint hf.continuousOn hp.continuous hz)
    (fun z h => (hf.differentiableOn (by simp) z (hsO h)).differentiableAt (hO.mem_nhds (hsO h)))
    (fun z _ => hp.differentiable (by simp) z)
  change (∫ z, inner ℝ (f z) (fderiv ℝ φ z e)) =
    -(∫ z, inner ℝ (fderiv ℝ f z e) (φ z)) at hparts
  have hl : (∫ z in D, inner ℝ (fderiv ℝ f z e) (φ z)) =
      ∫ z, inner ℝ (fderiv ℝ f z e) (φ z) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z h => by
      rw [hz z (fun h' => h (hs h')), inner_zero_right]
  have hr : (∫ z in D, inner ℝ (f z) (fderiv ℝ φ z e)) =
      ∫ z, inner ℝ (f z) (fderiv ℝ φ z e) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z h => by
      rw [hz' z (fun h' => h (hs h')), inner_zero_right]
  rw [hl, hr, hparts, neg_neg]

theorem all_available_color_slots_pull_to_the_same_interior_overlap_with_every_smooth_weight_and_first_test :
  ∀ (F : OpenPartialHomeomorph V V) (O : Set V),
    ContDiffOn ℝ ∞ F F.source → ContDiffOn ℝ ∞ F.symm F.target →
    IsOpen O → O ⊆ Metric.ball (0 : V) 1 → closure O ⊆ F.source →
    ∀ (y : V) (R : ℝ), 0 < R → Metric.closedBall y R ⊆ Metric.ball (0 : V) 1 →
    let W := Metric.ball y R
    F '' closure O ⊆ W →
    let μ := (volume : Measure V).restrict W
    let ν := (volume : Measure V).restrict O
    let D := fun (i : Fin 4) (a : V → ℝ) z => fderiv ℝ a z (EuclideanSpace.single i (1 : ℝ))
    let P := fun (i j : Fin 4) z =>
      (fderiv ℝ (fun u => F u) z (EuclideanSpace.single i (1 : ℝ))).ofLp j
    (∀ q : V → Prop, (∀ᵐ z ∂μ, q z) → ∀ᵐ z ∂ν, q (F z)) ∧
    (∀ (a : V → ℝ), ContDiffOn ℝ ∞ a F.source → ∀ (u : ℕ → Lp C 2 μ), CauchySeq u →
      ∃ v : ℕ → Lp C 2 ν, CauchySeq v ∧
        ∀ n, (fun z => v n z) =ᵐ[ν] fun z => a z • u n (F z)) ∧
    ∀ (k : ℕ) (u : Slots W), OrderedWeakJets W k u →
      ∀ (l : List (Fin 4)), l.length < k →
      ∀ (i : Fin 4) (a : V → ℝ), ContDiffOn ℝ ∞ a F.source →
      ∀ (φ : V → C), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
        (∫ z, inner ℝ (D i a z • u l (F z) +
            ∑ j : Fin 4, (a z * P i j z) • u (j::l) (F z)) (φ z) ∂ν) =
         -(∫ z, inner ℝ (a z • u l (F z))
           (fderiv ℝ φ z (EuclideanSpace.single i (1 : ℝ))) ∂ν) := by
  intro F O hF hi ho hb hs y R hR hy W hW μ ν D P
  let K := F '' closure O
  let η := (volume : Measure V).restrict K
  have hk : IsCompact (closure O) := (Metric.isBounded_ball.subset hb).isCompact_closure
  obtain ⟨hK, hm, ⟨c, _, hmap⟩, hnull, hp, hrow⟩ :=
    one_smooth_four_dimensional_overlap_pulls_back_the_actual_null_sets_lp_rows_and_weighted_test_limits
      F O hF hi ho hb hs
  have hle : η ≤ μ := Measure.restrict_mono hW le_rfl
  have hmap' : Measure.map (fun x => F x) ν ≤ ENNReal.ofReal c • μ :=
    hmap.trans (by
      apply Measure.le_iff.mpr
      intro s _
      simp only [Measure.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hle s) zero_le)
  have hmem (f : V → C) (hf : MemLp f 2 μ) :
      MemLp (fun z => f (F z)) 2 ν := (hrow C).1 2 f (hf.mono_measure hle)
  have pull (a : V → ℝ) (ha : ContinuousOn a (closure O)) :=
    transfer hm ENNReal.ofReal_ne_top hmap' hmem a (compactMem ho hk a ha ⊤)
  have hn (q : V → Prop) (hq : ∀ᵐ z ∂μ, q z) : ∀ᵐ z ∂ν, q (F z) :=
    hnull q (ae_mono hle hq)
  refine ⟨hn, ?_, ?_⟩
  · intro a ha u hu
    obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hu
    obtain ⟨A,hA,ht⟩ := pull a (ha.continuousOn.mono hs)
    exact ⟨fun n => A (u n), (ht u v hv).cauchySeq, fun n => hA _⟩
  intro k u hu l hl i a ha φ hφ hc ht
  have hbox : Metric.closedBall y R ⊆
      {z : V | ∀ j : Fin 4, z.ofLp j ∈ Ioo (-Real.pi) Real.pi} := by
    intro z hz j
    have hz1 : ‖z‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hy hz
    have hcoord : |z.ofLp j| ≤ ‖z‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z j
    exact abs_lt.mp (hcoord.trans_lt (hz1.trans (by linarith [Real.pi_gt_three])))
  obtain ⟨_, _, hap⟩ :=
    each_order_of_the_actual_twelve_color_weak_field_has_one_bounded_smooth_approximation_on_the_smaller_compact_set
      y R hR hbox K hK hW k
  obtain ⟨h, f, v, hf, hv⟩ := hap u hu
  let e : V := EuclideanSpace.single i (1 : ℝ)
  let b := D i a
  let q := fun (j : Fin 4) (z : V) => a z * P i j z
  have hca := ha.continuousOn.mono hs
  have hcb : ContinuousOn b (closure O) :=
    ((ha.continuousOn_fderiv_of_isOpen F.open_source (by simp)).mono hs).clm_apply continuousOn_const
  have hcq (j : Fin 4) : ContinuousOn (q j) (closure O) := hca.mul (hp i j).1
  obtain ⟨A,hA,tA⟩ := pull a hca
  obtain ⟨B,hB,tB⟩ := pull b hcb
  choose Q hQ tQ using fun j => pull (q j) (hcq j)
  let S := fun (w : Slots W) => B (w l) + ∑ j : Fin 4, Q j (w (j::l))
  have hlj (j : Fin 4) : (j::l).length ≤ k := hl
  have ts : Tendsto (fun n => S (v n)) atTop (𝓝 (S h)) :=
    (tB (fun n => v n l) (h l) (hv l hl.le).2.2.1).add
      (tendsto_finsetSum Finset.univ fun j _ =>
        tQ j (fun n => v n (j::l)) (h (j::l)) (hv _ (hlj j)).2.2.1)
  have ta := tA (fun n => v n l) (h l) (hv l hl.le).2.2.1
  let G := fun n => a • (word l (f n) ∘ F)
  have hm1 (m : List (Fin 4)) (hml : m.length ≤ k) :
      (fun z => h m (F z)) =ᵐ[ν] fun z => u m (F z) :=
    hnull (fun x => h m x = u m x) (hv m hml).1
  have hm2 (n : ℕ) (m : List (Fin 4)) (hml : m.length ≤ k) :
      (fun z => v n m (F z)) =ᵐ[ν] fun z => word m (f n) (F z) :=
    hn (fun x => v n m x = word m (f n) x) ((hv m hml).2.1 n)
  have readA (n : ℕ) : ⇑(A (v n l)) =ᵐ[ν] G n :=
    (hA _).trans (weightedRead _ (hm2 n l hl.le))
  have readS (n : ℕ) : ⇑(S (v n)) =ᵐ[ν] fun z => fderiv ℝ (G n) z e := by
    have hh := sumRead (B (v n l)) (fun j => Q j (v n (j::l)))
      (fun z => b z • word l (f n) (F z))
      (fun j z => q j z • word (j::l) (f n) (F z))
      ((hB _).trans (weightedRead _ (hm2 n l hl.le)))
      (fun j => (hQ j _).trans (weightedRead _ (hm2 n _ (hlj j))))
    apply hh.trans
    filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
    exact (chain F hF a ha _ (smoothWord l _ (hf n).1) e z (hs (subset_closure hz))).symm
  have tl := pairing φ (compactMem ho hk φ hφ.continuous.continuousOn 2)
    _ _ ts (fun n z => fderiv ℝ (G n) z e) (fun z => b z • u l (F z) + ∑ j : Fin 4, q j z • u (j::l) (F z)) readS
    (sumRead (B (h l)) (fun j => Q j (h (j::l)))
      (fun z => b z • u l (F z)) (fun j z => q j z • u (j::l) (F z))
      ((hB _).trans (weightedRead _ (hm1 l hl.le)))
      (fun j => (hQ j _).trans (weightedRead _ (hm1 _ (hlj j)))))
  let ψ := fun z => fderiv ℝ φ z e
  have hψ : Continuous ψ := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have tr := pairing ψ (compactMem ho hk ψ hψ.continuousOn 2)
    _ _ ta G (fun z => a z • u l (F z)) readA
    ((hA _).trans (weightedRead _ (hm1 l hl.le)))
  apply tendsto_nhds_unique tl
  apply tr.neg.congr
  refine fun n => Eq.symm ?_
  have hg : ContDiffOn ℝ 1 (G n) F.source :=
    (ha.smul ((smoothWord l _ (hf n).1).comp_contDiffOn hF)).of_le (by simp)
  exact testIdentity F.source O F.open_source (subset_closure.trans hs) (G n) φ e hg hφ hc ht


end KnotHolonomy.ProofExecution20261113.OriginalACompactSmoothOverlapTransfersTheActualFirstTestOfEveryOrderedColorSlotAtOnce
