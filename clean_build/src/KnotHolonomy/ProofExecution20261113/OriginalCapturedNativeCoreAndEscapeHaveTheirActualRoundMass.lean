import KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeAtomicOrbitHasItsActualSectorBudget

noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal NNReal KnotHolonomy.ProofExecution20261113.S4RoundVolume

namespace KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeCoreAndEscapeHaveTheirActualRoundMass
open KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry
open KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualFiniteAtomicDefects.JointSupport
open private originalRoundZero_openEmbedding from
  KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualFiniteAtomicDefects.JointSupport

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 7000

local instance : CompactSpace S4 :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E5) 1)

private theorem chartZero_ne_pole (x : E4) : chartZero x ≠ omittedRoundPoint := by
  have hx : chartZero x ∈ range chartZero := ⟨x, rfl⟩
  rw [originalRoundZero_range] at hx
  simpa using hx

private theorem chartWithZero_read (p : S4) (hp : p ≠ omittedRoundPoint) :
    chartZero (chartZeroOPH p) = p := by
  apply chartZero_leftInverse
  intro he
  exact hp (Subtype.ext he)

private def nativeRoundAffineFun (T : E4 ≃ₜ E4) (p : S4) : S4 :=
  if p = omittedRoundPoint then omittedRoundPoint else chartZero (T (chartZeroOPH p))

private theorem nativeRoundAffineFun_finite (T : E4 ≃ₜ E4) (x : E4) :
    nativeRoundAffineFun T (chartZero x) = chartZero (T x) := by
  rw [nativeRoundAffineFun, if_neg (chartZero_ne_pole x), chartZero_inverse]

private theorem nativeRoundAffineFun_pole (T : E4 ≃ₜ E4) :
    nativeRoundAffineFun T omittedRoundPoint = omittedRoundPoint := by
  simp [nativeRoundAffineFun]

private theorem finite_native_chart_image_rect (W : Set S4) (hW : omittedRoundPoint ∉ W) :
    chartZero ⁻¹' W = chartZeroOPH '' W := by
  ext x
  constructor
  · intro hx
    exact ⟨chartZero x, hx, chartZero_inverse x⟩
  · rintro ⟨p,hp,rfl⟩
    have he : p ≠ omittedRoundPoint := fun h => hW (h ▸ hp)
    change chartZero (chartZeroOPH p) ∈ W
    rw [chartWithZero_read p he]
    exact hp

private theorem nativeRoundAffineFun_preimage (T : E4 ≃ₜ E4) (W : Set S4)
    (hW : omittedRoundPoint ∉ W) :
    nativeRoundAffineFun T ⁻¹' W = chartZero '' (T ⁻¹' (chartZero ⁻¹' W)) := by
  ext p
  constructor
  · intro hp
    have he : p ≠ omittedRoundPoint := by
      intro hh
      subst p
      change nativeRoundAffineFun T omittedRoundPoint ∈ W at hp
      exact hW ((nativeRoundAffineFun_pole T) ▸ hp)
    refine ⟨chartZeroOPH p, ?_, chartWithZero_read p he⟩
    change chartZero (T (chartZeroOPH p)) ∈ W
    change nativeRoundAffineFun T p ∈ W at hp
    rwa [nativeRoundAffineFun, if_neg he] at hp
  · rintro ⟨x,hx,rfl⟩
    change nativeRoundAffineFun T (chartZero x) ∈ W
    rw [nativeRoundAffineFun_finite]
    exact hx

private theorem nativeRoundAffineFun_continuous (T : E4 ≃ₜ E4) :
    Continuous (nativeRoundAffineFun T) := by
  rw [continuous_def]
  intro V hV
  by_cases hPole : omittedRoundPoint ∈ V
  · have hnot : omittedRoundPoint ∉ Vᶜ := by simpa using hPole
    have hC : IsCompact Vᶜ := hV.isClosed_compl.isCompact
    have hSub : Vᶜ ⊆ chartZeroOPH.source := by
      intro p hp
      apply (chartZero_source p).2
      intro h
      exact hnot ((Subtype.ext h : p = omittedRoundPoint) ▸ hp)
    have hK : IsCompact (chartZeroOPH '' Vᶜ) :=
      hC.image_of_continuousOn (chartZeroOPH.continuousOn.mono hSub)
    have hT : T ⁻¹' (chartZeroOPH '' Vᶜ) = T.symm '' (chartZeroOPH '' Vᶜ) := by
      ext x
      constructor
      · intro hx
        exact ⟨T x, hx, T.symm_apply_apply x⟩
      · rintro ⟨y,hy,rfl⟩
        change T (T.symm y) ∈ chartZeroOPH '' Vᶜ
        rwa [T.apply_symm_apply]
    have hClosed : IsClosed (nativeRoundAffineFun T ⁻¹' V)ᶜ := by
      change IsClosed (nativeRoundAffineFun T ⁻¹' Vᶜ)
      rw [nativeRoundAffineFun_preimage T _ hnot, finite_native_chart_image_rect _ hnot, hT]
      exact ((hK.image T.symm.continuous).image originalRoundZero_openEmbedding.continuous).isClosed
    simpa only [compl_compl] using hClosed.isOpen_compl
  · rw [nativeRoundAffineFun_preimage T _ hPole]
    exact originalRoundZero_openEmbedding.isOpenMap _
      ((hV.preimage originalRoundZero_openEmbedding.continuous).preimage T.continuous)

private theorem nativeRoundAffineFun_symm_left (T : E4 ≃ₜ E4) (p : S4) :
    nativeRoundAffineFun T.symm (nativeRoundAffineFun T p) = p := by
  by_cases hp : p = omittedRoundPoint
  · subst p
    rw [nativeRoundAffineFun_pole,nativeRoundAffineFun_pole]
  · have hT : nativeRoundAffineFun T p = chartZero (T (chartZeroOPH p)) := by
      rw [nativeRoundAffineFun, if_neg hp]
    rw [hT,nativeRoundAffineFun_finite,T.symm_apply_apply,chartWithZero_read p hp]

/-- Exact native S4 extension of the actual positive affine E4 match; the
unique omitted stereographic point is fixed, not dropped. -/
def actualCompactifiedNativeAffine (T : E4 ≃ₜ E4) : S4 ≃ₜ S4 where
  toFun := nativeRoundAffineFun T
  invFun := nativeRoundAffineFun T.symm
  left_inv := nativeRoundAffineFun_symm_left T
  right_inv := nativeRoundAffineFun_symm_left T.symm
  continuous_toFun := nativeRoundAffineFun_continuous T
  continuous_invFun := nativeRoundAffineFun_continuous T.symm

theorem actualCompactifiedNativeAffine_finite (T : E4 ≃ₜ E4) (x : E4) :
    actualCompactifiedNativeAffine T (chartZero x) = chartZero (T x) :=
  nativeRoundAffineFun_finite T x

theorem actualCompactifiedNativeAffine_pole (T : E4 ≃ₜ E4) :
    actualCompactifiedNativeAffine T omittedRoundPoint = omittedRoundPoint :=
  nativeRoundAffineFun_pole T

private theorem chartZeroMeasurableEmbedding : MeasurableEmbedding chartZero := by
  rw [← show (chartZeroOPH.symm : E4 → S4) = chartZero from
    funext chartZeroOPH_inverse_literal]
  exact KnotHolonomy.ProofExecution20261113.S4RoundVolume.inverse_chart_embedding
    chartZeroOPH chartZero_target

private theorem full_round_measure_exact_chart_and_omitted_split
    (S : FiniteMeasure S4) (W : Set S4) (hW : MeasurableSet W) :
    (S : Measure S4) W =
      (nativeFiniteRead S : Measure E4) (chartZero ⁻¹' W) +
      (S : Measure S4) (W ∩ {omittedRoundPoint}) := by
  have hC : chartZero '' (chartZero ⁻¹' W) = W \ {omittedRoundPoint} := by
    rw [Set.image_preimage_eq_inter_range, originalRoundZero_range] <;> rfl
  have hChart : (nativeFiniteRead S : Measure E4) (chartZero ⁻¹' W) =
      (S : Measure S4) (W \ {omittedRoundPoint}) := by
    change ((S : Measure S4).comap chartZero) (chartZero ⁻¹' W) = _
    rw [chartZeroMeasurableEmbedding.comap_apply, hC]
  have hD : Disjoint (W \ {omittedRoundPoint}) (W ∩ {omittedRoundPoint}) :=
    Set.disjoint_left.2 (fun _ h₀ h₁ => h₀.2 h₁.2)
  have hU : (W \ {omittedRoundPoint}) ∪ (W ∩ {omittedRoundPoint}) = W := by
    ext p
    by_cases hp : p = omittedRoundPoint <;> simp [hp]
  rw [hChart, ← measure_union hD (hW.inter (measurableSet_singleton omittedRoundPoint)),hU]

/-- True full compactified weak reads match under the actual finite affine
extension, including whatever measure lies at the omitted point. -/
theorem actualCompactifiedNativeAffine_transports_the_full_round_measure
    (T : E4 ≃ₜ E4) (S₀ S₁ : FiniteMeasure S4)
    (hE : (nativeFiniteRead S₁ : Measure E4) = (nativeFiniteRead S₀ : Measure E4).map T.symm)
    (hPole : (S₁ : Measure S4) {omittedRoundPoint} = (S₀ : Measure S4) {omittedRoundPoint}) :
    Measure.map (actualCompactifiedNativeAffine T) (S₁ : Measure S4) = (S₀ : Measure S4) := by
  ext W hW
  let T' := actualCompactifiedNativeAffine T
  change (Measure.map T' (S₁ : Measure S4)) W = (S₀ : Measure S4) W
  rw [Measure.map_apply T'.continuous.measurable hW]
  rw [full_round_measure_exact_chart_and_omitted_split S₁ _ (hW.preimage T'.continuous.measurable),
    full_round_measure_exact_chart_and_omitted_split S₀ _ hW]
  have hA : chartZero ⁻¹' (T' ⁻¹' W) = T ⁻¹' (chartZero ⁻¹' W) := by
    ext x
    change (T' (chartZero x) ∈ W) ↔ (chartZero (T x) ∈ W)
    rw [actualCompactifiedNativeAffine_finite]
  have hTP : T.symm ⁻¹' (T ⁻¹' (chartZero ⁻¹' W)) = chartZero ⁻¹' W := by
    ext x
    change (chartZero (T (T.symm x)) ∈ W) ↔ chartZero x ∈ W
    rw [T.apply_symm_apply]
  have hI : T' ⁻¹' W ∩ {omittedRoundPoint} = W ∩ {omittedRoundPoint} := by
    ext p
    constructor
    · rintro ⟨hp,h⟩
      have e : p = omittedRoundPoint := h
      subst p
      change T' omittedRoundPoint ∈ W at hp
      exact ⟨(actualCompactifiedNativeAffine_pole T) ▸ hp,rfl⟩
    · rintro ⟨hp,h⟩
      have e : p = omittedRoundPoint := h
      subst p
      have hPoleRead : T' omittedRoundPoint = omittedRoundPoint := actualCompactifiedNativeAffine_pole T
      exact ⟨show T' omittedRoundPoint ∈ W from hPoleRead.symm ▸ hp,rfl⟩
  rw [hA,hE,Measure.map_apply T.symm.continuous.measurable
    ((hW.preimage chartZeroMeasurableEmbedding.measurable).preimage T.continuous.measurable),
    hTP,hI]
  by_cases hp : omittedRoundPoint ∈ W
  · have hW' : W ∩ {omittedRoundPoint} = {omittedRoundPoint} := by
      ext p; by_cases he : p = omittedRoundPoint <;> simp [he,hp]
    rw [hW', hPole]
  · have hW' : W ∩ {omittedRoundPoint} = ∅ := by
      ext p; by_cases he : p = omittedRoundPoint <;> simp [he,hp]
    simp only [hW', measure_empty]

open KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualAffineDensityIdentity.DensitySupport
open private τbuffer τbuffer_le τbuffer_tendsto choose_successively_above from
  KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualFiniteAtomicDefects.JointSupport

private theorem native_round_distinct_spheres_positive_countable
    (μ : Measure E4) [IsFiniteMeasure μ] :
    {r : ℝ | 0 < μ (Metric.sphere (0 : E4) r)}.Countable := by
  let B := fun r : ℝ => Metric.sphere (0 : E4) r
  have hm (r : ℝ) : MeasurableSet (B r) := Metric.isClosed_sphere.measurableSet
  have hd : Pairwise (Function.onFun Disjoint B) := by
    intro r s hrs
    refine Set.disjoint_left.2 ?_
    intro x hxr hxs
    exact hrs ((Metric.mem_sphere.mp hxr).symm.trans (Metric.mem_sphere.mp hxs))
  exact μ.countable_meas_pos_of_disjoint_of_meas_iUnion_ne_top hm hd (measure_ne_top μ _)

private theorem native_round_good_radii_above
    (L : FiniteMeasure E4) (Rbase : ℝ) (hBase : 0 ≤ Rbase) :
    ∃ R : ℕ → ℝ, StrictMono R ∧ Tendsto R atTop atTop ∧
      (∀ k : ℕ, Rbase + (k : ℝ) + 1 < R k ∧ R k < Rbase + (k : ℝ) + 2) ∧
      (∀ k, (L : Measure E4) (Metric.sphere (0 : E4) (R k)) = 0) := by
  let bad := {r : ℝ | 0 < (L : Measure E4) (Metric.sphere (0 : E4) r)}
  have hBad : bad.Countable := native_round_distinct_spheres_positive_countable (L : Measure E4)
  have hExists (k : ℕ) : ∃ r ∈ Set.Ioo (Rbase + (k : ℝ) + 1) (Rbase + (k : ℝ) + 2),
      r ∉ bad := by
    by_contra! h
    have hz : (volume : Measure ℝ) (Set.Ioo (Rbase + (k : ℝ) + 1)
        (Rbase + (k : ℝ) + 2)) = 0 := (hBad.mono (fun r hr => h r hr)).measure_zero _
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hz
    linarith
  choose R hR hGood using hExists
  refine ⟨R, strictMono_nat_of_lt_succ ?_, ?_, (fun k => hR k), ?_⟩
  · intro k
    have hk := (hR k).2
    have hn := (hR (k+1)).1
    push_cast at hn
    linarith
  · refine tendsto_atTop.2 ?_
    intro r
    obtain ⟨k,hk⟩ := exists_nat_gt r
    filter_upwards [eventually_ge_atTop k] with j hj
    have hkj : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have h := (hR j).1
    linarith
  · intro k
    exact le_antisymm (le_of_not_gt (hGood k)) bot_le

private theorem actual_native_closed_ball_of_boundary_zero_reads_local_weak_mass
    (m : ℕ → FiniteMeasure E4) (L : FiniteMeasure E4)
    (h : NativeLocalMassBounds m L) (r : ℝ)
    (hSphere : (L : Measure E4) (Metric.sphere (0 : E4) r) = 0) :
    Tendsto (fun n => (m n : Measure E4) (Metric.closedBall (0 : E4) r)) atTop
      (𝓝 ((L : Measure E4) (Metric.closedBall (0 : E4) r))) := by
  let O := Metric.ball (0 : E4) r
  let K := Metric.closedBall (0 : E4) r
  let S := Metric.sphere (0 : E4) r
  have hU : O ∪ S = K := by
    ext x
    simp only [O,S,K,mem_union,Metric.mem_ball,Metric.mem_sphere,Metric.mem_closedBall]
    exact ⟨fun h => h.elim le_of_lt le_of_eq, lt_or_eq_of_le⟩
  have hd : Disjoint O S := by
    refine Set.disjoint_left.2 ?_
    intro x ho hs
    exact (ne_of_lt (Metric.mem_ball.mp ho)) (Metric.mem_sphere.mp hs)
  have hLK : (L : Measure E4) K = (L : Measure E4) O := by
    rw [← hU,measure_union hd Metric.isClosed_sphere.measurableSet,hSphere,add_zero]
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    rw [hLK] at ha
    exact (eventually_lt_of_lt_liminf (ha.trans_le (h.2 O Metric.isOpen_ball))).mono
      (fun n hn => hn.trans_le (measure_mono Metric.ball_subset_closedBall))
  · intro b hb
    exact eventually_lt_of_limsup_lt ((h.1 K (isCompact_closedBall _ _)).trans_lt hb)

private theorem real_native_enlarging_radius_captures_the_full_finite_chart
    (L : FiniteMeasure E4) (R : ℕ → ℝ) (hR : Monotone R)
    (hAtTop : Tendsto R atTop atTop) :
    Tendsto (fun k => ((L : Measure E4) (Metric.closedBall (0 : E4) (R k))).toReal)
      atTop (𝓝 ((L : Measure E4) univ).toReal) := by
  let W := fun k => Metric.closedBall (0 : E4) (R k)
  have hW : Monotone W := fun a b hab => Metric.closedBall_subset_closedBall (hR hab)
  have hAll : (⋃ k, W k) = (univ : Set E4) := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨k,hk⟩ := (hAtTop.eventually_ge_atTop (dist x (0 : E4))).exists
    exact mem_iUnion.mpr ⟨k,Metric.mem_closedBall.mpr hk⟩
  have hL := tendsto_measure_iUnion_atTop (μ := (L : Measure E4)) hW
  rw [hAll] at hL
  exact (ENNReal.continuousAt_toReal (measure_ne_top (L : Measure E4) univ)).tendsto.comp hL

/-- A single real exhaustion diagonal, subordinate to each row's actual
plateau/physical-radius condition and already selected atomic substage. -/
theorem one_actual_native_enlarging_ball_diagonal_after_the_same_atomic_subsequence
    (m : ℕ → FiniteMeasure E4) (L : FiniteMeasure E4)
    (hLocal : NativeLocalMassBounds m L)
    (γ : ℕ → ℕ) (hγ : StrictMono γ)
    (Rbase : ℝ) (hBase : 0 ≤ Rbase) (Good : ℕ → ℝ → ℕ → Prop)
    (hGood : ∀ k r, 0 < r → ∀ᶠ n in atTop, Good k r n) :
    ∃ (R : ℕ → ℝ) (sel : ℕ → ℕ),
      StrictMono R ∧ Tendsto R atTop atTop ∧ StrictMono sel ∧
      (∀ k : ℕ, Rbase + (k : ℝ) + 1 < R k ∧ R k < Rbase + (k : ℝ) + 2) ∧
      (∀ k, (L : Measure E4) (Metric.sphere (0 : E4) (R k)) = 0) ∧
      (∀ k, Good k (R k) (sel k)) ∧
      Tendsto (fun k => ((m (γ (sel k)) : Measure E4) (Metric.closedBall (0 : E4) (R k))).toReal)
        atTop (𝓝 ((L : Measure E4) univ).toReal) := by
  obtain ⟨R,hRS,hRAtTop,hRi,hBoundary⟩ := native_round_good_radii_above L Rbase hBase
  let W := fun k => Metric.closedBall (0 : E4) (R k)
  let e := τbuffer 1
  have he (k : ℕ) : 0 < e k := (τbuffer_le zero_lt_one k).1
  have he0 : Tendsto e atTop (𝓝 0) := τbuffer_tendsto 1
  have hEvery (k : ℕ) : Tendsto (fun n => ((m (γ n) : Measure E4) (W k)).toReal)
      atTop (𝓝 ((L : Measure E4) (W k)).toReal) :=
    ((ENNReal.continuousAt_toReal (measure_ne_top (L : Measure E4) (W k))).tendsto.comp
      (actual_native_closed_ball_of_boundary_zero_reads_local_weak_mass m L hLocal (R k) (hBoundary k))).comp
        hγ.tendsto_atTop
  have hN (k : ℕ) : ∃ N : ℕ, ∀ n, N ≤ n → Good k (R k) n ∧
      dist (((m (γ n) : Measure E4) (W k)).toReal) (((L : Measure E4) (W k)).toReal) < e k := by
    have hk : 0 < R k := by
      have hi : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith [(hRi k).1]
    exact eventually_atTop.mp ((hGood k (R k) hk).and (Metric.tendsto_nhds.mp (hEvery k) (e k) (he k)))
  choose N hN' using hN
  obtain ⟨sel,hSel,hSelN⟩ := choose_successively_above N
  refine ⟨R,sel,hRS,hRAtTop,hSel,hRi,hBoundary,(fun k => (hN' k _ (hSelN k)).1),?_⟩
  have hLimit := real_native_enlarging_radius_captures_the_full_finite_chart L R hRS.monotone hRAtTop
  apply Metric.tendsto_nhds.2
  intro δ hδ
  filter_upwards [(Metric.tendsto_nhds.mp hLimit (δ/2) (half_pos hδ)),
    he0.eventually_lt_const (half_pos hδ)] with k hK heK
  exact (dist_triangle _ (((L : Measure E4) (W k)).toReal) _).trans_lt
    (by linarith [(hN' k _ (hSelN k)).2])

theorem one_actual_native_enlarging_ball_diagonal_reads_its_entire_chart
    (m : ℕ → FiniteMeasure E4) (L : FiniteMeasure E4)
    (hLocal : NativeLocalMassBounds m L)
    (Rbase : ℝ) (hBase : 0 ≤ Rbase) (Good : ℕ → ℝ → ℕ → Prop)
    (hGood : ∀ k r, 0 < r → ∀ᶠ n in atTop, Good k r n) :
    ∃ (R : ℕ → ℝ) (sel : ℕ → ℕ),
      StrictMono R ∧ Tendsto R atTop atTop ∧ StrictMono sel ∧
      (∀ k : ℕ, Rbase + (k : ℝ) + 1 < R k ∧ R k < Rbase + (k : ℝ) + 2) ∧
      (∀ k, (L : Measure E4) (Metric.sphere (0 : E4) (R k)) = 0) ∧
      (∀ k, Good k (R k) (sel k)) ∧
      Tendsto (fun k => ((m (sel k) : Measure E4) (Metric.closedBall (0 : E4) (R k))).toReal)
        atTop (𝓝 ((L : Measure E4) univ).toReal) := by
  simpa only [id_eq] using
    (one_actual_native_enlarging_ball_diagonal_after_the_same_atomic_subsequence
      m L hLocal id strictMono_id Rbase hBase Good hGood)

open private affine_actual_closedBall_image from
  KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualFiniteAtomicDefects.CapturedSupport

private theorem actual_native_homeomorphism_image_complement
    (T : E4 ≃ₜ E4) (W : Set E4) : T '' Wᶜ = (T '' W)ᶜ := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩ hx
    obtain ⟨p,hp,e⟩ := hx
    exact hy (T.injective e ▸ hp)
  · intro hx
    refine ⟨T.symm x, ?_, T.apply_symm_apply x⟩
    intro h
    exact hx ⟨T.symm x,h,T.apply_symm_apply x⟩

private theorem two_original_positive_charts_fit_their_exact_transition
    (c₀ c₁ : E4) (s₀ s₁ : ℝ) (h₀ : 0 < s₀) (x : E4) :
    c₀ + s₀ • (s₀⁻¹ • (c₁-c₀) + (s₁/s₀) • x) = c₁ + s₁ • x := by
  have hs : s₀ * (s₁ / s₀) = s₁ := by field_simp [h₀.ne'] <;> ring
  rw [smul_add,smul_smul,mul_inv_cancel₀ h₀.ne',one_smul,smul_smul,hs]
  abel

private theorem actual_native_density_affine_physical_mass
    (cutoff : E4 → ℝ) (hc : Integrable cutoff (volume : Measure E4))
    (hNon : ∀ x, 0 ≤ cutoff x) (m : FiniteMeasure E4)
    (c : E4) (s : ℝ) (hs : 0 < s)
    (hm : (m : Measure E4) = (volume : Measure E4).withDensity
      (fun x => ENNReal.ofReal (s^4 * cutoff (c + s • x))))
    (W : Set E4) (hW : MeasurableSet W) :
    (m : Measure E4) W = ENNReal.ofReal (∫ x in (fun y : E4 => c + s • y) '' W, cutoff x) := by
  let u := fun x : E4 => s^4 * cutoff (c + s • x)
  have hi : Integrable u (volume : Measure E4) :=
    actual_native_positive_affine_quartic_density_is_integrable c s hs cutoff hc
  have hp : 0 ≤ᵐ[(volume : Measure E4)] u :=
    Eventually.of_forall (fun x => mul_nonneg (pow_nonneg hs.le _) (hNon _))
  change (m : Measure E4) = (nativeFiniteDensity u hi hp : Measure E4) at hm
  rw [hm,nativeFiniteDensity_measure _ _ _ _ hW]
  exact congrArg ENNReal.ofReal (actual_closed_native_rank_four_affine_volume_identity c s hs W hW cutoff).symm

private theorem actual_native_density_affine_physical_mass_real
    (cutoff : E4 → ℝ) (hc : Integrable cutoff (volume : Measure E4))
    (hNon : ∀ x, 0 ≤ cutoff x) (m : FiniteMeasure E4)
    (c : E4) (s : ℝ) (hs : 0 < s)
    (hm : (m : Measure E4) = (volume : Measure E4).withDensity
      (fun x => ENNReal.ofReal (s^4 * cutoff (c + s • x))))
    (W : Set E4) (hW : MeasurableSet W) :
    ((m : Measure E4) W).toReal = ∫ x in (fun y : E4 => c + s • y) '' W, cutoff x := by
  rw [actual_native_density_affine_physical_mass cutoff hc hNon m c s hs hm W hW,
    ENNReal.toReal_ofReal (integral_nonneg hNon)]

theorem original_native_read_same_physical_masks
    (D : E4 → ℝ) (hD : Integrable D (volume : Measure E4))
    (hNon : ∀ x, 0 ≤ D x) (m₀ m₁ : FiniteMeasure E4)
    (c₀ c₁ : E4) (s₀ s₁ : ℝ) (h₀ : 0 < s₀) (h₁ : 0 < s₁)
    (hm₀ : (m₀ : Measure E4) = (volume : Measure E4).withDensity (fun x =>
      ENNReal.ofReal (s₀^4*D (c₀+s₀ • x))))
    (hm₁ : (m₁ : Measure E4) = (volume : Measure E4).withDensity (fun x =>
      ENNReal.ofReal (s₁^4*D (c₁+s₁ • x))))
    (R : ℝ) :
    let T := fun x : E4 => (s₀⁻¹ • (c₁-c₀)) + (s₁/s₀) • x
    let W := Metric.closedBall (0 : E4) R
    let V := Metric.closedBall c₁ (s₁*R)
    let ψ₀ := fun x : E4 => c₀+s₀ • x
    let ψ₁ := fun x : E4 => c₁+s₁ • x
    ψ₁ '' W = V ∧ ψ₀ '' (T '' W) = V ∧ ψ₁ '' Wᶜ = Vᶜ ∧ ψ₀ '' (T '' W)ᶜ = Vᶜ ∧
    (m₀ : Measure E4) (T '' W) = (m₁ : Measure E4) W ∧
    (m₀ : Measure E4) (T '' W)ᶜ = (m₁ : Measure E4) Wᶜ ∧
    ((m₁ : Measure E4) W).toReal = ∫ x in V, D x ∧
    ((m₁ : Measure E4) Wᶜ).toReal = ∫ x in Vᶜ, D x ∧
    ((m₁ : Measure E4) univ).toReal = ∫ x, D x := by
  intro T W V ψ₀ ψ₁
  let E := actualNativeMatchingAffine (s₀⁻¹ • (c₁-c₀)) (s₁/s₀) (div_pos h₁ h₀)
  let A₀ := actualNativeMatchingAffine c₀ s₀ h₀
  let A₁ := actualNativeMatchingAffine c₁ s₁ h₁
  have hW : MeasurableSet W := Metric.isClosed_closedBall.measurableSet
  have hTW : MeasurableSet (T '' W) := E.measurableEmbedding.measurableSet_image.mpr hW
  have hμ (x : E4) : ψ₀ (T x) = ψ₁ x := two_original_positive_charts_fit_their_exact_transition c₀ c₁ s₀ s₁ h₀ x
  have hImg₁ : ψ₁ '' W = V := by
    change (fun x : E4 => c₁ + s₁ • x) '' Metric.closedBall 0 R = _
    simpa only [smul_zero, add_zero] using affine_actual_closedBall_image c₁ (0:E4) h₁
  have hImg₀ : ψ₀ '' (T '' W) = V := by
    rw [Set.image_image]
    exact (congrArg (fun g : E4 → E4 => g '' W) (funext hμ)).trans hImg₁
  have hOut₁ : ψ₁ '' Wᶜ = Vᶜ :=
    (actual_native_homeomorphism_image_complement A₁ W).trans (congrArg Set.compl hImg₁)
  have hOut₀ : ψ₀ '' (T '' W)ᶜ = Vᶜ :=
    (actual_native_homeomorphism_image_complement A₀ (T '' W)).trans (congrArg Set.compl hImg₀)
  have hmIn₁ := actual_native_density_affine_physical_mass D hD hNon m₁ c₁ s₁ h₁ hm₁ W hW
  have hmIn₀ := actual_native_density_affine_physical_mass D hD hNon m₀ c₀ s₀ h₀ hm₀ (T '' W) hTW
  have hmOut₁ := actual_native_density_affine_physical_mass D hD hNon m₁ c₁ s₁ h₁ hm₁ Wᶜ hW.compl
  have hmOut₀ := actual_native_density_affine_physical_mass D hD hNon m₀ c₀ s₀ h₀ hm₀ (T '' W)ᶜ hTW.compl
  change _ = ENNReal.ofReal (∫ x in ψ₁ '' W, D x) at hmIn₁
  change _ = ENNReal.ofReal (∫ x in ψ₀ '' (T '' W), D x) at hmIn₀
  change _ = ENNReal.ofReal (∫ x in ψ₁ '' Wᶜ, D x) at hmOut₁
  change _ = ENNReal.ofReal (∫ x in ψ₀ '' (T '' W)ᶜ, D x) at hmOut₀
  rw [hImg₁] at hmIn₁
  rw [hImg₀] at hmIn₀
  rw [hOut₁] at hmOut₁
  rw [hOut₀] at hmOut₀
  refine ⟨hImg₁,hImg₀,hOut₁,hOut₀,hmIn₀.trans hmIn₁.symm,hmOut₀.trans hmOut₁.symm,?_,?_,?_⟩
  · rw [hmIn₁,ENNReal.toReal_ofReal (integral_nonneg hNon)]
  · rw [hmOut₁,ENNReal.toReal_ofReal (integral_nonneg hNon)]
  · have h := actual_native_density_affine_physical_mass_real D hD hNon m₁ c₁ s₁ h₁ hm₁
      univ MeasurableSet.univ
    change _ = ∫ x in A₁ '' univ, D x at h
    have hRange : Set.range (A₁ : E4 → E4) = univ :=
      Set.eq_univ_of_forall (fun y => ⟨A₁.symm y,A₁.apply_symm_apply y⟩)
    simpa only [Set.image_univ,hRange,setIntegral_univ] using h

open Manifold Bundle KnotHolonomy.FullContracts20261013
open scoped _root_.Topology Manifold ContDiff BigOperators
set_option backward.isDefEq.respectTransparency false
universe v
open _root_.KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate (V MetricField)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (nativeObservedEnergyDensity nativeCutoffEnergyDensity the_actual_native_curvature_cutoff_keeps_its_own_energy)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeDeckEquivarianceCarriesItsActualOrbitMass
  (the_same_actual_native_weak_deck_source_keeps_every_physical_image_mass)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerRotationEntry integerLift)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions (DeckGroup)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalSelectedWindowDeckOrbitsHaveTheirActualPhysicalSectorMass (NativeAction originalDeckRows originalStrictSector)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalMaximalNativeCyclicAtlasHasItsActualFullLiftEnergy.TransportSupport
open _root_.KnotHolonomy.ProofExecution20261113.OriginalPuncturedNativeAtlasesAttainTheirActualSharpMaximum
open _root_.KnotHolonomy.ProofExecution20261113.OriginalPuncturedNativeAtlasesAttainTheirActualSharpMaximum.PunctureSupport
open _root_.KnotHolonomy.ProofExecution20261113.OriginalPuncturedMaximalDeckAtlasEventuallyCapturesItsActualCandidates
open _root_.KnotHolonomy.ProofExecution20261113.OriginalPuncturedMaximalDeckAtlasEventuallyCapturesItsActualCandidates.CaptureSupport
open _root_.KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualAffineDensityIdentity.DensitySupport
open private spatialRotationIso finiteDeckCircle from
  KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions

open KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualAffineDensityIdentity
open KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualFiniteAtomicDefects.CapturedSupport

open KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualFiniteAtomicDefects
open KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualFiniteAtomicDefects.JointSupport
open KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry (S4 chartZero)
open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume


open KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualAffineDensityIdentity.DensitySupport
open KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualFiniteAtomicDefects.CapturedSupport

/-- Core and exterior energy of one original captured representative. All fields
are read from the same diagonal of the given jointly compactified weak pair
and the already chosen physical positive-atom windows. -/
def NativeMatchedCoreAndExteriorRecovery
    (roundEnergy : ℝ) (x₀ : E4) (U : Set E4)
    (raw cutoff : ℕ → E4 → ℝ)
    (c₀ c₁ : ℕ → E4) (s₀ s₁ : ℕ → ℝ)
    (z : ℕ → E4) (r : ℕ → ℝ) (z₀ : E4) (r₀ : ℝ)
    (m₀ m₁ : ℕ → FiniteMeasure E4) (κ : ℕ → ℕ) (S₀ S₁ : FiniteMeasure S4)
    (L₀ L₁ : FiniteMeasure E4) (P : Finset E4) (ι : ℕ → ℕ) (d : ℕ → ℝ) : Prop :=
  let T := fun n (x : E4) => z n + r n • x
  let T₀ := fun x : E4 => z₀ + r₀ • x
  let ψ₀ := fun n (x : E4) => c₀ n + s₀ n • x
  let ψ₁ := fun n (x : E4) => c₁ n + s₁ n • x
  let atomNew := ∑ p ∈ P, ((L₁ : Measure E4) {p}).toReal
  let atomOld := ∑ p ∈ P, ((L₀ : Measure E4) {T₀ p}).toReal
  let escape := ((S₁ : Measure S4) {omittedRoundPoint}).toReal
  let full := ((S₁ : Measure S4) univ).toReal
  ∃ Tbar : S4 ≃ₜ S4,
    (∀ x, Tbar (chartZero x) = chartZero (T₀ x)) ∧
    Tbar omittedRoundPoint = omittedRoundPoint ∧
    Measure.map Tbar (S₁ : Measure S4) = (S₀ : Measure S4) ∧
    ((S₀ : Measure S4) {omittedRoundPoint} = (S₁ : Measure S4) {omittedRoundPoint}) ∧
    (∀ p, p ∈ P.image T₀ ↔ 0 < (L₀ : Measure E4) {p}) ∧
    atomOld = atomNew ∧
    ((L₀ : Measure E4) univ).toReal = roundEnergy + atomOld ∧
    ((L₁ : Measure E4) univ).toReal = roundEnergy + atomNew ∧
    ((S₀ : Measure S4) univ).toReal = roundEnergy + atomOld + escape ∧
    full = roundEnergy + atomNew + escape ∧
    ∃ (R : ℕ → ℝ) (sel : ℕ → ℕ),
      let a := fun k => κ (ι (sel k))
      let newMask := fun k => Metric.closedBall (0 : E4) (R k)
      let oldMask := fun k => T (a k) '' newMask k
      let radius := fun k => s₁ (a k) * R k
      let phys := fun k => Metric.closedBall (c₁ (a k)) (radius k)
      let atomBase := fun k => ⋃ p ∈ P,
        Metric.closedBall (c₁ (a k) + s₁ (a k) • p) (s₁ (a k) * d (sel k))
      StrictMono R ∧ Tendsto R atTop atTop ∧ StrictMono sel ∧
      (∀ k, 0 < R k ∧ (L₁ : Measure E4) (Metric.sphere (0 : E4) (R k)) = 0 ∧
        (L₀ : Measure E4) (T₀ '' Metric.sphere (0 : E4) (R k)) = 0) ∧
      (∀ k, 0 < radius k ∧ phys k ⊆ U ∧ atomBase k ⊆ phys k) ∧
      Tendsto radius atTop (𝓝 0) ∧ Tendsto (fun k => c₁ (a k)) atTop (𝓝 x₀) ∧
      (∀ k,
        ψ₁ (a k) '' newMask k = phys k ∧ ψ₀ (a k) '' oldMask k = phys k ∧
        ψ₁ (a k) '' (newMask k)ᶜ = (phys k)ᶜ ∧
        ψ₀ (a k) '' (oldMask k)ᶜ = (phys k)ᶜ ∧
        (m₀ (a k) : Measure E4) (oldMask k) = (m₁ (a k) : Measure E4) (newMask k) ∧
        (m₀ (a k) : Measure E4) (oldMask k)ᶜ = (m₁ (a k) : Measure E4) (newMask k)ᶜ ∧
        ((m₁ (a k) : Measure E4) (newMask k)).toReal = ∫ x in phys k, raw (a k) x ∧
        ((m₁ (a k) : Measure E4) (newMask k)ᶜ).toReal = ∫ x in (phys k)ᶜ, cutoff (a k) x) ∧
      Tendsto (fun k => ∫ x in phys k, raw (a k) x) atTop (𝓝 (roundEnergy + atomNew)) ∧
      Tendsto (fun k => ∫ x in (phys k)ᶜ, cutoff (a k) x) atTop (𝓝 escape) ∧
      Tendsto (fun k => ∫ x, cutoff (a k) x) atTop (𝓝 full)

def NativeSaturatedAtomOrbitBudgetWithCoreExterior
    (ν V' : ℕ) [NeZero ν] (E : ℝ) (x₀ : E4)
    (G : NativeAction ν) (U : Set E4) (raw : ℕ → E4 → ℝ)
    (c : Fin V' → ℕ → E4) (s : ℕ → ℝ) (j₀ : Fin V')
    (move : Fin V' → DeckGroup ν) (deck : DeckGroup ν → Fin V' ≃ Fin V')
    (roundEnergy : ℝ) (cutoff : ℕ → E4 → ℝ) (c₀ : ℕ → E4) (s₀ : ℕ → ℝ)
    (z : ℕ → E4) (r : ℕ → ℝ) (z₀ : E4) (r₀ : ℝ)
    (m₀ m₁ : ℕ → FiniteMeasure E4) (κ : ℕ → ℕ) (S₀ S₁ : FiniteMeasure S4)
    (L₀ L₁ : FiniteMeasure E4) : Prop :=
  let T₀ := fun p : E4 => z₀ + r₀ • p
  ∃ P : Finset E4,
    (∀ p : E4, p ∈ P ↔ 0 < (L₁ : Measure E4) {p}) ∧
    (∀ γ : DeckGroup ν, deck γ j₀ = j₀ → G γ '' (P : Set E4) = P) ∧
    (∀ p, p ∈ P → (L₁ : Measure E4) {p} = (L₀ : Measure E4) {T₀ p}) ∧
    ∃ (ι : ℕ → ℕ) (d : ℕ → ℝ),
      let a := κ ∘ ι
      let packet := fun n (j : Fin V') =>
        ⋃ p ∈ P, Metric.closedBall (c j (a n) + s (a n) • G (move j) p) (s (a n) * d n)
      let basePacket := fun n =>
        ⋃ p ∈ P, Metric.closedBall (c j₀ (a n) + s (a n) • p) (s (a n) * d n)
      let Q := fun n => ⋃ γ : DeckGroup ν, G γ '' basePacket n
      let S := originalStrictSector ν G
      let total := ∑ p ∈ P, ((L₁ : Measure E4) {p}).toReal
      let totalOld := ∑ p ∈ P, ((L₀ : Measure E4) {T₀ p}).toReal
      StrictMono ι ∧ Tendsto d atTop (𝓝 0) ∧
      Tendsto (fun n => s (a n) * d n) atTop (𝓝 0) ∧
      (∀ n, 0 < d n ∧ d n ≤ 1) ∧
      (∀ n j, packet n j = G (move j) '' basePacket n) ∧
      (∀ n, Q n = ⋃ j, packet n j) ∧
      (∀ n γ x, G γ x ∈ Q n ↔ x ∈ Q n) ∧
      (∀ᶠ n in atTop, Q n ⊆ U ∧ Pairwise (fun i j : Fin V' => Disjoint (packet n i) (packet n j))) ∧
      (∀ R : ℝ, 0 < R → ∀ᶠ n in atTop, Q n ⊆ Metric.ball x₀ R) ∧
      (∀ n j, MeasurableSet (packet n j)) ∧
      (∀ᶠ n in atTop, ∀ j, (∫ y in packet n j, raw (a n) y) = ∫ y in basePacket n, raw (a n) y) ∧
      Tendsto (fun n => ∫ y in basePacket n, raw (a n) y) atTop (𝓝 total) ∧
      Tendsto (fun n => ∫ y in Q n, raw (a n) y) atTop (𝓝 ((V' : ℝ) * total)) ∧
      Tendsto (fun n => ∫ y in S ∩ Q n, raw (a n) y) atTop (𝓝 ((V' : ℝ) / (ν : ℝ) * total)) ∧
      totalOld = total ∧ (V' : ℝ) * total ≤ E ∧
      (V' : ℝ) / (ν : ℝ) * total ≤ E / (ν : ℝ) ∧
      NativeMatchedCoreAndExteriorRecovery roundEnergy x₀ U raw cutoff c₀ (c j₀) s₀ s
        z r z₀ r₀ m₀ m₁ κ S₀ S₁ L₀ L₁ P ι d

def SameOriginalB2814PacketWithItsCoreExteriorRecovery
    (ν V' : ℕ) [NeZero ν] (E : ℝ) (x₀ : E4)
    (G : NativeAction ν) (U : Set E4) (roundEnergy : ℝ) (raw cutoff : ℕ → E4 → ℝ)
    (c₀ : ℕ → E4) (c : Fin V' → ℕ → E4) (s₀ s : ℕ → ℝ)
    (j₀ : Fin V') (move : Fin V' → DeckGroup ν) (deck : DeckGroup ν → Fin V' ≃ Fin V')
    (z : ℕ → E4) (r : ℕ → ℝ) (z₀ : E4) (r₀ : ℝ)
    (u w : ℕ → E4 → ℝ) (fOld fNew : E4 → ℝ)
    (oldHoles newHoles : Finset E4) : Prop :=
  let T := fun n (p : E4) => z n + r n • p
  let T₀ := fun (p : E4) => z₀ + r₀ • p
  let diagDensity := fun (f : E4 → ℝ) => (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (f x))
  ∃ (m₀ m₁ : ℕ → FiniteMeasure E4) (κ : ℕ → ℕ) (S₀ S₁ : FiniteMeasure S4)
     (L₀ L₁ : FiniteMeasure E4),
    StrictMono κ ∧
    (∀ n, (m₀ n : Measure E4) = diagDensity (u n) ∧ (m₁ n : Measure E4) = diagDensity (w n)) ∧
    (∀ n, (m₀ n).mass = (m₁ n).mass ∧ (m₁ n).mass ≤ Real.toNNReal E) ∧
    Tendsto (fun n => (m₀ (κ n)).map chartZero) atTop (𝓝 S₀) ∧
    Tendsto (fun n => (m₁ (κ n)).map chartZero) atTop (𝓝 S₁) ∧
    S₀.mass = S₁.mass ∧ S₀.mass ≤ Real.toNNReal E ∧
    L₀ = nativeFiniteRead S₀ ∧ L₁ = nativeFiniteRead S₁ ∧
    ((S₀ : Measure S4) univ = (L₀ : Measure E4) univ + (S₀ : Measure S4) {omittedRoundPoint}) ∧
    ((S₁ : Measure S4) univ = (L₁ : Measure E4) univ + (S₁ : Measure S4) {omittedRoundPoint}) ∧
    NativeLocalMassBounds (m₀ ∘ κ) L₀ ∧ NativeLocalMassBounds (m₁ ∘ κ) L₁ ∧
    (L₀ : Measure E4) = diagDensity fOld + Measure.sum
      (fun p : (oldHoles : Set E4) => ((L₀ : Measure E4) {p.1}) • Measure.dirac p.1) ∧
    (L₁ : Measure E4) = diagDensity fNew + Measure.sum
      (fun p : (newHoles : Set E4) => ((L₁ : Measure E4) {p.1}) • Measure.dirac p.1) ∧
    (∀ p : E4, (0 < (L₁ : Measure E4) {p} ↔ 0 < (L₀ : Measure E4) {T₀ p}) ∧
      (L₁ : Measure E4) {p} = (L₀ : Measure E4) {T₀ p} ∧
      (0 < (L₁ : Measure E4) {p} → p ∈ newHoles ∧ T₀ p ∈ oldHoles)) ∧
    (L₁ : Measure E4) = (L₀ : Measure E4).map (fun p => r₀⁻¹ • (p-z₀)) ∧
    NativePhysicalAtomWindows raw U c₀ (c j₀) s₀ s T T₀ m₀ m₁ L₀ L₁ κ ∧
    NativeSaturatedAtomOrbitBudgetWithCoreExterior ν V' E x₀ G U raw c s j₀ move deck
      roundEnergy cutoff c₀ s₀ z r z₀ r₀ m₀ m₁ κ S₀ S₁ L₀ L₁


def ExpectedWholeB2820OriginalCapturedNativeCoreExterior : Prop :=
  ∀ (ν ell : ℕ) [NeZero ν] (E : ℝ) (x₀ : E4) (K₀ O U : Set E4)
    (θ : E4 → ℝ) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (sourceIndex : ℕ → ℕ),
    let raw := fun n => nativeObservedEnergyDensity g (A n) (J n)
    let density := fun n => nativeCutoffEnergyDensity K₀ θ g (A n) (J n)
    let D := fun (k : ℤ) (x : E4) => x₀ + integerDeck ν k (x-x₀)
    let Rot := fun k => (integerRotationEntry ν k : Matrix (Fin 4) (Fin 4) ℝ)
    0 < ν → 0 ≤ E → IsCompact K₀ → IsOpen O → IsOpen U → x₀ ∈ U → U ⊆ O → O ⊆ K₀ →
    Continuous θ → (∀ x ∈ K₀, 0 ≤ θ x ∧ θ x ≤ 1) → (∀ x ∈ U, θ x = 1) →
    (∀ i j : Fin 4, ContinuousOn (fun x => g x i j) K₀) →
    (∀ x ∈ K₀, (g x).PosDef) →
    (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
    (∀ n i, MemLp (A n i) 4 ((volume : Measure E4).restrict K₀)) →
    (∀ k x, x ∈ U ∩ D k ⁻¹' U → ∀ i j : Fin 4,
      g (D k x) i j = ∑ p : Fin 4, ∑ q : Fin 4, Rot k i p * g x p q * Rot k j q) →
    (∀ n (k : ℤ) i, A n i =ᵐ[((volume : Measure E4).restrict U)] fun x =>
      ∑ j : Fin 4, Rot k j i • actualAd (integerLift ν ell k)⁻¹ (A n j (D k x))) →
    (∀ n, (∫ x in K₀, raw n x) ≤ E) →
    ∃ (N : ℕ) (σ : ℕ → ℕ) (roundEnergy : Fin N → ℝ) (axis : Fin N → Bool)
      (center : Fin N → ℕ → E4) (radius : Fin N → ℕ → ℝ) (bad : Fin N → Finset E4)
      (L : ℕ) (physical : Fin L → Fin N) (rep : Fin N → Fin L)
      (upCenter : Fin L → ℕ → E4) (upRadius : Fin L → ℕ → ℝ)
      (deckIndex : DeckGroup ν → Fin L ≃ Fin L)
      (fOld : Fin N → E4 → ℝ) (qOld : Fin N → ℕ → E4 → ℝ)
      (moveOld : Fin L → DeckGroup ν),
      let G : NativeAction ν := fun γ => spatialRotationIso (finiteDeckCircle ν γ)
      NativePuncturedAtlasFamily.{v} density sourceIndex N σ roundEnergy axis center radius bad ∧
      FixedActualPuncturedOrbitLiftRows ν x₀ N L axis center radius physical rep upCenter upRadius deckIndex ∧
      OriginalSharpRowsOnThisFixedNativeLift.{v} ν E U raw density sourceIndex σ N L
        roundEnergy axis center radius bad physical rep upCenter upRadius deckIndex ∧
      (∀ (M : ℕ) (τ : ℕ → ℕ) (otherEnergy : Fin M → ℝ) (otherAxis : Fin M → Bool)
        (otherCenter : Fin M → ℕ → E4) (otherRadius : Fin M → ℕ → ℝ) (otherBad : Fin M → Finset E4),
        NativePuncturedAtlasFamily.{v} density sourceIndex M τ otherEnergy otherAxis otherCenter otherRadius otherBad →
        ActualPuncturedAtlasOrbits ν x₀ M otherAxis otherCenter otherRadius → M ≤ N) ∧
      EveryFurtherOriginalCandidateHasCommonCapture.{v} ν L x₀ U raw density sourceIndex σ upCenter upRadius ∧
      (∀ i, NativeRoundPuncturedRead.{v} density sourceIndex σ (center i) (radius i)
         (roundEnergy i) (bad i) (fOld i) (qOld i)) ∧
      (∀ i : Fin L, deckIndex (moveOld i) (rep (physical i)) = i) ∧
      ∀ (ρ : ℕ → ℕ), StrictMono ρ →
        ∀ (eNew : ℝ) (aNew : Bool) (cNew : ℕ → E4) (rNew : ℕ → ℝ) (newBad : Finset E4)
          (V' : ℕ) (newPhysical : Fin V' → Fin 1) (newRep : Fin 1 → Fin V')
          (newUpCenter : Fin V' → ℕ → E4) (newUpRadius : Fin V' → ℕ → ℝ)
          (newDeckIndex : DeckGroup ν → Fin V' ≃ Fin V'),
        NativePuncturedAtlasFamily.{v} density sourceIndex 1 (σ ∘ ρ)
          (fun _ => eNew) (fun _ => aNew) (fun _ => cNew) (fun _ => rNew) (fun _ => newBad) →
        FixedActualPuncturedOrbitLiftRows ν x₀ 1 V' (fun _ => aNew) (fun _ => cNew) (fun _ => rNew)
          newPhysical newRep newUpCenter newUpRadius newDeckIndex →
        ∃ (fNew : E4 → ℝ) (qNew : ℕ → E4 → ℝ) (moveNew : Fin V' → DeckGroup ν),
          NativeRoundPuncturedRead.{v} density sourceIndex (σ ∘ ρ) cNew rNew eNew newBad fNew qNew ∧
          (∀ j, newDeckIndex (moveNew j) (newRep (newPhysical j)) = j) ∧
          (∀ j : Fin V', ∃ (i : Fin L) (τ : ℕ → ℕ) (z₀ : E4) (r₀ : ℝ),
            let z := fun n => (upRadius i (ρ (τ n)))⁻¹ •
              (newUpCenter j (τ n) - upCenter i (ρ (τ n)))
            let r := fun n => newUpRadius j (τ n) / upRadius i (ρ (τ n))
            let T := fun n (x : E4) => z n + r n • x
            let T₀ := fun (x : E4) => z₀ + r₀ • x
            let ψ₀ := fun n (x : E4) => upCenter i (ρ (τ n)) + upRadius i (ρ (τ n)) • x
            let ψ₁ := fun n (x : E4) => newUpCenter j (τ n) + newUpRadius j (τ n) • x
            let u := fun n x => (upRadius i (ρ (τ n)))^4 *
              density (sourceIndex (σ (ρ (τ n)))) (ψ₀ n x)
            let w := fun n x => (newUpRadius j (τ n))^4 *
              density (sourceIndex (σ (ρ (τ n)))) (ψ₁ n x)
            let f := fun x => fOld (physical i) ((G (moveOld i)).symm x)
            let gNew := fun x => fNew ((G (moveNew j)).symm x)
            let oldHoles := (bad (physical i)).image (G (moveOld i))
            let newHoles := newBad.image (G (moveNew j))
            StrictMono τ ∧ 0 < r₀ ∧ Tendsto z atTop (𝓝 z₀) ∧ Tendsto r atTop (𝓝 r₀) ∧
            (∀ R ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) R,
                dist (T n x) (T₀ x) < ε) ∧
            (∀ n x, ψ₁ n x = ψ₀ n (T n x) ∧ w n x = (r n)^4 * u n (T n x)) ∧
            (∀ R : ℝ, ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) R,
              ψ₁ n x ∈ U ∧ ψ₀ n (T n x) ∈ U ∧
              (newUpRadius j (τ n))^4 * raw (sourceIndex (σ (ρ (τ n)))) (ψ₁ n x) =
                (r n)^4 * ((upRadius i (ρ (τ n)))^4 *
                  raw (sourceIndex (σ (ρ (τ n)))) (ψ₀ n (T n x)))) ∧
            OffFiniteNativeMassConvergence oldHoles u f ∧
            OffFiniteNativeMassConvergence newHoles w gNew ∧
            (∀ K : Set E4, IsCompact K → Disjoint K ((newHoles : Set E4) ∪ T₀ ⁻¹' (oldHoles : Set E4)) →
              (∫ x in K, gNew x) = ∫ y in T₀ '' K, f y) ∧
            gNew =ᵐ[(volume : Measure E4)] (fun x => r₀^4 * f (T₀ x)) ∧
            (∫ x, gNew x ∂(volume : Measure E4)) = (∫ y, f y ∂(volume : Measure E4)) ∧
            eNew = roundEnergy (physical i) ∧
            ActualOriginalCapturedAtomicDefect E (fun n => raw (sourceIndex (σ (ρ (τ n))))) U
              (fun n => upCenter i (ρ (τ n))) (fun n => newUpCenter j (τ n))
              (fun n => upRadius i (ρ (τ n))) (fun n => newUpRadius j (τ n))
              z r z₀ r₀ u w f gNew oldHoles newHoles) ∧
          let j := newRep 0
          ∃ (i : Fin L) (τ : ℕ → ℕ) (z₀ : E4) (r₀ : ℝ)
            (F : Fin V' ≃ {k : Fin L // physical k = physical i}),
            let z := fun n => (upRadius i (ρ (τ n)))⁻¹ •
              (newUpCenter j (τ n) - upCenter i (ρ (τ n)))
            let r := fun n => newUpRadius j (τ n) / upRadius i (ρ (τ n))
            let ψ₀ := fun n (p : E4) => upCenter i (ρ (τ n)) + upRadius i (ρ (τ n)) • p
            let ψ₁ := fun n (p : E4) => newUpCenter j (τ n) + newUpRadius j (τ n) • p
            let stage := fun n => sourceIndex (σ (ρ (τ n)))
            let u := fun n p => (upRadius i (ρ (τ n)))^4 * density (stage n) (ψ₀ n p)
            let w := fun n p => (newUpRadius j (τ n))^4 * density (stage n) (ψ₁ n p)
            let f := fun p => fOld (physical i) ((G (moveOld i)).symm p)
            let gNew := fun p => fNew ((G (moveNew j)).symm p)
            let oldHoles := (bad (physical i)).image (G (moveOld i))
            let newHoles := newBad.image (G (moveNew j))
            StrictMono τ ∧ 0 < r₀ ∧ Tendsto z atTop (𝓝 z₀) ∧ Tendsto r atTop (𝓝 r₀) ∧
            (F j).1 = i ∧
            (∀ k γ, (F (newDeckIndex γ k)).1 = deckIndex γ (F k).1) ∧
            (∀ k, ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in atTop, ActualNativeComparability C
              (upCenter (F k).1 (ρ (τ n))) (newUpCenter k (τ n))
              (upRadius (F k).1 (ρ (τ n))) (newUpRadius k (τ n))) ∧
            (∀ k h, (∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in atTop, ActualNativeComparability C
              (upCenter h (ρ (τ n))) (newUpCenter k (τ n))
              (upRadius h (ρ (τ n))) (newUpRadius k (τ n))) → h = (F k).1) ∧
            V' = (if aNew then 1 else ν) ∧
            V' = (if axis (physical i) then 1 else ν) ∧
            (∀ k, Tendsto (fun n => newUpRadius k (τ n) / upRadius (F k).1 (ρ (τ n))) atTop (𝓝 r₀) ∧
              Tendsto (fun n => (upRadius (F k).1 (ρ (τ n)))⁻¹ •
                (newUpCenter k (τ n)-upCenter (F k).1 (ρ (τ n)))) atTop (𝓝 (G (moveNew k) z₀))) ∧
            eNew = roundEnergy (physical i) ∧
            SameOriginalB2814PacketWithItsCoreExteriorRecovery ν V' E x₀ G U eNew
              (raw ∘ stage) (density ∘ stage) (upCenter i ∘ ρ ∘ τ) (fun k => newUpCenter k ∘ τ)
              (upRadius i ∘ ρ ∘ τ) (newUpRadius j ∘ τ) j moveNew newDeckIndex
              z r z₀ r₀ u w f gNew oldHoles newHoles


private theorem actual_real_univ_is_its_native_diffuse_and_positive_atom_sum
    (L : FiniteMeasure E4) (holes P : Finset E4) (f : E4 → ℝ)
    (hf : Integrable f (volume : Measure E4)) (hNon : ∀ x, 0 ≤ f x)
    (hDef : (L : Measure E4) = (volume : Measure E4).withDensity (fun p => ENNReal.ofReal (f p)) +
      Measure.sum (fun p : (holes : Set E4) => ((L : Measure E4) {p.1}) • Measure.dirac p.1))
    (hSub : P ⊆ holes) (hPositive : ∀ p, p ∈ P ↔ 0 < (L : Measure E4) {p}) :
    ((L : Measure E4) univ).toReal = (∫ p, f p) +
      ∑ p ∈ P, ((L : Measure E4) {p}).toReal := by
  classical
  let μ : Measure E4 := L
  let atoms := Measure.sum (fun p : (holes : Set E4) => μ {p.1} • Measure.dirac p.1)
  have hAtom : atoms univ = ∑ p ∈ holes, μ {p} := by
    have ht : atoms univ = ∑' p : (holes : Set E4), μ {p.1} := by
      change (Measure.sum (fun p : (holes : Set E4) => μ {p.1} • Measure.dirac p.1)) univ = _
      rw [Measure.sum_apply _ MeasurableSet.univ]
      apply tsum_congr
      intro p
      simp [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, smul_eq_mul]
    rw [ht,tsum_fintype]
    refine Finset.sum_bij (fun (q : (holes : Set E4)) _ => q.1)
      (fun q _ => q.2) ?_ ?_ ?_
    · intro p _ q _ he
      exact Subtype.ext he
    · intro q hq
      exact ⟨⟨q,hq⟩,Finset.mem_univ _,rfl⟩
    · intro q _
      rfl
  have hMass : μ univ = ENNReal.ofReal (∫ p, f p) + ∑ p ∈ holes, μ {p} := by
    change μ = (nativeFiniteDensity f hf (Eventually.of_forall hNon) : Measure E4) + atoms at hDef
    nth_rw 1 [hDef]
    rw [Measure.add_apply, nativeFiniteDensity_measure f hf (Eventually.of_forall hNon) _ MeasurableSet.univ,
      setIntegral_univ, hAtom]
  have hDrop : (∑ p ∈ holes, μ {p}) = ∑ p ∈ P, μ {p} := by
    symm
    apply Finset.sum_subset hSub
    intro p _ hp
    exact le_antisymm (le_of_not_gt (fun h => hp ((hPositive p).mpr h))) bot_le
  have hFin : (∑ p ∈ P, μ {p}) ≠ ⊤ := by
    exact ENNReal.sum_ne_top.mpr (fun p _ => measure_ne_top μ {p})
  change (μ univ).toReal = _
  rw [hMass,hDrop,ENNReal.toReal_add ENNReal.ofReal_ne_top hFin,
    ENNReal.toReal_ofReal (integral_nonneg hNon), ENNReal.toReal_sum (fun p _ => measure_ne_top μ {p})]

private theorem original_one_matched_chart_mass_fixes_its_equal_finite_pole
    (T : E4 ≃ₜ E4) (S₀ S₁ : FiniteMeasure S4) (L₀ L₁ : FiniteMeasure E4)
    (hTotal : S₀.mass = S₁.mass)
    (hSplit₀ : (S₀ : Measure S4) univ = (L₀ : Measure E4) univ + (S₀ : Measure S4) {omittedRoundPoint})
    (hSplit₁ : (S₁ : Measure S4) univ = (L₁ : Measure E4) univ + (S₁ : Measure S4) {omittedRoundPoint})
    (hMap : (L₁ : Measure E4) = (L₀ : Measure E4).map T.symm) :
    (S₀ : Measure S4) {omittedRoundPoint} = (S₁ : Measure S4) {omittedRoundPoint} := by
  have hChartTotals : (L₀ : Measure E4) univ = (L₁ : Measure E4) univ := by
    rw [hMap, Measure.map_apply T.symm.continuous.measurable MeasurableSet.univ, preimage_univ]
  have hSphereTotals : (S₀ : Measure S4) univ = (S₁ : Measure S4) univ := by
    rw [← FiniteMeasure.ennreal_mass, ← FiniteMeasure.ennreal_mass, hTotal]
  have hPlus : (L₀ : Measure E4) univ + (S₀ : Measure S4) {omittedRoundPoint} =
      (L₀ : Measure E4) univ + (S₁ : Measure S4) {omittedRoundPoint} :=
    hSplit₀.symm.trans (hSphereTotals.trans (hSplit₁.trans
      (congrArg (fun q => q + (S₁ : Measure S4) {omittedRoundPoint}) hChartTotals.symm)))
  exact le_antisymm
    ((ENNReal.add_le_add_iff_left (measure_ne_top (L₀ : Measure E4) univ)).mp hPlus.le)
    ((ENNReal.add_le_add_iff_left (measure_ne_top (L₀ : Measure E4) univ)).mp hPlus.ge)

private theorem original_native_positive_atoms_transport_full_sum
    (T : E4 ≃ₜ E4) (L₀ L₁ : FiniteMeasure E4) (P : Finset E4)
    (hP : ∀ p, p ∈ P ↔ 0 < (L₁ : Measure E4) {p})
    (hAtom : ∀ p : E4, (L₁ : Measure E4) {p} = (L₀ : Measure E4) {T p}) :
    (∀ p : E4, p ∈ P.image T ↔ 0 < (L₀ : Measure E4) {p}) ∧
    (∑ p ∈ P.image T, ((L₀ : Measure E4) {p}).toReal) = ∑ p ∈ P, ((L₁ : Measure E4) {p}).toReal := by
  classical
  constructor
  · intro p
    constructor
    · intro hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      rw [← hAtom q]
      exact (hP q).mp hq
    · intro hp
      refine Finset.mem_image.mpr ⟨T.symm p, (hP _).mpr ?_, T.apply_symm_apply p⟩
      simpa only [hAtom, T.apply_symm_apply] using hp
  · rw [Finset.sum_image (fun a _ b _ h => T.injective h)]
    exact Finset.sum_congr rfl (fun p _ => congrArg ENNReal.toReal (hAtom p).symm)

private theorem the_one_original_anchored_weak_pair_recovers_its_actual_physical_core_and_escape
    (M : ℝ) (x₀ : E4) (U : Set E4) (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (raw cutoff : ℕ → E4 → ℝ)
    (hCut : ∀ n, Integrable (cutoff n) (volume : Measure E4))
    (hNon : ∀ n x, 0 ≤ cutoff n x)
    (hRawEq : ∀ n ⦃x⦄, x ∈ U → cutoff n x = raw n x)
    (c₀ c₁ : ℕ → E4) (s₀ s₁ : ℕ → ℝ)
    (h₀ : ∀ n, 0 < s₀ n) (h₁ : ∀ n, 0 < s₁ n)
    (hc : Tendsto c₁ atTop (𝓝 x₀)) (hs : Tendsto s₁ atTop (𝓝 0))
    (z₀ : E4) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (m₀ m₁ : ℕ → FiniteMeasure E4) (κ : ℕ → ℕ) (hκ : StrictMono κ)
    (S₀ S₁ : FiniteMeasure S4) (L₀ L₁ : FiniteMeasure E4)
    (hWeak₁ : Tendsto (fun n => (m₁ (κ n)).map chartZero) atTop (𝓝 S₁))
    (hSame : S₀.mass = S₁.mass)
    (hRead₀ : L₀ = nativeFiniteRead S₀) (hRead₁ : L₁ = nativeFiniteRead S₁)
    (hPole₀ : (S₀ : Measure S4) univ = (L₀ : Measure E4) univ + (S₀ : Measure S4) {omittedRoundPoint})
    (hPole₁ : (S₁ : Measure S4) univ = (L₁ : Measure E4) univ + (S₁ : Measure S4) {omittedRoundPoint})
    (hLocal₁ : NativeLocalMassBounds (m₁ ∘ κ) L₁)
    (hMap : (L₁ : Measure E4) = (L₀ : Measure E4).map (fun x => r₀⁻¹ • (x-z₀)))
    (hStage : ∀ n, (m₀ n : Measure E4) = (volume : Measure E4).withDensity
        (fun x => ENNReal.ofReal ((s₀ n)^4 * cutoff n (c₀ n + s₀ n • x))) ∧
      (m₁ n : Measure E4) = (volume : Measure E4).withDensity
        (fun x => ENNReal.ofReal ((s₁ n)^4 * cutoff n (c₁ n + s₁ n • x))))
    (P : Finset E4) (ι : ℕ → ℕ) (hι : StrictMono ι)
    (d : ℕ → ℝ) (hd : ∀ n, 0 < d n ∧ d n ≤ 1)
    (hP : ∀ p, p ∈ P ↔ 0 < (L₁ : Measure E4) {p})
    (hAtom : ∀ p : E4, (L₁ : Measure E4) {p} = (L₀ : Measure E4) {z₀+r₀ • p})
    (hCore₀ : ((L₀ : Measure E4) univ).toReal = M +
      ∑ p ∈ P, ((L₀ : Measure E4) {z₀+r₀ • p}).toReal)
    (hCore₁ : ((L₁ : Measure E4) univ).toReal = M + ∑ p ∈ P, ((L₁ : Measure E4) {p}).toReal) :
    NativeMatchedCoreAndExteriorRecovery M x₀ U raw cutoff c₀ c₁ s₀ s₁
      (fun n => (s₀ n)⁻¹ • (c₁ n-c₀ n)) (fun n => s₁ n / s₀ n)
      z₀ r₀ m₀ m₁ κ S₀ S₁ L₀ L₁ P ι d := by
  classical
  let T₀ := actualNativeMatchingAffine z₀ r₀ hr₀
  let Tbar := actualCompactifiedNativeAffine T₀
  have hpole :=
    original_one_matched_chart_mass_fixes_its_equal_finite_pole T₀ S₀ S₁ L₀ L₁ hSame hPole₀ hPole₁ hMap
  have hMap' : (L₁ : Measure E4) = (L₀ : Measure E4).map T₀.symm := hMap
  have hMapNative : (nativeFiniteRead S₁ : Measure E4) = (nativeFiniteRead S₀ : Measure E4).map T₀.symm := by
    rw [← hRead₀, ← hRead₁]
    exact hMap'
  have hPush : Measure.map Tbar (S₁ : Measure S4) = (S₀ : Measure S4) :=
    actualCompactifiedNativeAffine_transports_the_full_round_measure T₀ S₀ S₁ hMapNative hpole.symm
  have hAtomRows := original_native_positive_atoms_transport_full_sum T₀ L₀ L₁ P hP hAtom
  have hAtomSum : (∑ p ∈ P, ((L₀ : Measure E4) {T₀ p}).toReal) =
      ∑ p ∈ P, ((L₁ : Measure E4) {p}).toReal :=
    Finset.sum_congr rfl (fun p _ => congrArg ENNReal.toReal (hAtom p).symm)
  have hS₀Real : ((S₀ : Measure S4) univ).toReal = M +
      (∑ p ∈ P, ((L₀ : Measure E4) {z₀+r₀ • p}).toReal) + ((S₁ : Measure S4) {omittedRoundPoint}).toReal := by
    rw [hPole₀, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hCore₀, hpole]
  have hS₁Real : ((S₁ : Measure S4) univ).toReal = M +
      (∑ p ∈ P, ((L₁ : Measure E4) {p}).toReal) + ((S₁ : Measure S4) {omittedRoundPoint}).toReal := by
    rw [hPole₁, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hCore₁]
  refine ⟨Tbar, actualCompactifiedNativeAffine_finite T₀, actualCompactifiedNativeAffine_pole T₀,
    hPush,hpole,hAtomRows.1,hAtomSum,hCore₀,hCore₁,hS₀Real,hS₁Real,?_⟩
  let a₀ := κ ∘ ι
  let Rbase : ℝ := ∑ p ∈ P, (‖p‖+1)
  have hRbase : 0 ≤ Rbase := Finset.sum_nonneg (fun p _ => by positivity)
  have hPNorm (p : E4) (hp : p ∈ P) : ‖p‖ + 1 ≤ Rbase :=
    Finset.single_le_sum (f := fun p : E4 => ‖p‖+1) (fun p _ => by positivity) hp
  let Good := fun k R n =>
    Metric.closedBall (c₁ (a₀ n)) (s₁ (a₀ n)* R) ⊆ U ∧
      s₁ (a₀ n)*R < τbuffer 1 k
  have hCenter₀ : Tendsto (c₁ ∘ a₀) atTop (𝓝 x₀) :=
    hc.comp ((hκ.comp hι).tendsto_atTop)
  have hScale₀ : Tendsto (s₁ ∘ a₀) atTop (𝓝 0) :=
    hs.comp ((hκ.comp hι).tendsto_atTop)
  have hGood (k : ℕ) (R : ℝ) (hR : 0 < R) : ∀ᶠ n in atTop, Good k R n := by
    obtain ⟨u,hu,hinside⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
    have hWin := shrinking_affine_image_is_eventually_in_each_original_ball
      (c₁ ∘ a₀) (s₁ ∘ a₀) x₀ R u hCenter₀ hScale₀ hu
    have hScaleR : Tendsto (fun n => s₁ (a₀ n)*R) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, zero_mul] using (hScale₀.mul
        (tendsto_const_nhds (x := R) : Tendsto (fun _ : ℕ => R) atTop (𝓝 R)))
    filter_upwards [hWin, hScaleR.eventually_lt_const (τbuffer_le zero_lt_one k).1] with n hn hnr
    refine ⟨?_,hnr⟩
    have hEq : (fun x : E4 => c₁ (a₀ n) + s₁ (a₀ n) • x) '' Metric.closedBall 0 R =
        Metric.closedBall (c₁ (a₀ n)) (s₁ (a₀ n)*R) := by
      simpa only [smul_zero, add_zero] using affine_actual_closedBall_image (c₁ (a₀ n)) (0 : E4) (h₁ (a₀ n))
    rw [← hEq]
    exact hn.trans hinside
  obtain ⟨R,sel,hRmono,hRinf,hSel,hRinterval,hNull,hGoodDiag,hMassDiag⟩ :=
    one_actual_native_enlarging_ball_diagonal_after_the_same_atomic_subsequence
      (m₁ ∘ κ) L₁ hLocal₁ ι hι Rbase hRbase Good hGood
  let a := fun k => κ (ι (sel k))
  let rad := fun k => s₁ (a k)*R k
  let body := fun k => Metric.closedBall (c₁ (a k)) (rad k)
  let W := fun k => Metric.closedBall (0:E4) (R k)
  let TV := fun k (p : E4) =>
    (s₀ (a k))⁻¹ • (c₁ (a k)-c₀ (a k)) + (s₁ (a k)/s₀ (a k)) • p
  have hRpos (k : ℕ) : 0 < R k := by
    have hh : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
    linarith [(hRinterval k).1]
  have hBodyIn (k : ℕ) : body k ⊆ U := (hGoodDiag k).1
  have hRadPos (k : ℕ) : 0 < rad k := mul_pos (h₁ (a k)) (hRpos k)
  have hRadius : Tendsto rad atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (τbuffer_tendsto 1)
      (fun k => (hRadPos k).le) (fun k => (hGoodDiag k).2.le)
  have hCenter : Tendsto (fun k => c₁ (a k)) atTop (𝓝 x₀) := hCenter₀.comp hSel.tendsto_atTop
  have hBaseIn (k : ℕ) :
      (⋃ p ∈ P, Metric.closedBall (c₁ (a k)+s₁ (a k) • p) (s₁ (a k)*d (sel k))) ⊆ body k := by
    intro x hx
    simp only [mem_iUnion] at hx
    obtain ⟨p,hp,hxp⟩ := hx
    have hDistA : dist x (c₁ (a k)+s₁ (a k) • p) ≤ s₁ (a k)*d (sel k) :=
      Metric.mem_closedBall.mp hxp
    have hDistB : dist (c₁ (a k)+s₁ (a k) • p) (c₁ (a k)) = s₁ (a k)*‖p‖ := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (h₁ (a k))]
    apply Metric.mem_closedBall.mpr
    calc
      dist x (c₁ (a k)) ≤ dist x (c₁ (a k)+s₁ (a k) • p) +
          dist (c₁ (a k)+s₁ (a k) • p) (c₁ (a k)) := dist_triangle _ _ _
      _ ≤ s₁ (a k) * d (sel k) + s₁ (a k)*‖p‖ := add_le_add hDistA hDistB.le
      _ = s₁ (a k) * (‖p‖ + d (sel k)) := by ring
      _ ≤ s₁ (a k) * R k := by
        have hTiny : ‖p‖ + d (sel k) ≤ ‖p‖ + 1 := by
          linarith only [(hd (sel k)).2]
        have hBig : Rbase ≤ R k := by
          have hcast : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have hint : Rbase + (k : ℝ) + 1 < R k := (hRinterval k).1
          linarith only [hcast, hint]
        exact mul_le_mul_of_nonneg_left (hTiny.trans ((hPNorm p hp).trans hBig)) (h₁ (a k)).le
  have hOldNull (k : ℕ) :
      (L₀ : Measure E4) (T₀ '' Metric.sphere (0 : E4) (R k)) = 0 := by
    have h := hNull k
    have hM : (L₁ : Measure E4) = (L₀ : Measure E4).map T₀.symm := hMap
    rwa [hM, Measure.map_apply T₀.symm.continuous.measurable Metric.isClosed_sphere.measurableSet,
      ← T₀.image_eq_preimage_symm] at h
  have hStageReads (k : ℕ) :=
    original_native_read_same_physical_masks (cutoff (a k)) (hCut (a k)) (hNon (a k))
      (m₀ (a k)) (m₁ (a k)) (c₀ (a k)) (c₁ (a k)) (s₀ (a k)) (s₁ (a k))
      (h₀ (a k)) (h₁ (a k)) (hStage (a k)).1 (hStage (a k)).2 (R k)
  have hRaw (k : ℕ) : (∫ x in body k, cutoff (a k) x) = ∫ x in body k, raw (a k) x :=
    setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet
      (fun x hx => hRawEq (a k) (hBodyIn k hx))
  have hReads (k : ℕ) :
      (fun x : E4 => c₁ (a k)+s₁ (a k) • x) '' W k = body k ∧
      (fun x : E4 => c₀ (a k)+s₀ (a k) • x) '' (TV k '' W k) = body k ∧
      (fun x : E4 => c₁ (a k)+s₁ (a k) • x) '' (W k)ᶜ = (body k)ᶜ ∧
      (fun x : E4 => c₀ (a k)+s₀ (a k) • x) '' (TV k '' W k)ᶜ = (body k)ᶜ ∧
      (m₀ (a k) : Measure E4) (TV k '' W k) = (m₁ (a k) : Measure E4) (W k) ∧
      (m₀ (a k) : Measure E4) (TV k '' W k)ᶜ = (m₁ (a k) : Measure E4) (W k)ᶜ ∧
      ((m₁ (a k) : Measure E4) (W k)).toReal = ∫ x in body k, raw (a k) x ∧
      ((m₁ (a k) : Measure E4) (W k)ᶜ).toReal = ∫ x in (body k)ᶜ, cutoff (a k) x := by
    obtain ⟨hI₁,hI₀,hE₁,hE₀,hmI,hmE,hRealI,hRealE,_⟩ := hStageReads k
    exact ⟨hI₁,hI₀,hE₁,hE₀,hmI,hmE,hRealI.trans (hRaw k),hRealE⟩
  have hMainCore : Tendsto (fun k => ∫ x in body k, raw (a k) x) atTop
      (𝓝 (M + ∑ p ∈ P, ((L₁ : Measure E4) {p}).toReal)) := by
    rw [← hCore₁]
    exact hMassDiag.congr (fun k => (hReads k).2.2.2.2.2.2.1)
  have hSphereMassRead :
      Tendsto (fun n => ((m₁ (κ n)).map chartZero : Measure S4) univ)
        atTop (𝓝 ((S₁ : Measure S4) univ)) := by
    simpa only [Function.comp_def, FiniteMeasure.ennreal_mass] using
      ((ENNReal.continuous_coe.tendsto S₁.mass).comp hWeak₁.mass)
  have hChartStageMass :
      Tendsto (fun n => (m₁ (κ n) : Measure E4) univ) atTop (𝓝 ((S₁ : Measure S4) univ)) :=
    hSphereMassRead.congr (fun n => by
      rw [((m₁ (κ n)).map_apply' chartZeroMeasurableEmbedding.measurable.aemeasurable
        MeasurableSet.univ), preimage_univ])
  have hRealTotal :=
    ((ENNReal.continuousAt_toReal (measure_ne_top (S₁ : Measure S4) univ)).tendsto.comp hChartStageMass).comp
      ((hι.comp hSel).tendsto_atTop)
  have hCutoffTotal : Tendsto (fun k => ∫ x, cutoff (a k) x)
      atTop (𝓝 (((S₁ : Measure S4) univ).toReal)) :=
    hRealTotal.congr (fun k => (hStageReads k).2.2.2.2.2.2.2.2)
  have hOutside : Tendsto (fun k => ∫ x in (body k)ᶜ, cutoff (a k) x) atTop
      (𝓝 (((S₁ : Measure S4) {omittedRoundPoint}).toReal)) := by
    have hSubtract := hCutoffTotal.sub hMainCore
    rw [hS₁Real, add_sub_cancel_left] at hSubtract
    refine hSubtract.congr ?_
    intro k
    have hs := integral_add_compl (μ := (volume : Measure E4))
      (Metric.isClosed_closedBall.measurableSet : MeasurableSet (body k)) (hCut (a k))
    rw [hRaw k] at hs
    linarith
  exact ⟨R,sel,hRmono,hRinf,hSel,(fun k => ⟨hRpos k,hNull k,hOldNull k⟩),
    (fun k => ⟨hRadPos k,hBodyIn k,hBaseIn k⟩),hRadius,hCenter,hReads,hMainCore,hOutside,hCutoffTotal⟩

open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113.OriginalPuncturedNativeAtlasesAttainTheirActualSharpMaximum.PunctureSupport
open KnotHolonomy.ProofExecution20261113.OriginalMaximalNativeCyclicAtlasHasItsActualFullLiftEnergy.TransportSupport
open KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeAtomicOrbitHasItsActualSectorBudget

private theorem original_native_rotated_punctured_round_mass
    (density : ℕ → E4 → ℝ) (sourceIndex σ : ℕ → ℕ) (c : ℕ → E4) (s : ℕ → ℝ)
    (M : ℝ) (bad : Finset E4) (f : E4 → ℝ) (q : ℕ → E4 → ℝ)
    (G : E4 ≃ₗᵢ[ℝ] E4) (h : NativeRoundPuncturedRead.{v} density sourceIndex σ c s M bad f q) :
    Integrable (fun x => f (G.symm x)) (volume : Measure E4) ∧
    (∀ x, 0 ≤ f (G.symm x)) ∧ (∫ x, f (G.symm x)) = M := by
  obtain ⟨_,_,_,_,energyUp,b,hInt,_,_,hPull,hf,hNon,_,_,_,_,hTotal⟩ := h
  have hRead : (∫ x, f x) = M :=
    (the_same_punctured_profile_retains_its_actual_total_round_energy energyUp hInt b f hPull).trans hTotal.symm
  exact ⟨G.symm.measurePreserving.integrable_comp_of_integrable hf,
    (fun x => hNon _),
    (original_rotated_profile_keeps_its_exact_integral_and_ball_difference G (q 0) f 1).1.trans hRead⟩

set_option maxHeartbeats 24000000 in
theorem the_same_captured_native_weak_pair_recovers_its_actual_round_core_and_escape :
    ExpectedWholeB2820OriginalCapturedNativeCoreExterior.{v} := by
  classical
  intro ν ell hνinst E x₀ K₀ O U θ g A J sourceIndex raw density D Rot
    hν hE hK hO hU hx₀ hUO hOK hθ hθRange hθOne hMetric hMetricPos hRows hA hGMetric hGA hBudget
  have first :=
    @the_same_captured_native_atom_orbit_has_its_actual_equivariant_fibre_and_sector_budget.{v}
      ν ell hνinst E x₀ K₀ O U θ g A J sourceIndex
      hν hE hK hO hU hx₀ hUO hOK hθ hθRange hθOne hMetric hMetricPos hRows hA hGMetric hGA hBudget
  obtain ⟨N,σ,energy,axis,center,radius,bad,L,physical,rep,upCenter,upRadius,deckIndex,
    fOld,qOld,moveOld,hFam,hLift,hSharp,hMax,hCapture,hOldProfile,hOldMove,hFurther⟩ := first
  let G : NativeAction ν := fun γ => spatialRotationIso (finiteDeckCircle ν γ)
  have hCut n := the_actual_native_curvature_cutoff_keeps_its_own_energy K₀ U θ g (A n) (J n)
    hK (hUO.trans hOK) hθ hθRange hθOne hMetric hMetricPos (hA n) (hRows n).2.1
  refine ⟨N,σ,energy,axis,center,radius,bad,L,physical,rep,upCenter,upRadius,deckIndex,
    fOld,qOld,moveOld,hFam,hLift,hSharp,hMax,hCapture,hOldProfile,hOldMove,?_⟩
  intro ρ hρ eNew aNew cNew rNew newBad V' newPhysical newRep
    newUpCenter newUpRadius newDeckIndex hCandidate hNewLift
  obtain ⟨fNew,qNew,moveNew,hNewProfile,hNewMove,hMatch,hAnchored⟩ :=
    hFurther ρ hρ eNew aNew cNew rNew newBad V' newPhysical newRep
      newUpCenter newUpRadius newDeckIndex hCandidate hNewLift
  refine ⟨fNew,qNew,moveNew,hNewProfile,hNewMove,hMatch,?_⟩
  let j := newRep 0
  obtain ⟨i,τ,z₀,r₀,F,hτ,hR₀,hz,hr,hAnchor,hEquiv,hCmp,hUnique,hNV,hOV,hAll,hEnergy,hPair⟩ :=
    hAnchored
  refine ⟨i,τ,z₀,r₀,F,hτ,hR₀,hz,hr,hAnchor,hEquiv,hCmp,hUnique,hNV,hOV,hAll,hEnergy,?_⟩
  let stage := fun n => sourceIndex (σ (ρ (τ n)))
  let c₀ := upCenter i ∘ ρ ∘ τ
  let s₀ := upRadius i ∘ ρ ∘ τ
  let c₁ := newUpCenter j ∘ τ
  let s₁ := newUpRadius j ∘ τ
  let T₀ := fun p : E4 => z₀+r₀ • p
  let f := fun p => fOld (physical i) ((G (moveOld i)).symm p)
  let e := fun p => fNew ((G (moveNew j)).symm p)
  let oldHoles := (bad (physical i)).image (G (moveOld i))
  let newHoles := newBad.image (G (moveNew j))
  have h₀ (n : ℕ) : 0 < s₀ n := hLift.2.2.2.1 i (ρ (τ n))
  have h₁ (n : ℕ) : 0 < s₁ n := hNewLift.2.2.2.1 j (τ n)
  have hc : Tendsto c₁ atTop (𝓝 x₀) := (hNewLift.2.2.2.2.1 j).1.comp hτ.tendsto_atTop
  have hs : Tendsto s₁ atTop (𝓝 0) := (hNewLift.2.2.2.2.1 j).2.comp hτ.tendsto_atTop
  obtain ⟨m₀,m₁,κ,S₀,S₁,L₀,L₁,hκ,hStage,hM,hWeak₀,hWeak₁,hS,hSBound,hRead₀,hRead₁,
    hPole₀,hPole₁,hLoc₀,hLoc₁,hDF₀,hDF₁,hAtoms,hMap,hWindows,hSector⟩ := hPair
  obtain ⟨P,hP,hPStable,hAtomSame,ι,d,hι,hd,hPhys,hSize,hImg,hUnion,hSat,hIn,
    hSmall,hWinMeas,hWinEd,hBaseLim,hUpLim,hSectorLim,hOldSum,hUB,hLB⟩ := hSector
  have hFil₁ : P ⊆ newHoles := fun p hp => ((hAtoms p).2.2 ((hP p).mp hp)).1
  have hFil₀ : P.image T₀ ⊆ oldHoles := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact ((hAtoms q).2.2 ((hP q).mp hq)).2
  have hAtomsExact (p : E4) : (L₁ : Measure E4) {p} = (L₀ : Measure E4) {T₀ p} :=
    (hAtoms p).2.1
  have hRealMap := original_native_positive_atoms_transport_full_sum
    (actualNativeMatchingAffine z₀ r₀ hR₀) L₀ L₁ P hP hAtomsExact
  have hP₀ : ∀ p, p ∈ P.image T₀ ↔ 0 < (L₀ : Measure E4) {p} := hRealMap.1
  obtain ⟨hi₀,hn₀,hRound₀⟩ :=
    original_native_rotated_punctured_round_mass density sourceIndex σ (center (physical i))
      (radius (physical i)) (energy (physical i)) (bad (physical i)) (fOld (physical i))
      (qOld (physical i)) (G (moveOld i)) (hOldProfile (physical i))
  obtain ⟨hi₁,hn₁,hRound₁⟩ :=
    original_native_rotated_punctured_round_mass density sourceIndex (σ ∘ ρ) cNew rNew eNew newBad
      fNew qNew (G (moveNew j)) hNewProfile
  have hCore₀ : ((L₀ : Measure E4) univ).toReal = eNew +
      ∑ p ∈ P, ((L₀ : Measure E4) {T₀ p}).toReal := by
    rw [actual_real_univ_is_its_native_diffuse_and_positive_atom_sum L₀ oldHoles (P.image T₀)
      f hi₀ hn₀ hDF₀ hFil₀ hP₀, hRound₀, ← hEnergy]
    exact congrArg (fun x : ℝ => eNew+x)
      (Finset.sum_image (fun p hp q hq e => (actualNativeMatchingAffine z₀ r₀ hR₀).injective e))
  have hCore₁ : ((L₁ : Measure E4) univ).toReal = eNew +
      ∑ p ∈ P, ((L₁ : Measure E4) {p}).toReal := by
    rw [actual_real_univ_is_its_native_diffuse_and_positive_atom_sum L₁ newHoles P
      e hi₁ hn₁ hDF₁ hFil₁ hP, hRound₁]
  have hRec := the_one_original_anchored_weak_pair_recovers_its_actual_physical_core_and_escape
    eNew x₀ U hU hx₀ (raw ∘ stage) (density ∘ stage)
    (fun n => (hCut (stage n)).2.1) (fun n => (hCut (stage n)).2.2.1)
    (fun n => (hCut (stage n)).2.2.2.2.1)
    c₀ c₁ s₀ s₁ h₀ h₁ hc hs z₀ r₀ hR₀ m₀ m₁ κ hκ S₀ S₁ L₀ L₁
    hWeak₁ hS hRead₀ hRead₁ hPole₀ hPole₁ hLoc₁ hMap hStage P ι hι d hSize hP hAtomsExact hCore₀ hCore₁
  refine ⟨m₀,m₁,κ,S₀,S₁,L₀,L₁,hκ,hStage,hM,hWeak₀,hWeak₁,hS,hSBound,hRead₀,hRead₁,hPole₀,hPole₁,
    hLoc₀,hLoc₁,hDF₀,hDF₁,hAtoms,hMap,hWindows,?_⟩
  exact ⟨P,hP,hPStable,hAtomSame,ι,d,hι,hd,hPhys,hSize,hImg,hUnion,hSat,hIn,hSmall,hWinMeas,hWinEd,
    hBaseLim,hUpLim,hSectorLim,hOldSum,hUB,hLB,hRec⟩

end KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeCoreAndEscapeHaveTheirActualRoundMass
