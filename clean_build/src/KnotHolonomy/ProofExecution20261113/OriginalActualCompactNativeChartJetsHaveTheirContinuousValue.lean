import KnotHolonomy.ProofExecution20261113.OriginalASDCompactLocalWeakJetsHaveOneSmoothPhysicalCore
import KnotHolonomy.ProofExecution20261113.OriginalStrongOrderedSobolevRowsHaveTheirActualSmoothRepresentative
import KnotHolonomy.ProofExecution20261113.OriginalCompactFourDimensionalJetsControlTheirActualProducts
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets

noncomputable section
open Set Filter Function MeasureTheory
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (E4 Flat OrderedWeakJets)
open KnotHolonomy.ProofExecution20261113.OriginalUnitBallSmoothFieldsHaveTheirActualMorreyControl (Ball)

namespace KnotHolonomy.ProofExecution20261113.OriginalActualCompactNativeChartJetsHaveTheirContinuousValue
universe u

open OriginalCompactFourDimensionalJetsControlTheirActualProducts
open OriginalStrongOrderedSobolevRowsHaveTheirActualSmoothRepresentative
open OriginalASDCompactLocalWeakJetsHaveOneSmoothPhysicalCore

open private tsupport_wordDeriv_subset from
  KnotHolonomy.ProofExecution20261113.OriginalASDCompactLocalWeakJetsHaveOneSmoothPhysicalCore

private abbrev D4 {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (w : List (Fin 4)) (g : E4 → F) : E4 → F :=
  w.foldr (fun i f x => fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))) g

private theorem full_infinite_box (c : E4) (r : ℝ)
    (hb : Metric.closedBall c r ⊆ Ball) :
    Metric.closedBall c r ⊆ {x : E4 | ∀ i : Fin 4,
      x.ofLp i ∈ Ioo (-Real.pi) Real.pi} := by
  intro x hx i
  have hn : ‖x‖ < 1 := by
    simpa only [Ball, Metric.mem_ball, dist_zero_right] using hb hx
  have hi : |x.ofLp i| ≤ ‖x‖ := by
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le x i
  exact abs_lt.mp ((hi.trans_lt hn).trans (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) Real.two_le_pi))

private theorem supported_norm_of_restrict
    {A : Type u} [NormedAddCommGroup A] {B : Set E4}
    (hB : MeasurableSet B) {f : E4 → A} (hSupp : Function.support f ⊆ B) :
    eLpNorm f 2 volume = eLpNorm f 2 (Flat B) := by
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hB, indicator_eq_self.mpr hSupp]

private theorem read_norm_isometry {F : Type u} {A : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    (e : F ≃ₗᵢ[ℝ] A) (B : Set E4) (f : Lp F 2 (Flat B)) :
    ‖e.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 (Flat B) f‖ = ‖f‖ := by
  let L := e.toContinuousLinearEquiv.toContinuousLinearMap
  change ‖L.compLpL 2 (Flat B) f‖ = ‖f‖
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable (L.compLpL 2 (Flat B) f))
    (Lp.aestronglyMeasurable f)
  filter_upwards [L.coeFn_compLpL f] with x hx
  rw [hx]
  exact e.norm_map (f x)

private theorem cutoff_approximation_uses_full_volume
    {A : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {B : Set E4} (hB : MeasurableSet B)
    (J : Lp A 2 (Flat B)) (g : ℕ → E4 → A)
    (approx : ℕ → Lp A 2 (Flat B))
    (hg : ∀ n, Function.support (g n) ⊆ B)
    (hA : ∀ n, (fun z => approx n z) =ᵐ[Flat B] g n)
    (hConv : Tendsto approx atTop (𝓝 J)) :
    let J₀ := B.indicator (fun z => J z);
    MemLp J₀ 2 volume ∧
      Tendsto (fun n => eLpNorm (fun z => g n z - J₀ z) 2 volume) atTop (𝓝 0) ∧
      Tendsto (fun n => (eLpNorm (g n) 2 volume).toReal) atTop (𝓝 ‖J‖) := by
  classical
  intro J₀
  have hJ : MemLp J₀ 2 volume := (memLp_indicator_iff_restrict hB).mpr (Lp.memLp J)
  have hAE : J₀ =ᵐ[Flat B] fun z => J z := by
    filter_upwards [ae_restrict_mem (μ := volume) hB] with z hz
    exact indicator_of_mem hz _
  have hS : Function.support J₀ ⊆ B := by
    intro z hz
    by_contra h
    exact hz (indicator_of_notMem h _)
  have hNorm (n : ℕ) :
      eLpNorm (fun z => g n z - J₀ z) 2 volume = ENNReal.ofReal ‖approx n - J‖ := by
    have hs : Function.support (fun z => g n z - J₀ z) ⊆ B := by
      intro z hz
      by_contra hn
      have h1 : g n z = 0 := notMem_support.mp (fun h => hn (hg n h))
      have h2 : J₀ z = 0 := notMem_support.mp (fun h => hn (hS h))
      exact hz (by simp [h1,h2])
    have he : (fun z => (approx n - J) z) =ᵐ[Flat B] fun z => g n z - J₀ z := by
      filter_upwards [Lp.coeFn_sub (approx n) J,hA n,hAE] with z h0 h1 h2
      rw [h0, Pi.sub_apply, h1, h2]
    rw [supported_norm_of_restrict hB hs, ← eLpNorm_congr_ae he, Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  refine ⟨hJ,?_ ,?_⟩
  · have h := (hConv.sub_const J).norm
    have h' : Tendsto (fun n => ‖approx n - J‖) atTop (𝓝 0) := by
      simpa only [sub_self,norm_zero] using h
    simpa only [hNorm, ENNReal.ofReal_zero, Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h'
  · have he (n : ℕ) : (eLpNorm (g n) 2 volume).toReal = ‖approx n‖ := by
      rw [supported_norm_of_restrict hB (hg n), ← eLpNorm_congr_ae (hA n), Lp.norm_def]
    simpa only [he] using hConv.norm

private theorem finite_coordinate_completion
    (d : ℕ) (c : E4) (r : ℝ) (Q : Set E4)
    (hr : 0 < r) (hBall : Metric.closedBall c r ⊆ Ball)
    (hQ : IsCompact Q) (hQB : Q ⊆ Metric.ball c r) :
    let A := EuclideanSpace ℝ (Fin d)
    let B := Metric.ball c r
    ∃ D : ℝ, 0 < D ∧ ∀ jets : List (Fin 4) → Lp A 2 (Flat B),
      OrderedWeakJets B 3 jets →
      ∃ G : E4 → A, Continuous G ∧
        (G =ᵐ[(volume : Measure E4).restrict Q] fun z => jets [] z) ∧
        ∀ z, ‖G z‖ ≤ D * ∑ j : Fin 4, ∑ a : Fin j.val → Fin 4, ‖jets (List.ofFn a)‖ := by
  classical
  intro A B
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hBallB : B ⊆ Ball := Metric.ball_subset_closedBall.trans hBall
  obtain ⟨χ,η,hχS,hχC,hχB,hηS,hηC,hηB,hχone,hηone,hFamily⟩ :=
    the_same_cutoff_local_weak_jets_have_one_compact_smooth_physical_core
      d c r hr (full_infinite_box c r hBall) Q hQ hQB
  obtain ⟨C,hC,hCore⟩ := hFamily 3
  obtain ⟨M,hM,hMorrey⟩ := the_actual_compact_four_dimensional_jets_control_their_l4_and_uniform_values A
  refine ⟨M * (80 * C), mul_pos hM (mul_pos (by norm_num) hC),?_⟩
  intro jets hWeak
  obtain ⟨J,v,P,hv,hRows,hBound⟩ := hCore jets
    (fun w i hw f hf => hWeak w i hw f hf.1 hf.2.1 hf.2.2)
  let J₀ (w : List (Fin 4)) := B.indicator (fun z => J w z)
  have hSmooth (n : ℕ) : ContDiff ℝ ∞ (v n) ∧ HasCompactSupport (v n) ∧ tsupport (v n) ⊆ Ball :=
    ⟨(hv n).1,(hv n).2.1,((hv n).2.2.trans hηB).trans hBallB⟩
  have hApproach (w : List (Fin 4)) (hw : w.length ≤ 3) :
      MemLp (J₀ w) 2 volume ∧
      Tendsto (fun n => eLpNorm (fun z => D4 w (v n) z - J₀ w z) 2 volume) atTop (𝓝 0) ∧
      Tendsto (fun n => (eLpNorm (D4 w (v n)) 2 volume).toReal) atTop (𝓝 ‖J w‖) := by
    have hs (n : ℕ) : Function.support (D4 w (v n)) ⊆ B :=
      (subset_tsupport _).trans ((tsupport_wordDeriv_subset (v n) w).trans ((hv n).2.2.trans hηB))
    exact cutoff_approximation_uses_full_volume hB (J w) (fun n => D4 w (v n)) (P w) hs
      (hRows w hw).2.2.2.1 (hRows w hw).2.2.2.2
  have hBasis (i : Fin 4) : S4StereographicMetric.basis i = EuclideanSpace.single i (1 : ℝ) := rfl
  have hBasisWord (w : List (Fin 4)) (f : E4 → A) :
      w.foldr (fun i g z => fderiv ℝ g z (S4StereographicMetric.basis i)) f = D4 w f := by
    simp only [hBasis,D4]
  obtain ⟨G,hG,hUniform⟩ := the_actual_strong_ordered_sobolev_rows_have_their_same_smooth_representative
    A 0 v J₀ hSmooth (fun w hw => by
      simpa only [hBasisWord] using (And.intro (hApproach w hw).1 (hApproach w hw).2.1))
  have h0 := hUniform [] (by simp)
  have hUL : TendstoUniformly v G atTop := h0.1
  have h0Q : G =ᵐ[volume.restrict Q] fun z => jets [] z := by
    filter_upwards [ae_restrict_of_ae (s := Q) h0.2,(hRows [] (by simp)).2.2.1,
      ae_restrict_mem (μ := volume) hQ.measurableSet] with z h₁ h₂ hz
    change G z = J₀ [] z at h₁
    rw [h₁,show J₀ [] z = J [] z from indicator_of_mem (hQB hz) _,h₂]
  let cost := ∑ j : Fin 4, ∑ a : Fin j.val → Fin 4, ‖jets (List.ofFn a)‖
  have hWord (w : List (Fin 4)) (hw : w.length ≤ 3) : ‖J w‖ ≤ C * cost := by
    let a : Fin w.length → Fin 4 := w.get
    have ha : List.ofFn a = w := List.ofFn_get w
    rw [← ha]
    exact hBound w.length a hw
  let N₂ (w : List (Fin 4)) (n : ℕ) := (eLpNorm (D4 w (v n)) 2 volume).toReal
  let limCost := (∑ i : Fin 4, ∑ j : Fin 4, ‖J [j,i]‖) +
    ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ‖J [k,j,i]‖
  have hSum : Tendsto
      (fun n => (∑ i : Fin 4, ∑ j : Fin 4, N₂ [j,i] n) +
        ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, N₂ [k,j,i] n) atTop (𝓝 limCost) := by
    exact (tendsto_finsetSum Finset.univ (fun i _ => tendsto_finsetSum Finset.univ
      (fun j _ => (hApproach [j,i] (by simp)).2.2))).add
      (tendsto_finsetSum Finset.univ (fun i _ => tendsto_finsetSum Finset.univ
        (fun j _ => tendsto_finsetSum Finset.univ (fun k _ => (hApproach [k,j,i] (by simp)).2.2))))
  have hLC : limCost ≤ 80 * (C * cost) := by
    calc
      limCost ≤ (∑ i : Fin 4, ∑ j : Fin 4, C * cost) +
          ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, C * cost := by
        exact add_le_add (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hWord [j,i] (by simp))
          (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            Finset.sum_le_sum fun k _ => hWord [k,j,i] (by simp))
      _ = _ := by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  refine ⟨G,hG.continuous,h0Q,?_⟩
  intro z
  have hMor (n : ℕ) : ‖v n z‖ ≤ M *
      ((∑ i : Fin 4, ∑ j : Fin 4, N₂ [j,i] n) +
        ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, N₂ [k,j,i] n) := by
    simpa only [hBasis, N₂, D4, List.foldr_cons, List.foldr_nil] using
      (hMorrey (v n) (hSmooth n).1 (hSmooth n).2.1 (hSmooth n).2.2).2 z
  calc
    ‖G z‖ ≤ M * limCost :=
      le_of_tendsto_of_tendsto (hUL.tendsto_at z).norm (hSum.const_mul M) (Eventually.of_forall hMor)
    _ ≤ M * (80 * (C * cost)) := mul_le_mul_of_nonneg_left hLC hM.le
    _ = M * (80 * C) * cost := by ring

theorem the_actual_ordered_h3_chart_rows_have_their_same_continuous_zero_value :
    ∀ (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [FiniteDimensional ℝ F] (c : E4) (r : ℝ) (Q : Set E4)
    (hr : 0 < r) (hBall : Metric.closedBall c r ⊆ Ball)
    (hQ : IsCompact Q) (hQB : Q ⊆ Metric.ball c r),
    ∃ D : ℝ, 0 < D ∧
      ∀ jets : List (Fin 4) → Lp F 2 (Flat (Metric.ball c r)),
        OrderedWeakJets (Metric.ball c r) 3 jets →
        ∃ G : E4 → F, Continuous G ∧
          (G =ᵐ[(volume : Measure E4).restrict Q] fun z => jets [] z) ∧
          (∀ z, ‖G z‖ ≤ D *
            ∑ j : Fin 4, ∑ a : Fin j.val → Fin 4, ‖jets (List.ofFn a)‖) ∧
          ∀ (O : Set E4), IsOpen O → O ⊆ Q →
            ∀ (A : E4 → E4) (B : F → F),
              Continuous A → Continuous B → MapsTo A O Q →
              (MeasurePreserving A ((volume : Measure E4).restrict O)
                ((volume : Measure E4).restrict (A '' O))) →
              ((fun z => B (jets [] (A z))) =ᵐ[(volume : Measure E4).restrict O]
                fun z => jets [] z) →
              EqOn (fun z => B (G (A z))) G O
:= by
  classical
  intro F _ _ _ _ c r Q hr hBall hQ hQB
  let e := (stdOrthonormalBasis ℝ F).repr
  let A := EuclideanSpace ℝ (Fin (Module.finrank ℝ F))
  let L : F →L[ℝ] A := e.toContinuousLinearEquiv.toContinuousLinearMap
  let B := Metric.ball c r
  obtain ⟨D,hD,hFinite⟩ := finite_coordinate_completion (Module.finrank ℝ F) c r Q hr hBall hQ hQB
  refine ⟨D,hD,?_⟩
  intro jets hWeak
  let J (w : List (Fin 4)) := L.compLpL 2 (Flat B) (jets w)
  have hJ : OrderedWeakJets B 3 J :=
    OriginalASDRegularSourcePRO002HigherFixedReadWeakJets.same_fixed_linear_read_preserves_every_actual_ordered_weak_jet
      L B 3 jets hWeak
  obtain ⟨g,hg,hRead,hBound⟩ := hFinite J hJ
  let G : E4 → F := e.symm ∘ g
  have hG : Continuous G := e.symm.continuous.comp hg
  have hReadG : G =ᵐ[(volume : Measure E4).restrict Q] fun z => jets [] z := by
    filter_upwards [hRead,ae_restrict_of_ae_restrict_of_subset hQB
      (L.coeFn_compLpL (jets []))] with z h₁ h₂
    change g z = J [] z at h₁
    change J [] z = e (jets [] z) at h₂
    change e.symm (g z) = _
    rw [h₁, h₂, e.symm_apply_apply]
  have hNorm (w : List (Fin 4)) : ‖J w‖ = ‖jets w‖ := read_norm_isometry e B (jets w)
  refine ⟨G,hG,hReadG,?_ ,?_⟩
  · intro z
    change ‖e.symm (g z)‖ ≤ _
    simpa only [e.symm.norm_map,hNorm] using hBound z
  · intro O hO hOQ A₀ B₀ hAc hBc hAQ hAP hAeq
    have hImageQ : A₀ '' O ⊆ Q := MapsTo.image_subset hAQ
    have hReadA : (fun z => G (A₀ z)) =ᵐ[volume.restrict O] fun z => jets [] (A₀ z) :=
      hAP.quasiMeasurePreserving.ae_eq_comp
        (ae_restrict_of_ae_restrict_of_subset hImageQ hReadG)
    have hReadO := ae_restrict_of_ae_restrict_of_subset hOQ hReadG
    have hEq : (fun z => B₀ (G (A₀ z))) =ᵐ[volume.restrict O] G := by
      filter_upwards [hReadA,hReadO,hAeq] with z h₁ h₂ h₃
      rw [h₁, h₂, h₃]
    exact Measure.eqOn_open_of_ae_eq (μ := (volume : Measure E4)) hEq hO
      (hBc.comp (hG.comp hAc)).continuousOn hG.continuousOn

end KnotHolonomy.ProofExecution20261113.OriginalActualCompactNativeChartJetsHaveTheirContinuousValue
