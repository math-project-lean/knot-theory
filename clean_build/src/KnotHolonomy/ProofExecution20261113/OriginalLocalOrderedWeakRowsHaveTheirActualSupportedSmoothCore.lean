import KnotHolonomy.ProofExecution20261113.OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactLocalWeakJetsHaveOneSmoothPhysicalCore

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff ENNReal BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalLocalOrderedWeakRowsHaveTheirActualSupportedSmoothCore

open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (E4 Ball)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection)

def ExpectedActualLocalOrderedWeakRowsHaveTheirSameSupportedSmoothCore : Prop :=
  ∀ (d : ℕ) (x₀ : E4) (r : ℝ) (K : Set E4),
    let V := EuclideanSpace ℝ (Fin d)
    let W := Metric.ball x₀ r
    let μ := (volume : Measure E4).restrict W
    let δ := fun (w : List (Fin 4)) (f : E4 → V) =>
      w.foldr (fun i g x => fderiv ℝ g x (S4StereographicMetric.basis i)) f
    let δ₀ := fun (w : List (Fin 4)) (f : E4 → ℝ) =>
      w.foldr (fun i g x => fderiv ℝ g x (S4StereographicMetric.basis i)) f
    let splits := fun (w : List (Fin 4)) =>
      w.foldr (fun i (s : List (List (Fin 4) × List (Fin 4))) =>
        (s.map (fun p => (i :: p.1, p.2))) ++ (s.map (fun p => (p.1, i :: p.2)))) [([], [])]
    0 < r → Metric.closedBall x₀ r ⊆ Ball → IsCompact K → K ⊆ W →
    ∃ (χ η : E4 → ℝ),
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ W ∧
      ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ W ∧
      (∀ x ∈ K, χ =ᶠ[𝓝 x] (fun _ => 1)) ∧
      (∀ x ∈ tsupport χ, η =ᶠ[𝓝 x] (fun _ => 1)) ∧
      ∀ (m : ℕ) (J : List (Fin 4) → E4 → V),
        let A := fun w x => ((splits w).map (fun p => δ₀ p.1 χ x • J p.2 x)).sum
        (∀ w, w.length ≤ m → MemLp (J w) 2 μ) →
        (∀ w i, w.length < m → weakSixLocalDirection W (J w) (J (i :: w)) i) →
        ∃ F : ℕ → E4 → V,
          (∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n) ∧ tsupport (F n) ⊆ tsupport η) ∧
          ∀ w, w.length ≤ m →
            EqOn (A w) (J w) K ∧ Function.support (A w) ⊆ tsupport χ ∧
            MemLp (A w) 2 volume ∧ (∀ n, MemLp (δ w (F n)) 2 volume) ∧
            Tendsto (fun n => eLpNorm (fun x => δ w (F n) x - A w x) 2 volume) atTop (𝓝 0)


open scoped InnerProductSpace
open OriginalASDCompactLocalWeakJetsHaveOneSmoothPhysicalCore
  (the_same_cutoff_local_weak_jets_have_one_compact_smooth_physical_core)
open private wordDeriv_germ wordDeriv_zero wordDeriv_const_of_ne_nil
  tsupport_wordDeriv_subset wordSplits_lengths list_sum_zero wordSplits_sum_at_const_one
  ae_forall_mem_list from
  KnotHolonomy.ProofExecution20261113.OriginalASDCompactLocalWeakJetsHaveOneSmoothPhysicalCore

private abbrev Fiber (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev dx {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 4) (f : E4 → E) (x : E4) : E :=
  fderiv ℝ f x (S4StereographicMetric.basis i)

private theorem closed_ball_inside_periodic_cell (x₀ : E4) (r : ℝ)
    (h : Metric.closedBall x₀ r ⊆ Ball) :
    Metric.closedBall x₀ r ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi} := by
  intro x hx i
  have hxnorm : ‖x‖ < 1 := by
    have hxball : dist x 0 < 1 := Metric.mem_ball.mp (h hx)
    simpa only [dist_zero_right] using hxball
  have hCoord : |x.ofLp i| ≤ ‖x‖ := by
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le x i
  exact abs_lt.mp ((hCoord.trans_lt hxnorm).trans (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) Real.two_le_pi))

private def coordinate {d : ℕ} (j : Fin d) : Fiber d →L[ℝ] ℝ :=
  PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin d => ℝ) j

private theorem coordinate_derivative {d : ℕ} {φ : E4 → Fiber d}
    (hφ : ContDiff ℝ ∞ φ) (i : Fin 4) (j : Fin d) (x : E4) :
    dx i (fun y => coordinate j (φ y)) x = coordinate j (dx i φ x) := by
  change fderiv ℝ (coordinate j ∘ φ) x (S4StereographicMetric.basis i) = _
  rw [((coordinate j).hasFDerivAt.comp x
    ((hφ.differentiable (by simp)) x).hasFDerivAt).fderiv]
  rfl

private theorem inner_test_coordinates {d : ℕ} {μ : Measure E4} {f g : E4 → Fiber d}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, inner ℝ (f x) (g x) ∂μ) =
      ∑ j : Fin d, ∫ x, coordinate j (g x) * coordinate j (f x) ∂μ := by
  have hInt (j : Fin d) : Integrable (fun x => coordinate j (g x) * coordinate j (f x)) μ :=
    ((coordinate j).comp_memLp' hg).integrable_mul ((coordinate j).comp_memLp' hf)
  calc
    _ = ∫ x, ∑ j : Fin d, coordinate j (g x) * coordinate j (f x) ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by simp [PiLp.inner_apply, RCLike.inner_apply, coordinate]
    _ = _ := integral_finsetSum Finset.univ (fun j _ => hInt j)

private theorem finite_vector_weak_test {d : ℕ} {W : Set E4} {f g : E4 → Fiber d}
    (i : Fin 4) (hf : MemLp f 2 (volume.restrict W))
    (hg : MemLp g 2 (volume.restrict W)) (h : weakSixLocalDirection W f g i)
    (φ : E4 → Fiber d) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφW : tsupport φ ⊆ W) :
    (∫ x in W, inner ℝ (g x) (φ x)) = -(∫ x in W, inner ℝ (f x) (dx i φ x)) := by
  have hSmooth : ContDiff ℝ ∞ (dx i φ) :=
    (hφ.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hDCompact : HasCompactSupport (dx i φ) :=
    hφc.fderiv_apply ℝ (S4StereographicMetric.basis i)
  have hLpφ : MemLp φ 2 (volume.restrict W) :=
    (hφ.continuous.memLp_of_hasCompactSupport (μ := volume) hφc).restrict W
  have hLpDφ : MemLp (dx i φ) 2 (volume.restrict W) :=
    (hSmooth.continuous.memLp_of_hasCompactSupport (μ := volume) hDCompact).restrict W
  rw [inner_test_coordinates hg hLpφ, inner_test_coordinates hf hLpDφ, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  let ψ : E4 → ℝ := fun x => coordinate j (φ x)
  have hSupp : Function.support ψ ⊆ Function.support φ := by
    intro x hx
    by_contra hzero
    have h0 : φ x = 0 := Function.notMem_support.mp hzero
    exact hx (show coordinate j (φ x) = 0 by rw [h0, map_zero])
  have hψ : ContDiff ℝ ∞ ψ := (coordinate j).contDiff.comp hφ
  have hψc : HasCompactSupport ψ := hφc.mono hSupp
  have hψW : tsupport ψ ⊆ W := (closure_mono hSupp).trans hφW
  have hL : (∫ x in W, ψ x • g x) = -(∫ x in W, dx i ψ x • f x) :=
    h ψ hψ hψc hψW
  have hIL : Integrable (fun x => ψ x • g x) (volume.restrict W) := by
    have hψ2 : MemLp ψ 2 (volume.restrict W) := (hψ.continuous.memLp_of_hasCompactSupport
      (μ := volume) hψc).restrict W
    exact (memLp_one_iff_integrable).mp (hψ2.smul hg)
  have hDψc : HasCompactSupport (dx i ψ) :=
    hψc.fderiv_apply ℝ (S4StereographicMetric.basis i)
  have hDψ : ContDiff ℝ ∞ (dx i ψ) :=
    (hψ.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hIR : Integrable (fun x => dx i ψ x • f x) (volume.restrict W) := by
    have hψ2 : MemLp (dx i ψ) 2 (volume.restrict W) :=
      (hDψ.continuous.memLp_of_hasCompactSupport (μ := volume) hDψc).restrict W
    exact (memLp_one_iff_integrable).mp (hψ2.smul hf)
  calc
    _ = coordinate j (∫ x in W, ψ x • g x) := by
      simpa only [Function.comp_apply, map_smul, smul_eq_mul, ψ] using
        (coordinate j).integral_comp_comm hIL
    _ = -coordinate j (∫ x in W, dx i ψ x • f x) := by rw [hL, map_neg]
    _ = _ := by
      congr 1
      simpa only [Function.comp_apply, map_smul, smul_eq_mul, ψ, coordinate_derivative hφ i j]
        using ((coordinate j).integral_comp_comm hIR).symm

private theorem supported_memLp_over_volume {d : ℕ} {W : Set E4} {f : E4 → Fiber d}
    (hW : MeasurableSet W) (hzero : ∀ x ∉ W, f x = 0)
    (hf : MemLp f 2 (volume.restrict W)) : MemLp f 2 volume := by
  have hInd := (memLp_indicator_iff_restrict hW).mpr hf
  have hSupp : Function.support f ⊆ W := fun x hx =>
    by_contra fun hn => hx (hzero x hn)
  rwa [indicator_eq_self.mpr hSupp] at hInd

private theorem supported_eLpNorm {d : ℕ} {W : Set E4} {f : E4 → Fiber d}
    (hW : MeasurableSet W) (hzero : ∀ x ∉ W, f x = 0) :
    eLpNorm f 2 volume = eLpNorm f 2 (volume.restrict W) := by
  have hSupp : Function.support f ⊆ W := fun x hx =>
    by_contra fun hn => hx (hzero x hn)
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hW, indicator_eq_self.mpr hSupp]

theorem the_actual_local_ordered_weak_rows_have_their_same_supported_smooth_core :
    ExpectedActualLocalOrderedWeakRowsHaveTheirSameSupportedSmoothCore := by
  intro d x₀ r K V W μ δ δ₀ splits hr hBall hK hKW
  have hW : MeasurableSet W := Metric.isOpen_ball.measurableSet
  obtain ⟨χ, η, hχ, hχc, hχW, hη, hηc, hηW, hχone, hηone, hCore⟩ :=
    the_same_cutoff_local_weak_jets_have_one_compact_smooth_physical_core
      d x₀ r hr (closed_ball_inside_periodic_cell x₀ r hBall) K hK hKW
  refine ⟨χ, η, hχ, hχc, hχW, hη, hηc, hηW, hχone, hηone, ?_⟩
  intro m J A hMem hWeak
  let jets (w : List (Fin 4)) : Lp V 2 μ :=
    if hw : w.length ≤ m then (hMem w hw).toLp (J w) else 0
  have hJets (w : List (Fin 4)) (hw : w.length ≤ m) :
      (fun x : E4 => jets w x) =ᵐ[μ] J w := by
    simpa only [jets, dite_eq_left hw] using (hMem w hw).coeFn_toLp
  have hTest (w : List (Fin 4)) (i : Fin 4) (hw : w.length < m)
      (φ : E4 → V) (hφ : ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ W) :
      (∫ x, inner ℝ (jets (i :: w) x) (φ x) ∂μ) =
        -(∫ x, inner ℝ (jets w x) (dx i φ x) ∂μ) := by
    have hNext : (i :: w).length ≤ m := Nat.succ_le_of_lt hw
    rw [integral_congr_ae ((hJets (i :: w) hNext).mono
          fun x hx => congrArg (fun z => inner ℝ z (φ x)) hx),
        integral_congr_ae ((hJets w hw.le).mono
          fun x hx => congrArg (fun z => inner ℝ z (dx i φ x)) hx)]
    exact finite_vector_weak_test i (hMem w hw.le) (hMem (i :: w) hNext)
      (hWeak w i hw) φ hφ.1 hφ.2.1 hφ.2.2
  obtain ⟨_, _, hCoreM⟩ := hCore m
  obtain ⟨localJets, F, approx, hF, hWJets, _⟩ := hCoreM jets hTest
  refine ⟨F, hF, ?_⟩
  intro w hw
  obtain ⟨hSplit, _, _, hApprox, hConv⟩ := hWJets w hw
  have hLocal : (fun x : E4 => localJets w x) =ᵐ[μ] A w := by
    have hEach : ∀ᵐ x ∂μ, ∀ p ∈ splits w, jets p.2 x = J p.2 x :=
      ae_forall_mem_list (splits w) (fun p x => jets p.2 x = J p.2 x)
        (fun p hp => hJets p.2 ((wordSplits_lengths w p hp).2.trans hw))
    filter_upwards [hEach, hSplit] with x hx hxSplit
    change localJets w x =
      ((splits w).map fun p => δ₀ p.1 χ x • jets p.2 x).sum at hxSplit
    rw [hxSplit]
    change ((splits w).map fun p => δ₀ p.1 χ x • jets p.2 x).sum =
      ((splits w).map fun p => δ₀ p.1 χ x • J p.2 x).sum
    congr 1
    exact List.map_congr_left fun p hp => congrArg (δ₀ p.1 χ x • ·) (hx p hp)
  have hAeq : EqOn (A w) (J w) K := by
    intro x hx
    refine wordSplits_sum_at_const_one (fun p => δ₀ p χ x) ?_ ?_ (fun p => J p x) w
    · exact (hχone x hx).eq_of_nhds
    · intro p hp
      have h := (wordDeriv_germ (hχone x hx) p).eq_of_nhds
      rw [wordDeriv_const_of_ne_nil (1 : ℝ) hp] at h
      exact h
  have hAZ {x : E4} (hx : x ∉ tsupport χ) : A w x = 0 := by
    have hχ0 : χ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hx
    apply list_sum_zero
    intro p _
    have h := (wordDeriv_germ hχ0 p.1).eq_of_nhds
    rw [wordDeriv_zero] at h
    have hZero : δ₀ p.1 χ x = 0 := h
    change δ₀ p.1 χ x • J p.2 x = 0
    rw [hZero, zero_smul]
  have hASupp : Function.support (A w) ⊆ tsupport χ :=
    fun _ hx => by_contra fun h => hx (hAZ h)
  have hAMem : MemLp (A w) 2 volume :=
    supported_memLp_over_volume hW (fun x hx => hAZ (fun h => hx (hχW h)))
      ((memLp_congr_ae hLocal).mp (Lp.memLp (localJets w)))
  have hFZ (n : ℕ) {x : E4} (hx : x ∉ W) : δ w (F n) x = 0 :=
    image_eq_zero_of_notMem_tsupport
      (fun h => hx (hηW ((hF n).2.2 (tsupport_wordDeriv_subset (F n) w h))))
  have hFRep (n : ℕ) : (fun x : E4 => approx w n x) =ᵐ[μ] δ w (F n) :=
    hApprox n
  have hFMem (n : ℕ) : MemLp (δ w (F n)) 2 volume :=
    supported_memLp_over_volume hW (fun _ => hFZ n)
      ((memLp_congr_ae (hFRep n)).mp (Lp.memLp (approx w n)))
  have hNorm (n : ℕ) :
      eLpNorm (fun x => δ w (F n) x - A w x) 2 volume =
        ENNReal.ofReal ‖approx w n - localJets w‖ := by
    rw [supported_eLpNorm hW (fun x hx => by
      change δ w (F n) x - A w x = 0
      rw [hFZ n hx, hAZ (fun h => hx (hχW h)), sub_self])]
    have hDiff : (fun x : E4 => (approx w n - localJets w) x) =ᵐ[μ]
        fun x => δ w (F n) x - A w x := by
      filter_upwards [Lp.coeFn_sub (approx w n) (localJets w), hFRep n, hLocal] with x hx hδ hA
      rw [hx, Pi.sub_apply, hδ, hA]
    rw [← eLpNorm_congr_ae hDiff, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  have hNormConv : Tendsto (fun n => ‖approx w n - localJets w‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hConv.sub_const (localJets w)).norm
  refine ⟨hAeq, hASupp, hAMem, hFMem, ?_⟩
  simp only [hNorm]
  have hOfReal : Tendsto (fun n => ENNReal.ofReal ‖approx w n - localJets w‖)
      atTop (𝓝 (ENNReal.ofReal 0)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hNormConv
  simpa only [ENNReal.ofReal_zero] using hOfReal

end KnotHolonomy.ProofExecution20261113.OriginalLocalOrderedWeakRowsHaveTheirActualSupportedSmoothCore
