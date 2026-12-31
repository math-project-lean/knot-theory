import KnotHolonomy.ProofExecution20261113.OriginalTheActualSmoothedCutAndItsFirstCoefficientJetHaveOneBound

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 60000000
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff BigOperators Pointwise InnerProductSpace ENNReal NNReal
open KnotHolonomy.ProofExecution20261113
open OriginalCoulombSameFieldHasItsActualHigherWeakJets (E4 C4 firstWeakJet)
open OriginalTheActualSmoothedCutAndItsFirstCoefficientJetHaveOneBound

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameCutCoefficientRetainsBothRoughDerivatives

private abbrev Op := C4 →L[ℂ] C4
private abbrev dx {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E4 → E) (i : Fin 4) (x : E4) := fderiv ℝ f x (S4StereographicMetric.basis i)

private theorem dx_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E4 → E} (hf : ContDiff ℝ ∞ f) (i : Fin 4) : ContDiff ℝ ∞ (dx f i) :=
  (ContinuousLinearMap.apply ℝ E (S4StereographicMetric.basis i)).contDiff.comp
    (hf.fderiv_right (by simp))

private theorem local_cost {K : Set E4} {X : E4 → Op} {C E : ℝ}
    (hm : MemLp X 4 volume) (hb : (eLpNorm X 4 volume).toReal ≤ C) (hc : C ≤ E) :
    (eLpNorm X 4 (volume.restrict K)).toReal ≤ E := by
  exact (ENNReal.toReal_mono hm.eLpNorm_ne_top
    (eLpNorm_mono_measure X Measure.restrict_le_self)).trans (hb.trans hc)

private theorem collect_terms (K : Set E4) (ρ : E4 → ℝ) (B H : E4 → Op)
    (G : Fin 4 → E4 → Op) (T : Fin 4 → Fin 4 → E4 → Op) (j k : Fin 4) :
    let Z := K.indicator (fun x =>
      (dx (dx ρ j) k x • H x + dx ρ j x • G k x) + dx (dx B j) k x)
    K.indicator (fun x => (dx ρ k x • G j x + ρ x • T j k x) + Z x) =
      K.indicator (fun x =>
        dx (dx ρ j) k x • H x + dx ρ j x • G k x +
          dx ρ k x • G j x + ρ x • T j k x + dx (dx B j) k x) := by
  intro Z
  funext x
  by_cases hx : x ∈ K
  · simp only [Z, Set.indicator_of_mem hx]
    abel
  · simp only [Set.indicator_of_notMem hx]

theorem the_same_cut_coefficient_retains_both_rough_derivatives :
    ∀ (K : Set E4) (ρ : E4 → ℝ) (B : E4 → C4 →L[ℂ] C4),
    IsCompact K → ContDiff ℝ ∞ ρ → ContDiff ℝ ∞ B →
    ∀ D : ℝ, 0 ≤ D → ∃ L : ℝ, 0 ≤ L ∧
    ∀ (H : E4 → C4 →L[ℂ] C4) (G : Fin 4 → E4 → C4 →L[ℂ] C4)
      (T : Fin 4 → Fin 4 → E4 → C4 →L[ℂ] C4) (F : ℕ → E4 → C4 →L[ℂ] C4),
    Continuous H → (∀ n, ContDiff ℝ ∞ (F n)) → TendstoUniformlyOn F H atTop K →
    (∀ j, MemLp (G j) 4 volume) → (∀ j k, MemLp (T j k) 4 volume) →
    (∀ j, Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (F n) x
      (S4StereographicMetric.basis j) - G j x) 4 (volume.restrict K)) atTop (𝓝 0)) →
    (∀ j k, Tendsto (fun n => eLpNorm (fun x =>
      fderiv ℝ (fun y => fderiv ℝ (F n) y (S4StereographicMetric.basis j)) x
        (S4StereographicMetric.basis k) - T j k x) 4 (volume.restrict K)) atTop (𝓝 0)) →
    (∀ x ∈ K, ‖H x‖ ≤ D) →
    (∀ j, (eLpNorm (G j) 4 volume).toReal ≤ D) →
    (∀ j k, (eLpNorm (T j k) 4 volume).toReal ≤ D) →
    let Hρ := fun x => ρ x • H x + B x
    let Gρ := fun j => K.indicator (fun x =>
      (fderiv ℝ ρ x (S4StereographicMetric.basis j) • H x + ρ x • G j x) +
        fderiv ℝ B x (S4StereographicMetric.basis j))
    let Fρ := fun n x => ρ x • F n x + B x
    let Tρ := fun j k => K.indicator (fun x =>
      fderiv ℝ (fun y => fderiv ℝ ρ y (S4StereographicMetric.basis j)) x
          (S4StereographicMetric.basis k) • H x +
      fderiv ℝ ρ x (S4StereographicMetric.basis j) • G k x +
      fderiv ℝ ρ x (S4StereographicMetric.basis k) • G j x +
      ρ x • T j k x +
      fderiv ℝ (fun y => fderiv ℝ B y (S4StereographicMetric.basis j)) x
        (S4StereographicMetric.basis k))
    Continuous Hρ ∧ (∀ n, ContDiff ℝ ∞ (Fρ n)) ∧ TendstoUniformlyOn Fρ Hρ atTop K ∧
    (∀ j, MemLp (Gρ j) 4 volume) ∧ (∀ j k, MemLp (Tρ j k) 4 volume) ∧
    (∀ j, Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (Fρ n) x
      (S4StereographicMetric.basis j) - Gρ j x) 4 (volume.restrict K)) atTop (𝓝 0)) ∧
    (∀ j k, Tendsto (fun n => eLpNorm (fun x =>
      fderiv ℝ (fun y => fderiv ℝ (Fρ n) y (S4StereographicMetric.basis j)) x
        (S4StereographicMetric.basis k) - Tρ j k x) 4 (volume.restrict K)) atTop (𝓝 0)) ∧
    (∀ x ∈ K, ‖Hρ x‖ ≤ L) ∧
    (∀ j, (eLpNorm (Gρ j) 4 volume).toReal ≤ L) ∧
    (∀ j k, (eLpNorm (Tρ j k) 4 volume).toReal ≤ L) := by
  intro K ρ B hK hρ hB D hD
  choose C hC using fun j =>
    the_actual_smoothed_cut_and_its_first_coefficient_jet_have_one_bound
      K (dx ρ j) (dx B j) hK (dx_smooth hρ j) (dx_smooth hB j) D hD
  let E := D + ∑ j, C j
  have hDE : D ≤ E := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => (hC j).1)
  have hCE (j : Fin 4) : C j ≤ E := by
    have hs : C j ≤ ∑ k, C k :=
      Finset.single_le_sum (f := C) (fun k _ => (hC k).1) (Finset.mem_univ j)
    exact hs.trans (le_add_of_nonneg_left hD)
  obtain ⟨L, hL, combine, first⟩ :=
    the_actual_smoothed_cut_and_its_first_coefficient_jet_have_one_bound
      K ρ B hK hρ hB E (hD.trans hDE)
  refine ⟨L, hL, ?_⟩
  intro H G T F hH hF hu hG hT hg ht hHb hGb hTb Hρ Gρ Fρ Tρ
  obtain ⟨h0, b0, hf, hlim, m1, b1, l1, _, hsplit, _⟩ :=
    first H G F hH (fun x hx => (hHb x hx).trans hDE) hF hu hG
      (fun j => (hGb j).trans hDE) hg
  have second (j k : Fin 4) :
      MemLp (Tρ j k) 4 volume ∧ (eLpNorm (Tρ j k) 4 volume).toReal ≤ L ∧
      Tendsto (fun n => eLpNorm (dx (dx (Fρ n) j) k - Tρ j k) 4 (volume.restrict K))
        atTop (𝓝 0) := by
    let Z := K.indicator (fun x =>
      (dx (dx ρ j) k x • H x + dx ρ j x • G k x) + dx (dx B j) k x)
    let R := fun n x => dx ρ j x • F n x + dx B j x
    have hr (n : ℕ) : ContDiff ℝ ∞ (R n) :=
      ((dx_smooth hρ j).smul (hF n)).add (dx_smooth hB j)
    obtain ⟨_, _, _, _, mz, bz, lz, _⟩ :=
      (hC j).2.2 H G F hH hHb hF hu hG hGb hg
    have hm : MemLp Z 4 volume := mz k
    have hb : (eLpNorm Z 4 volume).toReal ≤ C j := bz k
    have hl : Tendsto (fun n => eLpNorm (dx (R n) k - Z) 4 (volume.restrict K))
        atTop (𝓝 0) := lz k
    let W := K.indicator (fun x => (dx ρ k x • G j x + ρ x • T j k x) + Z x)
    have he : W = Tρ j k := collect_terms K ρ B H G T j k
    have hder (n : ℕ) : dx (dx (Fρ n) j) k = fun x =>
        (dx ρ k x • dx (F n) j x + ρ x • dx (dx (F n) j) k x) + dx (R n) k x :=
      funext (hsplit n j k)
    obtain ⟨mw, bw, lw⟩ := combine k (G j) (T j k) Z
      (fun n => dx (F n) j) (fun n => dx (dx (F n) j) k) (fun n => dx (R n) k)
      ((hG j).restrict K) (local_cost (hG j) (hGb j) hDE)
      (fun n => (dx_smooth (hF n) j).continuous) (hg j)
      ((hT j k).restrict K) (local_cost (hT j k) (hTb j k) hDE)
      (fun n => (dx_smooth (dx_smooth (hF n) j) k).continuous) (ht j k)
      (hm.restrict K) (local_cost hm hb (hCE j))
      (fun n => (dx_smooth (hr n) k).continuous) hl
    rw [← he]
    refine ⟨mw, bw, ?_⟩
    simp_rw [hder]
    exact lw
  exact ⟨h0, hf, hlim, m1, fun j k => (second j k).1, l1,
    fun j k => (second j k).2.2, b0, b1, fun j k => (second j k).2.1⟩

private theorem checkedExpected :
  ∀ (K : Set E4) (ρ : E4 → ℝ) (B : E4 → C4 →L[ℂ] C4),
    IsCompact K → ContDiff ℝ ∞ ρ → ContDiff ℝ ∞ B →
    ∀ D : ℝ, 0 ≤ D → ∃ L : ℝ, 0 ≤ L ∧
    ∀ (H : E4 → C4 →L[ℂ] C4) (G : Fin 4 → E4 → C4 →L[ℂ] C4)
      (T : Fin 4 → Fin 4 → E4 → C4 →L[ℂ] C4) (F : ℕ → E4 → C4 →L[ℂ] C4),
    Continuous H → (∀ n, ContDiff ℝ ∞ (F n)) → TendstoUniformlyOn F H atTop K →
    (∀ j, MemLp (G j) 4 volume) → (∀ j k, MemLp (T j k) 4 volume) →
    (∀ j, Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (F n) x
      (S4StereographicMetric.basis j) - G j x) 4 (volume.restrict K)) atTop (𝓝 0)) →
    (∀ j k, Tendsto (fun n => eLpNorm (fun x =>
      fderiv ℝ (fun y => fderiv ℝ (F n) y (S4StereographicMetric.basis j)) x
        (S4StereographicMetric.basis k) - T j k x) 4 (volume.restrict K)) atTop (𝓝 0)) →
    (∀ x ∈ K, ‖H x‖ ≤ D) →
    (∀ j, (eLpNorm (G j) 4 volume).toReal ≤ D) →
    (∀ j k, (eLpNorm (T j k) 4 volume).toReal ≤ D) →
    let Hρ := fun x => ρ x • H x + B x
    let Gρ := fun j => K.indicator (fun x =>
      (fderiv ℝ ρ x (S4StereographicMetric.basis j) • H x + ρ x • G j x) +
        fderiv ℝ B x (S4StereographicMetric.basis j))
    let Fρ := fun n x => ρ x • F n x + B x
    let Tρ := fun j k => K.indicator (fun x =>
      fderiv ℝ (fun y => fderiv ℝ ρ y (S4StereographicMetric.basis j)) x
          (S4StereographicMetric.basis k) • H x +
      fderiv ℝ ρ x (S4StereographicMetric.basis j) • G k x +
      fderiv ℝ ρ x (S4StereographicMetric.basis k) • G j x +
      ρ x • T j k x +
      fderiv ℝ (fun y => fderiv ℝ B y (S4StereographicMetric.basis j)) x
        (S4StereographicMetric.basis k))
    Continuous Hρ ∧ (∀ n, ContDiff ℝ ∞ (Fρ n)) ∧ TendstoUniformlyOn Fρ Hρ atTop K ∧
    (∀ j, MemLp (Gρ j) 4 volume) ∧ (∀ j k, MemLp (Tρ j k) 4 volume) ∧
    (∀ j, Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (Fρ n) x
      (S4StereographicMetric.basis j) - Gρ j x) 4 (volume.restrict K)) atTop (𝓝 0)) ∧
    (∀ j k, Tendsto (fun n => eLpNorm (fun x =>
      fderiv ℝ (fun y => fderiv ℝ (Fρ n) y (S4StereographicMetric.basis j)) x
        (S4StereographicMetric.basis k) - Tρ j k x) 4 (volume.restrict K)) atTop (𝓝 0)) ∧
    (∀ x ∈ K, ‖Hρ x‖ ≤ L) ∧
    (∀ j, (eLpNorm (Gρ j) 4 volume).toReal ≤ L) ∧
    (∀ j k, (eLpNorm (Tρ j k) 4 volume).toReal ≤ L) := the_same_cut_coefficient_retains_both_rough_derivatives

end KnotHolonomy.ProofExecution20261113.OriginalTheSameCutCoefficientRetainsBothRoughDerivatives
