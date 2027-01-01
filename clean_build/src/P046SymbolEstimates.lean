import P046SymbolRegularity
import P046FourierWeights

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1000000
open Set Function Filter
open scoped ContDiff Topology BigOperators Matrix.Norms.Elementwise

namespace P046.SymbolEstimates
open I07FourierCore P046.SymbolRegularity

section Homogeneous
variable {d : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {U K : Set (Point d)} {a : Point d → Point d → Y}

/-- A smooth degree-minus-one symbol has the required finite spatial jet
budget on an actual compact chart core. The bound is proved on the compact
unit sphere and transported by the literal frequency homogeneity. -/
theorem homogeneous_finite_jet_bound (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (ha : ContDiffOn ℝ ∞ (Function.uncurry a) (U ×ˢ ({0}ᶜ : Set (Point d))))
    (hhom : ∀ x ∈ U, ∀ ξ : Point d, ξ ≠ 0 → ∀ t : ℝ, t ≠ 0 →
      a x (t • ξ) = t⁻¹ • a x ξ) (M : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m ≤ M, ∀ x ∈ K, ∀ ξ : Point d, ξ ≠ 0 →
      ‖iteratedFDeriv ℝ m (fun y => a y ξ) x‖ ≤ B * ‖ξ‖⁻¹ := by
  classical
  have hsubset : K ×ˢ Metric.sphere (0 : Point d) 1 ⊆ U ×ˢ ({0}ᶜ : Set (Point d)) := by
    intro p hp
    refine ⟨hKU hp.1, ?_⟩
    change p.2 ≠ 0
    intro hz
    have hs : ‖p.2‖ = 1 := by simpa [Metric.mem_sphere] using hp.2
    simpa [hz] using hs
  have hj (j : Fin (M+1)) : ∃ B : ℝ, ∀ p ∈ K ×ˢ Metric.sphere (0 : Point d) 1,
      ‖iteratedFDeriv ℝ j.val (fun y => a y p.2) p.1‖ ≤ B :=
    (hK.prod (isCompact_sphere (0 : Point d) 1)).exists_bound_of_continuousOn
      (((spatialJet_smooth hU isClosed_singleton.isOpen_compl ha j.val).continuousOn).mono hsubset)
  choose B hB using hj
  let bound : ℝ := ∑ j : Fin (M+1), max (B j) 0
  have hbound : 0 ≤ bound := Finset.sum_nonneg (fun _ _ => le_max_right _ _)
  refine ⟨bound,hbound,?_⟩
  intro m hm x hx ξ hξ
  let j : Fin (M+1) := ⟨m,Nat.lt_succ_of_le hm⟩
  let η : Point d := ‖ξ‖⁻¹ • ξ
  have hnorm : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  have heta : ‖η‖ = 1 := by
    dsimp [η]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg ξ)),
      inv_mul_cancel₀ hnorm]
  have heta0 : η ≠ 0 := by
    intro h
    simpa [h] using heta
  have hηsphere : η ∈ Metric.sphere (0 : Point d) 1 := by
    simpa [Metric.mem_sphere] using heta
  have hscale : ‖ξ‖ • η = ξ := by
    simp only [η,smul_smul,mul_inv_cancel₀ hnorm,one_smul]
  have he : (fun y => a y ξ) =ᶠ[𝓝 x] (fun y => ‖ξ‖⁻¹ • a y η) := by
    filter_upwards [hU.mem_nhds (hKU hx)] with y hy
    simpa only [hscale] using hhom y hy η heta0 ‖ξ‖ hnorm
  have hpair : (x,η) ∈ U ×ˢ ({0}ᶜ : Set (Point d)) := ⟨hKU hx,heta0⟩
  have hpairSmooth : ContDiffAt ℝ ∞ (Function.uncurry a) (x,η) :=
    ha.contDiffAt ((hU.prod isClosed_singleton.isOpen_compl).mem_nhds hpair)
  have hax : ContDiffAt ℝ ∞ (fun y => a y η) x :=
    hpairSmooth.comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hjet := (he.iteratedFDeriv ℝ m).self_of_nhds
  rw [iteratedFDeriv_const_smul_apply' (hax.of_le (by simp))] at hjet
  have hb := hB j (x,η) ⟨hx,hηsphere⟩
  have hb' : ‖iteratedFDeriv ℝ m (fun y => a y η) x‖ ≤ bound :=
    hb.trans ((le_max_left _ _).trans
      (Finset.single_le_sum (fun k _ => le_max_right (B k) 0) (Finset.mem_univ j)))
  rw [hjet,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg ξ))]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hb' (inv_nonneg.mpr (norm_nonneg ξ))

theorem bracket_le_two_norm {ξ : Point d} (hξ : 1 ≤ ‖ξ‖) :
    FourierWeights.bracket ξ ≤ 2 * ‖ξ‖ := by
  apply (sq_le_sq₀ (FourierWeights.bracket_nonneg ξ) (by positivity)).mp
  rw [FourierWeights.bracket_sq]
  nlinarith [sq_nonneg (‖ξ‖-1)]

/-- The high-frequency cutoff converts the homogeneous inverse estimate
into the exact Japanese-bracket order-minus-one estimate, including ξ=0. -/
theorem highpass_finite_jet_bound
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (ha : ContDiffOn ℝ ∞ (Function.uncurry a) (U ×ˢ ({0}ᶜ : Set (Point d))))
    (hhom : ∀ x ∈ U, ∀ ξ : Point d, ξ ≠ 0 → ∀ t : ℝ, t ≠ 0 →
      a x (t • ξ) = t⁻¹ • a x ξ) (M : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m ≤ M, ∀ x ∈ K, ∀ ξ : Point d,
      ‖iteratedFDeriv ℝ m (fun y => P046.CutoffGeometry.highFrequency d ξ • a y ξ) x‖ ≤
        B * FourierWeights.bracket ξ ^ (-1 : ℤ) := by
  obtain ⟨B,hB,hjet⟩ := homogeneous_finite_jet_bound hU hK hKU ha hhom M
  refine ⟨2*B,mul_nonneg (by norm_num) hB,?_⟩
  intro m hm x hx ξ
  by_cases hlow : ‖ξ‖ ≤ 1
  · have hr := P046.CutoffGeometry.highFrequency_zero_of_norm_le_one d ξ hlow
    simpa only [hr,zero_smul,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero] using
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hB)
        (zpow_nonneg (FourierWeights.bracket_nonneg ξ) (-1 : ℤ)))
  · have hhigh : 1 < ‖ξ‖ := lt_of_not_ge hlow
    have hξ : ξ ≠ 0 := norm_pos_iff.mp (lt_trans (by norm_num) hhigh)
    have hpair : (x,ξ) ∈ U ×ˢ ({0}ᶜ : Set (Point d)) := ⟨hKU hx,hξ⟩
    have hpairSmooth : ContDiffAt ℝ ∞ (Function.uncurry a) (x,ξ) :=
      ha.contDiffAt ((hU.prod isClosed_singleton.isOpen_compl).mem_nhds hpair)
    have hax : ContDiffAt ℝ ∞ (fun y => a y ξ) x :=
      hpairSmooth.comp x (contDiffAt_id.prodMk contDiffAt_const)
    rw [iteratedFDeriv_const_smul_apply' (hax.of_le (by simp)),norm_smul]
    have hr := P046.CutoffGeometry.highFrequency_range d ξ
    rw [Real.norm_eq_abs,abs_of_nonneg hr.1]
    have hb : FourierWeights.bracket ξ ≤ 2 * ‖ξ‖ := bracket_le_two_norm hhigh.le
    have hnorm : 0 < ‖ξ‖ := lt_trans (by norm_num) hhigh
    calc
      _ ≤ ‖iteratedFDeriv ℝ m (fun y => a y ξ) x‖ :=
        mul_le_of_le_one_left (norm_nonneg _) hr.2
      _ ≤ B * ‖ξ‖⁻¹ := hjet m hm x hx ξ hξ
      _ ≤ (2*B) * FourierWeights.bracket ξ ^ (-1 : ℤ) := by
        rw [zpow_neg_one]
        have ht : ‖ξ‖⁻¹ ≤ 2 * (FourierWeights.bracket ξ)⁻¹ := by
          have ht' : (1 : ℝ) / ‖ξ‖ ≤ 2 / FourierWeights.bracket ξ :=
            (div_le_div_iff₀ hnorm (FourierWeights.bracket_pos ξ)).mpr (by simpa using hb)
          simpa only [one_div,div_eq_mul_inv,one_mul] using ht'
        calc
          _ ≤ B * (2 * (FourierWeights.bracket ξ)⁻¹) := mul_le_mul_of_nonneg_left ht hB
          _ = _ := by ring

end Homogeneous

end P046.SymbolEstimates
