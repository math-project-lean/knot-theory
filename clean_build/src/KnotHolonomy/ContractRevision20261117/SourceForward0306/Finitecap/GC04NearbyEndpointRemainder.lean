import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC04UniformNearbyRemainder
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
open GC03
theorem nearby_endpoint_remainder {m : ℕ} {g : MetricCoeff m} {K inner outer : Set (Coord m)}
    (D : GC03Data g K inner outer) (hio : inner ⊆ outer) (p : Coord m) (hpk : p ∈ K)
    (hs : ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) p) (hn : (g p).det ≠ 0)
    (τ : ℝ) (ht : 0 < τ) (htD : τ < D.time) :
    ∀ η > 0, ∃ δ > 0, ∀ q v : Coord m, dist q p < δ → ‖v‖ < δ →
      ‖normalizedExp D q τ v - q - v‖ ≤ η*‖v‖ := by
  obtain ⟨R,hR,hRD,rem⟩ := uniform_nearby_time_remainder D hio p hpk hs hn
  have hτ : τ ∈ Ioo (-D.time) D.time := ⟨(neg_lt_zero.mpr D.time_pos).trans ht,htD⟩
  intro η hη
  obtain ⟨d,hd,H⟩ := rem (η*R) (mul_pos hη hR)
  refine ⟨min R (min (R*τ) (R*d)),lt_min hR (lt_min (mul_pos hR ht) (mul_pos hR hd)),?_⟩
  intro q v hq hvel
  have hqR := hq.trans_le (min_le_left _ _)
  have hv := hvel.trans_le (min_le_right _ _)
  have hzero := near_tube (v := (0 : Coord m)) hpk (hqR.trans hRD) (by simpa using D.radius_pos)
  have ez : normalizedExp D q τ 0 = q := by
    have h := flow_scale D hio q (0 : Coord m) 0 (by norm_num) hzero (by simpa using hzero) τ hτ
    simpa [normalizedExp,reparam,D.initial _ hzero] using congrArg Prod.fst h
  by_cases vz : v = 0
  · simp [vz,ez]
  have vn : 0 < ‖v‖ := norm_pos_iff.mpr vz
  let s := ‖v‖ / R
  let w := (R / ‖v‖) • v
  have hsp : 0 < s := div_pos vn hR
  have hsd : s < d := (div_lt_iff₀ hR).mpr (by simpa [mul_comm] using lt_of_lt_of_le hv (min_le_right _ _))
  have hst : s < τ := (div_lt_iff₀ hR).mpr (by simpa [mul_comm] using lt_of_lt_of_le hv (min_le_left _ _))
  have wn : ‖w‖ = R := by
    rw [show w = (R / ‖v‖) • v from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hR vn)]
    field_simp
  have sw : s • w = v := by
    dsimp [s,w]; rw [smul_smul]; field_simp; exact one_smul ℝ v
  have cs : (s/τ)*τ = s := div_mul_cancel₀ s ht.ne'
  have cw : (s/τ) • w = τ⁻¹ • v := by
    calc
      _ = (τ⁻¹ * s) • w := congrArg (fun r : ℝ => r • w) (by ring)
      _ = τ⁻¹ • (s • w) := (smul_smul τ⁻¹ s w).symm
      _ = _ := congrArg (fun u : Coord m => τ⁻¹ • u) sw
  have hc : |s/τ| ≤ 1 := by rw [abs_of_pos (div_pos hsp ht)]; exact (div_le_one ht).mpr hst.le
  have tube := near_tube hpk (hqR.trans hRD) (wn.trans_lt hRD)
  have tube2 : (q,(s/τ) • w) ∈ Metric.thickening D.radius (phaseZero K) := by
    apply near_tube hpk (hqR.trans hRD)
    rw [norm_smul, Real.norm_eq_abs, wn]
    exact (mul_le_of_le_one_left hR.le hc).trans_lt hRD
  have sc := congrArg Prod.fst (flow_scale D hio q w (s/τ) hc tube tube2 τ hτ)
  have eq : normalizedExp D q τ v = (D.flow (q,w) s).1 := by simpa [normalizedExp,reparam,cs,cw] using sc
  rw [eq,← sw]
  have hb := H q hqR.le w wn.le s hsp.le hsd
  calc
    _ ≤ η * R * s := hb
    _ = η * ‖s • w‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hsp,wn]; ring
#print axioms nearby_endpoint_remainder
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
