import DG10R983CompactPositive
noncomputable section
set_option autoImplicit false
open Set Filter Metric
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R983
open DG08
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceCapFilledChartedSpace
open GC01
open KnotHolonomy.Dots.SharedGeometry

theorem compact_regular_zeros_parameter_tube
 (U V K : Set E4) (hU : IsOpen U) (hV : IsOpen V) (h0 : (0:E4)∈U)
 (hK : IsCompact K) (hKV : K⊆V) (F : E4×E4→E4)
 (hF : ContDiffOn ℝ 1 F (U×ˢV))
 (hreg : ∀x∈K, F (0,x)=0 → (fderiv ℝ (fun y=>F (0,y)) x).det ≠ 0) :
 ∃δ:ℝ, 0<δ ∧ ∀p, ‖p‖<δ → p∈U ∧
   ∀x∈K, F (p,x)=0 → (fderiv ℝ (fun y=>F (p,y)) x).det ≠ 0 := by
 let D : E4×E4 → E4→L[ℝ]E4 := fun z =>
   (fderiv ℝ F z).comp (ContinuousLinearMap.inr ℝ E4 E4)
 have hD : ContinuousOn D (U×ˢV) :=
   (hF.continuousOn_fderiv_of_isOpen (hU.prod hV) (by norm_num)).clm_comp continuousOn_const
 have heq (p x:E4) (hp:p∈U) (hx:x∈V) :
     fderiv ℝ (fun y=>F (p,y)) x = D (p,x) := by
   have hf : DifferentiableAt ℝ F (p,x) := (hF.contDiffAt ((hU.prod hV).mem_nhds ⟨hp,hx⟩)).differentiableAt (by norm_num)
   have hi := (hasFDerivAt_const (𝕜 := ℝ) p x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)
   exact (hf.hasFDerivAt.comp x hi).fderiv
 let s : E4×E4→ℝ := fun z=>‖F z‖ + |(D z).det|
 have hs : ContinuousOn s (U×ˢV) := hF.continuousOn.norm.add
   (ContinuousLinearMap.continuous_det.comp_continuousOn hD).abs
 have hpos : ∀x∈K, 0<s (0,x) := by
   intro x hx
   by_cases hz : F (0,x)=0
   · have hd : (D (0,x)).det ≠ 0 := by rw [←heq 0 x h0 (hKV hx)]; exact hreg x hx hz
     dsimp [s]
     rw [hz, norm_zero, zero_add]
     exact abs_pos.mpr hd
   · exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hz) (abs_nonneg _)
 obtain ⟨δ,hδ,ht⟩ := compact_positive_parameter_tube U V K hU hV h0 hK hKV s hs hpos
 obtain ⟨ρ,hρ,hρU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
 refine ⟨min δ ρ, lt_min hδ hρ, ?_⟩
 intro p hp
 have hpU : p∈U := hρU (by simpa only [mem_ball,dist_zero_right] using hp.trans_le (min_le_right _ _))
 refine ⟨hpU, ?_⟩
 intro x hx hz
 have hh := ht p (hp.trans_le (min_le_left _ _)) x hx
 dsimp [s] at hh
 rw [hz,norm_zero,zero_add] at hh
 rw [heq p x hpU (hKV hx)]
 exact abs_pos.mp hh
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R983
