import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06IntrinsicDistance
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
open GC03 GC04 GC05
variable {m : ℕ} {g : MetricCoeff m} {K I O : Set (Coord m)} {D : GC03Data g K I O}
def normalPath (B : GC05Data D) (z : Phase m) : ℝ → Phase m :=
  let w := B.chart.symm z
  let b := D.time/2
  reparam b (D.flow (w.1,b⁻¹ • w.2))
theorem normalPath_laws (A : GC04Data D) (B : GC05Data D) (z : Phase m) (hz : z ∈ B.chart.target) :
    normalPath B z 0 = (z.1,(B.chart.symm z).2) ∧ (normalPath B z 1).1 = z.2 ∧
    ∀ t ∈ Icc (0:ℝ) 1, (normalPath B z t).1 ∈ I ∧
      HasDerivAt (normalPath B z) (spray g (normalPath B z t)) t ∧
      ContDiffAt ℝ ∞ (fun w : Phase m × ℝ => normalPath B w.1 w.2) (z,t) := by
  let v := B.chart.symm z
  let b := D.time/2
  let w : Phase m := (v.1,b⁻¹ • v.2)
  have tw : w ∈ Metric.thickening D.radius (phaseZero K) := (B.tube_bound _ (B.chart.map_target hz)).2
  have ep : endpointPair D v = z := by rw [←B.forward]; exact B.chart.right_inv hz
  have base : v.1 = z.1 := by simpa only [endpointPair] using congrArg Prod.fst ep
  have hb : 0 < b := half_pos D.time_pos
  refine ⟨?_,?_,?_⟩
  · change reparam b (D.flow w) 0 = _
    simp only [reparam,mul_zero,D.initial _ tw]; change (v.1,b • b⁻¹ • v.2) = (z.1,v.2); simp [smul_smul,hb.ne',base]
  · simpa only [normalPath,reparam,mul_one,endpointPair,normalizedExp,v,b,w] using congrArg Prod.snd ep
  · intro t ht
    have h : b*t ∈ Ioo (-D.time) D.time := ⟨(neg_lt_zero.mpr D.time_pos).trans_le (mul_nonneg hb.le ht.1),
      (by simpa using mul_le_mul_of_nonneg_left ht.2 hb.le : b*t ≤ b).trans_lt (half_lt_self D.time_pos)⟩
    refine ⟨D.chart_bound w tw _ ⟨h.1.le,h.2.le⟩,reparam_equation _ _ _ _ (D.equation w tw _ ⟨h.1.le,h.2.le⟩),?_⟩
    have log := ((B.smooth_inverse _ hz).contDiffAt (B.chart.open_target.mem_nhds hz)).comp (z,t) contDiffAt_fst
    let F := fun u : Phase m × ℝ => (((B.chart.symm u.1).1,b⁻¹ • (B.chart.symm u.1).2),b*u.2)
    have c : ContDiffAt ℝ ∞ F (z,t) := (log.fst.prodMk ((contDiffAt_const (c := b⁻¹)).smul log.snd)).prodMk ((contDiffAt_const (c := b)).mul contDiffAt_snd)
    have flow := (A.joint_smooth (w,b*t) ⟨tw,h⟩).contDiffAt ((Metric.isOpen_thickening.prod isOpen_Ioo).mem_nhds ⟨tw,h⟩)
    have a := flow.comp (z,t) c
    let post := fun y : Phase m => (y.1,b • y.2)
    have postc : ContDiff ℝ ∞ post := by dsimp [post]; fun_prop
    have out := postc.contDiffAt.comp (z,t) a
    simpa only [normalPath,reparam,F,b,post,Function.comp_def] using out
theorem uniform_interpolation_bound (A : GC04Data D) (B : GC05Data D) (hK : IsCompact K) (hio : I ⊆ O)
    (R : ℝ) (hr : 0 < R) :
    ∃ δ > 0, ∀ p ∈ K, ∀ x y, dist x p < δ → dist y p < δ →
      (x,y) ∈ B.chart.target ∧ ∀ t ∈ Icc (0:ℝ) 1, dist (normalPath B (x,y) t).1 p < R := by
  let E := Phase m × ℝ
  let C : Set E := ((fun p : Coord m => (p,p)) '' K) ×ˢ Icc (0:ℝ) 1
  have cc : IsCompact C := (hK.image (continuous_id.prodMk continuous_id)).prod isCompact_Icc
  let S : Set E := interior {w | w.1 ∈ B.chart.target ∧ dist (normalPath B w.1 w.2).1 w.1.1 < R/2}
  have sub : C ⊆ S := by
    rintro ⟨z,t⟩ ⟨⟨p,pk,rfl⟩,ht⟩
    have src : (p,0) ∈ B.chart.source := B.source_eq ▸ in_tube pk (by simpa using B.positive)
    have ep : B.chart (p,0) = (p,p) := by rw [B.forward]; exact Prod.ext rfl (A.zero p pk)
    have tg := B.chart.map_source src
    have inv := B.chart.left_inv src
    rw [ep] at tg inv
    have htube := in_tube (v := (0 : Coord m)) pk (by simpa using D.radius_pos)
    let b := D.time/2
    have hb : 0 < b := half_pos D.time_pos
    have time : b*t ∈ Ioo (-D.time) D.time := ⟨(neg_lt_zero.mpr D.time_pos).trans_le (mul_nonneg hb.le ht.1),
      (by simpa using mul_le_mul_of_nonneg_left ht.2 hb.le : b*t ≤ b).trans_lt (half_lt_self D.time_pos)⟩
    have sc := flow_scale D hio p (0 : Coord m) 0 (by norm_num) htube (by simpa using htube) _ time
    have zero : (normalPath B (p,p) t).1 = p := by simpa [normalPath,reparam,inv,b,D.initial _ htube] using congrArg Prod.fst sc
    have cp := ((normalPath_laws A B _ tg).2.2 t ht).2.2.continuousAt.fst
    have distc : ContinuousAt (fun u : E => dist (normalPath B u.1 u.2).1 u.1.1) ((p,p),t) := cp.dist continuousAt_fst.fst
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (B.chart.open_target.mem_nhds tg),
      distc.preimage_mem_nhds (gt_mem_nhds (show dist (normalPath B (p,p) t).1 p < R/2 by rw [zero,dist_self]; exact half_pos hr))] with u hu H
    exact ⟨hu,H⟩
  obtain ⟨d,hd,inc⟩ := cc.exists_thickening_subset_open isOpen_interior sub
  refine ⟨min d (R/2),lt_min hd (half_pos hr),?_⟩
  intro p pk x y hx hy
  have bound (t) (ht : t ∈ Icc (0:ℝ) 1) : (x,y) ∈ B.chart.target ∧ dist (normalPath B (x,y) t).1 x < R/2 := by
    have ins : ((x,y),t) ∈ Metric.thickening d C := Metric.mem_thickening_iff.mpr
      ⟨((p,p),t),⟨⟨p,pk,rfl⟩,ht⟩,by simpa [Prod.dist_eq,hd] using And.intro (hx.trans_le (min_le_left _ _)) (hy.trans_le (min_le_left _ _))⟩
    exact interior_subset (s := {w : E | w.1 ∈ B.chart.target ∧ dist (normalPath B w.1 w.2).1 w.1.1 < R/2}) (inc ins)
  refine ⟨(bound 0 (by norm_num)).1,?_⟩
  intro t ht
  linarith [dist_triangle (normalPath B (x,y) t).1 x p,(bound t ht).2,hx.trans_le (min_le_right d (R/2))]
#print axioms normalPath_laws
#print axioms uniform_interpolation_bound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
