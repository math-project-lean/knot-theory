import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06ClosedTrajectories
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
theorem uniform_log_small (A : GC04Data D) (B : GC05Data D) (hK : IsCompact K) (R : ℝ) (hr : 0 < R) :
    ∃ e > 0, ∀ p ∈ K, ∀ x y, dist x p < e → dist y p < e → (x,y) ∈ B.chart.target ∧ ‖(B.chart.symm (x,y)).2‖ < R := by
  let G := B.chart.target ∩ {u | ‖(B.chart.symm u).2‖ < R}
  have oG : IsOpen G := by
    apply isOpen_iff_mem_nhds.mpr
    intro u hu
    have lg := ((B.smooth_inverse _ hu.1).contDiffAt (B.chart.open_target.mem_nhds hu.1)).continuousAt.snd.norm
    exact inter_mem (B.chart.open_target.mem_nhds hu.1) (lg.preimage_mem_nhds (gt_mem_nhds hu.2))
  have inc : ((fun p : Coord m => (p,p)) '' K) ⊆ G := by
    rintro _ ⟨p,pk,rfl⟩
    have src : (p,0) ∈ B.chart.source := B.source_eq ▸ in_tube pk (by simpa using B.positive)
    have ep : B.chart (p,0) = (p,p) := by rw [B.forward]; exact Prod.ext rfl (A.zero p pk)
    have inv := B.chart.left_inv src
    rw [ep] at inv
    exact ⟨by change (p,p) ∈ B.chart.target; rw [←ep]; exact B.chart.map_source src,by change ‖(B.chart.symm (p,p)).2‖ < R; simpa [inv] using hr⟩
  obtain ⟨e,he,hex⟩ := (hK.image (continuous_id.prodMk continuous_id)).exists_thickening_subset_open oG inc
  exact ⟨e,he,fun p pk x y hx hy => hex (Metric.mem_thickening_iff.mpr ⟨(p,p),⟨p,pk,rfl⟩,by simpa [Prod.dist_eq] using And.intro hx hy⟩)⟩
theorem all_speed_uniqueness (A : GC04Data D) (B : GC05Data D) (hK : IsCompact K)
    (hs : ∀ p ∈ I, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) p) (hp : ∀ p ∈ I, (g p).PosDef) :
    ∃ δ > 0, ∀ p ∈ K, ∀ Y : ℝ → Phase m,
      (∀ t ∈ Icc (0:ℝ) 1, dist (Y t).1 p < δ ∧ HasDerivAt Y (spray g (Y t)) t) →
        EqOn Y (normalPath B ((Y 0).1,(Y 1).1)) (Icc 0 1) := by
  let r := B.radius/2
  have hr : 0 < r := half_pos B.positive
  obtain ⟨e,he,small⟩ := uniform_log_small A B hK r hr
  let δ := min e r
  refine ⟨δ,lt_min he hr,?_⟩
  intro p pk Y hy
  let x := (Y 0).1
  let v := (Y 0).2
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have hx := (hy 0 h0).1
  have xr : dist x p < B.radius := (hx.trans_le (min_le_right e r)).trans (half_lt_self B.positive)
  have pair (t) (ht : t ∈ Icc (0:ℝ) 1) := small _ pk x (Y t).1 (hx.trans_le (min_le_left _ _))
    ((hy t ht).1.trans_le (min_le_left _ _))
  have compare (c : ℝ) (hc : c ∈ Icc (0:ℝ) 1) (hv : ‖c • v‖ ≤ r) :
      EqOn (reparam c Y) (normalPath B (B.chart (x,c • v))) (Icc 0 1) ∧
      c • v = (B.chart.symm (x,(Y c).1)).2 := by
    have src : (x,c • v) ∈ B.chart.source := by
      rw [B.source_eq]
      apply Metric.mem_thickening_iff.mpr
      exact ⟨(p,0),⟨p,pk,rfl⟩,by simpa [Prod.dist_eq] using And.intro xr (hv.trans_lt (half_lt_self B.positive))⟩
    let u := B.chart (x,c • v)
    have iu : B.chart.symm u = (x,c • v) := B.chart.left_inv src
    have fu : u.1 = x := by dsimp [u]; rw [B.forward]; rfl
    have T := normalPath_laws A B u (B.chart.map_source src)
    have eq0 : reparam c Y 0 = normalPath B u 0 := by rw [T.1,iu,fu]; simp [reparam,x,v]
    have ct (t) (ht : t ∈ Icc (0:ℝ) 1) : c*t ∈ Icc (0:ℝ) 1 :=
      ⟨mul_nonneg hc.1 ht.1,(by simpa using mul_le_mul_of_nonneg_left ht.2 hc.1 : c*t ≤ c).trans hc.2⟩
    have H := closed_chart_unique hs (fun q hq => (hp q hq).det_pos.ne') 0 1 _ _ eq0
      (fun t ht => ⟨(B.target_box (pair _ (ct t ht)).1).2,reparam_equation _ _ _ _ (hy _ (ct t ht)).2⟩)
      (fun t ht => ⟨(T.2.2 t ht).1,(T.2.2 t ht).2.1⟩)
    refine ⟨H,?_⟩
    have endp := (congrArg Prod.fst (H h1)).trans T.2.1
    have ud : (Y c).1 = u.2 := by simpa [reparam] using endp
    have ux : u = (x,(Y c).1) := Prod.ext fu ud.symm
    rw [←ux,iu]
  have vlt : ‖v‖ < r := by
    by_contra! big
    have nv : 0 < ‖v‖ := hr.trans_le big
    let c := r/‖v‖
    have cp : 0 < c := div_pos hr nv
    have cb : c ≤ 1 := (div_le_one nv).mpr big
    have vs : ‖c • v‖ = r := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos cp]; dsimp [c]; field_simp
    obtain ⟨_,same⟩ := compare c ⟨cp.le,cb⟩ vs.le
    have impossible := (pair c ⟨cp.le,cb⟩).2
    rw [←same,vs] at impossible
    exact lt_irrefl _ impossible
  have cmp := compare 1 h1 (by simpa using vlt.le)
  have ysrc : (x,v) ∈ B.chart.source := by
    rw [B.source_eq]; exact Metric.mem_thickening_iff.mpr ⟨(p,0),⟨p,pk,rfl⟩,by simpa [Prod.dist_eq] using And.intro xr (vlt.trans (half_lt_self B.positive))⟩
  have ep : B.chart (x,v) = (x,(Y 1).1) := by
    have eqEnd := (congrArg Prod.fst (cmp.1 h1)).trans (normalPath_laws A B _ (B.chart.map_source (by simpa using ysrc))).2.1
    apply Prod.ext
    · rw [B.forward]; rfl
    · simpa [reparam] using eqEnd.symm
  intro t ht
  simpa [reparam,ep,x] using cmp.1 ht
#print axioms all_speed_uniqueness
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
