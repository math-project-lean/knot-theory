import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06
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
theorem Hessian_of_slice (F : Phase m → ℝ) (p q v : Coord m) (U : Set (Phase m)) (oU : IsOpen U)
    (hq : (p,q) ∈ U) (C : ContDiffOn ℝ ∞ F U) :
    fderiv ℝ (fderiv ℝ (fun y => F (p,y))) q v v = ordinaryHessian F (p,q) v := by
  let f := fun y => F (p,y)
  let line := fun t : ℝ => q+t • v
  let line2 := fun t : ℝ => (p,line t)
  have z : line 0 = q := by simp [line]
  have zz : line2 0 = (p,q) := by simp [line2,z]
  have td : HasDerivAt line v 0 := by simpa [line] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add q
  have sd : HasDerivAt line2 (0,v) 0 := (hasDerivAt_const (0:ℝ) p).prodMk td
  let L := (0 : Coord m →L[ℝ] Coord m).prod (ContinuousLinearMap.id ℝ (Coord m))
  have P (x : Coord m) : HasFDerivAt (fun y : Coord m => (p,y)) L x :=
    (hasFDerivAt_const p x).prodMk (hasFDerivAt_id x)
  have sf (x : Coord m) (h : (p,x) ∈ U) : ContDiffAt ℝ ∞ f x := by
    have c : ContDiffAt ℝ ∞ (fun y : Coord m => (p,y)) x := contDiffAt_const.prodMk contDiffAt_id
    have E := ((C _ h).contDiffAt (oU.mem_nhds h)).comp x c
    exact E
  have eq (x : Coord m) (h : (p,x) ∈ U) :
      fderiv ℝ f x v = fderiv ℝ F (p,x) (0,v) := by
    have aD := ((C _ h).contDiffAt (oU.mem_nhds h)).differentiableAt (by simp)
    have hh : HasFDerivAt f ((fderiv ℝ F (p,x)).comp L) x := aD.hasFDerivAt.comp x (P x)
    rw [hh.fderiv]; rfl
  have near : (fun t => fderiv ℝ f (line t) v) =ᶠ[𝓝 0] fun t => fderiv ℝ F (line2 t) (0,v) := by
    filter_upwards [sd.continuousAt.preimage_mem_nhds (oU.mem_nhds (zz ▸ hq))] with t ht
    exact eq _ ht
  have fd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) q) (line 0) := by
    rw [z]; exact (((sf q hq).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have FD : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (p,q)) (line2 0) := by
    rw [zz]; exact ((((C _ hq).contDiffAt (oU.mem_nhds hq)).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h1 := (fd.comp_hasDerivAt 0 td).clm_apply (hasDerivAt_const (0:ℝ) v)
  have h2 := (FD.comp_hasDerivAt 0 sd).clm_apply (hasDerivAt_const (0:ℝ) ((0,v) : Phase m))
  exact (by simpa only [Function.comp_def,map_zero,add_zero] using h1 :
    HasDerivAt (fun t => fderiv ℝ f (line t) v) _ 0).unique
    ((by simpa only [ordinaryHessian,Function.comp_def,map_zero,add_zero] using h2 :
      HasDerivAt (fun t => fderiv ℝ F (line2 t) (0,v)) _ 0).congr_of_eventuallyEq near)
theorem actual_anchor_hessian (B : GC05Data D) (C : GC06Data B) (hi : IsOpen I)
    (hs : ∀ p ∈ I, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) p) :
    ∃ r > 0, ∀ p ∈ K, ∀ q, dist q p < r →
      let d := fun y => (intrinsicBoxDistance g O p y)^2
      ContDiffAt ℝ ∞ d q ∧ ∀ v : Coord m, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ d) q v v := by
  obtain ⟨δ,hd,_,law⟩ := C.distance_smooth_minimum
  obtain ⟨R,hr,pos⟩ := C.positive_hessian
  refine ⟨min δ R,lt_min hd hr,?_⟩
  intro p pk q hq d
  have h := lt_min_iff.mp hq
  have tg := (law p pk q h.1).1
  have germ : d =ᶠ[𝓝 q] fun y => normalSquare B (p,y) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (show q ∈ Metric.ball p δ from h.1)] with y hy
    exact (law p pk y hy).2.2.1
  have sf := ((normal_square_laws B hi hs).1 _ tg).contDiffAt (B.chart.open_target.mem_nhds tg)
  have cm : ContDiffAt ℝ ∞ (fun y : Coord m => (p,y)) q := contDiffAt_const.prodMk contDiffAt_id
  have reg := sf.comp q cm
  refine ⟨reg.congr_of_eventuallyEq germ,?_⟩
  intro v hv
  rw [germ.fderiv.fderiv_eq,Hessian_of_slice _ _ _ _ _ B.chart.open_target tg (normal_square_laws B hi hs).1]
  exact (pos p pk q h.2 v hv).1
#print axioms actual_anchor_hessian
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
