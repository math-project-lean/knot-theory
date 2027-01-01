import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11CommonClosedNormalStar
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC11
open GC03 GC04 GC05 GC06
variable {m : ℕ} {g : MetricCoeff m} {K I O : Set (Coord m)} {D : GC03Data g K I O}
/-- Correct the normal coordinates by the derivative of their actual inverse at
the ray origin. This normalization works with either incoming chart sign. -/
theorem positive_normal_log_on_star (B : GC05Data D) (p : Coord m) (A : Set (Coord m))
    (dom : ∀ a ∈ A,(p,a) ∈ B.chart.target) (zero : 0 ∈ normalLog B p '' A)
    (star : StarConvex ℝ 0 (normalLog B p '' A)) :
    let f := normalLog B p
    let ex := fun v : Coord m => (B.chart (p,v)).2
    let L := fderiv ℝ ex 0
    L.det ≠ 0 ∧ StarConvex ℝ 0 ((fun a => L (f a)) '' A) ∧
    ∀ a ∈ A, 0 < (fderiv ℝ (fun b => L (f b)) a).det := by
  intro f ex L
  let U := (fun y : Coord m => (p,y)) ⁻¹' B.chart.target
  let V := (fun v : Coord m => (p,v)) ⁻¹' B.chart.source
  obtain ⟨ou,ov,sf,se,fm,em,le,lf⟩ := normalLog_coordinates B p
  have invEq {a : Coord m} (ha : a ∈ U) : ex (f a) = a := le ha
  have inv (a : Coord m) (ha : a ∈ U) :
      (fderiv ℝ ex (f a)).det * (fderiv ℝ f a).det = 1 := by
    have df := ((sf.contDiffAt (ou.mem_nhds ha)).differentiableAt (by simp))
    have de := ((se.contDiffAt (ov.mem_nhds (fm ha))).differentiableAt (by simp))
    have eq : ex ∘ f =ᶠ[𝓝 a] id := by filter_upwards [ou.mem_nhds ha] with t ht; exact invEq ht
    have he := fderiv_comp a de df
    rw [eq.fderiv_eq,fderiv_id] at he
    have hh := congrArg ContinuousLinearMap.det he
    simpa [ContinuousLinearMap.det,LinearMap.det_comp] using hh.symm
  obtain ⟨a0,ha0,fa0⟩ := zero
  have inv0 := inv a0 (dom a0 ha0)
  change f a0 = 0 at fa0
  rw [fa0] at inv0
  have nz : L.det ≠ 0 := by intro hz; change (fderiv ℝ ex 0).det = 0 at hz; rw [hz] at inv0; norm_num at inv0
  refine ⟨nz,?_,?_⟩
  · intro z hz α β hα hβ hab
    obtain ⟨a,ha,rfl⟩ := hz
    obtain ⟨b,hb,eq⟩ := star (mem_image_of_mem (normalLog B p) ha) hα hβ hab
    refine ⟨b,hb,?_⟩
    change L (f b) = _
    change f b = _ at eq
    rw [eq]; simp; rfl
  · intro a ha
    let t := fun r : ℝ => r • f a
    have tv : MapsTo t (Icc 0 1) V := by
      intro r hr
      have rr := star (mem_image_of_mem (normalLog B p) ha) (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel 1 r)
      simp only [smul_zero,zero_add] at rr
      obtain ⟨b,hb,he⟩ := rr
      change r • normalLog B p a ∈ V
      rw [← he]; exact fm (dom b hb)
    let v := fun r : ℝ => L.det * (fderiv ℝ f (ex (t r))).det
    have ct : Continuous t := continuous_id.smul continuous_const
    have ce : ContinuousOn (ex ∘ t) (Icc 0 1) := se.continuousOn.comp ct.continuousOn tv
    have cf : ContinuousOn (fderiv ℝ f) U := sf.continuousOn_fderiv_of_isOpen ou (by simp)
    have cv : ContinuousOn v (Icc 0 1) := continuousOn_const.mul
      (ContinuousLinearMap.continuous_det.comp_continuousOn (cf.comp ce (fun r hr => em (tv hr))))
    have non (r : ℝ) (hr : r ∈ Icc 0 1) : v r ≠ 0 := by
      apply mul_ne_zero nz
      intro hz
      have h := inv _ (em (tv hr))
      rw [hz,mul_zero] at h; norm_num at h
    have v0 : v 0 = 1 := by
      change L.det * (fderiv ℝ f (ex ((0:ℝ) • f a))).det = 1
      rw [zero_smul,← fa0,invEq (dom a0 ha0)]; exact inv0
    have v1 : 0 < v 1 := by
      by_contra! bad
      obtain ⟨r,hr,he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) (cv.neg) (show 0 ∈ Icc (-v 0) (-v 1) by rw [v0]; exact ⟨by norm_num,neg_nonneg.mpr bad⟩)
      exact non r hr (neg_eq_zero.mp he)
    change 0 < L.det * (fderiv ℝ f (ex ((1:ℝ) • f a))).det at v1
    rw [one_smul,invEq (dom a ha)] at v1
    have df := (sf.contDiffAt (ou.mem_nhds (dom a ha))).differentiableAt (by simp)
    have eq := fderiv_comp a L.differentiableAt df
    change fderiv ℝ (fun b => L (f b)) a = _ at eq
    rw [eq,L.fderiv]
    change 0 < LinearMap.det (L.toLinearMap.comp (fderiv ℝ f a).toLinearMap)
    rw [LinearMap.det_comp]
    exact v1
#print axioms positive_normal_log_on_star
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC11
