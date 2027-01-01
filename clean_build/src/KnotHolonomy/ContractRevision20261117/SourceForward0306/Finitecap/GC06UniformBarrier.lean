import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06LogGradient

set_option maxHeartbeats 8000000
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
def rho (B : GC05Data D) (p q : Coord m) : ℝ := Real.sqrt (normalSquare B (p,q))
theorem normal_zero (A : GC04Data D) (B : GC05Data D) (p : Coord m) (pk : p ∈ K) : rho B p p = 0 := by
  have src : (p,0) ∈ B.chart.source := B.source_eq ▸ in_tube pk (by simpa using B.positive)
  have eq : B.chart (p,0) = (p,p) := by rw [B.forward]; exact Prod.ext rfl (A.zero p pk)
  have inv := B.chart.left_inv src
  rw [eq] at inv
  simp [rho,normalSquare,inv,metricSquare]
theorem positive_rho (A : GC04Data D) (B : GC05Data D) (hp : ∀ p ∈ I, (g p).PosDef)
    (p q : Coord m) (pk : p ∈ K) (ht : (p,q) ∈ B.chart.target) (neq : q ≠ p) : 0 < rho B p q := by
  apply Real.sqrt_pos.mpr
  apply metricSquare_pos (hp _ (B.target_box ht).1)
  intro zero
  have ep := B.chart.right_inv ht; rw [B.forward] at ep
  have pE : (B.chart.symm (p,q)).1 = p := by simpa only [endpointPair] using congrArg Prod.fst ep
  have sE := congrArg Prod.snd ep
  simp only [endpointPair,pE,zero,A.zero p pk] at sE
  exact neq sE.symm
theorem uniform_radial_barrier (A : GC04Data D) (B : GC05Data D) (hK : IsCompact K) (hi : IsOpen I)
    (hs : ∀ p ∈ I, ∀ l j, ContDiffAt ℝ ∞ (fun y => g y l j) p) (hp : ∀ p ∈ I, (g p).PosDef) :
    ∃ R > 0, ∃ c > 0, ∃ δ > 0, δ ≤ R ∧
      (∀ p ∈ K, ∀ q, dist q p ≤ R → (p,q) ∈ B.chart.target) ∧
      (∀ p ∈ K, ∀ q, dist q p = R → c ≤ rho B p q) ∧
      (∀ p ∈ K, ∀ q, dist q p < δ → rho B p q < c) := by
  classical
  let R := B.targetRadius/2
  have hr : 0 < R := half_pos B.targetPositive
  have cover (p) (pk : p ∈ K) (q : Coord m) (hq : dist q p ≤ R) : (p,q) ∈ B.chart.target := by
    apply B.target_uniform
    apply Metric.mem_thickening_iff.mpr
    exact ⟨(p,p),⟨p,pk,rfl⟩,by simpa [Prod.dist_eq,B.targetPositive] using hq.trans_lt (half_lt_self B.targetPositive)⟩
  let S := (fun u : Phase m => (u.1,u.1+u.2)) '' (K ×ˢ Metric.sphere (0:Coord m) R)
  have cs : IsCompact S := (hK.prod (isCompact_sphere _ R)).image (continuous_fst.prodMk (continuous_fst.add continuous_snd))
  have mem (p q : Coord m) (pk : p ∈ K) (h : dist q p = R) : (p,q) ∈ S :=
    ⟨(p,q-p),⟨pk,by simpa [Metric.mem_sphere,dist_eq_norm] using h⟩,by simp⟩
  have outside (u : Phase m) (hu : u ∈ S) : u.1 ∈ K ∧ dist u.2 u.1 = R := by
    obtain ⟨⟨p,v⟩,⟨pk,hv⟩,rfl⟩ := hu
    exact ⟨pk,by simpa [dist_eq_norm,Metric.mem_sphere] using hv⟩
  have cr := (normal_square_laws B hi hs).1.continuousOn.sqrt
  have cc : ∃ c > 0, ∀ u ∈ S, c ≤ rho B u.1 u.2 := by
    by_cases ne : S.Nonempty
    · have sub : S ⊆ B.chart.target := fun u hu => cover _ (outside u hu).1 _ (outside u hu).2.le
      obtain ⟨u,hu,min⟩ := cs.exists_isMinOn ne (cr.mono sub)
      have h := outside u hu
      have neq : u.2 ≠ u.1 := by intro eq; exact hr.ne (by simpa [eq] using h.2)
      exact ⟨_,positive_rho A B hp _ _ h.1 (sub hu) neq,fun x hx => min hx⟩
    · exact ⟨1,one_pos,fun u hu => False.elim (ne ⟨u,hu⟩)⟩
  obtain ⟨c,hc,cb⟩ := cc
  let U := B.chart.target ∩ {u | Real.sqrt (normalSquare B u) < c}
  have ou : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr; intro u hu
    exact inter_mem (B.chart.open_target.mem_nhds hu.1) ((cr.continuousAt (B.chart.open_target.mem_nhds hu.1)).preimage_mem_nhds (gt_mem_nhds hu.2))
  have sub : ((fun p => (p,p)) '' K) ⊆ U := by
    rintro _ ⟨p,pk,rfl⟩
    exact ⟨cover p pk p (by simpa using hr.le),by change rho B p p < c; rwa [normal_zero A B p pk]⟩
  obtain ⟨d,hd,inc⟩ := (hK.image (continuous_id.prodMk continuous_id)).exists_thickening_subset_open ou sub
  refine ⟨R,hr,c,hc,min R d,lt_min hr hd,min_le_left _ _,cover,fun p pk q h => cb _ (mem _ _ pk h),?_⟩
  intro p pk q h
  have hq := h.trans_le (min_le_right R d)
  exact (inc (Metric.mem_thickening_iff.mpr ⟨(p,p),⟨p,pk,rfl⟩,by simpa [Prod.dist_eq,hd] using hq⟩)).2
#print axioms uniform_radial_barrier
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
