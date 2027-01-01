import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06IntrinsicDistance
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
open GC03 GC04 GC05
variable {m : ℕ} {g : MetricCoeff m} {K I O : Set (Coord m)} {D : GC03Data g K I O}
def pathBall (g : MetricCoeff m) (U : Set (Coord m)) (p : Coord m) (r : ℝ) :=
  {q | ∃ L < r, PiecewiseLength g U p q L}
theorem shell_cost (A : GC04Data D) (B : GC05Data D) (hK : IsCompact K) (hi : IsOpen I)
    (hs : ∀ p ∈ I, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) p) (hp : ∀ p ∈ I, (g p).PosDef)
    (r R : ℝ) (hr : 0 < r) (cover : ∀ p ∈ K, ∀ q, dist q p ≤ R → (p,q) ∈ B.chart.target) :
    ∃ c > 0, ∀ p ∈ K, ∀ q, r ≤ dist q p → dist q p ≤ R → c ≤ rho B p q := by
  let Z := Metric.closedBall (0:Coord m) R \ Metric.ball 0 r
  have cp : IsCompact Z := (isCompact_closedBall _ R).diff Metric.isOpen_ball
  let S := (fun u : Phase m => (u.1,u.1+u.2)) '' (K ×ˢ Z)
  have cs : IsCompact S := (hK.prod cp).image (continuous_fst.prodMk (continuous_fst.add continuous_snd))
  have prop (u : Phase m) (hu : u ∈ S) : u.1 ∈ K ∧ dist u.2 u.1 ∈ Icc r R := by
    obtain ⟨⟨p,v⟩,⟨pk,hb,hv⟩,rfl⟩ := hu
    exact ⟨pk,by simpa [dist_eq_norm,Metric.mem_ball] using (not_lt.mp (show ¬ dist v 0 < r from hv)),
      by simpa [dist_eq_norm,Metric.mem_closedBall] using hb⟩
  by_cases ne : S.Nonempty
  · have sub : S ⊆ B.chart.target := fun u hu => cover _ (prop u hu).1 _ (prop u hu).2.2
    have cr := (normal_square_laws B hi hs).1.continuousOn.sqrt
    obtain ⟨z,hz,min⟩ := cs.exists_isMinOn ne (cr.mono sub)
    have neq : z.2 ≠ z.1 := by intro eq; have h := (prop z hz).2.1; rw [eq,dist_self] at h; linarith
    refine ⟨_,positive_rho A B hp _ _ (prop z hz).1 (sub hz) neq,?_⟩
    intro p pk q r₁ r₂
    apply min (a := (p,q))
    refine ⟨(p,q-p),⟨pk,?_,?_⟩,by simp⟩
    · simpa [Metric.mem_closedBall,dist_eq_norm] using r₂
    · simpa [Metric.mem_ball,dist_eq_norm] using r₁
  · refine ⟨1,one_pos,?_⟩
    intro p pk q r₁ r₂
    apply False.elim; apply ne
    refine ⟨(p,q),(p,q-p),⟨pk,?_,?_⟩,by simp⟩
    · simpa [Metric.mem_closedBall,dist_eq_norm] using r₂
    · simpa [Metric.mem_ball,dist_eq_norm] using r₁
theorem pathBall_iff_local (A : GC04Data D) (B : GC05Data D) (hi : IsOpen I)
    (hs : ∀ p ∈ I, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) p) (hp : ∀ p ∈ I, (g p).PosDef)
    (U : Set (Coord m)) (iU : I ⊆ U) (gu : ∀ x ∈ U, ∀ i j, ContinuousAt (fun y => g y i j) x)
    (p : Coord m) (pk : p ∈ K) {R c : ℝ} (hr : 0 < R) (hc : 0 < c)
    (cover : ∀ q, dist q p ≤ R → (p,q) ∈ B.chart.target) (bar : ∀ q, dist q p = R → c ≤ rho B p q)
    (q : Coord m) : q ∈ pathBall g U p c ↔ dist q p < R ∧ rho B p q < c := by
  constructor
  · rintro ⟨l,hl,path⟩
    have L := integrated_barrier A B hi hs hp U gu p R c cover bar path
    have z0 : cutRadius c R (dist p p) (rho B p p) = 0 := by simp [cutRadius,normal_zero A B p pk,hr,hc.le]
    rw [z0,sub_zero] at L
    have short := L.trans_lt hl
    unfold cutRadius at short
    split at short
    · rename_i hx; exact ⟨hx,(min_lt_iff.mp short).resolve_left (lt_irrefl _)⟩
    · exact False.elim (lt_irrefl _ short)
  · rintro ⟨hq,hρ⟩
    exact ⟨rho B p q,hρ,piecewise_mono iU (genuine_competitor A B hi
      (fun y hy i j => (hs y hy i j).differentiableAt (by simp)) hp p q (cover q hq.le))⟩
#print axioms shell_cost
#print axioms pathBall_iff_local
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
