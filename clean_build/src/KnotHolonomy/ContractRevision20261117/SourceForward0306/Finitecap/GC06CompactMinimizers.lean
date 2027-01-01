import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06CompactCurveLimit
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
def broken (B : GC05Data D) (p q x : Coord m) (t : ℝ) : Phase m :=
  ((normalPath B (p,x) t).1,(normalPath B (x,q) t).1)
def brokenCost (B : GC05Data D) (p q x : Coord m) : ℝ := rho B p x + rho B x q
theorem normalPath_length (A : GC04Data D) (B : GC05Data D) (hi : IsOpen I)
    (hs : ∀ p ∈ I, ∀ i j, DifferentiableAt ℝ (fun y => g y i j) p) (hp : ∀ p ∈ I, (g p).PosDef)
    (x y : Coord m) (tg : (x,y) ∈ B.chart.target) :
    pathLength g (fun t => (normalPath B (x,y) t).1) 0 1 = rho B x y := by
  let Y := normalPath B (x,y)
  have H := normalPath_laws A B (x,y) tg
  have d (t) (ht : t ∈ Icc (0:ℝ) 1) : (Y t).1 ∈ I ∧ HasDerivAt Y (spray g (Y t)) t :=
    ⟨(H.2.2 t ht).1,(H.2.2 t ht).2.1⟩
  have E (t) (ht : t ∈ Icc (0:ℝ) 1) : metricSquare g (Y t).1 (deriv (fun s => (Y s).1) t) = normalSquare B (x,y) := by
    have dx : HasDerivAt (fun s => (Y s).1) (Y t).2 t := (d t ht).2.fst
    rw [dx.deriv,constant_speed d hi hs hp (show (0:ℝ) ∈ Icc (0:ℝ) 1 by norm_num) ht]
    change metricSquare g (normalPath B (x,y) 0).1 (normalPath B (x,y) 0).2 = _
    rw [H.1]; rfl
  unfold pathLength
  calc
    _ = ∫ _ : ℝ in (0:ℝ)..1, rho B x y := by
      apply intervalIntegral.integral_congr
      exact fun t ht => congrArg Real.sqrt (E t (by simpa using ht))
    _ = _ := by simp
/-- Arbitrary minimizing sequences in the compact broken-geodesic family, not a preselected
constant geodesic. Both halves converge uniformly along the SAME extracted subsequence. Each
curve's cost is its actual integral length. Both halves, including the limit, remain inside
the same closed compact subset of the original inner box. -/
theorem minimizing_curve_limit (A : GC04Data D) (B : GC05Data D) (hi : IsOpen I)
    (hs : ∀ p ∈ I, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) p) (hp : ∀ p ∈ I, (g p).PosDef)
    (p q : Coord m) (C : Set (Coord m)) (cp : IsCompact C)
    (inT : ∀ x ∈ C, (p,x) ∈ B.chart.target ∧ (x,q) ∈ B.chart.target)
    (z : ℕ → Coord m) (hz : ∀ n, z n ∈ C) (l : ℝ) (hl : Tendsto (brokenCost B p q ∘ z) atTop (𝓝 l)) :
    ∃ S : Set (Coord m), IsCompact S ∧ IsClosed S ∧ S ⊆ I ∧
      (∀ x ∈ C, ∀ t ∈ Icc (0:ℝ) 1, (broken B p q x t).1 ∈ S ∧ (broken B p q x t).2 ∈ S) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ n : ℕ, ∀ t ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1, dist s t < δ →
        dist (broken B p q (z n) s) (broken B p q (z n) t) < ε) ∧
      ∃ x ∈ C, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        pathLength g (fun t => (broken B p q x t).1) 0 1 +
        pathLength g (fun t => (broken B p q x t).2) 0 1 = l ∧
        ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ) 1, dist (broken B p q (z (φ n)) t) (broken B p q x t) < ε := by
  let T := C ×ˢ Icc (0:ℝ) 1
  let F := fun a : Coord m × ℝ => broken B p q a.1 a.2
  have cont : ContinuousOn F T := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    have L := ((normalPath_laws A B _ (inT x hx).1).2.2 t ht).2.2.continuousAt.fst
    have R := ((normalPath_laws A B _ (inT x hx).2).2.2 t ht).2.2.continuousAt.fst
    let P := fun w : Coord m × ℝ => ((p,w.1),w.2)
    let Q := fun w : Coord m × ℝ => ((w.1,q),w.2)
    have P' : ContinuousAt P (x,t) := by dsimp [P]; fun_prop
    have Q' : ContinuousAt Q (x,t) := by dsimp [Q]; fun_prop
    have ll := L.comp (f := P) P'
    have rr := R.comp (f := Q) Q'
    exact (ll.prodMk rr).continuousWithinAt
  have img : IsCompact (F '' T) := (cp.prod isCompact_Icc).image_of_continuousOn cont
  let S := Prod.fst '' (F '' T) ∪ Prod.snd '' (F '' T)
  have cs : IsCompact S := (img.image continuous_fst).union (img.image continuous_snd)
  have sub : S ⊆ I := by
    rintro y (⟨_,⟨⟨x,t⟩,⟨hx,ht⟩,rfl⟩,rfl⟩ | ⟨_,⟨⟨x,t⟩,⟨hx,ht⟩,rfl⟩,rfl⟩)
    · exact ((normalPath_laws A B _ (inT x hx).1).2.2 t ht).1
    · exact ((normalPath_laws A B _ (inT x hx).2).2.2 t ht).1
  have inside (x) (hx : x ∈ C) (t) (ht : t ∈ Icc (0:ℝ) 1) : (broken B p q x t).1 ∈ S ∧ (broken B p q x t).2 ∈ S := by
    have mem : broken B p q x t ∈ F '' T := ⟨(x,t),⟨hx,ht⟩,rfl⟩
    exact ⟨Or.inl ⟨_,mem,rfl⟩,Or.inr ⟨_,mem,rfl⟩⟩
  have cr := (normal_square_laws B hi hs).1.continuousOn.sqrt
  have c : ContinuousOn (brokenCost B p q) C := by
    intro x hx
    have l := (cr.continuousAt (B.chart.open_target.mem_nhds (inT x hx).1)).comp (f := fun x : Coord m => (p,x)) (continuousAt_const.prodMk continuousAt_id)
    have r := (cr.continuousAt (B.chart.open_target.mem_nhds (inT x hx).2)).comp (f := fun x : Coord m => (x,q)) (continuousAt_id.prodMk continuousAt_const)
    exact (l.add r).continuousWithinAt
  obtain ⟨equi,x,hx,φ,strict,val,lim⟩ := compact_curve_limit C cp (broken B p q) cont (brokenCost B p q) c z hz l hl
  have dd := fun x (hx : x ∈ I) i j => (hs x hx i j).differentiableAt (by simp)
  refine ⟨S,cs,cs.isClosed,sub,inside,equi,x,hx,φ,strict,?_,lim⟩
  change pathLength g (fun t => (normalPath B (p,x) t).1) 0 1 + pathLength g (fun t => (normalPath B (x,q) t).1) 0 1 = _
  rw [normalPath_length A B hi dd hp p x (inT x hx).1,normalPath_length A B hi dd hp x q (inT x hx).2]; exact val
#print axioms minimizing_curve_limit
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
