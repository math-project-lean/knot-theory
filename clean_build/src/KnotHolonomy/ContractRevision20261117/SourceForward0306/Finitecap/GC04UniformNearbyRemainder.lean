import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC04UnitTimeExp
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
open GC03
theorem near_tube {m : ℕ} {K : Set (Coord m)} {p q v : Coord m} {r : ℝ}
    (hp : p ∈ K) (hq : dist q p < r) (hv : ‖v‖ < r) :
    (q,v) ∈ Metric.thickening r (phaseZero K) := by
  exact Metric.mem_thickening_iff.mpr ⟨(p,0),⟨p,hp,rfl⟩,by simpa [Prod.dist_eq] using And.intro hq hv⟩
/-- Uniform first-order expansion in time over a whole closed initial-velocity
ball. Continuity in the initial data comes from the actual Picard theorem,
transported onto the chosen GC03 family by uniqueness. -/
theorem uniform_nearby_time_remainder {m : ℕ} {g : MetricCoeff m} {K inner outer : Set (Coord m)}
    (D : GC03Data g K inner outer) (hio : inner ⊆ outer) (p : Coord m) (hpk : p ∈ K)
    (hs : ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) p) (hn : (g p).det ≠ 0) :
    ∃ R > 0, R < D.radius ∧ ∀ η > 0, ∃ d > 0, ∀ q : Coord m, dist q p ≤ R → ∀ v : Coord m, ‖v‖ ≤ R →
      ∀ s : ℝ, 0 ≤ s → s < d →
      ‖(D.flow (q,v) s).1 - q - s • v‖ ≤ η * s := by
  obtain ⟨r,hr,e,he,F,hC,hF⟩ := continuous_geodesic_family g (p,0) hs hn
  let R := min r D.radius / 2
  have hR : 0 < R := half_pos (lt_min hr D.radius_pos)
  have hRr : R < r := (half_lt_self (lt_min hr D.radius_pos)).trans_le (min_le_left _ _)
  have hRD : R < D.radius := (half_lt_self (lt_min hr D.radius_pos)).trans_le (min_le_right _ _)
  refine ⟨R,hR,hRD,?_⟩
  intro η hη
  have hu := ((isCompact_closedBall (p,(0 : Coord m)) r).prod (isCompact_Icc (a := -e) (b := e))).uniformContinuousOn_of_continuous hC.snd
  obtain ⟨δ,hδ,hcont⟩ := Metric.uniformContinuousOn_iff.mp hu η hη
  let d := min δ (min e D.time)
  have hd : 0 < d := lt_min hδ (lt_min he D.time_pos)
  have hde : d ≤ e := (min_le_right _ _).trans (min_le_left _ _)
  have hdD : d ≤ D.time := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨d, hd,?_⟩
  intro q hq v hv s hs0 hsd
  have hvb : (q,v) ∈ Metric.closedBall (p,0) r := by
    simpa [Metric.mem_closedBall,Prod.dist_eq] using And.intro (hq.trans hRr.le) (hv.trans hRr.le)
  have hvm := near_tube hpk (hq.trans_lt hRD) (hv.trans_lt hRD)
  have hFv := hF (q,v) hvb
  have sub (t : ℝ) (ht : t ∈ Ioo (-d) d) : t ∈ Ioo (-e) e ∧ t ∈ Icc (-D.time) D.time :=
    ⟨⟨lt_of_le_of_lt (neg_le_neg hde) ht.1,ht.2.trans_le hde⟩,
    ⟨(neg_le_neg hdD).trans ht.1.le,ht.2.le.trans hdD⟩⟩
  have eq : EqOn (D.flow (q,v)) (fun t => F ((q,v),t)) (Ioo (-d) d) :=
    D.unique_in_chart (show (0:ℝ) ∈ Ioo (-d) d from ⟨neg_lt_zero.mpr hd,hd⟩) _ _
      ((D.initial _ hvm).trans hFv.1.symm)
      (fun t ht => hio (D.chart_bound _ hvm _ (sub t ht).2))
      (fun t ht => D.equation _ hvm _ (sub t ht).2)
      (fun t ht => hFv.2 t (sub t ht).1)
  have sus (t : ℝ) (ht : t ∈ Icc 0 s) : t ∈ Ioo (-d) d := ⟨(neg_lt_zero.mpr hd).trans_le ht.1,ht.2.trans_lt hsd⟩
  let f := fun t : ℝ => (D.flow (q,v) t).1 - q - t • v
  have der (t : ℝ) (ht : t ∈ Icc 0 s) : HasDerivAt f ((D.flow (q,v) t).2 - v) t := by
    have H := (solution_components g _ t (D.equation _ hvm t (sub t (sus t ht)).2)).1
    have V : HasDerivAt (fun s : ℝ => s • v) v t := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const v
    apply HasDerivAt.congr_of_eventuallyEq ((H.sub_const q).sub V)
    exact Eventually.of_forall fun _ => rfl
  have bnd (t : ℝ) (ht : t ∈ Icc 0 s) : ‖(D.flow (q,v) t).2 - v‖ ≤ η := by
    have H := (sub t (sus t ht)).1
    have ltδ : t < δ := (sus t ht).2.trans_le (min_le_left _ _)
    have dd : dist ((q,v),t) ((q,v),(0:ℝ)) < δ := by simpa [Prod.dist_eq,Real.dist_eq,abs_of_nonneg ht.1] using And.intro hδ ltδ
    have hv0 : (0:ℝ) ∈ Icc (-e) e := ⟨(neg_lt_zero.mpr he).le,he.le⟩
    have z := hcont ((q,v),t) ⟨hvb,H.1.le,H.2.le⟩ ((q,v),0) ⟨hvb,hv0⟩ dd
    simpa [dist_eq_norm,hFv.1,eq (sus t ht)] using z.le
  have H := (convex_Icc (0:ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (der t ht).hasDerivWithinAt) bnd (show 0 ∈ Icc 0 s from ⟨le_rfl,hs0⟩)
    (show s ∈ Icc 0 s from ⟨hs0,le_rfl⟩)
  simpa [f,D.initial _ hvm,Real.norm_eq_abs,abs_of_nonneg hs0] using H
#print axioms uniform_nearby_time_remainder
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
