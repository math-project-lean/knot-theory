import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02PolygonCurve
noncomputable section
set_option autoImplicit false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry

def fullCosts (c x y : Model 4) (r : ℝ) (g : CoordinateMetric) : Set ℝ :=
  Set.range (fun a : ActualPiecewiseCurve c r x y => a.length g)

def puncturedPolygonCosts (c x y : Model 4) (r : ℝ) (g : CoordinateMetric) : Set ℝ :=
  {t | ∃ms, PuncturedPolygon c r x ms y ∧ polygonMetricLength g x ms y = t}

theorem actual_length_infimum_eq {c x y : Model 4} {r : ℝ} (g : CoordinateMetric)
    (hg : ContinuousOn (fun z : Model 4×Model 4=>g z.1 z.2 z.2)
      (Metric.closedBall c r ×ˢ (univ : Set (Model 4))))
    (hx : normalProjection x≠0) (hy : normalProjection y≠0) :
    sInf (fullCosts c x y r g) = sInf (puncturedPolygonCosts c x y r g) := by
  let F := fullCosts c x y r g
  let P := puncturedPolygonCosts c x y r g
  change sInf F = sInf P
  have sub : P ⊆ F := by
    rintro _ ⟨ms,h,rfl⟩
    exact puncturedPolygon_actualCurve g ms h
  have bF : BddBelow F := by
    refine ⟨0,?_⟩
    rintro _ ⟨a,rfl⟩
    exact a.length_nonneg g
  by_cases hn : F.Nonempty
  · obtain ⟨_,a,rfl⟩ := hn
    obtain ⟨ms,h,_⟩ := a.punctured_polygon_approx g hg hx hy 1 zero_lt_one
    have pn : P.Nonempty := ⟨_,ms,h,rfl⟩
    refine le_antisymm (le_csInf pn (fun t ht=>csInf_le bF (sub ht))) (le_csInf ⟨_,a,rfl⟩ ?_)
    rintro _ ⟨b,rfl⟩
    by_contra! bad
    obtain ⟨ws,hw,hd⟩ := b.punctured_polygon_approx g hg hx hy _ (sub_pos.mpr bad)
    have lo := csInf_le (bF.mono sub) (show polygonMetricLength g x ws y ∈ P from ⟨ws,hw,rfl⟩)
    rw [Real.dist_eq] at hd
    have hh := (abs_lt.mp hd).2
    linarith
  · have fe := Set.not_nonempty_iff_eq_empty.mp hn
    have pe : P = ∅ := Set.eq_empty_of_subset_empty (fe ▸ sub)
    rw [fe,pe]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.actual_length_infimum_eq
