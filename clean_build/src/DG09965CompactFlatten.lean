import DG09965DeterminantBounds
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG09965
/-- Genuine two-point Taylor control, not a finite list of maps. -/
theorem strict_local_approx {d : ℕ} {f : Coord d → Coord d}
    {A : Coord d →L[ℝ] Coord d} {x : Coord d}
    (h : HasStrictFDerivAt f A x) (δ : ℝ≥0) (hδ : 0<δ) :
    ∃r:ℝ, 0<r ∧ ApproximatesLinearOn f A (Metric.ball x r) δ := by
  have ev : ∀ᶠ p : Coord d × Coord d in 𝓝 (x,x),
      ‖f p.1 - f p.2 - A (p.1-p.2)‖ ≤ (δ:ℝ)*‖p.1-p.2‖ :=
    h.isLittleO.bound (show (0:ℝ)<δ from hδ)
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp ev
  refine ⟨r,hr,?_⟩
  rw [ApproximatesLinearOn.eq_1]
  intro a ha b hb'
  exact @hb (a,b) (show (a,b)∈Metric.ball (x,x) r from by simpa only [Metric.mem_ball, Prod.dist_eq, max_lt_iff] using And.intro ha hb')
/-- A compact critical piece has a FINITE open cover by genuine Taylor
flattening neighborhoods, each centered on that SAME critical piece.
Every subset of a chosen neighborhood obeys the desired image bound.
This alone does not assert a bounded-overlap mesh or sum-of-volumes bound. -/
theorem compact_finite_flatten {d : ℕ} (f : Coord d → Coord d)
    (U K : Set (Coord d)) (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (hK : IsCompact K) (hKU : K⊆U) (hz : ∀x∈K, (fderiv ℝ f x).det=0)
    (m : ℝ≥0) (hm : 0<m) :
    ∃ (r : K → ℝ) (t : Finset K), (∀x,0<r x) ∧
      K ⊆ ⋃ x∈t, Metric.ball x.val (r x) ∧
      ∀x∈t, ∀s⊆Metric.ball x.val (r x), volume (f '' s) ≤ (m:ℝ≥0∞)*volume s := by
  classical
  have all (x:K) : ∃r:ℝ,0<r ∧ ∀s⊆Metric.ball x.val r,
      volume (f '' s) ≤ (m:ℝ≥0∞)*volume s := by
    have hp : ∀ᶠ δ:ℝ≥0 in 𝓝[Ioi 0] 0,0<δ := self_mem_nhdsWithin
    obtain ⟨δ,hb,hδ⟩ := ((singular_flattening (fderiv ℝ f x.val) (hz _ x.property) m hm).and hp).exists
    have hs := (hf.contDiffAt (hU.mem_nhds (hKU x.property))).hasStrictFDerivAt (by norm_num)
    obtain ⟨r,hr,ha⟩ := strict_local_approx hs δ hδ
    exact ⟨r,hr,fun s hsub => hb s f (ha.mono_set hsub)⟩
  choose r hr hb using all
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover (fun x:K => Metric.ball x.val (r x))
    (fun _ => Metric.isOpen_ball) (by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (hr ⟨x,hx⟩)⟩)
  exact ⟨r,t,hr,ht,fun x _ => hb x⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG09965
