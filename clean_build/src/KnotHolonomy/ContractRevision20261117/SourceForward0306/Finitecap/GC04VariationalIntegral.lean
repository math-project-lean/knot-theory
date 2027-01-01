import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC04UnitTimeExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
open GC03
abbrev Phase (m : ℕ) := Coord m × Coord m
abbrev Frame (m : ℕ) := Phase m →L[ℝ] Phase m
def liftedSpray {m : ℕ} (g : MetricCoeff m) (w : Phase m × Frame m) : Phase m × Frame m :=
  (spray g w.1,(fderiv ℝ (spray g) w.1).comp w.2)
theorem liftedSpray_smooth {m : ℕ} (g : MetricCoeff m) (w : Phase m × Frame m)
    (hs : ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) w.1.1)
    (hn : (g w.1.1).det ≠ 0) : ContDiffAt ℝ ∞ (liftedSpray g) w := by
  have S := spray_contDiffAt g w.1 hs hn
  exact (S.comp w contDiffAt_fst).prodMk (((S.fderiv_right (m := ∞) (by simp)).comp w contDiffAt_fst).clm_comp contDiffAt_snd)
/-- The linearized integral equation has an actual operator-valued solution
along THIS chosen geodesic, including at nonzero initial velocities. This is
not yet the identification of that solution with an initial-state derivative. -/
theorem actual_variational_integral {m : ℕ} {g : MetricCoeff m} {K inner outer : Set (Coord m)}
    (D : GC03Data g K inner outer) (hio : inner ⊆ outer)
    (hs : ∀ p ∈ inner, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) p)
    (hn : ∀ p ∈ inner, (g p).det ≠ 0) (z : Phase m)
    (hz : z ∈ Metric.thickening D.radius (phaseZero K)) :
    ∃ δ > 0, δ ≤ D.time ∧ ∃ J : ℝ → Frame m, J 0 = ContinuousLinearMap.id ℝ _ ∧
      (∀ t ∈ Ioo (-δ) δ, HasDerivAt J ((fderiv ℝ (spray g) (D.flow z t)).comp (J t)) t) ∧
      ∀ t ∈ Ico (0:ℝ) δ, J t = ContinuousLinearMap.id ℝ _ +
        ∫ s in (0:ℝ)..t, (fderiv ℝ (spray g) (D.flow z s)).comp (J s) := by
  have hi : z.1 ∈ inner := by
    simpa [D.initial _ hz] using D.chart_bound _ hz 0 ⟨(neg_lt_zero.mpr D.time_pos).le,D.time_pos.le⟩
  let w : Phase m × Frame m := (z,ContinuousLinearMap.id ℝ _)
  have h := (liftedSpray_smooth g w (hs _ hi) (hn _ hi)).of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)
  obtain ⟨r,hr,e,he,H⟩ := h.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt 0
  obtain ⟨Y,h0,hy⟩ := H w (Metric.mem_closedBall_self hr.le)
  simp only [zero_sub, zero_add] at hy
  let δ := min e D.time
  have hd : 0 < δ := lt_min he D.time_pos
  have sub (t : ℝ) (ht : t ∈ Ioo (-δ) δ) : t ∈ Ioo (-e) e ∧ t ∈ Icc (-D.time) D.time :=
    ⟨⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) ht.1,ht.2.trans_le (min_le_left _ _)⟩,
    ⟨(neg_le_neg (min_le_right _ _)).trans ht.1.le,ht.2.le.trans (min_le_right _ _)⟩⟩
  have eq : EqOn (D.flow z) (fun t => (Y t).1) (Ioo (-δ) δ) :=
    D.unique_in_chart (show 0 ∈ Ioo (-δ) δ from ⟨neg_lt_zero.mpr hd,hd⟩) _ _
      ((D.initial _ hz).trans (congrArg Prod.fst h0).symm)
      (fun t ht => hio (D.chart_bound _ hz _ (sub t ht).2))
      (fun t ht => D.equation _ hz _ (sub t ht).2)
      (fun t ht => (hy t (sub t ht).1).fst)
  let J := fun t => (Y t).2
  have j0 : J 0 = ContinuousLinearMap.id ℝ _ := congrArg Prod.snd h0
  have jder (t : ℝ) (ht : t ∈ Ioo (-δ) δ) : HasDerivAt J ((fderiv ℝ (spray g) (D.flow z t)).comp (J t)) t := by
    rw [eq ht]
    exact (hy t (sub t ht).1).snd
  refine ⟨δ,hd,min_le_right _ _,J,j0,jder,?_⟩
  intro t ht
  have incl (s : ℝ) (hs : s ∈ uIcc (0:ℝ) t) : s ∈ Ioo (-δ) δ := by
    rw [uIcc_of_le ht.1] at hs
    exact ⟨(neg_lt_zero.mpr hd).trans_le hs.1, hs.2.trans_lt ht.2⟩
  have hint : ContinuousOn (fun s => (fderiv ℝ (spray g) (D.flow z s)).comp (J s)) (uIcc (0:ℝ) t) := by
    intro s hst
    have hs' := incl s hst
    have hst' := (sub s hs').2
    have hin := D.chart_bound _ hz _ hst'
    have hdf := ((spray_contDiffAt g (D.flow z s) (hs _ hin) (hn _ hin)).fderiv_right (m := ∞) (by simp)).continuousAt
    exact ((hdf.comp (D.equation z hz s hst').continuousAt).clm_comp (jder s hs').continuousAt).continuousWithinAt
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hst => jder s (incl s hst)) hint.intervalIntegrable
  rw [ft,j0]; abel
#print axioms liftedSpray_smooth
#print axioms actual_variational_integral
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
