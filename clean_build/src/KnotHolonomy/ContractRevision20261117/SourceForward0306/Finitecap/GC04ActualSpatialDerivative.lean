import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC04OperatorCylinder
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC04TwoSidedGronwall
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
open GC03
/-- True Fréchet derivative of the actual chosen geodesic in all initial
phase variables. The same J, spatial ball, and symmetric time interval work
for every point, including nonzero initial velocities. -/
theorem actual_spatial_derivative {m : ℕ} {g : MetricCoeff m} {K inner outer : Set (Coord m)}
    (D : GC03Data g K inner outer) (hi : IsOpen inner) (hio : inner ⊆ outer)
    (hs : ∀ p ∈ inner, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) p)
    (hn : ∀ p ∈ inner, (g p).det ≠ 0) (z : Phase m)
    (hz : z ∈ Metric.thickening D.radius (phaseZero K)) :
    ∃ a > 0, ∃ T > 0, T < D.time ∧ ∃ J : Phase m × ℝ → Frame m,
      ContinuousOn J (Metric.ball z a ×ˢ Icc (-T) T) ∧
      ∀ w ∈ Metric.ball z a, w ∈ Metric.thickening D.radius (phaseZero K) ∧
      J (w,0) = ContinuousLinearMap.id ℝ _ ∧ ∀ t ∈ Icc (-T) T,
      HasFDerivAt (fun x => D.flow x t) (J (w,t)) w ∧
      HasDerivAt (fun s => J (w,s)) ((fderiv ℝ (spray g) (D.flow w t)).comp (J (w,t))) t := by
  have zi : z.1 ∈ inner := by
    simpa [D.initial _ hz] using D.chart_bound _ hz 0 ⟨(neg_lt_zero.mpr D.time_pos).le,D.time_pos.le⟩
  obtain ⟨r,hr,M,hM,L,hL,bound⟩ := local_quadratic_spray g inner hi hs hn z zi
  obtain ⟨a,ha,T,hT,hTD,J,hC,H⟩ := operator_cylinder D hio hs hn z hz r hr
  refine ⟨a,ha,T,hT,hTD,J,hC,?_⟩
  intro w hw
  obtain ⟨hwTube,J0,Jd⟩ := H w hw
  refine ⟨hwTube,J0,?_⟩
  intro t ht
  refine ⟨?_,(Jd t ht).2⟩
  let C := L * Real.exp (M*T)^2 / M * (Real.exp (M*T)-1)
  have eqsol (x) (hx : x ∈ Metric.ball z a) (s : ℝ) (ht : s ∈ Icc (-T) T) :
      HasDerivAt (D.flow x) (spray g (D.flow x s)) s ∧ D.flow x s ∈ Metric.ball z r :=
    ⟨D.equation x (H x hx).1 _ ⟨(neg_le_neg hTD.le).trans ht.1,ht.2.trans hTD.le⟩,
     ((H x hx).2.2 s ht).1⟩
  have quadratic (h : Phase m) (hx : w+h ∈ Metric.ball z a) :
      ‖D.flow (w+h) t - D.flow w t - J (w,t) h‖ ≤ C*‖h‖^2 :=
    two_sided_gronwall (spray g) (fderiv ℝ (spray g)) (Metric.ball z r) M L T hM hL hT.le bound
      (D.flow w) (D.flow (w+h)) (fun s => J (w,s)) w h (D.initial _ hwTube)
      (D.initial _ (H _ hx).1) J0 (eqsol w hw) (eqsol _ hx) (fun s hs => (Jd s hs).2) t ht
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  have cn : 0 < |C|+1 := by positivity
  have hw' := Metric.mem_ball.mp hw
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨min (a-dist w z) (ε/(|C|+1)),lt_min (sub_pos.mpr hw') (div_pos hε cn),?_⟩
  intro h hh
  rw [dist_zero_right] at hh
  have wh : w+h ∈ Metric.ball z a := by
    apply Metric.mem_ball.mpr
    calc
      _ ≤ dist (w+h) w + dist w z := dist_triangle _ _ _
      _ = ‖h‖ + dist w z := by simp [dist_eq_norm]
      _ < a := by linarith [hh.trans_le (min_le_left _ _)]
  have small := (lt_div_iff₀ cn).mp (hh.trans_le (min_le_right _ _))
  calc
    _ ≤ C*‖h‖^2 := quadratic h wh
    _ ≤ (|C|+1)*‖h‖^2 := mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (sq_nonneg _)
    _ = (‖h‖*(|C|+1))*‖h‖ := by ring
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right small.le (norm_nonneg _)
#print axioms actual_spatial_derivative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
