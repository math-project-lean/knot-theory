import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06SpeedConservation
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
open GC03 GC04 GC05
variable {m : ℕ} {g : MetricCoeff m} {K I O : Set (Coord m)} {D : GC03Data g K I O}
theorem constant_speed {Y : ℝ → Phase m} {a b s t : ℝ} (hy : ∀ r ∈ Icc a b, (Y r).1 ∈ I ∧ HasDerivAt Y (spray g (Y r)) r)
    (hi : IsOpen I) (hs : ∀ p ∈ I, ∀ l j, DifferentiableAt ℝ (fun x => g x l j) p)
    (hp : ∀ p ∈ I, (g p).PosDef) (h₀ : s ∈ Icc a b) (h₁ : t ∈ Icc a b) :
    metricSquare g (Y t).1 (Y t).2 = metricSquare g (Y s).1 (Y s).2 := by
  let E := fun r => metricSquare g (Y r).1 (Y r).2
  have Hz (r) (hr : r ∈ uIcc s t) : HasDerivAt E 0 r := by
    obtain ⟨hrI,eq⟩ := hy r (uIcc_subset_Icc h₀ h₁ hr)
    apply speed_derivative_zero eq (hs _ hrI) _ (hp _ hrI).det_pos.ne'
    filter_upwards [hi.mem_nhds hrI] with x hx
    ext i j; simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hp x hx).isHermitian i) j
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt Hz intervalIntegrable_const
  simpa [E,sub_eq_zero] using ft.symm
def pathLength (g : MetricCoeff m) (q : ℝ → Coord m) (a b : ℝ) : ℝ :=
  ∫ t in a..b, Real.sqrt (metricSquare g (q t) (deriv q t))
theorem normal_log_length (B : GC05Data D) (hi : IsOpen I)
    (hs : ∀ p ∈ I, ∀ l j, DifferentiableAt ℝ (fun x => g x l j) p)
    (hp : ∀ p ∈ I, (g p).PosDef) (u : Phase m) (hu : u ∈ B.chart.target) :
    ∃ Y : ℝ → Phase m, Y 0 = (u.1,(B.chart.symm u).2) ∧ (Y 1).1 = u.2 ∧
      (∀ t ∈ Icc (0:ℝ) 1, (Y t).1 ∈ I ∧ HasDerivAt Y (spray g (Y t)) t) ∧
      pathLength g (fun t => (Y t).1) 0 1 = Real.sqrt (normalSquare B u) := by
  obtain ⟨Y,Y0,Y1,Yd⟩ := normal_connector B u hu
  refine ⟨Y,Y0,Y1,Yd,?_⟩
  have E (t) (ht : t ∈ Icc (0:ℝ) 1) : metricSquare g (Y t).1 (deriv (fun s => (Y s).1) t) = normalSquare B u := by
    have H : HasDerivAt (fun s => (Y s).1) (Y t).2 t := (Yd t ht).2.fst
    rw [H.deriv,constant_speed Yd hi hs hp (show (0:ℝ) ∈ Icc (0:ℝ) 1 by norm_num) ht,Y0]
    rfl
  unfold pathLength
  calc
    _ = ∫ _ : ℝ in (0:ℝ)..1, Real.sqrt (normalSquare B u) := by
      apply intervalIntegral.integral_congr
      intro x hx; exact congrArg Real.sqrt (E x (by simpa using hx))
    _ = _ := by simp
#print axioms constant_speed
#print axioms normal_log_length
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
