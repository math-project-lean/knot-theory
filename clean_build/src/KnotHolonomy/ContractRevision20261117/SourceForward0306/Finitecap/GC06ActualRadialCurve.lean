import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06RadialLength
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
inductive PiecewiseLength (g : MetricCoeff m) (U : Set (Coord m)) : Coord m → Coord m → ℝ → Prop where
  | seg (X : ℝ → Coord m) (a b : ℝ) (hab : a ≤ b) (reg : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 X t)
      (inside : MapsTo X (Icc a b) U) : PiecewiseLength g U (X a) (X b) (pathLength g X a b)
  | join {x y z : Coord m} {l k : ℝ} : PiecewiseLength g U x y l → PiecewiseLength g U y z k →
      PiecewiseLength g U x z (l+k)
def intrinsicBoxDistance (g : MetricCoeff m) (U : Set (Coord m)) (p q : Coord m) : ℝ :=
  sInf {l | PiecewiseLength g U p q l}
theorem genuine_competitor (A : GC04Data D) (B : GC05Data D) (hi : IsOpen I)
    (hs : ∀ p ∈ I, ∀ l j, DifferentiableAt ℝ (fun y => g y l j) p) (hp : ∀ p ∈ I, (g p).PosDef)
    (p q : Coord m) (htgt : (p,q) ∈ B.chart.target) :
    PiecewiseLength g I p q (Real.sqrt (normalSquare B (p,q))) := by
  let z := B.chart.symm (p,q)
  let b := D.time/2
  let w : Phase m := (z.1,b⁻¹ • z.2)
  let Y := reparam b (D.flow w)
  let X := fun t => (Y t).1
  have hw := B.tube_bound _ (B.chart.map_target htgt)
  have tw : w ∈ Metric.thickening D.radius (phaseZero K) := hw.2
  have ep : endpointPair D z = (p,q) := by rw [←B.forward]; exact B.chart.right_inv htgt
  have zp : z.1 = p := by simpa only [endpointPair] using congrArg Prod.fst ep
  have hb : 0 < b := half_pos D.time_pos
  have tIn (t) (ht : t ∈ Icc (0:ℝ) 1) : b*t ∈ Ioo (-D.time) D.time :=
    ⟨(neg_lt_zero.mpr D.time_pos).trans_le (mul_nonneg hb.le ht.1),
      (by simpa using mul_le_mul_of_nonneg_left ht.2 hb.le : b*t ≤ b).trans_lt (half_lt_self D.time_pos)⟩
  have eqn (t) (ht : t ∈ Icc (0:ℝ) 1) :
      X t ∈ I ∧ HasDerivAt Y (spray g (Y t)) t := by
    have h := tIn t ht
    exact ⟨D.chart_bound w tw _ ⟨h.1.le,h.2.le⟩,reparam_equation g b t _ (D.equation w tw _ ⟨h.1.le,h.2.le⟩)⟩
  have reg (t) (ht : t ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ 1 X t := by
    have atp := (A.joint_smooth (w,b*t) ⟨tw,tIn t ht⟩).contDiffAt
      ((Metric.isOpen_thickening.prod isOpen_Ioo).mem_nhds ⟨tw,tIn t ht⟩)
    have T : ContDiffAt ℝ ∞ (fun s : ℝ => (w,b*s)) t := by fun_prop
    have HH := (atp.comp t T).fst
    have full : ContDiffAt ℝ ∞ X t := by simpa only [X,Y,reparam,Function.comp_def] using HH
    exact full.of_le (by simp)
  have Y0 : Y 0 = (p,z.2) := by
    simp only [Y,reparam,mul_zero,D.initial _ tw]; change (z.1,b • b⁻¹ • z.2) = (p,z.2)
    simp [smul_smul,hb.ne',zp]
  have X0 : X 0 = p := congrArg Prod.fst Y0
  have X1 : X 1 = q := by simpa only [X,Y,reparam,mul_one,endpointPair,normalizedExp,b,w] using congrArg Prod.snd ep
  have E (t) (ht : t ∈ Icc (0:ℝ) 1) : metricSquare g (X t) (deriv X t) = normalSquare B (p,q) := by
    have H : HasDerivAt X (Y t).2 t := (eqn t ht).2.fst
    rw [H.deriv]
    change metricSquare g (Y t).1 (Y t).2 = _
    rw [constant_speed eqn hi hs hp (show (0:ℝ) ∈ Icc (0:ℝ) 1 by norm_num) ht,Y0]
    rfl
  have L : pathLength g X 0 1 = Real.sqrt (normalSquare B (p,q)) := by
    unfold pathLength
    calc
      _ = ∫ _ : ℝ in (0:ℝ)..1, Real.sqrt (normalSquare B (p,q)) := by
        apply intervalIntegral.integral_congr
        exact fun x hx => congrArg Real.sqrt (E x (by simpa using hx))
      _ = _ := by simp
  simpa only [X0,X1,L] using PiecewiseLength.seg (g := g) (U := I) X 0 1 (by norm_num) reg (fun t ht => (eqn t ht).1)
#print axioms genuine_competitor
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
