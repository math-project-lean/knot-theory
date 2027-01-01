import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG02IntrinsicSprayOverlap
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG02
open GC03 GC04 GC05
variable {m : ℕ} {g h : MetricCoeff m} {K I O L V W : Set (Coord m)}
def unitCurve (D : GC03Data g K I O) (z : Phase m) :=
  reparam (D.time/2) (D.flow (z.1,(D.time/2)⁻¹ • z.2))
theorem unitCurve_laws {D : GC03Data g K I O} (B : GC05Data D) {z : Phase m}
    (hz : z ∈ B.chart.source) :
    unitCurve D z 0 = z ∧ (unitCurve D z 1).1 = (B.chart z).2 ∧
    ∀ t ∈ Ioo (-2:ℝ) 2, HasDerivAt (unitCurve D z) (spray g (unitCurve D z t)) t := by
  have tpos := half_pos D.time_pos
  have hu := (B.tube_bound _ hz).2
  refine ⟨by simp only [unitCurve,reparam,mul_zero,D.initial _ hu,smul_smul,mul_inv_cancel₀ tpos.ne',one_smul],?_,?_⟩
  · rw [B.forward]; simp [unitCurve,reparam,endpointPair,normalizedExp]
  · intro t ht
    have dom : D.time/2*t ∈ Icc (-D.time) D.time := by
      constructor <;> nlinarith [mul_pos tpos (sub_pos.mpr ht.1), mul_pos tpos (sub_pos.mpr ht.2)]
    exact reparam_equation _ _ _ _ (D.equation _ hu _ dom)
theorem exp_clock_transition {D : GC03Data g K I O} {F : GC03Data h L V W}
    (B : GC05Data D) (C : GC05Data F) (f : Coord m → Coord m) (U : Set (Coord m))
    (maps : MapsTo f U W) (metrics : ∀ q ∈ U, MetricOverlapAt g h f q)
    (z : Phase m) (hz : z ∈ B.chart.source) (hF : tangentChange f z ∈ C.chart.source)
    (within : ∀ t ∈ Ioo (-1:ℝ) (3/2), (unitCurve D z t).1 ∈ U) :
    C.chart (tangentChange f z) = (f (B.chart z).1,f (B.chart z).2) := by
  obtain ⟨d0,d1,de⟩ := unitCurve_laws B hz
  obtain ⟨f0,f1,fe⟩ := unitCurve_laws C hF
  have sub : Ioo (-1:ℝ) (3/2) ⊆ Ioo (-2:ℝ) 2 := by intro t ht; exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have law := F.unique_in_chart (show (0:ℝ) ∈ Ioo (-1:ℝ) (3/2) by constructor <;> norm_num)
    (fun t => tangentChange f (unitCurve D z t)) (unitCurve F (tangentChange f z))
    (by rw [d0,f0]) (fun t ht => maps (within t ht))
    (fun t ht => tangent_change_ode (metrics _ (within t ht)) (de t (sub ht))) (fun t ht => fe t (sub ht))
  have eq := congrArg Prod.fst (law (show (1:ℝ) ∈ Ioo (-1:ℝ) (3/2) by constructor <;> norm_num))
  refine Prod.ext ?_ ?_
  · rw [B.forward,C.forward]; rfl
  · exact f1.symm.trans (eq.symm.trans (congrArg f d1))
#print axioms unitCurve_laws
#print axioms exp_clock_transition
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG02
