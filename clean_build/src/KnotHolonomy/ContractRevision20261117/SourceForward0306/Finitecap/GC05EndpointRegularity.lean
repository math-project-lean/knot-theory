import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC04JointCOne
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC04JointExpDerivative
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC05
open GC03 GC04
def endpointPair {m : ℕ} {g : MetricCoeff m} {K inner outer : Set (Coord m)}
    (D : GC03Data g K inner outer) (u : Phase m) : Phase m :=
  (u.1,normalizedExp D u.1 (D.time/2) u.2)
/-- One map on the whole chart, NOT a different endpoint time for each p.
Scale into the local joint-C¹ cylinder, then identify the germ by uniqueness. -/
theorem endpointPair_regular {m : ℕ} {g : MetricCoeff m} {K inner outer : Set (Coord m)}
    (D : GC03Data g K inner outer) (hi : IsOpen inner) (hio : inner ⊆ outer)
    (hs : ∀ p ∈ inner, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) p)
    (hn : ∀ p ∈ inner, (g p).det ≠ 0) (p : Coord m) (hp : p ∈ K) :
    ContDiffAt ℝ 1 (endpointPair D) (p,0) := by
  let z : Phase m := (p,0)
  have hz : z ∈ Metric.thickening D.radius (phaseZero K) :=
    in_tube hp (by simpa using D.radius_pos)
  obtain ⟨a,ha,T,hT,H⟩ := actual_joint_C_one D hi hio hs hn z hz
  let b := D.time/2
  have hb : 0 < b := half_pos D.time_pos
  have hbT : b < D.time := half_lt_self D.time_pos
  let s := min T b / 2
  have hpos : 0 < s := half_pos (lt_min hT hb)
  have hst : s < T := (half_lt_self (lt_min hT hb)).trans_le (min_le_left _ _)
  have hsb : s < b := (half_lt_self (lt_min hT hb)).trans_le (min_le_right _ _)
  let P := fun (t : ℝ) (v : Phase m) => (v.1,t⁻¹ • v.2)
  have smoothP (t : ℝ) : ContDiff ℝ 1 (P t) := by unfold P; fun_prop
  have G : ContDiffAt ℝ 1 (fun v : Phase m => D.flow (P s v) s) z := by
    have Pz : P s z = z := by simp [P,z]
    have atpoint : (P s z,s) ∈ Metric.ball z a ×ˢ Ioo (-T) T :=
      ⟨by simp only [Pz]; exact Metric.mem_ball_self ha,(neg_lt_zero.mpr hT).trans hpos,hst⟩
    exact (H.contDiffAt ((Metric.isOpen_ball.prod isOpen_Ioo).mem_nhds atpoint)).comp z
      ((smoothP s).contDiffAt.prodMk contDiffAt_const)
  have tub (t : ℝ) : ∀ᶠ w in 𝓝 z, P t w ∈ Metric.thickening D.radius (phaseZero K) :=
    (smoothP t).continuous.continuousAt.preimage_mem_nhds (Metric.isOpen_thickening.mem_nhds (by simpa [P,z] using hz))
  have same : endpointPair D =ᶠ[𝓝 z] fun w : Phase m => (w.1,(D.flow (P s w) s).1) := by
    filter_upwards [tub b,tub s] with w wb ws
    have c : |s/b| ≤ 1 := by rw [abs_of_pos (div_pos hpos hb)]; exact (div_le_one hb).mpr hsb.le
    have iden : (s/b) • (s⁻¹ • w.2) = b⁻¹ • w.2 := by rw [smul_smul]; congr 1; field_simp
    have h := flow_scale D hio w.1 (s⁻¹ • w.2) (s/b) c ws (by simpa [iden] using wb)
      b ⟨(neg_lt_zero.mpr D.time_pos).trans hb,hbT⟩
    have v := congrArg Prod.fst h
    change (w.1,(D.flow (w.1,b⁻¹ • w.2) b).1) = _
    exact congrArg (fun y : Coord m => (w.1,y)) (by simpa [P,reparam,iden,div_mul_cancel₀ s hb.ne'] using v)
  exact (contDiffAt_fst.prodMk G.fst).congr_of_eventuallyEq same
#print axioms endpointPair_regular
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC05
