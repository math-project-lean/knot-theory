import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06
import Mathlib.Analysis.Convex.Star
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC11
open GC03 GC04 GC05 GC06
variable {m : ℕ} {g : MetricCoeff m} {K I O : Set (Coord m)} {D : GC03Data g K I O}
private theorem shrink_phase {r : ℝ} {p v : Coord m} (h : (p,v) ∈ Metric.thickening r (phaseZero K))
    {t : ℝ} (ht : |t| ≤ 1) : (p,t • v) ∈ Metric.thickening r (phaseZero K) := by
  obtain ⟨_,⟨q,hq,rfl⟩,hd⟩ := Metric.mem_thickening_iff.mp h
  refine Metric.mem_thickening_iff.mpr ⟨(q,0),⟨q,hq,rfl⟩,?_⟩
  simp only [Prod.dist_eq,dist_zero_right,max_lt_iff] at hd ⊢
  exact ⟨hd.1,(norm_smul_le _ _).trans_lt ((mul_le_of_le_one_left (norm_nonneg v) (by simpa using ht)).trans_lt hd.2)⟩
def normalLog (B : GC05Data D) (p y : Coord m) := (B.chart.symm (p,y)).2
theorem log_normal_segment (B : GC05Data D) (hio : I ⊆ O) (p y : Coord m) (py : (p,y) ∈ B.chart.target)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    normalLog B p (normalPath B (p,y) t).1 = t • normalLog B p y := by
  let z := B.chart.symm (p,y)
  let b := D.time/2
  have hsrc : z ∈ B.chart.source := B.chart.map_target py
  have ep : endpointPair D z = (p,y) := by rw [←B.forward]; exact B.chart.right_inv py
  have pe : z.1 = p := congrArg Prod.fst ep
  have ht' : |t| ≤ 1 := by simpa only [abs_of_nonneg ht.1] using ht.2
  have sc : (z.1,t • z.2) ∈ B.chart.source := by
    rw [B.source_eq] at hsrc ⊢; exact shrink_phase hsrc ht'
  have hz := (B.tube_bound _ hsrc).2
  have hsc := shrink_phase hz ht'
  have bih : b ∈ Ioo (-D.time) D.time := by dsimp [b]; constructor <;> linarith [D.time_pos]
  have hflow := flow_scale D hio z.1 (b⁻¹ • z.2) t ht' hz hsc b bih
  have fe : B.chart (z.1,t • z.2) = (p,(normalPath B (p,y) t).1) := by
    rw [B.forward]
    apply Prod.ext pe
    change (D.flow (z.1,b⁻¹ • (t • z.2)) b).1 = (D.flow (z.1,b⁻¹ • z.2) (b*t)).1
    rw [smul_comm b⁻¹ t,hflow]
    change (D.flow _ (t*b)).1 = _
    rw [mul_comm t b]
  change (B.chart.symm (p,_)).2 = t • z.2
  rw [←fe,B.chart.left_inv sc]
theorem normalLog_star (B : GC05Data D) (hio : I ⊆ O) (p : Coord m) (S : Set (Coord m))
    (hp : p ∈ S) (seg : ∀ y ∈ S,(p,y) ∈ B.chart.target ∧ ∀ t ∈ Icc (0:ℝ) 1,(normalPath B (p,y) t).1 ∈ S) :
    StarConvex ℝ 0 (normalLog B p '' S) := by
  intro z hz a b ha hb hab
  obtain ⟨y,hy,rfl⟩ := hz
  have ht : b ∈ Icc (0:ℝ) 1 := ⟨hb,by linarith⟩
  exact ⟨_,(seg y hy).2 b ht,by rw [log_normal_segment B hio p y (seg y hy).1 b ht,smul_zero,zero_add]⟩
#print axioms log_normal_segment
#print axioms normalLog_star
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC11
