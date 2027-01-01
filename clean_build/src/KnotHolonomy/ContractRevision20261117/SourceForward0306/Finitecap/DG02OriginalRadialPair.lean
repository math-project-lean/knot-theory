import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC05
noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG02
open GC03 GC04 GC05
variable {m : ℕ} {g : MetricCoeff m} {K I O : Set (Coord m)} {D : GC03Data g K I O}
def radial (t : ℝ) (z : Phase m) : Phase m := (z.1,t • z.2)
theorem radial_mem (B : GC05Data D) {z : Phase m} (hz : z ∈ B.chart.source)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : radial t z ∈ B.chart.source := by
  rw [B.source_eq] at hz ⊢
  obtain ⟨_,⟨p,hp,rfl⟩,h⟩ := Metric.mem_thickening_iff.mp hz
  apply Metric.mem_thickening_iff.mpr
  refine ⟨(p,0),⟨p,hp,rfl⟩,?_⟩
  have h' : dist z.1 p < B.radius ∧ ‖z.2‖ < B.radius := by simpa [Prod.dist_eq] using h
  have le : ‖t • z.2‖ ≤ ‖z.2‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  simpa [radial,Prod.dist_eq] using And.intro h'.1 (le.trans_lt h'.2)
def radialPair (B : GC05Data D) (t : ℝ) (w : Phase m) := B.chart (radial t (B.chart.symm w))
theorem radialPair_laws (B : GC05Data D) {w : Phase m} (hw : w ∈ B.chart.target)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    radialPair B t w ∈ B.chart.target ∧ (radialPair B t w).1 = w.1 ∧
    (∀ C : Set (Coord m), (radialPair B t w).1 ∉ C ↔ w.1 ∉ C) ∧ radialPair B 1 w = w := by
  have h := B.chart.right_inv hw
  have hf : ∀ z, (B.chart z).1 = z.1 := by intro z; rw [B.forward]; rfl
  have e : (radialPair B t w).1 = w.1 := (hf _).trans ((hf (B.chart.symm w)).symm.trans (congrArg Prod.fst h))
  exact ⟨B.chart.map_source (radial_mem B (B.chart.map_target hw) ht),e,
    fun C => by rw [e],by simpa [radialPair,radial] using h⟩
#print axioms radial_mem
#print axioms radialPair_laws
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG02
