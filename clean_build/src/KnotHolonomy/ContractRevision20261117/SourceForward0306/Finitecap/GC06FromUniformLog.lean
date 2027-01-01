import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC05
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Matrix
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
open GC03 GC04 GC05
variable {m : ℕ} {g : MetricCoeff m} {K I O : Set (Coord m)} {D : GC03Data g K I O}
def metricSquare (g : MetricCoeff m) (p v : Coord m) : ℝ := ∑ i, ∑ j, v i * g p i j * v j
def normalSquare (A : GC05Data D) (u : Phase m) : ℝ := metricSquare g u.1 (A.chart.symm u).2
theorem normal_square_laws (A : GC05Data D) (hi : IsOpen I)
    (hs : ∀ p ∈ I, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) p) :
    ContDiffOn ℝ ∞ (normalSquare A) A.chart.target ∧
    ∀ z ∈ A.chart.source, normalSquare A (endpointPair D z) = metricSquare g z.1 z.2 := by
  constructor
  · intro u hu
    have log := (A.smooth_inverse u hu).contDiffAt (A.chart.open_target.mem_nhds hu)
    have M (i j : Fin m) := (hs _ (A.target_box hu).1 i j).comp u contDiffAt_fst
    apply ContDiffAt.contDiffWithinAt
    unfold normalSquare metricSquare
    apply ContDiffAt.sum; intro i _
    apply ContDiffAt.sum; intro j _
    have ev (k : Fin m) : ContDiffAt ℝ ∞ (fun x : Phase m => (A.chart.symm x).2 k) u :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k).contDiff.contDiffAt.comp u log.snd
    exact ((ev i).mul (M i j)).mul (ev j)
  · intro z hz
    have h : A.chart.symm (endpointPair D z) = z := by rw [←A.forward]; exact A.chart.left_inv hz
    unfold normalSquare; rw [h]; rfl
theorem normal_connector (A : GC05Data D) (u : Phase m) (hu : u ∈ A.chart.target) :
    ∃ Y : ℝ → Phase m, Y 0 = (u.1,(A.chart.symm u).2) ∧ (Y 1).1 = u.2 ∧
      ∀ t ∈ Icc (0:ℝ) 1, (Y t).1 ∈ I ∧ HasDerivAt Y (spray g (Y t)) t := by
  let z := A.chart.symm u
  have hz := A.tube_bound z (A.chart.map_target hu)
  have ep : endpointPair D z = u := by rw [←A.forward]; exact A.chart.right_inv hu
  let b := D.time/2
  have hb : 0 < b := half_pos D.time_pos
  let w : Phase m := (z.1,b⁻¹ • z.2)
  have tw : w ∈ Metric.thickening D.radius (phaseZero K) := hz.2
  refine ⟨reparam b (D.flow w),?_,?_,?_⟩
  · have hbase : z.1 = u.1 := by simpa only [endpointPair] using congrArg Prod.fst ep
    simp only [reparam,mul_zero,D.initial _ tw]; change (z.1,b • b⁻¹ • z.2) = (u.1,z.2)
    simp [smul_smul,hb.ne',hbase]
  · simpa only [reparam,mul_one,endpointPair,normalizedExp,b,w] using congrArg Prod.snd ep
  · intro t ht
    have hbt : b*t ∈ Icc (-D.time) D.time :=
      ⟨(neg_nonpos.mpr D.time_pos.le).trans (mul_nonneg hb.le ht.1),
        (by simpa using mul_le_mul_of_nonneg_left ht.2 hb.le : b*t ≤ b).trans (half_le_self D.time_pos.le)⟩
    exact ⟨D.chart_bound _ tw _ hbt,reparam_equation g b t _ (D.equation _ tw _ hbt)⟩
#print axioms normal_square_laws
#print axioms normal_connector
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
