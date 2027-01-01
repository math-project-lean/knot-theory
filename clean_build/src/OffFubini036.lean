import AxisPoint036
import AxisDom036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


variable {U : Set Plane} {R : Plane → Frame4} {b : Plane → ℝ}
  {A : FirstMatrix} {B : ZeroMatrix} {α : ℝ} {δ : TangentMat}
  {C D : FibreConn} {H Z : ZeroMatrix} {σ τ : Fin 4 → FlatOp}

variable {r : GaussianAtlas U R b A B} {e : Plane → Plane}

open private scaled_join_quasi from SurfaceMajorant036

theorem AxisInput.limit_integrable (d : AxisInput r α e δ C D H Z) :
    Integrable (offLimit R b α δ C D H Z) volume := by
  obtain ⟨M,B₀,c,hc,hBound⟩ := d.dominate
  let F (t : ℝ) (p : Axis2 × Axis2) :=
    t^2 * offEntry r e H Z t (join2 p.1 (t • p.2))
  let G := fun t : ℝ => if 0 < t then F t else (fun _ => 0)
  have hmeas (t : ℝ) : AEStronglyMeasurable (G t) volume := by
    by_cases ht : 0 < t
    · have hF := (d.integrable t ht).1.aestronglyMeasurable
      rw [show G t = F t from if_pos ht]
      exact (aestronglyMeasurable_const : AEStronglyMeasurable
        (fun _ : Axis2 × Axis2 => t^2) volume).mul
          (hF.comp_quasiMeasurePreserving (scaled_join_quasi t ht.ne'))
    · rw [show G t = (fun _ => 0) from if_neg ht]
      exact aestronglyMeasurable_const
  have hGn (p : Axis2 × Axis2) :
      Tendsto (fun t => G t p) (𝓝[>] (0:ℝ)) (𝓝 (offLimit R b α δ C D H Z p)) := by
    refine (d.point p).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [G,if_pos (show 0 < t from ht),F]
  have hOff := aestronglyMeasurable_of_tendsto_ae (μ := volume)
    (g := offLimit R b α δ C D H Z) (𝓝[>] (0:ℝ)) hmeas (Eventually.of_forall hGn)
  refine (axisMajorant_integrable M B₀ c hc).mono' hOff (Eventually.of_forall ?_)
  intro p
  apply le_of_tendsto (d.point p).norm
  have hle : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t ≤ 1 :=
    nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num : (0:ℝ) < 1))
  filter_upwards [self_mem_nhdsWithin,hle] with t ht ht'
  rw [Real.norm_eq_abs]
  exact hBound t ⟨ht,ht'⟩ p

theorem AxisInput.fubini (d : AxisInput r α e δ C D H Z) :
    (∫ p, offLimit R b α δ C D H Z p) =
       ∫ x, ∫ z, offLimit R b α δ C D H Z (x,z) := by
  exact integral_prod _ d.limit_integrable

#print axioms AxisInput.limit_integrable
#print axioms AxisInput.fubini
end Knot036.Chart
end
