import P053ParallelMetricField
import Lean.Elab.Command

run_cmd do
  IO.println "PHASE=P053ParallelFrameMetricCompatibility_imports_ready"
  (← IO.getStdout).flush

/-! A smooth parallel isometry forces metric compatibility of the same
connection. This supplies the skew law from the actual full frame, without
adding metric compatibility as a new geometric input. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 200000
open Set Function Filter
open scoped Topology ContDiff InnerProductSpace

namespace P053.ParallelFrameMetricCompatibility
universe u v w
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem connection_skew
    (U : Set E) (hU : IsOpen U)
    (Γ : E → E →L[ℝ] V →L[ℝ] V)
    (F : E → W →L[ℝ] V) (hF : ContDiffOn ℝ ∞ F U)
    (J : ∀ z ∈ U, W ≃ₗᵢ[ℝ] V)
    (hJ : ∀ z (hz : z ∈ U) a, J z hz a = F z a)
    (hPF : ∀ a z, z ∈ U → ∀ v,
      fderiv ℝ (fun y => F y a) z v + Γ z v (F z a) = 0)
    (z : E) (hz : z ∈ U) (v : E) (a b : V) :
    inner ℝ (Γ z v a) b + inner ℝ a (Γ z v b) = 0 := by
  let a₀ : W := (J z hz).symm a
  let b₀ : W := (J z hz).symm b
  have ha : F z a₀ = a := by
    rw [← hJ z hz a₀]
    exact (J z hz).apply_symm_apply a
  have hb : F z b₀ = b := by
    rw [← hJ z hz b₀]
    exact (J z hz).apply_symm_apply b
  have hFa : DifferentiableAt ℝ (fun y => F y a₀) z :=
    ((hF.clm_apply (contDiffOn_const (c := a₀))).contDiffAt
      (hU.mem_nhds hz)).differentiableAt (by simp)
  have hFb : DifferentiableAt ℝ (fun y => F y b₀) z :=
    ((hF.clm_apply (contDiffOn_const (c := b₀))).contDiffAt
      (hU.mem_nhds hz)).differentiableAt (by simp)
  have he : (fun y => inner ℝ (F y a₀) (F y b₀)) =ᶠ[𝓝 z]
      (fun _ => inner ℝ a₀ b₀) := by
    filter_upwards [hU.mem_nhds hz] with y hy
    rw [← hJ y hy a₀, ← hJ y hy b₀]
    exact (J y hy).inner_map_map a₀ b₀
  have hd : inner ℝ (fderiv ℝ (fun y => F y a₀) z v) (F z b₀) +
      inner ℝ (F z a₀) (fderiv ℝ (fun y => F y b₀) z v) = 0 := by
    rw [add_comm, ← fderiv_inner_apply ℝ hFa hFb, he.fderiv_eq]
    simp only [fderiv_const_apply, zero_apply]
  have hpa := eq_neg_of_add_eq_zero_left (hPF a₀ z hz v)
  have hpb := eq_neg_of_add_eq_zero_left (hPF b₀ z hz v)
  rw [hpa, hpb, ha, hb, inner_neg_left, inner_neg_right] at hd
  linarith

#print axioms connection_skew
end P053.ParallelFrameMetricCompatibility
