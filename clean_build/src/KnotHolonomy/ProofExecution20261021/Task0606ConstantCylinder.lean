import KnotHolonomy.ProofContracts20261013.AnalyticCylinderDomain
import KnotHolonomy.Handoff20261011.ActualTargetFullDomain
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
Constant spatial cylinder: the mixed energy term vanishes by real-line
integration by parts on a symmetric graph. This is a source draft; no native
validation or whole cylinder closedness/adjoint assertion is claimed here.

For the actual retained path the fixed spatial operator can be the already
self-adjoint full endpoint A_lambda: T_chi = A_lambda - chi * B_lambda.
The global constant-cylinder inverse weak regularity remains a separate goal.
No spectral decomposition, Fourier transform or weak compactness is imported.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Filter Topology MeasureTheory
open scoped InnerProductSpace

namespace KnotHolonomy.ProofExecution20261021.Task0606ConstantCylinder

section SymmetricGraph

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Symmetry on an unchanged graph source. Both maps take values in the
original Hilbert space; this does not prescribe a cylinder operator. -/
def SymmetricGraph (i A : D →L[ℝ] H) : Prop :=
  ∀ x y : D, ⟪i x, A y⟫_ℝ = ⟪A x, i y⟫_ℝ

/-- The exact real-line integration-by-parts cancellation. In the mollifier
route f and f' will be graph-valued smoothed curves. Only scalar integrability
and the actual first derivative are used; compact support is unnecessary. -/
theorem symmetric_graph_mixed_integral_eq_zero
    (i A : D →L[ℝ] H) (hsym : SymmetricGraph i A)
    (f f' : ℝ → D) (hf : ∀ t, HasDerivAt f (f' t) t)
    (hq : Integrable (fun t => ⟪i (f t), A (f t)⟫_ℝ))
    (hc : Integrable (fun t => ⟪i (f' t), A (f t)⟫_ℝ)) :
    (∫ t : ℝ, ⟪i (f' t), A (f t)⟫_ℝ) = 0 := by
  have hderiv (t : ℝ) :
      HasDerivAt (fun s => ⟪i (f s), A (f s)⟫_ℝ)
        (2 * ⟪i (f' t), A (f t)⟫_ℝ) t := by
    have hi : HasDerivAt (fun s => i (f s)) (i (f' t)) t :=
      i.hasFDerivAt.comp_hasDerivAt t (hf t)
    have hA : HasDerivAt (fun s => A (f s)) (A (f' t)) t :=
      A.hasFDerivAt.comp_hasDerivAt t (hf t)
    convert hi.inner ℝ hA using 1
    rw [hsym (f t) (f' t), real_inner_comm (A (f t)) (i (f' t))]
    ring
  have hz := integral_eq_zero_of_hasDerivAt_of_integrable hderiv (hc.const_mul 2) hq
  rw [integral_const_mul] at hz
  linarith

/-- The plus-cylinder energy equality after cancellation of its genuine
mixed term. No closedness, adjoint formula or desired energy bound is an input. -/
theorem symmetric_graph_integrable_energy
    (i A : D →L[ℝ] H) (hsym : SymmetricGraph i A)
    (f f' : ℝ → D) (hf : ∀ t, HasDerivAt f (f' t) t)
    (hq : Integrable (fun t => ⟪i (f t), A (f t)⟫_ℝ))
    (hc : Integrable (fun t => ⟪i (f' t), A (f t)⟫_ℝ))
    (hd : Integrable (fun t => ‖i (f' t)‖ ^ 2))
    (hA : Integrable (fun t => ‖A (f t)‖ ^ 2)) :
    (∫ t : ℝ, ‖i (f' t) + A (f t)‖ ^ 2) =
      (∫ t : ℝ, ‖i (f' t)‖ ^ 2) + (∫ t : ℝ, ‖A (f t)‖ ^ 2) := by
  have hz := symmetric_graph_mixed_integral_eq_zero i A hsym f f' hf hq hc
  calc
    (∫ t : ℝ, ‖i (f' t) + A (f t)‖ ^ 2) =
        ∫ t : ℝ, (‖i (f' t)‖ ^ 2 + 2 * ⟪i (f' t), A (f t)⟫_ℝ) +
          ‖A (f t)‖ ^ 2 := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => norm_add_sq_real _ _
    _ = (∫ t : ℝ, ‖i (f' t)‖ ^ 2) +
        2 * (∫ t : ℝ, ⟪i (f' t), A (f t)⟫_ℝ) +
        (∫ t : ℝ, ‖A (f t)‖ ^ 2) := by
      have hout := integral_add (hd.add (hc.const_mul 2)) hA
      have hin := integral_add hd (hc.const_mul 2)
      simp only [Pi.add_apply] at hout hin
      rw [hout, hin, integral_const_mul]
    _ = _ := by rw [hz]; ring

/-- Separate time and spatial square controls, derived from the energy
identity rather than assumed as a cylinder realization hypothesis. -/
theorem symmetric_graph_integrable_energy_controls
    (i A : D →L[ℝ] H) (hsym : SymmetricGraph i A)
    (f f' : ℝ → D) (hf : ∀ t, HasDerivAt f (f' t) t)
    (hq : Integrable (fun t => ⟪i (f t), A (f t)⟫_ℝ))
    (hc : Integrable (fun t => ⟪i (f' t), A (f t)⟫_ℝ))
    (hd : Integrable (fun t => ‖i (f' t)‖ ^ 2))
    (hA : Integrable (fun t => ‖A (f t)‖ ^ 2)) :
    (∫ t : ℝ, ‖i (f' t)‖ ^ 2) ≤ (∫ t : ℝ, ‖i (f' t) + A (f t)‖ ^ 2) ∧
    (∫ t : ℝ, ‖A (f t)‖ ^ 2) ≤ (∫ t : ℝ, ‖i (f' t) + A (f t)‖ ^ 2) := by
  have he := symmetric_graph_integrable_energy i A hsym f f' hf hq hc hd hA
  have hd0 : 0 ≤ (∫ t : ℝ, ‖i (f' t)‖ ^ 2) :=
    integral_nonneg fun t => sq_nonneg _
  have hA0 : 0 ≤ (∫ t : ℝ, ‖A (f t)‖ ^ 2) :=
    integral_nonneg fun t => sq_nonneg _
  constructor <;> linarith

/-- The same cancellation for the formal minus-time-derivative expression.
This is the energy input for inverse weak regularity of the ordinary adjoint. -/
theorem symmetric_graph_integrable_formal_energy
    (i A : D →L[ℝ] H) (hsym : SymmetricGraph i A)
    (f f' : ℝ → D) (hf : ∀ t, HasDerivAt f (f' t) t)
    (hq : Integrable (fun t => ⟪i (f t), A (f t)⟫_ℝ))
    (hc : Integrable (fun t => ⟪i (f' t), A (f t)⟫_ℝ))
    (hd : Integrable (fun t => ‖i (f' t)‖ ^ 2))
    (hA : Integrable (fun t => ‖A (f t)‖ ^ 2)) :
    (∫ t : ℝ, ‖A (f t) - i (f' t)‖ ^ 2) =
      (∫ t : ℝ, ‖i (f' t)‖ ^ 2) + (∫ t : ℝ, ‖A (f t)‖ ^ 2) := by
  have hz := symmetric_graph_mixed_integral_eq_zero i A hsym f f' hf hq hc
  have hc' : Integrable (fun t => ⟪A (f t), i (f' t)⟫_ℝ) := by
    simpa only [real_inner_comm] using hc
  have hz' : (∫ t : ℝ, ⟪A (f t), i (f' t)⟫_ℝ) = 0 := by
    simpa only [real_inner_comm] using hz
  calc
    (∫ t : ℝ, ‖A (f t) - i (f' t)‖ ^ 2) =
        ∫ t : ℝ, (‖A (f t)‖ ^ 2 - 2 * ⟪A (f t), i (f' t)⟫_ℝ) +
          ‖i (f' t)‖ ^ 2 := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => norm_sub_sq_real _ _
    _ = (∫ t : ℝ, ‖A (f t)‖ ^ 2) -
        2 * (∫ t : ℝ, ⟪A (f t), i (f' t)⟫_ℝ) +
        (∫ t : ℝ, ‖i (f' t)‖ ^ 2) := by
      have hout := integral_add (hA.sub (hc'.const_mul 2)) hd
      have hin := integral_sub hA (hc'.const_mul 2)
      simp only [Pi.add_apply, Pi.sub_apply] at hout hin
      rw [hout, hin, integral_const_mul]
    _ = _ := by rw [hz']; ring

/-- On the smooth compact graph core every scalar integrability premise of
mixed-term cancellation follows from the actual compactly supported curve. -/
theorem symmetric_graph_compact_mixed_integral_eq_zero
    (i A : D →L[ℝ] H) (hsym : SymmetricGraph i A)
    (f : ℝ → D) (hf : ContDiff ℝ 1 f) (hcf : HasCompactSupport f) :
    (∫ t : ℝ, ⟪i (deriv f t), A (f t)⟫_ℝ) = 0 := by
  have hqcs : HasCompactSupport (fun t => ⟪i (f t), A (f t)⟫_ℝ) := by
    simpa only [Function.comp_def] using
      hcf.comp_left (g := fun x : D => ⟪i x, A x⟫_ℝ) (by simp)
  have hccs : HasCompactSupport (fun t => ⟪i (deriv f t), A (f t)⟫_ℝ) := by
    apply hcf.deriv.mono
    intro t ht
    change deriv f t ≠ 0
    intro hzero
    exact ht (by simp [hzero])
  have hqcont : Continuous (fun t => ⟪i (f t), A (f t)⟫_ℝ) :=
    (i.continuous.comp hf.continuous).inner (A.continuous.comp hf.continuous)
  have hccont : Continuous (fun t => ⟪i (deriv f t), A (f t)⟫_ℝ) :=
    (i.continuous.comp (hf.continuous_deriv le_rfl)).inner
      (A.continuous.comp hf.continuous)
  exact symmetric_graph_mixed_integral_eq_zero i A hsym f (deriv f)
    (fun t => (hf.differentiable one_ne_zero t).hasDerivAt)
    (hqcont.integrable_of_hasCompactSupport hqcs)
    (hccont.integrable_of_hasCompactSupport hccs)

end SymmetricGraph

section ActualSelfAdjoint

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Graph symmetry is inherited from the original partial-map adjoint,
without imposing symmetry on graph coordinates by definition. -/
theorem symmetric_graph_of_actual_selfAdjoint
    (T : LinearPMap (RingHom.id ℝ) H H) (hT : IsSelfAdjoint T)
    (i A : D →L[ℝ] H) (hgraph : ∀ x : D, (i x, A x) ∈ T.graph) :
    SymmetricGraph i A := by
  have hformal : T.IsFormalAdjoint T := by
    have ha := LinearPMap.adjoint_isFormalAdjoint hT.dense_domain
    rw [LinearPMap.isSelfAdjoint_def.mp hT] at ha
    exact ha
  intro x y
  let tx : T.domain := ⟨i x, LinearPMap.mem_domain_of_mem_graph (hgraph x)⟩
  let ty : T.domain := ⟨i y, LinearPMap.mem_domain_of_mem_graph (hgraph y)⟩
  have hx : A x = T tx := T.mem_graph_snd_inj' (hgraph x) (T.mem_graph tx) rfl
  have hy : A y = T ty := T.mem_graph_snd_inj' (hgraph y) (T.mem_graph ty) rfl
  rw [hx, hy]
  exact (hformal tx ty).symm

end ActualSelfAdjoint

section ActualFullEndpoint

open KnotHolonomy.ProofContracts20261013.AnalyticTarget
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs

/-- The fixed full endpoint supplies actual graph symmetry. The realization
F is precisely the existing full-family graph output of task 06.02. -/
theorem actual_full_graph_symmetric
    (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle) (lambda : KnotHolonomy.Handoff20261011.birthTargetResidueInterval m)
    (F : BaselineGraph m hm z₀ →L[ℝ] TargetH m)
    (hF : ∀ u : BaselineGraph m hm z₀,
      (BaselineGraphValue m hm z₀ u, F u) ∈
        (targetFullMinimalHessian m hm z₀ lambda).graph) :
    SymmetricGraph (BaselineGraphValue m hm z₀) F :=
  symmetric_graph_of_actual_selfAdjoint
    (targetFullMinimalHessian m hm z₀ lambda)
    (targetFullMinimal_isSelfAdjoint m hm z₀ lambda)
    (BaselineGraphValue m hm z₀) F hF

/-- Exact mixed-energy cancellation for a compact smooth curve in the
unchanged actual baseline graph, with the actual full endpoint output. -/
theorem actual_full_compact_mixed_integral_eq_zero
    (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle) (lambda : KnotHolonomy.Handoff20261011.birthTargetResidueInterval m)
    (F : BaselineGraph m hm z₀ →L[ℝ] TargetH m)
    (hF : ∀ u : BaselineGraph m hm z₀,
      (BaselineGraphValue m hm z₀ u, F u) ∈
        (targetFullMinimalHessian m hm z₀ lambda).graph)
    (f : ℝ → BaselineGraph m hm z₀)
    (hf : ContDiff ℝ 1 f) (hcf : HasCompactSupport f) :
    (∫ t : ℝ, ⟪BaselineGraphValue m hm z₀ (deriv f t), F (f t)⟫_ℝ) = 0 :=
  symmetric_graph_compact_mixed_integral_eq_zero
    (BaselineGraphValue m hm z₀) F (actual_full_graph_symmetric m hm z₀ lambda F hF)
    f hf hcf

end ActualFullEndpoint

end KnotHolonomy.ProofExecution20261021.Task0606ConstantCylinder
