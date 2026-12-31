import KnotHolonomy.ProofExecution20261021.Task0606ConstantCylinder
import KnotHolonomy.ProofExecution20261021.Task0606TimeConvolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
Mollification restores the spatial graph from the original compact tensor
identity for -d/dt + A. The original real Hilbert space, L2 classes and actual
self-adjoint partial map are retained. No spatial-domain membership of u,
weak derivative of u, or desired mollified graph property is an input.

This is a source draft. Native execution waits for Root model/full-type gate
and registration. Whole constant-cylinder regularity/adjoint is not claimed.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Filter Topology MeasureTheory
open scoped InnerProductSpace Convolution SchwartzMap ContDiff

namespace KnotHolonomy.ProofExecution20261021.Task0606MollifiedGraph

open Task0606TimeConvolution

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Precisely the compact scalar tensor identity for -u' + A u = z.
All spatial test vectors are in the domain of the SAME partial map A.
This does not assume that u itself is pointwise in that domain. -/
def MinusTensorIdentity (A : LinearPMap (RingHom.id ℝ) H H)
    (u z : TimeL2 H) : Prop :=
  ∀ phi : 𝓢(ℝ, ℝ), HasCompactSupport (phi : ℝ → ℝ) → ∀ h : A.domain,
    (∫ s : ℝ, deriv (phi : ℝ → ℝ) s * ⟪u s, (h : H)⟫_ℝ) +
      (∫ s : ℝ, phi s * ⟪u s, A h⟫_ℝ) =
        (∫ s : ℝ, phi s * ⟪z s, (h : H)⟫_ℝ)

/-- The adjoint-domain characterization is applied to the original partial
map. Its self-adjointness supplies domain density and returns its SAME graph. -/
private theorem graph_mem_of_pairing
    (A : LinearPMap (RingHom.id ℝ) H H) (hA : IsSelfAdjoint A)
    (x y : H) (hpair : ∀ h : A.domain, ⟪y, (h : H)⟫_ℝ = ⟪x, A h⟫_ℝ) :
    (x, y) ∈ A.graph := by
  have hdom : x ∈ A.adjoint.domain :=
    LinearPMap.mem_adjoint_domain_of_exists (T := A) x ⟨y, hpair⟩
  have hval : A.adjoint ⟨x, hdom⟩ = y :=
    LinearPMap.adjoint_apply_eq hA.dense_domain ⟨x, hdom⟩ hpair
  have hg : (x, y) ∈ A.adjoint.graph := by
    rw [← hval]
    exact A.adjoint.mem_graph ⟨x, hdom⟩
  simpa only [LinearPMap.isSelfAdjoint_def.mp hA] using hg

/-- A fixed bounded inner functional commutes with the actual Bochner
integral. Haar swap puts the kernel on t-s; L2 point evaluation is not used. -/
private theorem pointConvolution_inner_eq
    (kappa : ℝ → ℝ) (hk : Continuous kappa) (hkc : HasCompactSupport kappa)
    (v : TimeL2 H) (t : ℝ) (h : H) :
    ⟪pointConvolution kappa v t, h⟫_ℝ =
      ∫ s : ℝ, kappa (t-s) * ⟪v s, h⟫_ℝ := by
  have hi : ConvolutionExistsAt kappa (v : ℝ → H) t
      (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    hkc.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hk
      ((Lp.memLp v).locallyIntegrable (by norm_num)) t
  have hswap : Integrable (fun s : ℝ => kappa (t-s) • v s) :=
    hi.integrable_swap
  calc
    ⟪pointConvolution kappa v t, h⟫_ℝ =
        ⟪(∫ s : ℝ, kappa (t-s) • v s), h⟫_ℝ := by
      rw [pointConvolution_eq_convolution, convolution_lsmul_swap]
    _ = ⟪h, (∫ s : ℝ, kappa (t-s) • v s)⟫_ℝ := real_inner_comm _ _
    _ = ∫ s : ℝ, ⟪h, kappa (t-s) • v s⟫_ℝ :=
      ((innerSL ℝ h).integral_comp_comm hswap).symm
    _ = ∫ s : ℝ, kappa (t-s) * ⟪v s, h⟫_ℝ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun s => by
        change ⟪h, kappa (t-s) • v s⟫_ℝ = kappa (t-s) * ⟪v s, h⟫_ℝ
        rw [real_inner_smul_right, real_inner_comm]

/-- For every original compact smooth scalar kernel, the mollified value
lies in the actual spatial domain at EVERY real time. The plus sign on the
derivative convolution follows from testing with rho(t-s). -/
theorem mollified_graph_at
    (A : LinearPMap (RingHom.id ℝ) H H) (hA : IsSelfAdjoint A)
    (u z : TimeL2 H) (hweak : MinusTensorIdentity A u z)
    (rho : ℝ → ℝ) (hrho : ContDiff ℝ ∞ rho) (hrhoc : HasCompactSupport rho)
    (t : ℝ) :
    (pointConvolution rho u t,
      pointConvolution rho z t + pointConvolution (deriv rho) u t) ∈ A.graph := by
  have hrho1 : ContDiff ℝ 1 rho := hrho.of_le (by simp)
  have htestSmooth : ContDiff ℝ ∞ (fun s : ℝ => rho (t-s)) :=
    hrho.comp (contDiff_const.sub contDiff_id)
  have htestCompact : HasCompactSupport (fun s : ℝ => rho (t-s)) :=
    hrhoc.comp_homeomorph (Homeomorph.subLeft t)
  let phi : 𝓢(ℝ, ℝ) := htestCompact.toSchwartzMap htestSmooth
  have hphi : HasCompactSupport (phi : ℝ → ℝ) := htestCompact
  have hw := hweak phi hphi
  apply graph_mem_of_pairing A hA
  intro h
  have he := hw h
  change
    (∫ s : ℝ, deriv (fun r : ℝ => rho (t-r)) s * ⟪u s, (h : H)⟫_ℝ) +
      (∫ s : ℝ, rho (t-s) * ⟪u s, A h⟫_ℝ) =
        (∫ s : ℝ, rho (t-s) * ⟪z s, (h : H)⟫_ℝ) at he
  simp_rw [deriv_comp_const_sub, neg_mul] at he
  rw [integral_neg] at he
  rw [inner_add_left,
    pointConvolution_inner_eq rho hrho.continuous hrhoc z t (h : H),
    pointConvolution_inner_eq (deriv rho) (hrho1.continuous_deriv le_rfl)
      hrhoc.deriv u t (h : H),
    pointConvolution_inner_eq rho hrho.continuous hrhoc u t (A h)]
  linarith

/-- Domain membership and the actual partial-map value are extracted from
the graph conclusion; neither is an extra regularity assumption. -/
theorem mollified_domain_and_action
    (A : LinearPMap (RingHom.id ℝ) H H) (hA : IsSelfAdjoint A)
    (u z : TimeL2 H) (hweak : MinusTensorIdentity A u z)
    (rho : ℝ → ℝ) (hrho : ContDiff ℝ ∞ rho) (hrhoc : HasCompactSupport rho)
    (t : ℝ) :
    ∃ hu : pointConvolution rho u t ∈ A.domain,
      A ⟨pointConvolution rho u t, hu⟩ =
        pointConvolution rho z t + pointConvolution (deriv rho) u t := by
  have hg := mollified_graph_at A hA u z hweak rho hrho hrhoc t
  have hu := LinearPMap.mem_domain_of_mem_graph hg
  refine ⟨hu, ?_⟩
  exact (A.mem_graph_snd_inj' hg (A.mem_graph ⟨_, hu⟩) rfl).symm

/-- The smoothed original H-valued function has its genuine classical time
derivative. Its L2 class and norm control are supplied by TimeConvolution. -/
theorem mollified_hasDerivAt
    (u : TimeL2 H) (rho : ℝ → ℝ)
    (hrho : ContDiff ℝ ∞ rho) (hrhoc : HasCompactSupport rho) (t : ℝ) :
    HasDerivAt (pointConvolution rho u) (pointConvolution (deriv rho) u t) t := by
  have hrho1 : ContDiff ℝ 1 rho := hrho.of_le (by simp)
  change HasDerivAt
    (rho ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (u : ℝ → H))
    ((deriv rho ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (u : ℝ → H)) t) t
  exact hrhoc.hasDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    hrho1 ((Lp.memLp u).locallyIntegrable (by norm_num)) t

end Hilbert

section ActualFullEndpoint

open KnotHolonomy.ProofContracts20261013.AnalyticTarget
open KnotHolonomy.ProofContracts20261013.AnalyticCylinder
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs

/-- Literal actual FullA/TargetY specialization. The compact tensor identity
must be supplied from the original ordinary-adjoint relation by the consumer;
it is not asserted globally here. No alternate spatial operator is chosen. -/
theorem actual_full_mollified_graph_at
    (m : ℕ) (hm : 2 ≤ m) (z0 : Circle)
    (lambda : KnotHolonomy.Handoff20261011.birthTargetResidueInterval m)
    (u z : TargetY m)
    (hweak : MinusTensorIdentity (targetFullMinimalHessian m hm z0 lambda) u z)
    (rho : ℝ → ℝ) (hrho : ContDiff ℝ ∞ rho) (hrhoc : HasCompactSupport rho)
    (t : ℝ) :
    (pointConvolution rho u t,
      pointConvolution rho z t + pointConvolution (deriv rho) u t) ∈
        (targetFullMinimalHessian m hm z0 lambda).graph :=
  mollified_graph_at (targetFullMinimalHessian m hm z0 lambda)
    (targetFullMinimal_isSelfAdjoint m hm z0 lambda) u z hweak rho hrho hrhoc t

end ActualFullEndpoint

end KnotHolonomy.ProofExecution20261021.Task0606MollifiedGraph
