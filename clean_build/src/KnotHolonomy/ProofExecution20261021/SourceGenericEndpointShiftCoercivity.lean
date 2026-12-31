import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Linarith
/-!
Generic spatial small-shift coercivity on the original real Hilbert norm.

The only mathematical inputs are the same partial map S, its self-adjointness,
and the stated unshifted gap on domain vectors orthogonal to its kernel.
S.ker is Mathlib's actual H-image of the domain kernel. No finite-dimensional
kernel, alternative domain/norm, or actual SOURCE gap supplier is assumed.

A later SOURCE caller must supply its own verified SA/gap. This module neither
supplies pending Phi/kernel-gap results nor proves any time coercivity. The
future same-H GenericR3 edge is SA+this shifted bound -> time inverse/energy.
For the literal raw family, the original tails are A+epsilon on chi=0,h'=-1
and R-epsilon on chi=1,h'=+1; the time derivative sign remains independent.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 200000

open Set
open scoped InnerProductSpace

namespace KnotHolonomy.ProofExecution20261021.SourceGenericEndpointShiftCoercivity

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceGenericEndpointShiftCoercivity.LAST.txt"
    "ESC:01:SOURCE_BEGIN_NOT_PASS")
  Lean.logInfo "ESC:01:SOURCE_BEGIN_NOT_PASS"

/-- The H-image kernel is closed in the original Hilbert norm. -/
private theorem kernel_H_image_closed
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (S : LinearPMap (RingHom.id ℝ) H H) (hSA : IsSelfAdjoint S) :
    IsClosed (S.ker : Set H) := by
  have hg : IsClosed (S.graph : Set (H × H)) := by
    simpa only [LinearPMap.IsClosed] using hSA.isClosed
  have heq :
      (S.ker : Set (H)) =
        (fun x : H => (x, (0 : H))) ⁻¹'
          (S.graph : Set (H × H)) := by
    apply Set.ext
    intro x
    change x ∈ S.ker ↔ (x, (0 : H)) ∈ S.graph
    rw [LinearPMap.mem_ker_iff (f := S), LinearPMap.mem_graph_iff S]
    constructor
    · intro hx
      rcases hx with ⟨v, hv, hz⟩
      exact ⟨v, hv.symm, hz⟩
    · intro hx
      rcases hx with ⟨v, hv, hz⟩
      exact ⟨v, hv.symm, hz⟩
  rw [heq]
  exact hg.preimage (continuous_id.prodMk continuous_const)

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceGenericEndpointShiftCoercivity.LAST.txt"
    "ESC:02:KERNEL_H_IMAGE_CLOSED_NOT_PASS")
  Lean.logInfo "ESC:02:KERNEL_H_IMAGE_CLOSED_NOT_PASS"

set_option maxHeartbeats 600000

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceGenericEndpointShiftCoercivity.LAST.txt"
    "ESC:03:SHIFTED_SPATIAL_PROOF_BEGIN_NOT_PASS")
  Lean.logInfo "ESC:03:SHIFTED_SPATIAL_PROOF_BEGIN_NOT_PASS"

/-- Both small shifts of the same self-adjoint partial map obey the lower bound
on every vector of its original domain. -/
theorem endpoint_shift_coercivity :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (S : LinearPMap (RingHom.id ℝ) H H) (hSA : IsSelfAdjoint S)
    (eta : ℝ) (heta : 0 < eta)
    (hgap : ∀ y : S.domain,
      (∀ k : S.domain, S k = 0 → inner ℝ (y : H) (k : H) = 0) →
      eta * ‖(y : H)‖ ≤ ‖S y‖)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (hsmall : epsilon < eta / 2),
    ∀ c : ℝ, (c = epsilon ∨ c = -epsilon) →
      ∀ x : S.domain, epsilon * ‖(x : H)‖ ≤ ‖S x + c • (x : H)‖ := by
  classical
  intro H _ _ _ S hSA eta heta hgap epsilon hepsilon hsmall
  have hepsilon_small : epsilon < eta / 2 := hsmall
  have hAdj : S.adjoint = S := LinearPMap.isSelfAdjoint_def.mp hSA
  have hdense : Dense (S.domain : Set (H)) := hSA.dense_domain
  have hsymm : S.IsFormalAdjoint S := by
    simpa only [hAdj] using
      (LinearPMap.adjoint_isFormalAdjoint (T := S) hdense)
  have hkerClosed : IsClosed (S.ker : Set H) := kernel_H_image_closed H S hSA
  let K : ClosedSubmodule ℝ (H) := ⟨S.ker, hkerClosed⟩
  letI : (K : Submodule ℝ (H)).HasOrthogonalProjection := by
    let := K.isClosed'
    infer_instance
  have hshift (s : ℝ) (hs : ‖s‖ = epsilon) :
      ∀ u : S.domain, epsilon * ‖(u : H)‖ ≤ ‖S u + s • (u : H)‖ := by
    intro u
    let k0 : (K : Submodule ℝ (H)) :=
      (K : Submodule ℝ (H)).orthogonalProjectionOnto
        (u : H)
    have hkKer : (k0 : H) ∈ S.ker := k0.property
    let kD : S.domain :=
      ⟨(k0 : H), LinearPMap.ker_le_domain (f := S) hkKer⟩
    have hkzero : S kD = 0 :=
      (LinearPMap.coe_mem_ker_iff (f := S) (x := kD)).mp hkKer
    let yD : S.domain := u - kD
    have horth (v : S.domain) (hv : S v = 0) :
        inner ℝ (yD : H) (v : H) = 0 := by
      have hvK : (v : H) ∈ (K : Submodule ℝ (H)) := by
        change (v : H) ∈ S.ker
        exact (LinearPMap.coe_mem_ker_iff (f := S) (x := v)).mpr hv
      change inner ℝ ((u : H) - (k0 : H))
        (v : H) = 0
      dsimp only [k0]
      rw [Submodule.coe_orthogonalProjectionOnto_apply]
      exact Submodule.starProjection_inner_eq_zero
        (K := (K : Submodule ℝ (H)))
        (u : H) (v : H) hvK
    have hyk : inner ℝ (yD : H) (kD : H) = 0 :=
      horth kD hkzero
    have hTyk : inner ℝ (S yD) (kD : H) = 0 := by
      rw [hsymm yD kD, hkzero]
      simp
    have hky : inner ℝ (kD : H) (yD : H) = 0 := by
      exact (real_inner_comm (yD : H)
        (kD : H)).trans hyk
    have hkTy : inner ℝ (kD : H) (S yD) = 0 := by
      exact (real_inner_comm (S yD)
        (kD : H)).trans hTyk
    have hgapY : eta * ‖(yD : H)‖ ≤ ‖S yD‖ :=
      hgap yD horth
    have hTy : S yD = S u := by
      change S.toFun (u - kD) = S.toFun u
      rw [map_sub]
      simp only [LinearPMap.toFun_eq_coe, hkzero, sub_zero]
    have hsum : (kD : H) + (yD : H) =
        (u : H) := by
      change (kD : H) +
        ((u : H) - (kD : H)) = (u : H)
      calc
        _ = ((u : H) - (kD : H)) +
            (kD : H) := add_comm _ _
        _ = (u : H) := sub_add_cancel _ _
    have hPyth := norm_add_sq_eq_norm_sq_add_norm_sq_real hky
    rw [hsum] at hPyth
    have htri : ‖S yD‖ ≤
        ‖S yD + s • (yD : H)‖ + epsilon * ‖(yD : H)‖ := by
      calc
        ‖S yD‖ = ‖(S yD + s • (yD : H)) -
            s • (yD : H)‖ := by simp
        _ ≤ ‖S yD + s • (yD : H)‖ +
            ‖s • (yD : H)‖ := norm_sub_le _ _
        _ = _ := by rw [norm_smul, hs]
    have htwo : 2 * epsilon ≤ eta := by
      linarith [heta]
    have hmul : (2 * epsilon) * ‖(yD : H)‖ ≤
        eta * ‖(yD : H)‖ :=
      mul_le_mul_of_nonneg_right htwo (norm_nonneg _)
    have hsmall : epsilon * ‖(yD : H)‖ ≤
        ‖S yD + s • (yD : H)‖ := by
      nlinarith only [hgapY, htri, hmul]
    have hsmallSq :
        (epsilon * ‖(yD : H)‖) *
            (epsilon * ‖(yD : H)‖) ≤
          ‖S yD + s • (yD : H)‖ *
            ‖S yD + s • (yD : H)‖ :=
      mul_le_mul hsmall hsmall
        (mul_nonneg (le_of_lt hepsilon) (norm_nonneg _)) (norm_nonneg _)
    have hshiftEq : S u + s • (u : H) =
        s • (kD : H) + (S yD + s • (yD : H)) := by
      calc
        _ = S yD + s • ((kD : H) + (yD : H)) := by
          rw [hTy, hsum]
        _ = S yD + (s • (kD : H) + s • (yD : H)) := by
          rw [smul_add]
        _ = _ := by
          rw [← add_assoc, add_comm (S yD) (s • (kD : H)), add_assoc]
    have hshiftOrth :
        inner ℝ (s • (kD : H))
          (S yD + s • (yD : H)) = 0 := by
      simp only [inner_add_right, real_inner_smul_left, inner_smul_right,
        hkTy, hky, mul_zero, add_zero]
    have hshiftPyth := norm_add_sq_eq_norm_sq_add_norm_sq_real hshiftOrth
    have hnormsk : ‖s • (kD : H)‖ = epsilon * ‖(kD : H)‖ := by
      rw [norm_smul, hs]
    rw [← hshiftEq, hnormsk] at hshiftPyth
    have hscaledPyth :
        (epsilon * ‖(u : H)‖) *
            (epsilon * ‖(u : H)‖) =
          (epsilon * ‖(kD : H)‖) *
              (epsilon * ‖(kD : H)‖) +
            (epsilon * ‖(yD : H)‖) *
              (epsilon * ‖(yD : H)‖) := by
      nlinarith only [congrArg (fun r : ℝ => epsilon * epsilon * r) hPyth]
    have hboundSq :
        (epsilon * ‖(u : H)‖) *
            (epsilon * ‖(u : H)‖) ≤
          ‖S u + s • (u : H)‖ *
            ‖S u + s • (u : H)‖ := by
      calc
        _ = _ := hscaledPyth
        _ ≤ _ := add_le_add le_rfl hsmallSq
        _ = _ := hshiftPyth.symm
    have hnonneg : 0 ≤ epsilon * ‖(u : H)‖ :=
      mul_nonneg (le_of_lt hepsilon) (norm_nonneg _)
    by_contra hcontra
    have hlt : ‖S u + s • (u : H)‖ <
        epsilon * ‖(u : H)‖ := lt_of_not_ge hcontra
    have hsumPos : 0 < epsilon * ‖(u : H)‖ +
        ‖S u + s • (u : H)‖ := by
      linarith only [hlt, hnonneg, norm_nonneg (S u + s • (u : H))]
    have hprodPos : 0 <
        (epsilon * ‖(u : H)‖ - ‖S u + s • (u : H)‖) *
          (epsilon * ‖(u : H)‖ + ‖S u + s • (u : H)‖) :=
      mul_pos (sub_pos.mpr hlt) hsumPos
    nlinarith only [hboundSq, hprodPos]
  intro c hc
  have hcNorm : ‖c‖ = epsilon := by
    rcases hc with hc | hc
    · rw [hc]
      exact Real.norm_of_nonneg (le_of_lt hepsilon)
    · rw [hc, norm_neg]
      exact Real.norm_of_nonneg (le_of_lt hepsilon)
  exact hshift c hcNorm

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceGenericEndpointShiftCoercivity.LAST.txt"
    "ESC:04:SPATIAL_THEOREM_END_SOURCE_EOF_NOT_PASS")
  Lean.logInfo "ESC:04:SPATIAL_THEOREM_END_SOURCE_EOF_NOT_PASS"

end KnotHolonomy.ProofExecution20261021.SourceGenericEndpointShiftCoercivity

#check (@KnotHolonomy.ProofExecution20261021.SourceGenericEndpointShiftCoercivity.endpoint_shift_coercivity :
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (S : LinearPMap (RingHom.id ℝ) H H) (hSA : IsSelfAdjoint S)
    (eta : ℝ) (heta : 0 < eta)
    (hgap : ∀ y : S.domain,
      (∀ k : S.domain, S k = 0 → inner ℝ (y : H) (k : H) = 0) →
      eta * ‖(y : H)‖ ≤ ‖S y‖)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (hsmall : epsilon < eta / 2),
    ∀ c : ℝ, (c = epsilon ∨ c = -epsilon) →
      ∀ x : S.domain, epsilon * ‖(x : H)‖ ≤ ‖S x + c • (x : H)‖)

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceGenericEndpointShiftCoercivity.LAST.txt"
    "ESC:05:WHOLE_TYPED_CHECK_END_NOT_PASS")
  Lean.logInfo "ESC:05:WHOLE_TYPED_CHECK_END_NOT_PASS"
