import KnotHolonomy.Dots.ParameterDomain
import KnotHolonomy.ConcretePhase
import KnotHolonomy.Handoff20261011.BirthTargetParameterInterval

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set KnotHolonomy KnotHolonomy.Dots.Interface KnotHolonomy.Handoff20261011
open KnotHolonomy.Dots.Development.FlatCorrespondence
open scoped Topology
set_option maxHeartbeats 5500000
set_option maxRecDepth 6800
open scoped ContDiff

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeFrequencyIsAnalyticOnTheClosedPositiveBranch

theorem the_actual_native_frequency_is_analytic_and_inverts_the_original_parameter_including_both_endpoints :
  ∀ (m : ℕ) (hm : 2 ≤ m),
    let U := birthTargetTerminalParameter m hm
    let Ω : ℝ → ℝ := fun u => birthPhaseAngle m u / (2 * Real.pi)
    ContinuousOn Ω (Icc 0 U) ∧ Ω 0 = birthTargetLowerResidue m ∧
    (∀ x : ParameterInterval m,
      birthTargetParameter m hm x.val ∈ Icc 0 U ∧ Ω (birthTargetParameter m hm x.val) = x.val) ∧
    ∀ u ∈ Icc 0 U,
      ContDiffAt ℝ ω Ω u ∧ Ω u ∈ birthTargetResidueInterval m ∧
      birthTargetParameter m hm (Ω u) = u ∧
      (u ∈ Ioo 0 U → Ω u ∈ Ioo (birthTargetLowerResidue m) (birthTargetUpperResidue m)) := by
  intro m hm U Ω
  have himage : birthTargetParameter m hm '' birthTargetResidueInterval m = Icc 0 U :=
    birthTargetParameter_image m hm
  have hmem (u : ℝ) (hu : u ∈ Icc 0 U) : Ω u ∈ birthTargetResidueInterval m := by
    rw [← himage] at hu
    obtain ⟨w,hw,rfl⟩ := hu
    exact (show Ω (birthTargetParameter m hm w) = w from
      birthTargetParameter_residue m hm hw).symm ▸ hw
  have hinv (u : ℝ) (hu : u ∈ Icc 0 U) : birthTargetParameter m hm (Ω u) = u :=
    birthTargetParameter_phase_leftInverse m hm hu
  have hreg (u : ℝ) (hu : u ∈ Icc 0 U) : ContDiffAt ℝ ω Ω u := by
    have hunit : u ∈ Icc (0 : ℝ) 1 :=
      ⟨hu.1,hu.2.trans (birthTargetTerminalParameter_mem m hm).2.le⟩
    have hc : ContDiffAt ℝ ω
        (fun t : ℝ => chebyshevS ((m : ℤ) - 1) (2 * Real.cos (t / (m : ℝ)))) u :=
      (Family.RileyImplicitBranch.chebyshevS_contDiff _).contDiffAt.comp u (by fun_prop)
    have hn : ContDiffAt ℝ ω (fun t : ℝ => Real.sin (t / (2 * (m : ℝ))) ^ 2) u := by
      fun_prop
    have hq : ContDiffAt ℝ ω (diagonalQ m) u := by
      unfold diagonalQ
      exact hn.add (contDiffAt_const.div ((contDiffAt_const (c := (4 : ℝ))).mul (hc.pow 2))
        (mul_ne_zero (by norm_num) (pow_ne_zero _ (chebyshevS_pos_unit_phase m hm u hunit).ne')))
    have ht := birthTargetPhase_bounds m hm (hmem u hu)
    have hs : 0 < Real.sin (2 * Real.pi * Ω u) :=
      Real.sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans (by linarith [Real.pi_pos]))
    have hs1 : Real.sin (2 * Real.pi * Ω u) < 1 :=
      (Real.sin_lt_sin_of_lt_of_le_pi_div_two
        (show -(Real.pi / 2) ≤ 2 * Real.pi * Ω u by linarith [ht.1,Real.pi_pos])
        le_rfl ht.2).trans_eq Real.sin_pi_div_two
    have he := birthTargetParameter_q m hm (hmem u hu)
    rw [hinv u hu] at he
    have hpos : 0 < diagonalQ m u := he.symm ▸ pow_pos hs 2
    have hroot : Real.sqrt (diagonalQ m u) = Real.sin (2 * Real.pi * Ω u) := by
      rw [he, Real.sqrt_sq hs.le]
    have hangle : ContDiffAt ℝ ω (birthPhaseAngle m) u :=
      (Real.contDiffAt_arcsin (x := Real.sqrt (diagonalQ m u))
        (by rw [hroot]; linarith only [hs])
        (by rw [hroot]; exact hs1.ne)).comp u (hq.sqrt hpos.ne')
    exact hangle.div_const (2 * Real.pi)
  refine ⟨fun u hu => (hreg u hu).continuousAt.continuousWithinAt,
    (birthTargetLowerResidue_eq_phase m hm).symm,?_,?_⟩
  · intro x
    refine ⟨?_,birthTargetParameter_residue m hm x.property⟩
    rw [← himage]
    exact ⟨x.val,x.property,rfl⟩
  intro u hu
  refine ⟨hreg u hu,hmem u hu,hinv u hu,?_⟩
  intro hi
  obtain ⟨hl,hr⟩ := hmem u hu
  constructor
  · refine hl.lt_of_ne ?_
    intro he
    have h := hinv u hu
    rw [← he,birthTargetParameter_lower] at h
    exact hi.1.ne h
  · refine hr.lt_of_ne ?_
    intro he
    have h := hinv u hu
    rw [he] at h
    exact hi.2.ne h.symm

end KnotHolonomy.ProofExecution20261113.OriginalNativeFrequencyIsAnalyticOnTheClosedPositiveBranch
