import KnotHolonomy.Dots.Development.ImmersedCobordism.SignedExceptionalFrames
import KnotHolonomy.Dots.Development.ImmersedCobordism.SignedBlowupAttachment

/-! # A literal global section of the actual tautological line

The section is P(s)(1,0). Its graph is defined inside the existing projector
fixed-vector subtype, with the inherited topology throughout.
-/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal ComplexConjugate
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

/-- The first column of the actual Hermitian projection, i.e. P(s)(1,0). -/
def exceptionalProjectorSection (s : BlowupSphere) : ℂ × ℂ :=
  ((1 + (blowupHeight s : ℂ)) / 2, blowupComplex s / 2)

theorem exceptionalProjectorSection_eq_projector (s : BlowupSphere) :
    ![(exceptionalProjectorSection s).1, (exceptionalProjectorSection s).2] =
      (blowupProjector s).mulVec ![1, 0] := by
  ext i
  fin_cases i <;> simp [exceptionalProjectorSection, blowupProjector, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem exceptionalProjectorSection_fixed (s : BlowupSphere) :
    (exceptionalProjectorSection s, s) ∈ localBlowupSet := by
  change (blowupProjector s).mulVec ![(exceptionalProjectorSection s).1, (exceptionalProjectorSection s).2] = _
  rw [exceptionalProjectorSection_eq_projector, Matrix.mulVec_mulVec, blowupProjector_idempotent]

theorem exceptionalProjectorSection_scaled_fixed (ε : ℝ) (s : BlowupSphere) :
    (ε • exceptionalProjectorSection s, s) ∈ localBlowupSet := by
  apply (localBlowup_mem_iff _).mpr
  have h := (localBlowup_mem_iff _).mp (exceptionalProjectorSection_fixed s)
  constructor
  · change (1 - (blowupHeight s : ℂ)) * ((ε : ℂ) * (exceptionalProjectorSection s).1) =
      star (blowupComplex s) * ((ε : ℂ) * (exceptionalProjectorSection s).2)
    linear_combination (ε : ℂ) * h.1
  · change (1 + (blowupHeight s : ℂ)) * ((ε : ℂ) * (exceptionalProjectorSection s).2) =
      blowupComplex s * ((ε : ℂ) * (exceptionalProjectorSection s).1)
    linear_combination (ε : ℂ) * h.2

/-- An actual graph inside the existing local blow-up manifold. -/
def exceptionalPerturbation (ε : ℝ) (s : BlowupSphere) : LocalBlowup :=
  ⟨(ε • exceptionalProjectorSection s, s), exceptionalProjectorSection_scaled_fixed ε s⟩

@[simp] theorem exceptionalPerturbation_projection (ε : ℝ) (s : BlowupSphere) :
    localBlowupSphere (exceptionalPerturbation ε s) = s := rfl

@[simp] theorem exceptionalPerturbation_blowdown (ε : ℝ) (s : BlowupSphere) :
    localBlowdown (exceptionalPerturbation ε s) = ε • exceptionalProjectorSection s := rfl

theorem exceptionalProjectorSection_continuous : Continuous exceptionalProjectorSection :=
  ((continuous_const.add (Complex.ofRealCLM.continuous.comp blowupHeight_continuous)).div_const 2).prodMk
    (blowupComplex_continuous.div_const 2)

theorem exceptionalPerturbation_continuous (ε : ℝ) : Continuous (exceptionalPerturbation ε) :=
  ((exceptionalProjectorSection_continuous.const_smul ε).prodMk continuous_id).subtype_mk _

theorem exceptionalPerturbation_isClosedEmbedding (ε : ℝ) : IsClosedEmbedding (exceptionalPerturbation ε) :=
  (show Function.LeftInverse localBlowupSphere (exceptionalPerturbation ε) from fun _ => rfl).isClosedEmbedding
    localBlowupSphere_continuous (exceptionalPerturbation_continuous ε)

theorem exceptionalPerturbation_range_isCompact (ε : ℝ) : IsCompact (range (exceptionalPerturbation ε)) :=
  isCompact_range (exceptionalPerturbation_continuous ε)

/-- The projector section vanishes only at the line perpendicular to (1,0). -/
theorem exceptionalProjectorSection_zero_iff (s : BlowupSphere) :
    exceptionalProjectorSection s = 0 ↔ s = southSphere 0 := by
  constructor
  · intro h
    have h0 := congrArg Prod.fst h
    have h1 := congrArg Prod.snd h
    have hh : blowupHeight s = -1 := by
      have hc : (1 + (blowupHeight s : ℂ)) / 2 = 0 := h0
      have he : (1 : ℂ) + (blowupHeight s : ℂ) = 0 := (div_eq_zero_iff).mp hc |>.resolve_right (by norm_num)
      have hr := congrArg Complex.re he
      simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at hr
      linarith
    have hb : blowupComplex s = 0 := (div_eq_zero_iff.mp h1).resolve_right (by norm_num)
    apply blowupSphere_ext
    · simpa [southSphere, northSphere_complex] using hb
    · simpa [southSphere] using hh
  · rintro rfl
    simp [exceptionalProjectorSection, southSphere, northSphere_complex]

/-- For nonzero displacement the perturbed sphere meets the old one at one actual parameter. -/
theorem exceptionalPerturbation_mem_exceptional_iff (ε : ℝ) (hε : ε ≠ 0) (s : BlowupSphere) :
    exceptionalPerturbation ε s ∈ exceptionalFiber ↔ s = southSphere 0 := by
  change ε • exceptionalProjectorSection s = 0 ↔ _
  rw [smul_eq_zero, or_iff_right hε, exceptionalProjectorSection_zero_iff]

@[simp] theorem exceptionalPerturbation_south_zero (ε : ℝ) :
    exceptionalPerturbation ε (southSphere 0) = exceptionalPoint (southSphere 0) := by
  apply Subtype.ext
  apply Prod.ext
  · change ε • exceptionalProjectorSection (southSphere 0) = 0
    rw [(exceptionalProjectorSection_zero_iff _).mpr rfl, smul_zero]
  · rfl

theorem exceptionalPerturbation_inter_exceptional (ε : ℝ) (hε : ε ≠ 0) :
    range (exceptionalPerturbation ε) ∩ exceptionalFiber = {exceptionalPoint (southSphere 0)} := by
  ext x
  constructor
  · rintro ⟨⟨s, rfl⟩, hs⟩
    rw [(exceptionalPerturbation_mem_exceptional_iff ε hε s).mp hs]
    exact exceptionalPerturbation_south_zero ε
  · intro hx
    have heq : x = exceptionalPoint (southSphere 0) := hx
    subst x
    exact ⟨⟨southSphere 0, exceptionalPerturbation_south_zero ε⟩, rfl⟩

/-- Physical Euclidean squared norm of the actual projection of (1,0). -/
theorem exceptionalProjectorSection_norm_sq (s : BlowupSphere) :
    ‖complexFour (exceptionalProjectorSection s)‖ ^ 2 = (1 + blowupHeight s) / 2 := by
  rw [complexFour_norm_sq]
  simp only [exceptionalProjectorSection, Complex.normSq_div, Complex.normSq_ofNat]
  have h0 : Complex.normSq (1 + (blowupHeight s : ℂ)) = (1 + blowupHeight s) ^ 2 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.normSq_ofReal]
    ring
  rw [h0]
  have h := blowupSphere_relation s
  nlinarith

theorem exceptionalProjectorSection_norm_le_one (s : BlowupSphere) :
    ‖complexFour (exceptionalProjectorSection s)‖ ≤ 1 := by
  have ht : blowupHeight s ≤ 1 := by
    have h := blowupSphere_relation s
    nlinarith [Complex.normSq_nonneg (blowupComplex s)]
  have hn := exceptionalProjectorSection_norm_sq s
  nlinarith [norm_nonneg (complexFour (exceptionalProjectorSection s))]

theorem exceptionalPerturbation_radius_bound (ε : ℝ) (s : BlowupSphere) :
    ‖realBlowdown (exceptionalPerturbation ε s)‖ ≤ |ε| := by
  change ‖complexFour (ε • exceptionalProjectorSection s)‖ ≤ _
  rw [map_smul, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg ε) (exceptionalProjectorSection_norm_le_one s)

theorem exceptionalPerturbation_range_subset_cut (ε r : ℝ) (h : |ε| ≤ r) :
    range (exceptionalPerturbation ε) ⊆ localBlowupClosedBall r := by
  rintro x ⟨s, rfl⟩
  change realBlowdown (exceptionalPerturbation ε s) ∈ Metric.closedBall (0 : E4) r
  simpa [Metric.mem_closedBall, dist_zero_right] using (exceptionalPerturbation_radius_bound ε s).trans h

end KnotHolonomy.Dots.Development.ImmersedCobordism
