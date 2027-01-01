import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG09
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.DiscreteSubset

noncomputable section
set_option autoImplicit false

open Set Function Filter
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09LocalAnalysis

abbrev V := EuclideanSpace ℝ (Fin 2)

/-- A genuinely small translation, obtained from the admitted two-dimensional
regular-value producer. The derivative in the conclusion is that of the
translated coefficient itself. -/
theorem exists_small_regular_translation (f : V → V) (U : Set V)
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (ε : ℝ) (hε : 0 < ε) :
    ∃ v : V, ‖v‖ < ε ∧
      ∀ x ∈ U, f x + v = 0 →
        Bijective (fderiv ℝ (fun y => f y + v) x) := by
  obtain ⟨w, hw, hreg⟩ := DG09.actual.regular2 1 (fun _ => f) (fun _ => U)
    (fun _ => hU) (fun _ => hf) 0 ε hε
  refine ⟨-w, ?_, ?_⟩
  · simpa only [Metric.mem_ball, dist_zero_right, norm_neg] using hw
  · intro x hx hz
    have hwx : f x = w := by simpa only [← sub_eq_add_neg, sub_eq_zero] using hz
    simpa only [fderiv_add_const] using hreg (0 : Fin 1) x hx hwx

/-- A plateau perturbation agrees with the same constant translation near
each point of the compact patch. No derivative of the cutoff is postulated. -/
theorem exists_small_plateau_perturbation (f : V → V) (U K : Set V)
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hKU : K ⊆ U)
    (χ : V → ℝ) (hχ : ∀ x ∈ K, χ =ᶠ[𝓝 x] fun _ => 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ v : V, ‖v‖ < ε ∧
      ∀ x ∈ K, f x + χ x • v = 0 →
        Bijective (fderiv ℝ (fun y => f y + χ y • v) x) := by
  obtain ⟨v, hv, hreg⟩ := exists_small_regular_translation f U hU hf ε hε
  refine ⟨v, hv, ?_⟩
  intro x hx hz
  have heq : (fun y => f y + χ y • v) =ᶠ[𝓝 x] fun y => f y + v := by
    filter_upwards [hχ x hx] with y hy
    simp only [hy, one_smul]
  rw [heq.fderiv_eq]
  apply hreg x (hKU hx)
  simpa only [(hχ x hx).eq_of_nhds, one_smul] using hz

/-- At a zero of the section coefficient, the derivative of its moving
frame contributes zero. This concerns the same coefficient function. -/
theorem zero_frame_derivative (f : V → V) (B : V → V →L[ℝ] V) (x : V)
    (hf : DifferentiableAt ℝ f x) (hB : DifferentiableAt ℝ B x)
    (hz : f x = 0) :
    fderiv ℝ (fun y => B y (f y)) x = (B x).comp (fderiv ℝ f x) := by
  rw [fderiv_clm_apply hB hf, hz]
  simp

/-- The intrinsic derivative change law at a zero: the actual base chart
derivative appears on the right of the new coefficient derivative. -/
theorem zero_chart_frame_derivative (f g h : V → V) (B : V → V →L[ℝ] V) (x : V)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (h x))
    (hh : DifferentiableAt ℝ h x) (hB : DifferentiableAt ℝ B x)
    (hz : f x = 0)
    (heq : g ∘ h =ᶠ[𝓝 x] fun y => B y (f y)) :
    (fderiv ℝ g (h x)).comp (fderiv ℝ h x) =
      (B x).comp (fderiv ℝ f x) := by
  rw [← fderiv_comp x hg hh, heq.fderiv_eq]
  exact zero_frame_derivative f B x hf hB hz

/-- The determinant sign is unchanged by positive base and fibre changes.
The intertwining identity is the zero-derivative identity just proved. -/
theorem det_sign_of_intertwining (A C B H : V →L[ℝ] V)
    (heq : C.comp H = B.comp A) (hB : 0 < B.det) (hH : 0 < H.det) :
    SignType.sign C.det = SignType.sign A.det := by
  have hd : C.det * H.det = B.det * A.det := by
    have hd' := congrArg ContinuousLinearMap.det heq
    change (C.toLinearMap.comp H.toLinearMap).det =
      (B.toLinearMap.comp A.toLinearMap).det at hd'
    simpa only [LinearMap.det_comp] using hd'
  have hneg : C.det < 0 ↔ A.det < 0 := by
    calc
      C.det < 0 ↔ C.det * H.det < 0 := by
        simpa only [zero_mul] using
          (mul_lt_mul_iff_of_pos_right hH : C.det * H.det < 0 * H.det ↔ C.det < 0).symm
      _ ↔ B.det * A.det < 0 := by rw [hd]
      _ ↔ A.det < 0 := by
        simpa only [mul_zero] using
          (mul_lt_mul_iff_of_pos_left hB : B.det * A.det < B.det * 0 ↔ A.det < 0)
  have hpos : 0 < C.det ↔ 0 < A.det := by
    calc
      0 < C.det ↔ 0 < C.det * H.det := (mul_pos_iff_of_pos_right hH).symm
      _ ↔ 0 < B.det * A.det := by rw [hd]
      _ ↔ 0 < A.det := mul_pos_iff_of_pos_left hB
  simp only [sign_apply, hpos, hneg]

/-- Invertibility transports through the exact zero-derivative identity. -/
theorem bijective_of_intertwining (A C : V →L[ℝ] V) (B H : V ≃L[ℝ] V)
    (heq : C.comp (H : V →L[ℝ] V) = (B : V →L[ℝ] V).comp A)
    (hA : Bijective A) : Bijective C := by
  have hf : (C : V → V) = B ∘ A ∘ H.symm := by
    funext y
    have hy := congrArg (fun L : V →L[ℝ] V => L (H.symm y)) heq
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, Function.comp_apply] using hy
  rw [hf]
  exact B.bijective.comp (hA.comp H.symm.bijective)

/-- A C1 coefficient with bijective derivative at a zero has no other zero
in an actual open neighbourhood. -/
theorem isolated_zero_of_bijective_fderiv (f : V → V) (x : V)
    (hf : ContDiffAt ℝ 1 f x) (hz : f x = 0)
    (hdf : Bijective (fderiv ℝ f x)) :
    ∃ U : Set V, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, f y = 0 → y = x := by
  let e : V ≃L[ℝ] V :=
    (LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap hdf).toContinuousLinearEquiv
  have he : (e : V →L[ℝ] V) = fderiv ℝ f x := by ext y; rfl
  have hder : HasFDerivAt f (e : V →L[ℝ] V) x := by
    rw [he]
    exact (hf.differentiableAt (by norm_num)).hasFDerivAt
  let ψ := hf.toOpenPartialHomeomorph f hder (by norm_num)
  have hx : x ∈ ψ.source := hf.mem_toOpenPartialHomeomorph_source hder (by norm_num)
  refine ⟨ψ.source, ψ.open_source, hx, ?_⟩
  intro y hy hyz
  apply ψ.injOn hy hx
  change f y = f x
  rw [hyz, hz]

/-- The isolated zero can be enclosed in an actual positive-radius closed
Euclidean disk with no other zero. -/
theorem isolated_zero_closed_disk (f : V → V) (x : V)
    (hf : ContDiffAt ℝ 1 f x) (hz : f x = 0)
    (hdf : Bijective (fderiv ℝ f x)) :
    ∃ r : ℝ, 0 < r ∧
      ∀ y ∈ Metric.closedBall x r, f y = 0 → y = x := by
  obtain ⟨U, hU, hx, hzero⟩ := isolated_zero_of_bijective_fderiv f x hf hz hdf
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  refine ⟨ε / 2, half_pos hε, ?_⟩
  intro y hy hyz
  apply hzero y (hball ?_) hyz
  exact (Metric.closedBall_subset_ball (half_lt_self hε)) hy

/-- The compactness-to-finiteness step uses the actual isolated subset,
without choosing any new zero set. -/
theorem finite_of_compact_of_isolated {X : Type*} [TopologicalSpace X]
    (Z : Set X) (hZ : IsCompact Z)
    (hi : ∀ x ∈ Z, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, y ∈ Z → y = x) : Z.Finite := by
  apply hZ.finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  obtain ⟨U, hU, hxU, huniq⟩ := hi x hx
  refine ⟨U, hU, ?_⟩
  ext y
  constructor
  · intro hy
    exact Set.mem_singleton_iff.mpr (huniq y hy.1 hy.2)
  · intro hy
    rcases Set.mem_singleton_iff.mp hy with rfl
    exact ⟨hxU, hx⟩

/-- A compact actual zero set is finite once the same coefficient is C1
and has bijective derivative at every one of those zeros. -/
theorem finite_zero_set (f : V → V) (Z : Set V) (hZ : IsCompact Z)
    (hzero : ∀ x ∈ Z, f x = 0)
    (hf : ∀ x ∈ Z, ContDiffAt ℝ 1 f x)
    (hdf : ∀ x ∈ Z, Bijective (fderiv ℝ f x)) : Z.Finite := by
  apply finite_of_compact_of_isolated Z hZ
  intro x hx
  obtain ⟨U, hU, hxU, huniq⟩ :=
    isolated_zero_of_bijective_fderiv f x (hf x hx) (hzero x hx) (hdf x hx)
  exact ⟨U, hU, hxU, fun y hy hyZ => huniq y hy (hzero y hyZ)⟩

#print axioms exists_small_regular_translation
#print axioms exists_small_plateau_perturbation
#print axioms zero_frame_derivative
#print axioms zero_chart_frame_derivative
#print axioms det_sign_of_intertwining
#print axioms bijective_of_intertwining
#print axioms isolated_zero_of_bijective_fderiv
#print axioms isolated_zero_closed_disk
#print axioms finite_of_compact_of_isolated
#print axioms finite_zero_set

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09LocalAnalysis
