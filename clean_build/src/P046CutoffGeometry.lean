import I07FourierCore
import I07OriginalCutoffs
import CutoffsOriginal
import CutoffCoefficientExtension
import Mathlib.Analysis.Matrix.Normed

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 800000
open Set Function Filter
open scoped ContDiff Topology BigOperators Matrix.Norms.Elementwise

namespace P046.CutoffGeometry
open I07FourierCore
open KnotHolonomy.ContractRevision20261117.SourceForward0306

def lowFrequencyBump (d : ℕ) : ContDiffBump (0 : Point d) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def highFrequency (d : ℕ) (ξ : Point d) : ℝ := 1 - lowFrequencyBump d ξ

theorem highFrequency4_exact_original :
    highFrequency 4 = I07OriginalCutoffs.highFrequency := rfl

theorem highFrequency_smooth (d : ℕ) : ContDiff ℝ ∞ (highFrequency d) :=
  contDiff_const.sub (lowFrequencyBump d).contDiff

theorem highFrequency_even (d : ℕ) (ξ : Point d) :
    highFrequency d (-ξ) = highFrequency d ξ := by
  simp only [highFrequency, (lowFrequencyBump d).neg]

theorem highFrequency_zero_near_zero (d : ℕ) :
    highFrequency d =ᶠ[𝓝 (0 : Point d)] 0 := by
  filter_upwards [(lowFrequencyBump d).eventuallyEq_one] with ξ hξ
  simp only [highFrequency, hξ, Pi.one_apply, Pi.zero_apply, sub_self]

theorem highFrequency_zero_of_norm_le_one (d : ℕ) (ξ : Point d) (hξ : ‖ξ‖ ≤ 1) :
    highFrequency d ξ = 0 := by
  have h : lowFrequencyBump d ξ = 1 := (lowFrequencyBump d).one_of_mem_closedBall
    (by simpa [lowFrequencyBump] using hξ)
  simp [highFrequency,h]

theorem highFrequency_one_outside (d : ℕ) (ξ : Point d) (hξ : 2 ≤ ‖ξ‖) :
    highFrequency d ξ = 1 := by
  have h : lowFrequencyBump d ξ = 0 := (lowFrequencyBump d).zero_of_le_dist
    (by simpa [lowFrequencyBump] using hξ)
  simp [highFrequency,h]

theorem highFrequency_range (d : ℕ) (ξ : Point d) :
    0 ≤ highFrequency d ξ ∧ highFrequency d ξ ≤ 1 := by
  have h0 : 0 ≤ lowFrequencyBump d ξ := (lowFrequencyBump d).nonneg
  have h1 : lowFrequencyBump d ξ ≤ 1 := (lowFrequencyBump d).le_one
  dsimp [highFrequency]
  constructor <;> linarith

variable {d N : ℕ}

theorem q_support (C : Fin d → Point d → Mat N) (χ r : Point d → ℝ) (ξ : Point d) :
    tsupport (fun x => q C χ r x ξ) ⊆ tsupport χ := by
  apply closure_minimal _ (isClosed_tsupport χ)
  intro x hx
  by_contra h
  have hχ : χ x = 0 := by
    by_contra hχ
    exact h (subset_tsupport χ hχ)
  exact hx (q_of_spatial_cutoff_zero C χ r x ξ hχ)

theorem q_spatial_jet_support (C : Fin d → Point d → Mat N)
    (χ r : Point d → ℝ) (ξ : Point d) (k : ℕ) :
    tsupport (iteratedFDeriv ℝ k (fun x => q C χ r x ξ)) ⊆ tsupport χ :=
  (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) (f := fun x => q C χ r x ξ) k).trans
    (q_support C χ r ξ)

theorem b_support (C : Fin d → Point d → Mat N) (C₀ : Point d → Mat N)
    (χ r : Point d → ℝ) (ξ : Point d) :
    tsupport (fun x => b C C₀ χ r x ξ) ⊆ tsupport χ := by
  apply closure_minimal _ (isClosed_tsupport χ)
  intro x hx
  by_contra h
  apply hx
  have hq : x ∉ tsupport (fun y => q C χ r y ξ) :=
    fun hxq => h (q_support C χ r ξ hxq)
  have hd := fderiv_of_notMem_tsupport (𝕜 := ℝ) hq
  have hχ : χ x = 0 := by
    by_contra hχ
    exact h (subset_tsupport χ hχ)
  simp [b, spatialPartial, hd, q_of_spatial_cutoff_zero C χ r x ξ hχ]

theorem b_spatial_jet_support (C : Fin d → Point d → Mat N)
    (C₀ : Point d → Mat N) (χ r : Point d → ℝ) (ξ : Point d) (k : ℕ) :
    tsupport (iteratedFDeriv ℝ k (fun x => b C C₀ χ r x ξ)) ⊆ tsupport χ :=
  (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) (f := fun x => b C C₀ χ r x ξ) k).trans
    (b_support C C₀ χ r ξ)

theorem q_zero_low_frequency (C : Fin d → Point d → Mat N) (χ : Point d → ℝ)
    (x ξ : Point d) (hξ : ‖ξ‖ ≤ 1) : q C χ (highFrequency d) x ξ = 0 :=
  q_of_frequency_cutoff_zero C χ (highFrequency d) x ξ
    (highFrequency_zero_of_norm_le_one d ξ hξ)

theorem b_zero_low_frequency (C : Fin d → Point d → Mat N) (C₀ : Point d → Mat N)
    (χ : Point d → ℝ) (x ξ : Point d) (hξ : ‖ξ‖ ≤ 1) :
    b C C₀ χ (highFrequency d) x ξ = 0 :=
  b_of_frequency_cutoff_zero C C₀ χ (highFrequency d) x ξ
    (highFrequency_zero_of_norm_le_one d ξ hξ)

universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {A : NativeAtlasData M} {i : A.Chart} {K : Set A.Model}

/-- The exact E16 middle cutoff is carried into q; its actual compact carrier
controls every spatial derivative, independently of the inverse construction. -/
theorem exact_middle_q_support (c : P038.Cutoffs.NestedCutoffs A i K)
    (C : Fin A.dimension → Point A.dimension → Mat N)
    (r : Point A.dimension → ℝ) (ξ : Point A.dimension) (k : ℕ) :
    tsupport (iteratedFDeriv ℝ k (fun x => q C c.middle.value r x ξ)) ⊆ c.middle.carrier :=
  (q_spatial_jet_support C c.middle.value r ξ k).trans c.middle.support_subset

theorem exact_middle_b_support (c : P038.Cutoffs.NestedCutoffs A i K)
    (C : Fin A.dimension → Point A.dimension → Mat N)
    (C₀ : Point A.dimension → Mat N)
    (r : Point A.dimension → ℝ) (ξ : Point A.dimension) (k : ℕ) :
    tsupport (iteratedFDeriv ℝ k (fun x => b C C₀ c.middle.value r x ξ)) ⊆ c.middle.carrier :=
  (b_spatial_jet_support C C₀ c.middle.value r ξ k).trans c.middle.support_subset

theorem exact_middle_q_compact (c : P038.Cutoffs.NestedCutoffs A i K)
    (C : Fin A.dimension → Point A.dimension → Mat N)
    (r : Point A.dimension → ℝ) (ξ : Point A.dimension) (k : ℕ) :
    HasCompactSupport (iteratedFDeriv ℝ k (fun x => q C c.middle.value r x ξ)) :=
  c.middle.compact_carrier.of_isClosed_subset (isClosed_tsupport _)
    (exact_middle_q_support c C r ξ k)

theorem exact_middle_b_compact (c : P038.Cutoffs.NestedCutoffs A i K)
    (C : Fin A.dimension → Point A.dimension → Mat N)
    (C₀ : Point A.dimension → Mat N)
    (r : Point A.dimension → ℝ) (ξ : Point A.dimension) (k : ℕ) :
    HasCompactSupport (iteratedFDeriv ℝ k (fun x => b C C₀ c.middle.value r x ξ)) :=
  c.middle.compact_carrier.of_isClosed_subset (isClosed_tsupport _)
    (exact_middle_b_support c C C₀ r ξ k)

end P046.CutoffGeometry
