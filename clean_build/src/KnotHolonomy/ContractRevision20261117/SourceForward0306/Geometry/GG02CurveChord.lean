import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02MetricLength
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

/-- Actual smooth-curve chord error from its actual derivative oscillation.
This is the finite-subdivision estimate, not an assumed polygon approximation. -/
theorem actualCurve_chord_remainder (f v : ℝ → Model 4) (v0 : Model 4)
    (a b ε : ℝ) (hab : a<b)
    (hf : ∀s∈Icc a b,HasDerivAt f (v s) s)
    (hv : ∀s∈Icc a b,‖v s-v0‖≤ε) :
    ‖f b-f a-(b-a) • v0‖ ≤ ε*(b-a) := by
  let r : ℝ → Model 4 := fun s => f s-s • v0
  have hr (s : ℝ) (hs : s∈Icc a b) : HasDerivAt r (v s-v0) s := by
    convert (hf s hs).sub ((hasDerivAt_id s).smul_const v0) using 1 <;> simp [r]
    rfl
  have hd : DifferentiableOn ℝ r (Icc a b) := fun s hs => (hr s hs).differentiableAt.differentiableWithinAt
  have hh := norm_image_sub_le_of_norm_deriv_le_segment hd (fun s hs => by
    have hs' : s∈Icc a b := ⟨hs.1,hs.2.le⟩
    rw [(hr s hs').hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab s hs')]
    exact hv s hs') b (by constructor <;> linarith)
  convert hh using 1
  congr 1
  dsimp [r]
  module

def actualChordVelocity (f : ℝ → Model 4) (a b : ℝ) : Model 4 :=
  (b-a)⁻¹ • (f b-f a)

theorem actualChordVelocity_error (f v : ℝ → Model 4) (v0 : Model 4)
    (a b ε : ℝ) (hab : a<b)
    (hf : ∀s∈Icc a b,HasDerivAt f (v s) s)
    (hv : ∀s∈Icc a b,‖v s-v0‖≤ε) :
    ‖actualChordVelocity f a b-v0‖≤ε := by
  have hpos : 0<b-a := sub_pos.mpr hab
  have hid : actualChordVelocity f a b-v0=(b-a)⁻¹ • (f b-f a-(b-a) • v0) := by
    simp [actualChordVelocity,smul_sub,smul_smul,ne_of_gt hpos]
  rw [hid,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos)]
  have h := mul_le_mul_of_nonneg_left (actualCurve_chord_remainder f v v0 a b ε hab hf hv) (le_of_lt (inv_pos.mpr hpos))
  have hc : (b-a)⁻¹*(ε*(b-a))=ε := by field_simp
  rwa [hc] at h
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.actualCurve_chord_remainder
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.actualChordVelocity_error
