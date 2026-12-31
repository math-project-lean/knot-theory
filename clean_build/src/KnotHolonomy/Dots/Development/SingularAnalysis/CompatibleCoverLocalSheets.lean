import KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCoverColorDescent
import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarLogLocalLift

/-! Actual smooth local right inverses through every punctured normal-cover
point, derived from the sealed native normal phase and genuine circle lifts. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold
namespace KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotBoundaryTorus
open ReferenceConnection NormalCone SmoothTorusDescent FlatCorrespondence BoundaryTransport

/-- The literal normal polar map is globally smooth in radius and angle. -/
theorem polarPoint_contDiff : ContDiff ℝ ∞ polarPoint := by
  have hc : ContDiff ℝ ∞ (fun t : ℝ => circleCoordinates (Circle.exp t)) :=
    (circleCoordinates_contMDiff.comp contMDiff_circleExp).contDiff
  exact contDiff_fst.smul (hc.comp contDiff_snd)

/-- A sheet selector centered at an actual covering angle; its rotated argument is smooth locally. -/
def localCoverSection (n : ℕ) (theta : ℝ) (y : E2) : E2 :=
  polarPoint (‖y‖, circleLocalLift ((n : ℝ)*theta) (normalPhase y) / (n : ℝ))

theorem localCoverSection_norm (n : ℕ) (theta : ℝ) (y : E2) :
    ‖localCoverSection n theta y‖ = ‖y‖ := by rw [localCoverSection, polarPoint_norm, abs_norm]

/-- Each actual sheet is a literal right inverse at every punctured base point. -/
theorem localCoverSection_covers {n : ℕ} (hn : n ≠ 0) (theta : ℝ) {y : E2} (hy : y ≠ 0) :
    coverMap n (localCoverSection n theta y) = y := by
  rw [localCoverSection, coverMap_polarPoint n (norm_pos_iff.mpr hy), coveredPolar]
  have he : (n : ℝ)*(circleLocalLift ((n : ℝ)*theta) (normalPhase y)/(n : ℝ)) =
      circleLocalLift ((n : ℝ)*theta) (normalPhase y) := by field_simp
  change ‖y‖ • circleCoordinates (Circle.exp ((n : ℝ)*
    (circleLocalLift ((n : ℝ)*theta) (normalPhase y)/(n : ℝ)))) = y
  rw [he, circleLocalLift_projects]
  exact normalPhase_reconstruct hy

/-- The centered sheet returns the specified actual covering point. -/
theorem localCoverSection_center {n : ℕ} (hn : n ≠ 0) {p : ℝ × ℝ} (hp : 0 < p.1) :
    localCoverSection n p.2 (coverMap n (polarPoint p)) = polarPoint p := by
  rw [localCoverSection, coverMap_norm, polarPoint_norm, abs_of_pos hp,
    normalPhase_cover n (polarPoint_ne_zero hp), normalPhase_polar hp,
    ← Circle.exp_natCast_mul, circleLocalLift_center]
  congr 1
  apply Prod.ext
  · rfl
  · change ((n : ℝ)*p.2)/(n : ℝ)=p.2
    field_simp

/-- Actual smoothness of the centered sheet, including base points on a principal-argument cut ray. -/
theorem localCoverSection_contDiffAt (n : ℕ) {p : ℝ × ℝ} (hp : 0 < p.1) :
    ContDiffAt ℝ ∞ (localCoverSection n p.2) (coverMap n (polarPoint p)) := by
  have hz := coverMap_ne_zero n (polarPoint_ne_zero hp)
  have hl : ContMDiffAt (𝓡 1) 𝓘(ℝ,ℝ) ∞ (circleLocalLift ((n : ℝ)*p.2))
      (normalPhase (coverMap n (polarPoint p))) := by
    rw [normalPhase_cover n (polarPoint_ne_zero hp), normalPhase_polar hp,
      ← Circle.exp_natCast_mul]
    exact circleLocalLift_contMDiffAt _
  have ha : ContDiffAt ℝ ∞ (fun y => circleLocalLift ((n : ℝ)*p.2) (normalPhase y))
      (coverMap n (polarPoint p)) :=
    (hl.comp _ (normalPhase_contMDiffAt hz)).contDiffAt
  exact polarPoint_contDiff.contDiffAt.comp _
    ((contDiffAt_norm ℝ hz).prodMk (ha.div_const (n : ℝ)))

/-- A genuine smooth local section passes through every actual punctured cover point.
The right-inverse identity is literal; no global branched-cover atlas is postulated. -/
theorem exists_smooth_cover_section {n : ℕ} (hn : n ≠ 0) {z : E2} (hz : z ≠ 0) :
    ∃ s : E2 → E2, s (coverMap n z) = z ∧
      ContDiffAt ℝ ∞ s (coverMap n z) ∧
      (∀ y : E2, y ≠ 0 → coverMap n (s y) = y) ∧ (∀ y, ‖s y‖=‖y‖) := by
  let p : ℝ × ℝ := (‖z‖,(normalComplexCLM z).arg)
  have hp : 0 < p.1 := norm_pos_iff.mpr hz
  have he : polarPoint p=z := polarPoint_norm_arg z
  refine ⟨localCoverSection n p.2, ?_, ?_, fun _ hy => localCoverSection_covers hn p.2 hy,
    localCoverSection_norm n p.2⟩
  · simpa only [he] using localCoverSection_center hn hp
  · simpa only [he] using localCoverSection_contDiffAt n hp

end KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
