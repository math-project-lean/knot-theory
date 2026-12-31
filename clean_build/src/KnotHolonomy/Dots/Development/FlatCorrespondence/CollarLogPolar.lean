import KnotHolonomy.Dots.Development.SingularAnalysis.NormalConeCover
import KnotHolonomy.Dots.Development.ReferenceConnection.SourceForm
import KnotHolonomy.Dots.Development.SmoothTorusDescent.LocalLift

/-! The literal logarithmic-polar parametrization of the existing punctured
tube source. The source circle, oriented normal plane and native model are kept.
No global logarithm or smoothness of a chosen argument branch is asserted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open Set Topology Filter Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotBoundaryTorus
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

/-- Base angle, logarithmic normal radius, normal angle, in that order. -/
abbrev CollarLogCoordinates := ℝ × (ℝ × ℝ)

/-- The actual source map uses the existing oriented normal polar map. -/
def collarLogPolar (w : CollarLogCoordinates) : Source :=
  (Circle.exp w.1, polarPoint (Real.exp w.2.1, w.2.2))

theorem collarLogPolar_normal_norm (w : CollarLogCoordinates) :
    ‖(collarLogPolar w).2‖ = Real.exp w.2.1 := by
  rw [collarLogPolar, polarPoint_norm, abs_of_pos (Real.exp_pos _)]

theorem collarLogPolar_normal_ne_zero (w : CollarLogCoordinates) : (collarLogPolar w).2 ≠ 0 :=
  polarPoint_ne_zero (Real.exp_pos _)

/-- The actual covering parametrization is native smooth everywhere on its
unwrapped coordinates, without selecting a global smooth argument downstairs. -/
theorem collarLogPolar_contMDiff :
    ContMDiff 𝓘(ℝ, CollarLogCoordinates) sourceModel ∞ collarLogPolar := by
  have hl : ContMDiff 𝓘(ℝ, CollarLogCoordinates) (𝓡 1) ∞ (fun w : CollarLogCoordinates => Circle.exp w.1) :=
    contMDiff_circleExp.comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).contMDiff
  have hr : ContDiff ℝ ∞ (fun w : CollarLogCoordinates => Real.exp w.2.1) :=
    Real.contDiff_exp.comp (contDiff_fst.comp contDiff_snd)
  have ht : ContMDiff 𝓘(ℝ, CollarLogCoordinates) (𝓡 1) ∞ (fun w : CollarLogCoordinates => Circle.exp w.2.2) :=
    contMDiff_circleExp.comp
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).contMDiff
  exact hl.prodMk (hr.contMDiff.smul (circleCoordinates_contMDiff.comp ht))

/-- A set-theoretic lift in the exact actual normal coordinates. Its argument
branches will only be used through genuine smooth local lifts in the descent proof. -/
def collarLogLift (x : Source) : CollarLogCoordinates :=
  ((x.1 : ℂ).arg, (Real.log ‖x.2‖, (normalComplexCLM x.2).arg))

/-- Every actual punctured-source point has its literal logarithmic-polar lift. -/
theorem collarLogLift_projects (x : Source) (hx : x.2 ≠ 0) :
    collarLogPolar (collarLogLift x) = x := by
  apply Prod.ext
  · exact Circle.exp_arg x.1
  · change polarPoint (Real.exp (Real.log ‖x.2‖), (normalComplexCLM x.2).arg) = x.2
    rw [Real.exp_log (norm_pos_iff.mpr hx), polarPoint_norm_arg]

/-- The true unwrapped domain of an inner collar of radius R. -/
def collarLogDomain (R : ℝ) : Set CollarLogCoordinates :=
  univ ×ˢ (Iio (Real.log R) ×ˢ univ)

theorem collarLogDomain_convex (R : ℝ) : Convex ℝ (collarLogDomain R) :=
  convex_univ.prod (convex_Iio (Real.log R) |>.prod convex_univ)

theorem collarLogDomain_isOpen (R : ℝ) : IsOpen (collarLogDomain R) :=
  isOpen_univ.prod (isOpen_Iio.prod isOpen_univ)

/-- The convex cover domain maps into exactly the genuine punctured radius range. -/
theorem collarLogPolar_mem_inner {R : ℝ} (hR : 0 < R) {w : CollarLogCoordinates}
    (hw : w ∈ collarLogDomain R) : (collarLogPolar w).2 ≠ 0 ∧ ‖(collarLogPolar w).2‖ < R := by
  refine ⟨collarLogPolar_normal_ne_zero w, ?_⟩
  rw [collarLogPolar_normal_norm, ← Real.exp_log hR]
  exact Real.exp_lt_exp.mpr hw.2.1

theorem collarLogLift_mem_domain {R : ℝ} {x : Source} (hx : x.2 ≠ 0) (hR : ‖x.2‖ < R) :
    collarLogLift x ∈ collarLogDomain R :=
  ⟨mem_univ _, Real.log_lt_log (norm_pos_iff.mpr hx) hR, mem_univ _⟩

/-- One positive base-circle period leaves the actual source point unchanged. -/
theorem collarLogPolar_longitude_period (w : CollarLogCoordinates) :
    collarLogPolar (w + (2 * Real.pi, (0, 0))) = collarLogPolar w := by
  apply Prod.ext
  · exact Circle.periodic_exp w.1
  · simp [collarLogPolar]

/-- One positive normal-circle period leaves the actual source point unchanged. -/
theorem collarLogPolar_meridian_period (w : CollarLogCoordinates) :
    collarLogPolar (w + (0, (0, 2 * Real.pi))) = collarLogPolar w := by
  apply Prod.ext
  · simp [collarLogPolar]
  · simp only [collarLogPolar, Prod.snd_add, Prod.fst_add, add_zero, polarPoint]
    rw [Circle.periodic_exp]

end KnotHolonomy.Dots.Development.FlatCorrespondence
