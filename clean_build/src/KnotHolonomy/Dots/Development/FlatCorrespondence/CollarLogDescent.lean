import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarLogLocalLift

/-! Actual fibers and smooth descent through the log-polar collar map.
Strict real deck invariance is an explicit input here; the relative primitive
construction proves it from additive periods in the subsequent consumer. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open Set Topology Filter Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotBoundaryTorus
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

/-- The actual inner punctured source domain, with arbitrary positive radius
supplied by the actual application. -/
def collarSourceDomain (R : ℝ) : Set Source := {x | x.2 ≠ 0 ∧ ‖x.2‖ < R}

theorem collarSourceDomain_isOpen (R : ℝ) : IsOpen (collarSourceDomain R) :=
  (isOpen_ne_fun continuous_snd continuous_const).inter
    (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)

/-- Every fiber of the actual map is precisely described by the original two
integer angle shifts; logarithmic radius is unchanged. -/
theorem collarLogPolar_fiber {u v : CollarLogCoordinates} (h : collarLogPolar u = collarLogPolar v) :
    ∃ n m : ℤ, u = (v.1 + n * (2 * Real.pi), (v.2.1, v.2.2 + m * (2 * Real.pi))) := by
  have hn := congrArg (fun x : Source => ‖x.2‖) h
  rw [collarLogPolar_normal_norm, collarLogPolar_normal_norm] at hn
  have hr := Real.exp_injective hn
  obtain ⟨n, hlong⟩ := Circle.exp_eq_exp.mp (congrArg Prod.fst h)
  have hp := congrArg normalPhase (congrArg Prod.snd h)
  change normalPhase (polarPoint (Real.exp u.2.1, u.2.2)) =
    normalPhase (polarPoint (Real.exp v.2.1, v.2.2)) at hp
  rw [normalPhase_polar (Real.exp_pos _), normalPhase_polar (Real.exp_pos _)] at hp
  obtain ⟨m, hnormal⟩ := Circle.exp_eq_exp.mp hp
  exact ⟨n, m, Prod.ext hlong (Prod.ext hr hnormal)⟩

/-- A concrete descended scalar function; smoothness is proved through true
local lifts, without treating principal arguments as globally smooth. -/
def collarDescendedFunction (Q : CollarLogCoordinates → ℝ) (x : Source) : ℝ := Q (collarLogLift x)

variable (R : ℝ) (Q : CollarLogCoordinates → ℝ)
  (hdeck : ∀ w ∈ collarLogDomain R, ∀ n m : ℤ,
    Q (w.1 + n * (2 * Real.pi), (w.2.1, w.2.2 + m * (2 * Real.pi))) = Q w)
include hdeck

/-- The constructed descent recovers the actual cover function on its genuine domain. -/
theorem collarDescendedFunction_lift {w : CollarLogCoordinates} (hw : w ∈ collarLogDomain R) :
    collarDescendedFunction Q (collarLogPolar w) = Q w := by
  obtain ⟨n, m, he⟩ := collarLogPolar_fiber
    (collarLogLift_projects (collarLogPolar w) (collarLogPolar_normal_ne_zero w))
  unfold collarDescendedFunction
  rw [he]
  exact hdeck w hw n m

/-- Every true local lift computes the same descended scalar on the actual
punctured inner collar. -/
theorem collarDescendedFunction_local (w : CollarLogCoordinates) {x : Source}
    (hx : x ∈ collarSourceDomain R) :
    collarDescendedFunction Q x = Q (collarLogLocalLift w x) := by
  have hd : collarLogLocalLift w x ∈ collarLogDomain R :=
    ⟨mem_univ _, Real.log_lt_log (norm_pos_iff.mpr hx.1) hx.2, mem_univ _⟩
  calc
    collarDescendedFunction Q x = collarDescendedFunction Q (collarLogPolar (collarLogLocalLift w x)) :=
      congrArg (collarDescendedFunction Q) (collarLogLocalLift_projects w x hx.1).symm
    _ = Q (collarLogLocalLift w x) := collarDescendedFunction_lift R Q hdeck hd

/-- Genuine native smooth descent follows from the proved fiber relation,
strict real deck invariance, and actual smooth local inverse germs. -/
theorem collarDescendedFunction_contMDiffOn
    (hQ : ContDiffOn ℝ ∞ Q (collarLogDomain R)) :
    ContMDiffOn sourceModel 𝓘(ℝ, ℝ) ∞ (collarDescendedFunction Q) (collarSourceDomain R) := by
  intro x hx
  let w := collarLogLift x
  have hw : w ∈ collarLogDomain R := collarLogLift_mem_domain hx.1 hx.2
  have hp : collarLogPolar w = x := collarLogLift_projects x hx.1
  have hL : ContMDiffAt sourceModel 𝓘(ℝ, CollarLogCoordinates) ∞ (collarLogLocalLift w) x := by
    rw [← hp]
    exact collarLogLocalLift_contMDiffAt w
  have hc : collarLogLocalLift w x = w := by rw [← hp, collarLogLocalLift_center]
  have hQa : ContDiffAt ℝ ∞ Q (collarLogLocalLift w x) := by
    rw [hc]
    exact (hQ w hw).contDiffAt ((collarLogDomain_isOpen R).mem_nhds hw)
  have hf := hQa.contMDiffAt.comp x hL
  have he : collarDescendedFunction Q =ᶠ[𝓝 x] (fun y => Q (collarLogLocalLift w y)) := by
    filter_upwards [(collarSourceDomain_isOpen R).mem_nhds hx] with y hy
    exact collarDescendedFunction_local R Q hdeck w hy
  exact (hf.congr_of_eventuallyEq he).contMDiffWithinAt

end KnotHolonomy.Dots.Development.FlatCorrespondence
