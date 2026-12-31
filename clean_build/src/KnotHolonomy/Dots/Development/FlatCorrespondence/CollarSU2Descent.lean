import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarNativeDomain
import KnotHolonomy.Dots.Development.GaugeGeometry.ManifoldMatrixCalculus

/-! Genuine joint smooth descent of a full SU2 family along the existing
actual collar cover. Smoothness is proved through the true local lifts, not
through a globally chosen argument branch. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Manifold
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Family.KnotTubeMap
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable (R : ℝ) (hR : 0 < R) {S : Type*}
  (G : CollarLogCoordinates × S → SU2)

/-- A concrete descended full group-valued map on the actual open collar. -/
def collarDescendedSU2Family (z : collarSourceOpen R × S) : SU2 :=
  G (collarOpenLocalLift R 0 z.1, z.2)

variable (hG : ∀ u v, collarOpenCover R hR u = collarOpenCover R hR v →
  ∀ t : S, G (u, t) = G (v, t))

include hG in
/-- The constructed map recovers the supplied family on every actual cover point. -/
theorem collarDescendedSU2Family_cover (w : CollarLogCoordinates) (t : S) :
    collarDescendedSU2Family R G (collarOpenCover R hR w, t) = G (w, t) :=
  hG _ w (collarOpenLocalLift_projects R hR 0 (collarOpenCover R hR w)) t

include hG in
/-- Every true local lift gives the SAME descended value, so no branch choice
is assumed continuous. -/
theorem collarDescendedSU2Family_local (w : CollarLogCoordinates) (x : collarSourceOpen R) (t : S) :
    collarDescendedSU2Family R G (x, t) = G (collarOpenLocalLift R w x, t) := by
  apply hG
  rw [collarOpenLocalLift_projects R hR 0 x, collarOpenLocalLift_projects R hR w x]

/-- Exact identity at an initial parameter survives genuine full-group descent. -/
theorem collarDescendedSU2Family_initial (t : S) (h0 : ∀ w, G (w, t) = 1) (x : collarSourceOpen R) :
    collarDescendedSU2Family R G (x, t) = 1 := h0 _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E H')
  [TopologicalSpace S] [ChartedSpace H' S]

include hG in
/-- Genuine joint native smoothness descends via actual smooth local inverse
branches of the existing collar map. Fiber invariance remains an explicit
ordinary hypothesis until supplied by the constructed comparison frame. -/
theorem collarDescendedSU2Family_contMDiff
    (hs : ContMDiff ((𝓘(ℝ, CollarLogCoordinates)).prod J) 𝓘(ℝ, Matrix2) ∞
      (fun z => (G z : Matrix2))) :
    ContMDiff (sourceModel.prod J) 𝓘(ℝ, Matrix2) ∞
      (fun z => (collarDescendedSU2Family R G z : Matrix2)) := by
  rintro ⟨x, t⟩
  obtain ⟨w, rfl⟩ := collarOpenCover_surjective R hR x
  have hL : ContMDiffAt (sourceModel.prod J) 𝓘(ℝ, CollarLogCoordinates) ∞
      (fun z : collarSourceOpen R × S => collarOpenLocalLift R w z.1)
      (collarOpenCover R hR w, t) := (collarOpenLocalLift_contMDiffAt R hR w).comp
    (f := fun z : collarSourceOpen R × S => z.1) (collarOpenCover R hR w, t) contMDiffAt_fst
  have hc := (hs (collarOpenLocalLift R w (collarOpenCover R hR w), t)).comp
    (f := fun z : collarSourceOpen R × S => (collarOpenLocalLift R w z.1, z.2))
    (collarOpenCover R hR w, t) (hL.prodMk contMDiffAt_snd)
  apply hc.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun z => congrArg (fun U : SU2 => (U : Matrix2))
    (collarDescendedSU2Family_local R hR G hG w z.1 z.2))

end KnotHolonomy.Dots.Development.FlatCorrespondence
