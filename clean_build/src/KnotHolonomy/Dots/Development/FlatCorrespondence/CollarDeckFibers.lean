import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarSU2Descent
import Mathlib.Algebra.Ring.Periodic

/-! Actual collar-cover fibers are exactly the two integer angular shifts.
The two genuine full-group periods therefore imply the required fiber
invariance for smooth descent. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Manifold
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotTubeMap
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

/-- The inverse radial reparameterization transfers the exact known log-polar
fiber theorem to the existing unrestricted actual collar cover. -/
theorem collarOpenCover_fiber (R : ℝ) (hR : 0 < R) {u v : CollarLogCoordinates}
    (h : collarOpenCover R hR u = collarOpenCover R hR v) :
    ∃ n m : ℤ, u = (v.1 + n * (2 * Real.pi), (v.2.1, v.2.2 + m * (2 * Real.pi))) := by
  have he : collarLogPolar (collarRadialReparam R u) = collarLogPolar (collarRadialReparam R v) :=
    congrArg (fun x : collarSourceOpen R => x.val) h
  obtain ⟨n, m, hm⟩ := collarLogPolar_fiber he
  refine ⟨n, m, ?_⟩
  simpa [collarRadialUnreparam, collarRadialReparam] using congrArg (collarRadialUnreparam R) hm

/-- Two exact full periods give invariance on every actual fiber, including
negative integer shifts; no real logarithm branch is identified modulo a phase. -/
theorem collarSU2Family_fiber_invariant_of_periods (R : ℝ) (hR : 0 < R)
    {S : Type*} (G : CollarLogCoordinates × S → SU2)
    (hL : ∀ w t, G (w + (2 * Real.pi, (0, 0)), t) = G (w, t))
    (hM : ∀ w t, G (w + (0, (0, 2 * Real.pi)), t) = G (w, t))
    (u v : CollarLogCoordinates) (huv : collarOpenCover R hR u = collarOpenCover R hR v) (t : S) :
    G (u, t) = G (v, t) := by
  obtain ⟨n, m, rfl⟩ := collarOpenCover_fiber R hR huv
  have hl : Function.Periodic (fun w : CollarLogCoordinates => G (w, t)) (2 * Real.pi, (0, 0)) :=
    fun w => hL w t
  have hm : Function.Periodic (fun w : CollarLogCoordinates => G (w, t)) (0, (0, 2 * Real.pi)) :=
    fun w => hM w t
  have he := ((hl.zsmul n).add_period (hm.zsmul m)) v
  have hv : v + (n • (2 * Real.pi, (0, 0)) + m • (0, (0, 2 * Real.pi)) : CollarLogCoordinates) =
      (v.1 + n * (2 * Real.pi), (v.2.1, v.2.2 + m * (2 * Real.pi))) := by
    ext <;> simp [Prod.smul_mk, zsmul_eq_mul]
  rw [hv] at he
  exact he

/-- A genuinely smooth full-SU2 family with these two actual periods has a
constructed jointly smooth representative on the actual open collar. -/
theorem collarDescendedSU2Family_contMDiff_of_periods (R : ℝ) (hR : 0 < R)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E H')
    {S : Type*} [TopologicalSpace S] [ChartedSpace H' S]
    (G : CollarLogCoordinates × S → SU2)
    (hL : ∀ w t, G (w + (2 * Real.pi, (0, 0)), t) = G (w, t))
    (hM : ∀ w t, G (w + (0, (0, 2 * Real.pi)), t) = G (w, t))
    (hs : ContMDiff ((𝓘(ℝ, CollarLogCoordinates)).prod J) 𝓘(ℝ, Matrix2) ∞
      (fun z => (G z : Matrix2))) :
    ContMDiff (sourceModel.prod J) 𝓘(ℝ, Matrix2) ∞
      (fun z => (collarDescendedSU2Family R G z : Matrix2)) :=
  collarDescendedSU2Family_contMDiff R hR G
    (collarSU2Family_fiber_invariant_of_periods R hR G hL hM) J hs

end KnotHolonomy.Dots.Development.FlatCorrespondence
