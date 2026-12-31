import KnotHolonomy.Dots.Development.BoundaryTransport.TorusPaths
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Actual smooth local lifts for the fixed framed boundary torus

The source remains the fixed `Circle × Circle` with its existing product sphere
manifold model. Rotated principal logarithms provide genuine smooth local right
inverses of the already constructed plane covering. The meridian/longitude axis
swap is retained explicitly. No new charted-space instance is introduced.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Function Filter Set Topology Manifold

namespace KnotHolonomy.Dots.Development.SmoothTorusDescent

open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Dots.Development.BoundaryTransport

local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact

/-- The actual covering to the fixed torus is smooth, with meridian second. -/
theorem planeToTorus_contMDiff :
    ContMDiff 𝓘(ℝ, Plane) torusModel ∞ planeToTorus :=
  (contMDiff_circleExp.comp (ContinuousLinearMap.snd ℝ ℝ ℝ).contMDiff).prodMk
    (contMDiff_circleExp.comp (ContinuousLinearMap.fst ℝ ℝ ℝ).contMDiff)

/-- Principal argument after rotating a circle point to the neighborhood of 1.
The map is used only locally for smoothness; it is not a global smooth logarithm. -/
def circleLocalLift (x : ℝ) (z : Circle) : ℝ :=
  x + Complex.arg (((Circle.exp x)⁻¹ * z : Circle) : ℂ)

/-- The rotated argument is a genuine right inverse to the actual exponential. -/
theorem circleLocalLift_projects (x : ℝ) (z : Circle) :
    Circle.exp (circleLocalLift x z) = z := by
  rw [circleLocalLift, Circle.exp_add, Circle.exp_arg]
  simp

@[simp] theorem circleLocalLift_center (x : ℝ) :
    circleLocalLift x (Circle.exp x) = x := by
  simp [circleLocalLift]

/-- Smoothness at the center follows from the proved complex logarithm on the slit plane. -/
theorem circleLocalLift_contMDiffAt (x : ℝ) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (circleLocalLift x) (Circle.exp x) := by
  have hratio : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞
      (fun z : Circle => (((Circle.exp x)⁻¹ * z : Circle) : ℂ)) :=
    by
      have hmul : ContDiff ℝ ∞ (fun z : ℂ => ((Circle.exp x : Circle) : ℂ)⁻¹ * z) :=
        contDiff_const.mul contDiff_id
      have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) :=
        contMDiff_coe_sphere (E := ℂ) (n := 1) (m := ∞)
      simpa only [Circle.coe_mul, Circle.coe_inv, Function.comp_def] using hmul.contMDiff.comp hcoe
  have hlog : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Complex.log (1 : ℂ) :=
    ((Complex.contDiffAt_log Complex.one_mem_slitPlane).restrict_scalars ℝ).contMDiffAt
  have hlog' : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Complex.log
      ((((Circle.exp x)⁻¹ * Circle.exp x : Circle) : ℂ)) := by simpa using hlog
  have hcomp := hlog'.comp (Circle.exp x) (hratio (Circle.exp x))
  have him := Complex.imCLM.contMDiff.contMDiffAt.comp (Circle.exp x) hcomp
  have hc : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun _ : Circle => x) (Circle.exp x) :=
    contMDiffAt_const
  convert hc.add him using 1
  funext z
  simp [circleLocalLift, Complex.log_im]

/-- Local plane lift in the fixed meridian-first convention. -/
def torusLocalLift (p : Plane) (q : TorusSource) : Plane :=
  (circleLocalLift p.1 q.2, circleLocalLift p.2 q.1)

/-- A genuine right inverse, not an assumed choice of tangent coordinates. -/
theorem torusLocalLift_projects (p : Plane) (q : TorusSource) :
    planeToTorus (torusLocalLift p q) = q := by
  apply Prod.ext <;> exact circleLocalLift_projects _ _

@[simp] theorem torusLocalLift_center (p : Plane) :
    torusLocalLift p (planeToTorus p) = p := by
  ext <;> simp [torusLocalLift, planeToTorus]

/-- At each chosen lift, the right inverse is genuinely smooth for the existing torus atlas. -/
theorem torusLocalLift_contMDiffAt (p : Plane) :
    ContMDiffAt torusModel 𝓘(ℝ, Plane) ∞ (torusLocalLift p) (planeToTorus p) :=
  ((circleLocalLift_contMDiffAt p.1).comp (planeToTorus p) contMDiffAt_snd).prodMk_space
    ((circleLocalLift_contMDiffAt p.2).comp (planeToTorus p) contMDiffAt_fst)

/-- Existing periodic gauge descent preserves every finite or smooth regularity order.
The local section is smooth at its center, so the descended regularity is inherited
from the original gauge rather than assumed. -/
theorem gaugeOnTorus_matrix_contMDiff_of_le {n : WithTop ℕ∞} (hn : n ≤ ∞)
    (g : PeriodicGauge) (hg : ContDiff ℝ n (fun p : Plane => (g.val p : Matrix2))) :
    ContMDiff torusModel 𝓘(ℝ, Matrix2) n
      (fun q : TorusSource => (gaugeOnTorus g q : Matrix2)) := by
  intro q
  obtain ⟨p, rfl⟩ := planeToTorus_surjective q
  have h := (hg.contMDiff.contMDiffAt).comp (planeToTorus p)
    ((torusLocalLift_contMDiffAt p).of_le hn)
  apply h.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun q => by
    have he := gaugeOnTorus_plane g (torusLocalLift p q)
    rw [torusLocalLift_projects] at he
    exact congrArg (fun u : SU2 => (u : Matrix2)) he)

/-- In particular, the existing periodic gauge descends as a smooth SU(2)-valued matrix map. -/
theorem gaugeOnTorus_matrix_contMDiff (g : PeriodicGauge)
    (hg : ContDiff ℝ ∞ (fun p : Plane => (g.val p : Matrix2))) :
    ContMDiff torusModel 𝓘(ℝ, Matrix2) ∞
      (fun q : TorusSource => (gaugeOnTorus g q : Matrix2)) :=
  gaugeOnTorus_matrix_contMDiff_of_le le_rfl g hg

end KnotHolonomy.Dots.Development.SmoothTorusDescent
