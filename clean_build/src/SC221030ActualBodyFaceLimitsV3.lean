import SC221030ActualCompactIntegralLimitV4
import SC221030ShrunkJointContinuityV2

set_option maxHeartbeats 8000000
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Filter Manifold MeasureTheory
open scoped ContDiff Manifold Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
/-- Limit of the original coefficient integral on the actual body simplex. -/
theorem actual_body_integral_limit (m k : ℕ)
 (alpha : IF01.Coordinates m → (IF01.Coordinates m) [⋀^Fin k]→L[ℝ] ℂ)
 (ha : ContDiffOn ℝ ∞ alpha (IF01.coordinateSimplex m))
 (v : Fin k → IF01.Coordinates m)
 (e : ℕ → ℝ) (he : ∀ j, e j ∈ Icc (0:ℝ) 1) (he0 : Tendsto e atTop (nhds 0)) :
 Tendsto (fun j => ∫ y in IF01.coordinateSimplex m, shrunkCoefficient m k alpha (e j) y v) atTop
   (nhds (∫ y in IF01.coordinateSimplex m, alpha y v)) := by
 have hc := (shrunk_joint_smooth m k alpha ha).continuousOn
 have hv : ContinuousOn (fun p : ℝ × IF01.Coordinates m => shrunkCoefficient m k alpha p.1 p.2 v)
   (Icc (0:ℝ) 1 ×ˢ IF01.coordinateSimplex m) := by
   have hv0 : Continuous (fun a : (IF01.Coordinates m) [⋀^Fin k]→L[ℝ] ℂ => a v) := by fun_prop
   exact hv0.comp_continuousOn hc
 simpa only [shrunk_zero] using actual_simplex_compact_integral_limit m
   (fun t y => shrunkCoefficient m k alpha t y v) hv e he he0

/-- The actual ordered face uses h_e composed with F_i, not a separately
centered face shrink. Its original differential vectors stay fixed. -/
theorem actual_face_integral_limit (k : ℕ)
 (alpha : IF01.Coordinates (k+1) → (IF01.Coordinates (k+1)) [⋀^Fin k]→L[ℝ] ℂ)
 (ha : ContDiffOn ℝ ∞ alpha (IF01.coordinateSimplex (k+1))) (i : Fin (k+2))
 (e : ℕ → ℝ) (he : ∀ j, e j ∈ Icc (0:ℝ) 1) (he0 : Tendsto e atTop (nhds 0)) :
 Tendsto (fun j => ∫ y in IF01.coordinateSimplex k,
   IF03.faceCoefficient k (shrunkCoefficient (k+1) k alpha (e j)) i y) atTop
   (nhds (∫ y in IF01.coordinateSimplex k, IF03.faceCoefficient k alpha i y)) := by
 have hc := (shrunk_joint_smooth (k+1) k alpha ha).continuousOn
 have hface : Continuous (IF03.coordinateFace k i) := continuous_iff_continuousAt.mpr
   (fun y => (IF03.coordinateFace_hasFDerivAt k i y).continuousAt)
 have hm : Continuous (fun p : ℝ × IF01.Coordinates k => (p.1,IF03.coordinateFace k i p.2)) :=
   continuous_fst.prodMk (hface.comp continuous_snd)
 have hcomp : ContinuousOn (fun p : ℝ × IF01.Coordinates k =>
   shrunkCoefficient (k+1) k alpha p.1 (IF03.coordinateFace k i p.2))
   (Icc (0:ℝ) 1 ×ˢ IF01.coordinateSimplex k) :=
   hc.comp hm.continuousOn (fun p hp => ⟨hp.1,IF03.coordinateFace_mem k i hp.2⟩)
 have hv : ContinuousOn (fun p : ℝ × IF01.Coordinates k =>
   IF03.faceCoefficient k (shrunkCoefficient (k+1) k alpha p.1) i p.2)
   (Icc (0:ℝ) 1 ×ˢ IF01.coordinateSimplex k) := by
   unfold IF03.faceCoefficient
   have hv0 : Continuous (fun a : (IF01.Coordinates (k+1)) [⋀^Fin k]→L[ℝ] ℂ =>
     a (fun j => IF03.coordinateFaceDerivative k i (Pi.single j 1))) := by fun_prop
   exact hv0.comp_continuousOn hcomp
 have h := actual_simplex_compact_integral_limit k
   (fun t y => IF03.faceCoefficient k (shrunkCoefficient (k+1) k alpha t) i y) hv e he he0
 simpa only [IF03.faceCoefficient,shrunk_zero] using h

theorem actual_boundary_integral_limit (k : ℕ)
 (alpha : IF01.Coordinates (k+1) → (IF01.Coordinates (k+1)) [⋀^Fin k]→L[ℝ] ℂ)
 (ha : ContDiffOn ℝ ∞ alpha (IF01.coordinateSimplex (k+1)))
 (e : ℕ → ℝ) (he : ∀ j, e j ∈ Icc (0:ℝ) 1) (he0 : Tendsto e atTop (nhds 0)) :
 Tendsto (fun j => IF03.boundaryIntegral k (shrunkCoefficient (k+1) k alpha (e j))) atTop
   (nhds (IF03.boundaryIntegral k alpha)) := by
 unfold IF03.boundaryIntegral
 exact tendsto_finsetSum _ (fun i _ => tendsto_const_nhds.smul (actual_face_integral_limit k alpha ha i e he he0))
#print axioms actual_body_integral_limit
#print axioms actual_face_integral_limit
#print axioms actual_boundary_integral_limit
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
