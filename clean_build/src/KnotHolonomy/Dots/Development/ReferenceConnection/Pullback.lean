import KnotHolonomy.Dots.Development.ManifoldConnections.TangentForms
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! Actual manifold pullback on the single canonical tangent-form boundary.
Local smoothness is proved on genuine open domains using the actual tangent map. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Function Filter Set Topology Manifold Bundle

namespace KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.ManifoldConnections

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F H')
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H M] [ChartedSpace H' N]

/-- Pull an actual tangent form through the actual manifold derivative. -/
def manifoldPullback (B : TangentMatrixForm J (M := N)) (f : M → N) :
    TangentMatrixForm I (M := M) := fun p => (B (f p)).comp (mfderiv I J f p)

@[simp] theorem manifoldPullback_apply (B : TangentMatrixForm J (M := N))
    (f : M → N) (p : M) (u : TangentSpace I p) :
    manifoldPullback I J B f p u = B (f p) (mfderiv I J f p u) := rfl

/-- Actual su(2) range is preserved by manifold pullback. -/
theorem manifoldPullback_mem_su2 (B : TangentMatrixForm J (M := N)) (f : M → N)
    (p : M) (u : TangentSpace I p) (hB : ∀ v, B (f p) v ∈ su2) :
    manifoldPullback I J B f p u ∈ su2 := hB _

/-- Pullback evaluation is genuinely smooth on the actual tangent bundle over
an open domain; no smooth extension outside the domain is assumed. -/
theorem manifoldPullback_contMDiffOn [IsManifold I 1 M] [IsManifold J 1 N]
    (B : TangentMatrixForm J (M := N)) (f : M → N) {s : Set M} {t : Set N}
    (hs : IsOpen s) (hf : ContMDiffOn I J ∞ f s) (hmap : MapsTo f s t)
    (hB : ContMDiffOn J.tangent 𝓘(ℝ, Matrix2) ∞
      (fun u : TangentBundle J N => B u.proj u.2) {u | u.proj ∈ t}) :
    ContMDiffOn I.tangent 𝓘(ℝ, Matrix2) ∞
      (fun u : TangentBundle I M => manifoldPullback I J B f u.proj u.2)
      {u | u.proj ∈ s} := by
  have ht := hf.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hs.uniqueMDiffOn
  have hcomp := hB.comp ht (fun u hu => hmap hu)
  apply hcomp.congr
  intro u hu
  change B (f u.proj) (mfderiv I J f u.proj u.2) =
    B (f u.proj) (mfderivWithin I J f s u.proj u.2)
  rw [mfderivWithin_eq_mfderiv (hs.uniqueMDiffOn u.proj hu)
    (((hf u.proj hu).contMDiffAt (hs.mem_nhds hu)).mdifferentiableAt (by simp))]

end KnotHolonomy.Dots.Development.ReferenceConnection
