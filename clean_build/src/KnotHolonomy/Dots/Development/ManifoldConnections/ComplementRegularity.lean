import KnotHolonomy.Dots.Development.ManifoldConnections.ComplementForms
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! Actual tangent-bundle smoothness gives the needed local regularity of chart
connection coefficients. The argument uses the tangent map of each genuine
inverse chart only on its open target, so no global extension is presumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Function Filter Set Topology Manifold Bundle

namespace KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Unknotting.KnotType

/-- A fixed vector in the actual Euclidean coordinate space defines its canonical
constant tangent section, with the vector-to-tangent conversion displayed. -/
def coordinateVectorSection (w : ComplementCoordinates) (x : ComplementCoordinates) :
    TangentBundle 𝓘(ℝ, ComplementCoordinates) ComplementCoordinates :=
  ⟨x, (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w⟩

theorem coordinateVectorSection_contMDiff (w : ComplementCoordinates) :
    ContMDiff 𝓘(ℝ, ComplementCoordinates) 𝓘(ℝ, ComplementCoordinates).tangent ∞
      (coordinateVectorSection w) := by
  apply contMDiff_vectorSpace_iff_contDiff.mpr
  change ContDiff ℝ ∞ (fun _ : ComplementCoordinates => w)
  exact contDiff_const

/-- Actual tangent-bundle smoothness yields smooth coordinate coefficients on
precisely the actual inverse-chart target. -/
theorem complementChartForm_contDiffOn (K : Representative)
    (B : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hB : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun u : TangentBundle (𝓡 3) (Complement K) => B u.proj u.2)) (a : Complement K) :
    ContDiffOn ℝ ∞ (complementChartForm K B a) (extChartAt (𝓡 3) a).target := by
  apply contDiffOn_clm_apply.mpr
  intro w
  have hopen := isOpen_extChartAt_target (I := 𝓡 3) a
  have hinv := contMDiffOn_extChartAt_symm (I := 𝓡 3) (n := ∞) a
  have ht := hinv.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hopen.uniqueMDiffOn
  have hv := coordinateVectorSection_contMDiff w
  have hc := ht.comp hv.contMDiffOn (fun x hx => hx)
  have h := hB.comp_contMDiffOn hc
  apply h.contDiffOn.congr
  intro x hx
  change B ((extChartAt (𝓡 3) a).symm x)
      (mfderiv 𝓘(ℝ, ComplementCoordinates) (𝓡 3) (extChartAt (𝓡 3) a).symm x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w)) =
    B ((extChartAt (𝓡 3) a).symm x)
      (mfderivWithin 𝓘(ℝ, ComplementCoordinates) (𝓡 3) (extChartAt (𝓡 3) a).symm
        (extChartAt (𝓡 3) a).target x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w))
  rw [mfderivWithin_eq_mfderiv (hopen.uniqueMDiffOn x hx)
    ((complementChartInverse_contMDiffAt K a hx).mdifferentiableAt (by simp))]

/-- Pointwise chart regularity follows intrinsically, with no coordinate smoothness axiom. -/
theorem complementChartForm_contDiffAt (K : Representative)
    (B : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hB : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun u : TangentBundle (𝓡 3) (Complement K) => B u.proj u.2)) (a : Complement K)
    {x : ComplementCoordinates} (hx : x ∈ (extChartAt (𝓡 3) a).target) :
    ContDiffAt ℝ ∞ (complementChartForm K B a) x :=
  ((complementChartForm_contDiffOn K B hB a) x hx).contDiffAt
    ((isOpen_extChartAt_target a).mem_nhds hx)

/-- A genuinely smooth tangent form on the actual complement has chart-compatible
existing curvature; the needed local coefficient regularity is derived. -/
theorem matrixFormCurvature_complementChartForm_overlap_of_smooth (K : Representative)
    (B : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hB : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun u : TangentBundle (𝓡 3) (Complement K) => B u.proj u.2)) (a b : Complement K)
    {x : ComplementCoordinates} (hx : x ∈ (complementTransition K a b).source)
    (u w : ComplementCoordinates) :
    matrixFormCurvature (complementChartForm K B a) x u w =
      matrixFormCurvature (complementChartForm K B b) (complementTransition K a b x)
        (fderiv ℝ (complementTransition K a b) x u)
        (fderiv ℝ (complementTransition K a b) x w) := by
  apply matrixFormCurvature_complementChartForm_overlap K B a b hx _ u w
  apply (complementChartForm_contDiffAt K B hB b _).differentiableAt (by simp)
  exact (extChartAt (𝓡 3) b).map_source ((complementTransition_source K a b x).mp hx).2

end KnotHolonomy.Dots.Development.ManifoldConnections
