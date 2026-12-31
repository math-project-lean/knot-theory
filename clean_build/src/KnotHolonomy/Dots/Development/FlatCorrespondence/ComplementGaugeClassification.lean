import KnotHolonomy.Dots.Development.FlatCorrespondence.FrameGaugeTransport
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementBasedGauge

/-!
# Actual full holonomy and smooth based-gauge classification

The original canonical smooth flat forms have equal recovered full-SU2 holonomy
exactly when a genuine smooth based full gauge relates them, and that based gauge
is unique. The proofs use actual covering-space naturality on all path classes.
This is a smooth theorem; singular weighted gauge membership is not asserted.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

variable (K : Representative)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ x u, A x u ∈ su2)
  (hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
  (hAf : ∀ x, complementCurvature K A x = 0)
  (B : TangentMatrixForm (𝓡 3) (M := Complement K)) (hB : ∀ x u, B x u ∈ su2)
  (hBr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => B z.proj z.2))
  (hBf : ∀ x, complementCurvature K B x = 0)

/-- Actual full-SU2 transport of original complement connections obeys the
endpoint gauge law on every genuine continuous path class. -/
theorem complementFlatTransport_gauge (g : Complement K → SU2)
    (hg : MDifferentiable (𝓡 3) 𝓘(ℝ, Matrix2) (fun x => (g x : Matrix2)))
    (hAB : manifoldGaugeTransform (𝓡 3) A g = B)
    {x y : Complement K} (γ : Path.Homotopic.Quotient x y) :
    complementFlatTransport K B hB hBr hBf γ =
      g y * complementFlatTransport K A hA hAr hAf γ * (g x)⁻¹ :=
  parallelFrameTransport_gauge
    (complementParallelCover K A hA hAr hAf) A (complementParallelFrame K A hA hAr hAf)
    (complementParallelFrame_mdifferentiableAt K A hA hAr hAf)
    (complementParallelFrame_mvfderiv K A hA hAr hAf)
    (complementParallelCover K B hB hBr hBf) B (complementParallelFrame K B hB hBr hBf)
    (complementParallelFrame_mdifferentiableAt K B hB hBr hBf)
    (complementParallelFrame_mvfderiv K B hB hBr hBf) g hg hAB γ

/-- Full recovered holonomy is conjugated by the actual supplied base gauge value. -/
theorem complementFlatHolonomy_gauge (g : Complement K → SU2)
    (hg : MDifferentiable (𝓡 3) 𝓘(ℝ, Matrix2) (fun x => (g x : Matrix2)))
    (hAB : manifoldGaugeTransform (𝓡 3) A g = B)
    (b : Complement K) (γ : FundamentalGroup (Complement K) b) :
    complementFlatHolonomy K B hB hBr hBf b γ =
      g b * complementFlatHolonomy K A hA hAr hAf b γ * (g b)⁻¹ :=
  complementFlatTransport_gauge K A hA hAr hAf B hB hBr hBf g hg hAB γ

/-- A genuine based gauge preserves the literal full recovered representation. -/
theorem complementFlatHolonomy_basedGauge (g : Complement K → SU2)
    (hg : MDifferentiable (𝓡 3) 𝓘(ℝ, Matrix2) (fun x => (g x : Matrix2)))
    (hAB : manifoldGaugeTransform (𝓡 3) A g = B)
    (b : Complement K) (hb : g b = 1) :
    complementFlatHolonomy K A hA hAr hAf b = complementFlatHolonomy K B hB hBr hBf b := by
  apply MonoidHom.ext
  intro γ
  have h := complementFlatHolonomy_gauge K A hA hAr hAf B hB hBr hBf g hg hAB b γ
  simpa only [hb, one_mul, inv_one, mul_one] using h.symm

/-- Every genuine differentiable based gauge equals the actual constructed
transport ratio. This proves uniqueness without differentiating arbitrary paths. -/
theorem complementTransportGauge_eq_of_basedGauge (g : Complement K → SU2)
    (hg : MDifferentiable (𝓡 3) 𝓘(ℝ, Matrix2) (fun x => (g x : Matrix2)))
    (hAB : manifoldGaugeTransform (𝓡 3) A g = B)
    (b : Complement K) (hb : g b = 1) :
    complementTransportGauge K A hA hAr hAf B hB hBr hBf b = g := by
  funext x
  rw [complementTransportGauge,
    complementFlatTransport_gauge K A hA hAr hAf B hB hBr hBf g hg hAB,
    hb, inv_one, mul_one, mul_inv_cancel_right]

/-- Exact smooth based-gauge classification of two original flat canonical
forms by their actual full-SU2 holonomy representations. -/
theorem complementFlatHolonomy_eq_iff_basedGauge (b : Complement K) :
    complementFlatHolonomy K A hA hAr hAf b = complementFlatHolonomy K B hB hBr hBf b ↔
      ∃ g : Complement K → SU2, g b = 1 ∧
        ContMDiff (𝓡 3) 𝓘(ℝ, Matrix2) ∞ (fun x => (g x : Matrix2)) ∧
        manifoldGaugeTransform (𝓡 3) A g = B := by
  constructor
  · exact exists_smooth_basedGauge_of_holonomy_eq K A hA hAr hAf b B hB hBr hBf
  · rintro ⟨g, hb, hg, hAB⟩
    exact complementFlatHolonomy_basedGauge K A hA hAr hAf B hB hBr hBf g
      (hg.mdifferentiable (by simp)) hAB b hb

/-- The resulting actual smooth based full gauge is unique. This statement is
on the original function/form carriers and adds no singular configuration quotient. -/
theorem existsUnique_smooth_basedGauge_of_holonomy_eq (b : Complement K)
    (hhol : complementFlatHolonomy K A hA hAr hAf b =
      complementFlatHolonomy K B hB hBr hBf b) :
    ∃! g : Complement K → SU2, g b = 1 ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, Matrix2) ∞ (fun x => (g x : Matrix2)) ∧
      manifoldGaugeTransform (𝓡 3) A g = B := by
  refine ⟨complementTransportGauge K A hA hAr hAf B hB hBr hBf b,
    ⟨complementTransportGauge_base K A hA hAr hAf B hB hBr hBf b,
      complementTransportGauge_contMDiff K A hA hAr hAf b B hB hBr hBf hhol,
      complementTransportGauge_gaugeTransform K A hA hAr hAf b B hB hBr hBf hhol⟩, ?_⟩
  rintro g ⟨hb, hg, hAB⟩
  exact (complementTransportGauge_eq_of_basedGauge K A hA hAr hAf B hB hBr hBf g
    (hg.mdifferentiable (by simp)) hAB b hb).symm

end KnotHolonomy.Dots.Development.FlatCorrespondence
