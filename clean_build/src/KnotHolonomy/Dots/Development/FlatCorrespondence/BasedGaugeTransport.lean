import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementNativeReconstruction
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementPathChoices

/-!
# Full-SU2 based gauge from equality of actual holonomy

The pointwise map is constructed from the two original flat connections' actual
path transports. Equality of their full based holonomy makes the ratio independent
of the chosen actual based path. Its equality with local transported-frame ratios
will supply genuine smoothness; no reference-path continuity is assumed.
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

/-- Pure full-group transport algebra, on actual endpoint-relative path classes
with the existing chronological convention. This introduces no transport carrier. -/
theorem transportRatio_path_independent {M G : Type*} [TopologicalSpace M] [Group G]
    (T₁ T₂ : {x y : M} → Path.Homotopic.Quotient x y → G)
    (h₁ : ∀ {x y z} (γ : Path.Homotopic.Quotient x y) (η : Path.Homotopic.Quotient y z),
      T₁ (γ.trans η) = T₁ η * T₁ γ)
    (h₂ : ∀ {x y z} (γ : Path.Homotopic.Quotient x y) (η : Path.Homotopic.Quotient y z),
      T₂ (γ.trans η) = T₂ η * T₂ γ)
    (s₁ : ∀ {x y} (γ : Path.Homotopic.Quotient x y), T₁ γ.symm = (T₁ γ)⁻¹)
    (s₂ : ∀ {x y} (γ : Path.Homotopic.Quotient x y), T₂ γ.symm = (T₂ γ)⁻¹)
    {b x : M} (hhol : ∀ γ : FundamentalGroup M b, T₁ γ = T₂ γ)
    (γ η : Path.Homotopic.Quotient b x) :
    T₂ γ * (T₁ γ)⁻¹ = T₂ η * (T₁ η)⁻¹ := by
  have h := hhol (γ.trans η.symm)
  rw [h₁, h₂, s₁, s₂] at h
  calc
    T₂ γ * (T₁ γ)⁻¹ = T₂ η * ((T₂ η)⁻¹ * T₂ γ) * (T₁ γ)⁻¹ := by group
    _ = T₂ η * ((T₁ η)⁻¹ * T₁ γ) * (T₁ γ)⁻¹ := by rw [← h]
    _ = T₂ η * (T₁ η)⁻¹ := by group

variable (K : Representative)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ x u, A x u ∈ su2)
  (hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
  (hAf : ∀ x, complementCurvature K A x = 0)
  (B : TangentMatrixForm (𝓡 3) (M := Complement K)) (hB : ∀ x u, B x u ∈ su2)
  (hBr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => B z.proj z.2))
  (hBf : ∀ x, complementCurvature K B x = 0) (b : Complement K)

/-- The actual pointwise full-SU2 gauge candidate uses reference paths selected
from the frozen genuine global path-connectedness theorem. -/
def complementTransportGauge (x : Complement K) : SU2 :=
  complementFlatTransport K B hB hBr hBf (actualComplementReferencePaths K b x) *
    (complementFlatTransport K A hA hAr hAf (actualComplementReferencePaths K b x))⁻¹

/-- Its actual based value is the identity, independently of holonomy equality. -/
theorem complementTransportGauge_base :
    complementTransportGauge K A hA hAr hAf B hB hBr hBf b b = 1 := by
  simp only [complementTransportGauge, actualComplementReferencePaths_base,
    complementFlatTransport, parallelFrameTransport_refl, inv_one, mul_one]

variable (hhol : complementFlatHolonomy K A hA hAr hAf b =
  complementFlatHolonomy K B hB hBr hBf b)

include hhol in
/-- The constructed gauge is the same ratio for every actual path to the point,
proved from full holonomy equality rather than adjoint equality. -/
theorem complementTransportGauge_eq_path {x : Complement K} (γ : Path.Homotopic.Quotient b x) :
    complementTransportGauge K A hA hAr hAf B hB hBr hBf b x =
      complementFlatTransport K B hB hBr hBf γ *
        (complementFlatTransport K A hA hAr hAf γ)⁻¹ := by
  apply transportRatio_path_independent
    (fun γ => complementFlatTransport K A hA hAr hAf γ)
    (fun γ => complementFlatTransport K B hB hBr hBf γ)
  · exact parallelFrameTransport_trans _ _ _ _ _
  · exact parallelFrameTransport_trans _ _ _ _ _
  · exact parallelFrameTransport_symm _ _ _ _ _
  · exact parallelFrameTransport_symm _ _ _ _ _
  · intro δ
    exact DFunLike.congr_fun hhol δ

include hhol in
/-- The global candidate equals the ratio of the already constructed genuine
transported local frames, on every canonical patch. Their smooth germs will
therefore prove the candidate itself smooth. -/
theorem complementTransportGauge_eq_localFrame (i x : Complement K) :
    complementTransportGauge K A hA hAr hAf B hB hBr hBf b x =
      transportedLocalFrame (complementParallelCover K B hB hBr hBf) B
        (complementParallelFrame K B hB hBr hBf)
        (complementParallelFrame_mdifferentiableAt K B hB hBr hBf)
        (complementParallelFrame_mvfderiv K B hB hBr hBf)
        (complementSimplyConnectedOpenCover K) (actualComplementReferencePaths K b) i x *
      (transportedLocalFrame (complementParallelCover K A hA hAr hAf) A
        (complementParallelFrame K A hA hAr hAf)
        (complementParallelFrame_mdifferentiableAt K A hA hAr hAf)
        (complementParallelFrame_mvfderiv K A hA hAr hAf)
        (complementSimplyConnectedOpenCover K) (actualComplementReferencePaths K b) i x)⁻¹ :=
  complementTransportGauge_eq_path K A hA hAr hAf B hB hBr hBf b hhol
    (localFrameAt (actualComplementReferencePaths K b)
      ((complementSimplyConnectedOpenCover K).simplyConnected i) x)

end KnotHolonomy.Dots.Development.FlatCorrespondence
