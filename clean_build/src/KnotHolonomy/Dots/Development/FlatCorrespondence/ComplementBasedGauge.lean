import KnotHolonomy.Dots.Development.FlatCorrespondence.BasedGaugeTransport
import KnotHolonomy.Dots.Development.FlatCorrespondence.BasedGaugeDifferential

/-!
# Actual smooth based gauge reconstruction on the complement

Equality of the recovered full-SU2 holonomies constructs an actual smooth based
gauge carrying one original smooth flat form to the other. All local-frame
regularity and native equations come from the existing genuine reconstruction.
Singular weighted gauge admissibility is a separate obligation.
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
  (hAf : ∀ x, complementCurvature K A x = 0) (b : Complement K)

local instance basedGaugeComplement_locallyPathConnected : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K

/-- The existing reconstructed local frame on the canonical complement cover,
using the reference paths supplied by its actual global connectivity. -/
def complementTransportedFrame (i x : Complement K) : SU2 :=
  transportedLocalFrame (complementParallelCover K A hA hAr hAf) A
    (complementParallelFrame K A hA hAr hAf)
    (complementParallelFrame_mdifferentiableAt K A hA hAr hAf)
    (complementParallelFrame_mvfderiv K A hA hAr hAf)
    (complementSimplyConnectedOpenCover K) (actualComplementReferencePaths K b) i x

/-- These are genuine smooth local matrix frames on the actual canonical patch. -/
theorem complementTransportedFrame_contMDiffAt (i x : Complement K)
    (hx : x ∈ (complementSimplyConnectedOpenCover K).baseSet i) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, Matrix2) ∞
      (fun y => (complementTransportedFrame K A hA hAr hAf b i y : Matrix2)) x :=
  transportedLocalFrame_contMDiffAt (complementParallelCover K A hA hAr hAf) A
    (complementParallelFrame K A hA hAr hAf)
    (complementParallelFrame_mdifferentiableAt K A hA hAr hAf)
    (complementParallelFrame_mvfderiv K A hA hAr hAf)
    (complementSimplyConnectedOpenCover K) (actualComplementReferencePaths K b)
    (complementParallelFrame_contMDiffAt K A hA hAr hAf) i hx

/-- Their actual native derivative is the original connection's parallel-frame
equation, with no additional local-existence premise. -/
theorem complementTransportedFrame_mvfderiv (i x : Complement K)
    (hx : x ∈ (complementSimplyConnectedOpenCover K).baseSet i)
    (u : TangentSpace (𝓡 3) x) :
    mvfderiv (𝓡 3) (fun y => (complementTransportedFrame K A hA hAr hAf b i y : Matrix2)) x u =
      -(A x u * (complementTransportedFrame K A hA hAr hAf b i x : Matrix2)) :=
  transportedLocalFrame_mvfderiv (complementParallelCover K A hA hAr hAf) A
    (complementParallelFrame K A hA hAr hAf)
    (complementParallelFrame_mdifferentiableAt K A hA hAr hAf)
    (complementParallelFrame_mvfderiv K A hA hAr hAf)
    (complementSimplyConnectedOpenCover K) (actualComplementReferencePaths K b) i hx u

variable (B : TangentMatrixForm (𝓡 3) (M := Complement K)) (hB : ∀ x u, B x u ∈ su2)
  (hBr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => B z.proj z.2))
  (hBf : ∀ x, complementCurvature K B x = 0)
  (hhol : complementFlatHolonomy K A hA hAr hAf b =
    complementFlatHolonomy K B hB hBr hBf b)

include hhol in
/-- Actual local-frame ratios prove global smoothness of the constructed full
gauge. No continuity of a global reference-path frame is assumed. -/
theorem complementTransportGauge_contMDiff :
    ContMDiff (𝓡 3) 𝓘(ℝ, Matrix2) ∞
      (fun x => (complementTransportGauge K A hA hAr hAf B hB hBr hBf b x : Matrix2)) := by
  intro x
  let i := (complementSimplyConnectedOpenCover K).indexAt x
  have hx : x ∈ (complementSimplyConnectedOpenCover K).baseSet i :=
    (complementSimplyConnectedOpenCover K).mem_baseSet_at x
  have he : complementTransportGauge K A hA hAr hAf B hB hBr hBf b =
      (fun y => complementTransportedFrame K B hB hBr hBf b i y *
        (complementTransportedFrame K A hA hAr hAf b i y)⁻¹) :=
    funext (complementTransportGauge_eq_localFrame K A hA hAr hAf B hB hBr hBf b hhol i)
  rw [he]
  exact parallelFrameRatio_contMDiffAt _ _
    (complementTransportedFrame_contMDiffAt K A hA hAr hAf b i x hx)
    (complementTransportedFrame_contMDiffAt K B hB hBr hBf b i x hx)

include hhol in
/-- The constructed global gauge obeys the literal native gauge PDE. -/
theorem complementTransportGauge_mvfderiv (x : Complement K) (u : TangentSpace (𝓡 3) x) :
    mvfderiv (𝓡 3)
      (fun y => (complementTransportGauge K A hA hAr hAf B hB hBr hBf b y : Matrix2)) x u =
      -(B x u * (complementTransportGauge K A hA hAr hAf B hB hBr hBf b x : Matrix2)) +
        (complementTransportGauge K A hA hAr hAf B hB hBr hBf b x : Matrix2) * A x u := by
  let i := (complementSimplyConnectedOpenCover K).indexAt x
  have hx : x ∈ (complementSimplyConnectedOpenCover K).baseSet i :=
    (complementSimplyConnectedOpenCover K).mem_baseSet_at x
  have he : complementTransportGauge K A hA hAr hAf B hB hBr hBf b =
      (fun y => complementTransportedFrame K B hB hBr hBf b i y *
        (complementTransportedFrame K A hA hAr hAf b i y)⁻¹) :=
    funext (complementTransportGauge_eq_localFrame K A hA hAr hAf B hB hBr hBf b hhol i)
  rw [he]
  exact parallelFrameRatio_mvfderiv A B _ _
    ((complementTransportedFrame_contMDiffAt K A hA hAr hAf b i x hx).mdifferentiableAt (by simp))
    ((complementTransportedFrame_contMDiffAt K B hB hBr hBf b i x hx).mdifferentiableAt (by simp))
    (complementTransportedFrame_mvfderiv K A hA hAr hAf b i x hx)
    (complementTransportedFrame_mvfderiv K B hB hBr hBf b i x hx) u

include hhol in
/-- Equality of recovered full holonomy yields the exact existing gauge action
from the first original canonical form to the second. -/
theorem complementTransportGauge_gaugeTransform :
    manifoldGaugeTransform (𝓡 3) A
      (complementTransportGauge K A hA hAr hAf B hB hBr hBf b) = B := by
  funext x
  apply ContinuousLinearMap.ext
  intro u
  let i := (complementSimplyConnectedOpenCover K).indexAt x
  have hx : x ∈ (complementSimplyConnectedOpenCover K).baseSet i :=
    (complementSimplyConnectedOpenCover K).mem_baseSet_at x
  have he : complementTransportGauge K A hA hAr hAf B hB hBr hBf b =
      (fun y => complementTransportedFrame K B hB hBr hBf b i y *
        (complementTransportedFrame K A hA hAr hAf b i y)⁻¹) :=
    funext (complementTransportGauge_eq_localFrame K A hA hAr hAf B hB hBr hBf b hhol i)
  rw [he]
  exact parallelFrameRatio_gaugeTransform A B _ _
    ((complementTransportedFrame_contMDiffAt K A hA hAr hAf b i x hx).mdifferentiableAt (by simp))
    ((complementTransportedFrame_contMDiffAt K B hB hBr hBf b i x hx).mdifferentiableAt (by simp))
    (complementTransportedFrame_mvfderiv K A hA hAr hAf b i x hx)
    (complementTransportedFrame_mvfderiv K B hB hBr hBf b i x hx) u

include hhol in
/-- A genuine smooth based full-SU2 gauge is constructed from equality of actual
full holonomy. This does not assert singular weighted gauge admissibility. -/
theorem exists_smooth_basedGauge_of_holonomy_eq :
    ∃ g : Complement K → SU2, g b = 1 ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, Matrix2) ∞ (fun x => (g x : Matrix2)) ∧
      manifoldGaugeTransform (𝓡 3) A g = B :=
  ⟨complementTransportGauge K A hA hAr hAf B hB hBr hBf b,
    complementTransportGauge_base K A hA hAr hAf B hB hBr hBf b,
    complementTransportGauge_contMDiff K A hA hAr hAf b B hB hBr hBf hhol,
    complementTransportGauge_gaugeTransform K A hA hAr hAf b B hB hBr hBf hhol⟩

end KnotHolonomy.Dots.Development.FlatCorrespondence
