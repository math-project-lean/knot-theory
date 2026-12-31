import KnotHolonomy.Dots.Development.FlatCorrespondence.CompatibleFrameHolonomy
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementFlatHolonomy
import KnotHolonomy.Dots.Development.FlatCorrespondence.FrameGaugeTransport
import KnotHolonomy.Dots.Development.FlatCorrespondence.ManifoldCover

/-! The canonical actual complement holonomy recovers a compatible full-SU2
representation with its literal base-frame conjugation, on all continuous paths. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable (K : Representative)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ x v, A x v ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
  (hflat : ∀ x, complementCurvature K A x = 0)
  {ι : Type*} (C : SimplyConnectedOpenCover (Complement K) ι)
  (F : ι → Complement K → SU2)
  (hD : ∀ i x, x ∈ C.baseSet i →
    MDifferentiableAt (𝓡 3) 𝓘(ℝ, Matrix2) (fun y => (F i y : Matrix2)) x)
  (hPDE : ∀ i x, x ∈ C.baseSet i → ∀ v : TangentSpace (𝓡 3) x,
    mvfderiv (𝓡 3) (fun y => (F i y : Matrix2)) x v = -(A x v * (F i x : Matrix2)))
  (b : Complement K) (p : (x : Complement K) → Path.Homotopic.Quotient b x)
  (ρ : FundamentalGroup (Complement K) b →* SU2)

local instance frameHolonomyComplement_locallyPathConnected : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K
include hD hPDE

/-- Native identity-gauge comparison identifies the chosen genuine parallel
atlas with the canonical actual complement holonomy, including the full center. -/
theorem complementFlatHolonomy_eq_frameHolonomy :
    complementFlatHolonomy K A hA hreg hflat b = parallelFrameHolonomy C A F hD hPDE b := by
  have he := parallelFrameHolonomy_basedGauge C A F hD hPDE
    (complementParallelCover K A hA hreg hflat) A (complementParallelFrame K A hA hreg hflat)
    (complementParallelFrame_mdifferentiableAt K A hA hreg hflat)
    (complementParallelFrame_mvfderiv K A hA hreg hflat) (fun _ => 1)
    mdifferentiable_const (manifoldGaugeTransform_one (𝓡 3) A) b rfl
  exact he.symm

/-- The literal canonical recovered representation has exactly the actual
base-frame conjugation derived by the representation frame-cover round trip. -/
theorem complementFlatHolonomy_of_compatibleFrame
    (hF : ∀ i j x, F j x * representationTransition C p ρ i j x = F i x)
    (γ : FundamentalGroup (Complement K) b) :
    complementFlatHolonomy K A hA hreg hflat b γ =
      (F (C.indexAt b) b * (show SU2 from representationBaseFrame C p ρ)) * ρ γ *
        (F (C.indexAt b) b * (show SU2 from representationBaseFrame C p ρ))⁻¹ := by
  rw [complementFlatHolonomy_eq_frameHolonomy K A hA hreg hflat C F hD hPDE b]
  exact compatibleFrame_holonomy C p ρ A F hD hPDE hF γ

/-- Genuine full base normalization gives exact canonical holonomy rho. -/
theorem complementFlatHolonomy_of_normalizedFrame
    (hF : ∀ i j x, F j x * representationTransition C p ρ i j x = F i x)
    (hbase : F (C.indexAt b) b * (show SU2 from representationBaseFrame C p ρ) = 1) :
    complementFlatHolonomy K A hA hreg hflat b = ρ := by
  rw [complementFlatHolonomy_eq_frameHolonomy K A hA hreg hflat C F hD hPDE b]
  exact compatibleFrame_holonomy_normalized C p ρ A F hD hPDE hF hbase

end KnotHolonomy.Dots.Development.FlatCorrespondence
