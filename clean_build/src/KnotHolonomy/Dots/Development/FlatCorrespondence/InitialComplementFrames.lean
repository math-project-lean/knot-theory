import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementNativeReconstruction
import KnotHolonomy.Dots.Development.FlatCorrespondence.NativeFrameConnection

/-! Actual initial canonical-patch frames extracted from an original smooth
flat complement connection, reusing its proved full transport reconstruction. -/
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
  (b : Complement K) (p : (x : Complement K) → Path.Homotopic.Quotient b x)

local instance initialFrameComplement_locallyPathConnected : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K

/-- The already constructed full transport applied to the canonical local
path frames; no continuity of the arbitrary global reference paths is used. -/
def initialComplementFrame (i x : Complement K) : SU2 :=
  transportedLocalFrame (E := ComplementCoordinates)
    (complementParallelCover K A hA hreg hflat) A (complementParallelFrame K A hA hreg hflat)
    (complementParallelFrame_mdifferentiableAt K A hA hreg hflat)
    (complementParallelFrame_mvfderiv K A hA hreg hflat) (complementSimplyConnectedOpenCover K) p i x

theorem initialComplementFrame_contMDiffAt (i : Complement K) {x : Complement K}
    (hx : x ∈ (complementSimplyConnectedOpenCover K).baseSet i) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, Matrix2) ∞
      (fun y => (initialComplementFrame K A hA hreg hflat b p i y : Matrix2)) x :=
  transportedLocalFrame_contMDiffAt (E := ComplementCoordinates)
    (complementParallelCover K A hA hreg hflat) A (complementParallelFrame K A hA hreg hflat)
    (complementParallelFrame_mdifferentiableAt K A hA hreg hflat)
    (complementParallelFrame_mvfderiv K A hA hreg hflat) (complementSimplyConnectedOpenCover K) p
    (complementParallelFrame_contMDiffAt K A hA hreg hflat) i hx

/-- Exact transition identity for the actual recovered full SU2 representation. -/
theorem initialComplementFrame_transition (i j x : Complement K) :
    initialComplementFrame K A hA hreg hflat b p j x *
      representationTransition (complementSimplyConnectedOpenCover K) p
        (complementFlatHolonomy K A hA hreg hflat b) i j x =
      initialComplementFrame K A hA hreg hflat b p i x := by
  rw [show representationTransition (complementSimplyConnectedOpenCover K) p
      (complementFlatHolonomy K A hA hreg hflat b) i j x =
      (initialComplementFrame K A hA hreg hflat b p j x)⁻¹ *
        initialComplementFrame K A hA hreg hflat b p i x from
    transportedLocalFrame_representationTransition (E := ComplementCoordinates)
      (complementParallelCover K A hA hreg hflat) A (complementParallelFrame K A hA hreg hflat)
      (complementParallelFrame_mdifferentiableAt K A hA hreg hflat)
      (complementParallelFrame_mvfderiv K A hA hreg hflat) (complementSimplyConnectedOpenCover K) p i j x]
  exact mul_inv_cancel_left _ _

theorem initialComplementFrame_PDE (i : Complement K) {x : Complement K}
    (hx : x ∈ (complementSimplyConnectedOpenCover K).baseSet i) (v : TangentSpace (𝓡 3) x) :
    mvfderiv (𝓡 3) (fun y => (initialComplementFrame K A hA hreg hflat b p i y : Matrix2)) x v =
      -(A x v * (initialComplementFrame K A hA hreg hflat b p i x : Matrix2)) :=
  transportedLocalFrame_mvfderiv (E := ComplementCoordinates)
    (complementParallelCover K A hA hreg hflat) A (complementParallelFrame K A hA hreg hflat)
    (complementParallelFrame_mdifferentiableAt K A hA hreg hflat)
    (complementParallelFrame_mvfderiv K A hA hreg hflat) (complementSimplyConnectedOpenCover K) p i hx v

/-- The original full-SU2 based frame is normalized exactly, including the
actual possibly nonconstant distinguished reference path at the basepoint. -/
theorem initialComplementFrame_baseFrame :
    initialComplementFrame K A hA hreg hflat b p ((complementSimplyConnectedOpenCover K).indexAt b) b *
      (show SU2 from representationBaseFrame (complementSimplyConnectedOpenCover K) p
        (complementFlatHolonomy K A hA hreg hflat b)) = 1 :=
  reconstructedPrincipalValue_baseFrame (E := ComplementCoordinates)
    (complementParallelCover K A hA hreg hflat) A (complementParallelFrame K A hA hreg hflat)
    (complementParallelFrame_mdifferentiableAt K A hA hreg hflat)
    (complementParallelFrame_mvfderiv K A hA hreg hflat) (complementSimplyConnectedOpenCover K) p

/-- Descending these actual canonical frames recovers the literal original
connection A, rather than only its based gauge class. -/
theorem initialComplementFrame_connection :
    nativeFrameConnection (𝓡 3) (complementSimplyConnectedOpenCover K)
      (initialComplementFrame K A hA hreg hflat b p) = A := by
  funext x
  apply ContinuousLinearMap.ext
  intro v
  rw [nativeFrameConnection, manifoldGaugeTransform_apply,
    initialComplementFrame_PDE K A hA hreg hflat b p _ (complementSimplyConnectedOpenCover K |>.mem_baseSet_at x)]
  have hi : (initialComplementFrame K A hA hreg hflat b p ((complementSimplyConnectedOpenCover K).indexAt x) x : Matrix2) *
      (((initialComplementFrame K A hA hreg hflat b p ((complementSimplyConnectedOpenCover K).indexAt x) x)⁻¹ : SU2) : Matrix2) = 1 := by
    change (((initialComplementFrame K A hA hreg hflat b p ((complementSimplyConnectedOpenCover K).indexAt x) x) *
      (initialComplementFrame K A hA hreg hflat b p ((complementSimplyConnectedOpenCover K).indexAt x) x)⁻¹ : SU2) : Matrix2) = 1
    simp
  simp only [Pi.zero_apply, zero_apply, mul_zero, zero_mul, neg_mul, zero_sub, neg_neg,
    mul_assoc, hi, mul_one]

end KnotHolonomy.Dots.Development.FlatCorrespondence
