import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeRotationCalculus
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeFrameRegularity

/-! Genuine smooth true-speed longitude and Cartesian normal fields on the actual source. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold Bundle
open scoped Manifold ContDiff
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Dots.Development.SingularAnalysis

/-- The explicit source frame is the genuine native pullback through the open inclusion. -/
theorem nativeTubeSourceConeFrame_eq_mpullback (K : Representative) (nu : ℝ)
    (x : nativeTubeSourceOpen K) (i : Fin 3) :
    nativeTubeSourceConeFrame K nu x i =
      VectorField.mpullback sourceModel sourceModel (fun y : nativeTubeSourceOpen K => (y : Source))
        (fun y => tubeConeSourceFrame K nu y i) x := by
  have hi : (mfderiv sourceModel sourceModel (fun y : nativeTubeSourceOpen K => (y : Source)) x).IsInvertible :=
    ⟨nativeTubeSourceDerivativeEquiv K x, rfl⟩
  symm
  apply hi.inverse_apply_eq.mpr
  exact ((nativeTubeSourceDerivativeEquiv K x).apply_symm_apply _).symm

theorem nativeTubeSourceConeFrame_contMDiff (K : Representative) (nu : ℝ) (i : Fin 3) :
    ContMDiff sourceModel sourceModel.tangent ∞
      (fun x : nativeTubeSourceOpen K => (⟨x, nativeTubeSourceConeFrame K nu x i⟩ : TangentBundle sourceModel (nativeTubeSourceOpen K))) := by
  intro x
  have hi : (mfderiv sourceModel sourceModel (fun y : nativeTubeSourceOpen K => (y : Source)) x).IsInvertible :=
    ⟨nativeTubeSourceDerivativeEquiv K x, rfl⟩
  have hc : ContMDiffAt sourceModel sourceModel ∞ (fun y : nativeTubeSourceOpen K => (y : Source)) x :=
    contMDiff_subtype_val.contMDiffAt
  have h := (tubeConeSourceFrame_contMDiffAt K nu x.property.2 i).mpullback_vectorField_preimage hc hi (by simp)
  simpa only [← nativeTubeSourceConeFrame_eq_mpullback K nu] using h

/-- Actual frame (unit longitude, Cartesian normal e0, Cartesian normal e1). -/
def nativeTubeCartesianFrame (K : Representative) (x : nativeTubeSourceOpen K) :
    Fin 3 → TangentSpace sourceModel x :=
  ![nativeTubeSourceConeFrame K 1 x 0,
    (nativeTubeSourceDerivativeEquiv K x).symm (0, EuclideanSpace.single 0 1),
    (nativeTubeSourceDerivativeEquiv K x).symm (0, EuclideanSpace.single 1 1)]

theorem nativeTubeCartesianFrame_longitude (K : Representative) (x : nativeTubeSourceOpen K) :
    nativeTubeCartesianFrame K x 0 = nativeTubeSourceConeFrame K 1 x 0 := rfl

/-- Actual first Cartesian vector as a positive polar-frame rotation. -/
theorem nativeTubeCartesianFrame_one (K : Representative) (x : nativeTubeSourceOpen K) :
    nativeTubeCartesianFrame K x 1 =
      nativeTubeRotation K 0 x • nativeTubeSourceConeFrame K 1 x 1 -
      nativeTubeRotation K 1 x • nativeTubeSourceConeFrame K 1 x 2 := by
  have h := nativeTubeSourceCoframe_expansion K one_ne_zero x
    ((nativeTubeSourceDerivativeEquiv K x).symm (0, EuclideanSpace.single 0 1))
  simpa [Fin.sum_univ_three, nativeTubeCartesianFrame, nativeTubeRotation, nativeTubeRadialCoordinates,
    nativeTubeSourceCoframe_lift, tubeConeSourceCoframe_apply, NormalCone.radialForm_apply,
    NormalCone.angularForm_apply, NormalCone.coneAngularForm, NormalCone.inner_coordinates,
    NormalCone.radialUnit, NormalCone.angularUnit, NormalCone.quarterTurn, sub_eq_add_neg] using h.symm

/-- Actual second Cartesian vector, in the same orientation. -/
theorem nativeTubeCartesianFrame_two (K : Representative) (x : nativeTubeSourceOpen K) :
    nativeTubeCartesianFrame K x 2 =
      nativeTubeRotation K 1 x • nativeTubeSourceConeFrame K 1 x 1 +
      nativeTubeRotation K 0 x • nativeTubeSourceConeFrame K 1 x 2 := by
  have h := nativeTubeSourceCoframe_expansion K one_ne_zero x
    ((nativeTubeSourceDerivativeEquiv K x).symm (0, EuclideanSpace.single 1 1))
  simpa [Fin.sum_univ_three, nativeTubeCartesianFrame, nativeTubeRotation, nativeTubeRadialCoordinates,
    nativeTubeSourceCoframe_lift, tubeConeSourceCoframe_apply, NormalCone.radialForm_apply,
    NormalCone.angularForm_apply, NormalCone.coneAngularForm, NormalCone.inner_coordinates,
    NormalCone.radialUnit, NormalCone.angularUnit, NormalCone.quarterTurn] using h.symm

/-- Every actual Cartesian field is C∞ on the genuine open source. -/
theorem nativeTubeCartesianFrame_contMDiff (K : Representative) (i : Fin 3) :
    ContMDiff sourceModel sourceModel.tangent ∞
      (fun x : nativeTubeSourceOpen K => (⟨x, nativeTubeCartesianFrame K x i⟩ : TangentBundle sourceModel (nativeTubeSourceOpen K))) := by
  have h0 := nativeTubeSourceConeFrame_contMDiff K 1 0
  have h1 := nativeTubeSourceConeFrame_contMDiff K 1 1
  have h2 := nativeTubeSourceConeFrame_contMDiff K 1 2
  have hc := nativeTubeRotation_contMDiff K 0
  have hs := nativeTubeRotation_contMDiff K 1
  fin_cases i
  · exact h0
  · change ContMDiff sourceModel sourceModel.tangent ∞
      (fun x : nativeTubeSourceOpen K => (⟨x, nativeTubeCartesianFrame K x 1⟩ : TangentBundle sourceModel (nativeTubeSourceOpen K)))
    have h := (hc.smul_section h1).sub_section (hs.smul_section h2)
    change ContMDiff sourceModel sourceModel.tangent ∞
      (fun x : nativeTubeSourceOpen K => (⟨x,
        nativeTubeRotation K 0 x • nativeTubeSourceConeFrame K 1 x 1 -
        nativeTubeRotation K 1 x • nativeTubeSourceConeFrame K 1 x 2⟩ : TangentBundle sourceModel (nativeTubeSourceOpen K))) at h
    simpa only [nativeTubeCartesianFrame_one] using h
  · change ContMDiff sourceModel sourceModel.tangent ∞
      (fun x : nativeTubeSourceOpen K => (⟨x, nativeTubeCartesianFrame K x 2⟩ : TangentBundle sourceModel (nativeTubeSourceOpen K)))
    have h := (hs.smul_section h1).add_section (hc.smul_section h2)
    change ContMDiff sourceModel sourceModel.tangent ∞
      (fun x : nativeTubeSourceOpen K => (⟨x,
        nativeTubeRotation K 1 x • nativeTubeSourceConeFrame K 1 x 1 +
        nativeTubeRotation K 0 x • nativeTubeSourceConeFrame K 1 x 2⟩ : TangentBundle sourceModel (nativeTubeSourceOpen K))) at h
    simpa only [nativeTubeCartesianFrame_two] using h

end KnotHolonomy.Dots.Development.SphereIntegration
