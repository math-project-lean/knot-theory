import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeCartesianFrame

/-! The actual Cartesian source frame extends smoothly through the normal origin. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold Bundle
open scoped Manifold ContDiff
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Unknotting.DiagramEquivalence

/-- Literal full-source frame: true-speed unit longitude and constant Cartesian normals. -/
def tubeCartesianSourceFrame (K : Representative) (x : Source) :
    Fin 3 → TangentSpace sourceModel x :=
  ![((tubeLongitudinalSpeed K x.1)⁻¹ • DiagramReparametrization.angularDirection x.1, 0),
    (0, EuclideanSpace.single 0 1), (0, EuclideanSpace.single 1 1)]

/-- The genuine open-inclusion differential gives exactly the full-source coordinates. -/
theorem nativeTubeCartesianFrame_inclusion (K : Representative) (x : nativeTubeSourceOpen K)
    (i : Fin 3) :
    nativeTubeSourceDerivativeEquiv K x (nativeTubeCartesianFrame K x i) =
      tubeCartesianSourceFrame K (x : Source) i := by
  fin_cases i
  all_goals exact (nativeTubeSourceDerivativeEquiv K x).apply_symm_apply _

/-- All three fields are genuinely smooth on Circle × E2, including the normal axis. -/
theorem tubeCartesianSourceFrame_contMDiff (K : Representative) (i : Fin 3) :
    ContMDiff sourceModel sourceModel.tangent ∞
      (fun x : Source => (⟨x, tubeCartesianSourceFrame K x i⟩ : TangentBundle sourceModel Source)) := by
  have hs : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun s => (tubeLongitudinalSpeed K s)⁻¹) :=
    (tubeLongitudinalSpeed_contMDiff K).inv₀ (fun s => (tubeLongitudinalSpeed_pos K s).ne')
  have hl := hs.smul_section tubeAngularDirection_contMDiff
  have hzC : ContMDiff (𝓡 1) (𝓡 1).tangent ∞
      (fun s : Circle => (⟨s, 0⟩ : TangentBundle (𝓡 1) Circle)) :=
    contMDiff_zeroSection ℝ (TangentSpace (𝓡 1))
  have hn (v : E2) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2).tangent ∞
      (fun z : E2 => (⟨z, v⟩ : TangentBundle 𝓘(ℝ, E2) E2)) := by
    intro z
    exact contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const
  have hp := (contMDiff_equivTangentBundleProd_symm (I := 𝓡 1) (I' := 𝓘(ℝ, E2))
    (M := Circle) (M' := E2) (n := ∞))
  fin_cases i
  · exact hp.comp ((hl.comp contMDiff_fst).prodMk ((hn 0).comp contMDiff_snd))
  · exact hp.comp ((hzC.comp contMDiff_fst).prodMk ((hn (EuclideanSpace.single 0 1)).comp contMDiff_snd))
  · exact hp.comp ((hzC.comp contMDiff_fst).prodMk ((hn (EuclideanSpace.single 1 1)).comp contMDiff_snd))

/-- The existing native field is exactly restriction by native open-inclusion pullback. -/
theorem nativeTubeCartesianFrame_eq_mpullback (K : Representative) (x : nativeTubeSourceOpen K)
    (i : Fin 3) :
    nativeTubeCartesianFrame K x i =
      VectorField.mpullback sourceModel sourceModel (fun y : nativeTubeSourceOpen K => (y : Source))
        (fun y => tubeCartesianSourceFrame K y i) x := by
  have hi : (mfderiv sourceModel sourceModel (fun y : nativeTubeSourceOpen K => (y : Source)) x).IsInvertible :=
    ⟨nativeTubeSourceDerivativeEquiv K x, rfl⟩
  symm
  apply hi.inverse_apply_eq.mpr
  exact (nativeTubeCartesianFrame_inclusion K x i).symm

end KnotHolonomy.Dots.Development.SphereIntegration
