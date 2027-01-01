import KnotHolonomy.ContractRevision20261020.NativeBoundaryRegularFullSource
import KnotHolonomy.ContractRevision20261020.NativeTubeFullSourceMetric

/-!
The actual true-speed Cartesian frame extends smoothly across the full
cover axis and remains orthonormal for the proved actual pulled metric.
Its original punctured-source Lie brackets are precisely restrictions of
the genuine full-source brackets.  These statements keep both native
manifold tangent maps and the actual longitude normalization.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis ReferenceConnection GaugeGeometry ManifoldConnections
open SU2HilbertTrace SU2OneForm FixedCone

/-- The genuine entire-source frame.  Its normal vectors are Cartesian,
so the definition includes the axis without any radial direction choice. -/
def nativeTubeFullCartesianFrame (K : Representative) (x : Source) :
    Fin 3 → TangentSpace sourceModel x :=
  ![((tubeLongitudinalSpeed K x.1)⁻¹ • DiagramReparametrization.angularDirection x.1, 0),
    (0, EuclideanSpace.single 0 1), (0, EuclideanSpace.single 1 1)]

theorem nativeTubeFullCartesianFrame_contMDiff (K : Representative) (i : Fin 3) :
    ContMDiff sourceModel sourceModel.tangent ∞
      (fun x : Source => (⟨x, nativeTubeFullCartesianFrame K x i⟩ :
        TangentBundle sourceModel Source)) := by
  have hs : ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ (fun s => (tubeLongitudinalSpeed K s)⁻¹) :=
    (tubeLongitudinalSpeed_contMDiff K).inv₀ (fun s => (tubeLongitudinalSpeed_pos K s).ne')
  have hl := hs.smul_section tubeAngularDirection_contMDiff
  have hzC : ContMDiff (𝓡 1) (𝓡 1).tangent ∞
      (fun s : Circle => (⟨s,0⟩ : TangentBundle (𝓡 1) Circle)) :=
    contMDiff_zeroSection ℝ (TangentSpace (𝓡 1))
  have hn (v : E2) : ContMDiff 𝓘(ℝ,E2) 𝓘(ℝ,E2).tangent ∞
      (fun z : E2 => (⟨z,v⟩ : TangentBundle 𝓘(ℝ,E2) E2)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  have hp := contMDiff_equivTangentBundleProd_symm
    (I := 𝓡 1) (I' := 𝓘(ℝ,E2)) (M := Circle) (M' := E2) (n := ∞)
  fin_cases i
  · exact hp.comp ((hl.comp contMDiff_fst).prodMk ((hn 0).comp contMDiff_snd))
  · exact hp.comp ((hzC.comp contMDiff_fst).prodMk
      ((hn (EuclideanSpace.single 0 1)).comp contMDiff_snd))
  · exact hp.comp ((hzC.comp contMDiff_fst).prodMk
      ((hn (EuclideanSpace.single 1 1)).comp contMDiff_snd))

/-- Actual full-source orthonormality includes the normal axis. -/
theorem nativeTubeFullCartesianFrame_orthonormal (K : Representative)
    (x : Source) (i j : Fin 3) :
    nativeTubeFullSourceInner K x
      (nativeTubeFullCartesianFrame K x i) (nativeTubeFullCartesianFrame K x j) =
      if i = j then 1 else 0 := by
  have hs := (tubeLongitudinalSpeed_pos K x.1).ne'
  fin_cases i <;> fin_cases j <;>
    simp [nativeTubeFullSourceInner, nativeTubeFullCartesianFrame,
      tubeLongitudeForm_angularDirection, EuclideanSpace.inner_eq_star_dotProduct,
      Fin.sum_univ_two]
  field_simp [hs]
  <;> ring

/-- Exact restriction of the full frame through the actual open inclusion. -/
theorem nativeTubeFullCartesianFrame_restrict (K : Representative)
    (x : nativeTubeSourceOpen K) (i : Fin 3) :
    nativeTubeSourceDerivativeEquiv K x (nativeTubeCartesianFrame K x i) =
      nativeTubeFullCartesianFrame K x.val i := by
  fin_cases i <;> exact (nativeTubeSourceDerivativeEquiv K x).apply_symm_apply _

theorem nativeTubeFullCartesianFrame_mpullback (K : Representative) (i : Fin 3) :
    VectorField.mpullback sourceModel sourceModel
      (fun x : nativeTubeSourceOpen K => (x : Source))
      (fun x => nativeTubeFullCartesianFrame K x i) =
        fun x => nativeTubeCartesianFrame K x i := by
  funext x
  have hi : (mfderiv sourceModel sourceModel
      (fun y : nativeTubeSourceOpen K => (y : Source)) x).IsInvertible :=
    ⟨nativeTubeSourceDerivativeEquiv K x, rfl⟩
  apply hi.inverse_apply_eq.mpr
  exact (nativeTubeFullCartesianFrame_restrict K x i).symm

/-- The original geometric bracket term is a restriction of an actual
smooth entire-source field, with the SAME inclusion differential. -/
theorem nativeTubeCartesianFrame_bracket_restrict (K : Representative)
    (x : nativeTubeSourceOpen K) (i j : Fin 3) :
    nativeTubeSourceDerivativeEquiv K x
      (VectorField.mlieBracket sourceModel
        (fun y => nativeTubeCartesianFrame K y i)
        (fun y => nativeTubeCartesianFrame K y j) x) =
    VectorField.mlieBracket sourceModel
      (fun y => nativeTubeFullCartesianFrame K y i)
      (fun y => nativeTubeFullCartesianFrame K y j) x.val := by
  have hi : (mfderiv sourceModel sourceModel
      (fun y : nativeTubeSourceOpen K => (y : Source)) x).IsInvertible :=
    ⟨nativeTubeSourceDerivativeEquiv K x, rfl⟩
  have hc : ContMDiff sourceModel sourceModel ∞
      (fun y : nativeTubeSourceOpen K => (y : Source)) := contMDiff_subtype_val
  have h := VectorField.mpullback_mlieBracket
    ((nativeTubeFullCartesianFrame_contMDiff K i).mdifferentiable (by simp) x.val)
    ((nativeTubeFullCartesianFrame_contMDiff K j).mdifferentiable (by simp) x.val)
    (hc x)
    (by simp : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω))
  rw [nativeTubeFullCartesianFrame_mpullback, nativeTubeFullCartesianFrame_mpullback] at h
  have hh := congrArg (nativeTubeSourceDerivativeEquiv K x) h
  exact (by
    change mfderiv sourceModel sourceModel
        (fun y : nativeTubeSourceOpen K => (y : Source)) x
        ((mfderiv sourceModel sourceModel
          (fun y : nativeTubeSourceOpen K => (y : Source)) x).inverse _) = _ at hh
    rw [hi.self_apply_inverse] at hh
    exact hh.symm)

theorem nativeTubeFullCartesianFrame_bracket_contMDiff
    (K : Representative) (i j : Fin 3) :
    ContMDiff sourceModel sourceModel.tangent ∞
      (fun x : Source => (⟨x, VectorField.mlieBracket sourceModel
        (fun y => nativeTubeFullCartesianFrame K y i)
        (fun y => nativeTubeFullCartesianFrame K y j) x⟩ :
          TangentBundle sourceModel Source)) := by
  let : IsManifold sourceModel (minSmoothness ℝ 2) Source :=
    IsManifold.of_le (n := ∞) (by simp)
  let : IsManifold sourceModel (∞ + 1) Source := by
    simpa using (inferInstance : IsManifold sourceModel ∞ Source)
  intro x
  exact (nativeTubeFullCartesianFrame_contMDiff K i x).mlieBracket_vectorField
    (nativeTubeFullCartesianFrame_contMDiff K j x) (by simp)

end KnotHolonomy.ContractRevision20261020.NativeFredholm
