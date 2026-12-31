import KnotHolonomy.Dots.Development.SingularAnalysis.RegularSourceRows
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeReferenceDerivative

/-! The actual unrestricted longitudinal remainder is a genuinely smooth,
bounded coefficient on the compact original Circle, with true speed retained. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Unknotting.DiagramEquivalence
open SphereIntegration ReferenceConnection GaugeGeometry ManifoldConnections SU2HilbertTrace SU2OneForm
open KnotHolonomy.Analysis.SU2AngularConnection

/-- Literal evaluation of the actual Circle covector on the true unit longitude. -/
def regularLongitudeCoefficient (K : Representative)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (s : Circle) : ℝ :=
  beta s ((tubeLongitudinalSpeed K s)⁻¹ • DiagramReparametrization.angularDirection s)

/-- Genuine smoothness of this coefficient follows from smooth tangent evaluation. -/
theorem regularLongitudeCoefficient_contMDiff (K : Representative)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2)) :
    ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ (regularLongitudeCoefficient K beta) := by
  have hs : ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ (fun s => (tubeLongitudinalSpeed K s)⁻¹) :=
    (tubeLongitudinalSpeed_contMDiff K).inv₀ (fun s => (tubeLongitudinalSpeed_pos K s).ne')
  exact hbeta.comp (hs.smul_section tubeAngularDirection_contMDiff)

/-- A finite bound is constructed on the actual compact longitude; no period is removed. -/
theorem regularLongitudeCoefficient_bounded (K : Representative)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : Circle, |regularLongitudeCoefficient K beta s| ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_univ : IsCompact (Set.univ : Set Circle)).exists_bound_of_continuousOn
    (regularLongitudeCoefficient_contMDiff K beta hbeta).continuous.continuousOn
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  intro s
  have hb : |regularLongitudeCoefficient K beta s| ≤ B := by
    simpa only [Real.norm_eq_abs] using hB s (Set.mem_univ s)
  exact hb.trans (le_max_right _ _)

/-- Exact faithful su2 coefficient in every full-source Cartesian direction. -/
theorem regularLongitudeMatrix_frame (K : Representative)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (x : Source) (i : Fin 3) :
    tangentFormToSU2 sourceModel (regularLongitudeMatrix beta) (regularLongitudeMatrix_su2 beta)
      x (tubeCartesianSourceFrame K x i) =
      angularConnection (if i = 0 then regularLongitudeCoefficient K beta x.1 else 0) := by
  apply Subtype.ext
  change regularLongitudeMatrix beta x (tubeCartesianSourceFrame K x i) =
    (if i = 0 then regularLongitudeCoefficient K beta x.1 else 0) • KnotHolonomy.Analysis.SU2AngularConnection.H
  rw [regularLongitudeMatrix_apply]
  fin_cases i <;> simp [tubeCartesianSourceFrame,regularLongitudeCoefficient]

/-- Actual derivative plus bounded longitudinal action. This algebraic formula
itself supplies no differentiability premise for the totalized derivative. -/
theorem regularSourceDerivative_principal (K : Representative)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (F : Source → HilbertSU2) (x : Source) (i : Fin 3) :
    regularSourceDerivative K beta F x i =
      mvfderiv sourceModel F x (tubeCartesianSourceFrame K x i) +
      (if i = 0 then regularLongitudeCoefficient K beta x.1 else 0) • adjoint (angularConnection 1) (F x) := by
  rw [regularSourceDerivative,hilbertNativeAdjointConnection_apply,
    regularLongitudeMatrix_frame K beta x i,hilbertAdjoint_angularConnection]

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
