import KnotHolonomy.ContractRevision20261029.ActualCoverRelativeThreeForm
import KnotHolonomy.ContractRevision20261029.NativeRelativeTransgressionPullback

/-!
The full-cover continuous three-form is identified with the SAME physical
relative three-form. The canonical expression agrees on EVERY off-axis
point, and its continuous representative agrees a.e. on every compact
full-source set, through the original normal-cover measure law.
No new regularity, trace or energy hypothesis is introduced.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualCoverRelativeThreeFormPullback
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeCoverCoefficientCurvature
open KnotHolonomy.ContractRevision20261020.NativeReferenceCoverCurvature
open KnotHolonomy.ContractRevision20261020.NativeCanonicalNormalTensor
open KnotHolonomy.ContractRevision20261020.NativeTwoTensorAlternation
open KnotHolonomy.ContractRevision20261020.NativeOriginalComplementAnchor
open KnotHolonomy.ContractRevision20261020.NativeOrbifoldCommutator
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverLp
open KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
open KnotHolonomy.ContractRevision20261021.ActualCurvatureNormalLift
open KnotHolonomy.ContractRevision20261029.ActualWeakTransgressionThreeForm
open KnotHolonomy.ContractRevision20261029.ActualWeakTransgressionPathNormalization
open KnotHolonomy.ContractRevision20261029.NativeRelativeTransgressionContinuity
open KnotHolonomy.ContractRevision20261029.NativeRelativeTransgressionPullback
open KnotHolonomy.ContractRevision20261029.ActualCoverRelativeThreeForm

theorem nativeAlternatingProjection_pullback_eval
    {X Y V W : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (I : V →L[ℝ] W) (L : Y →L[ℝ] X)
    (F : X [⋀^Fin 2]→L[ℝ] V)
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Y) W)
    (hB : ∀ v, B v = I (F (fun i => L (v i)))) (v : Fin 2 → Y) :
    nativeAlternatingProjection B v = I (F (fun i => L (v i))) := by
  let P := I.compContinuousAlternatingMap (F.compContinuousLinearMap L)
  have hBP : B = P.toContinuousMultilinearMap := by
    apply ContinuousMultilinearMap.ext
    intro w
    exact hB w
  rw [hBP, nativeAlternatingProjection_fixes]
  rfl

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

/-- Literal identification of the canonical cover expression with the
original physical relative three-form, on every off-axis tangent tuple. -/
theorem canonicalCoverRelativeThreeForm_offAxis
    (s : Completion.Surface d)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ∀ (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (w : Fin 3 → Model 4),
      canonicalCoverRelativeThreeForm S hS s u z.val w =
        relativeTransgressionThreeForm S.bundle
          (canonicalBackground S hS u.val) (canonicalDerivative S hS u.val)
          (referenceCurvature S u) (coverPoint nu (S.atlas.charts s).chart z)
          (fun i => coverTangent nu (S.atlas.charts s).chart z (w i)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro z w
  let q := coverPoint nu (S.atlas.charts s).chart z
  letI : NormedAddCommGroup (TangentSpace (𝓡 4) q) :=
    inferInstanceAs (NormedAddCommGroup (Model 4))
  letI : NormedSpace ℝ (TangentSpace (𝓡 4) q) :=
    inferInstanceAs (NormedSpace ℝ (Model 4))
  let I := (S.atlas.charts s).fiberIsometry z
  let L := coverTangent nu (S.atlas.charts s).chart z
  rw [relativeTransgressionThreeForm_eq_actualCurvature]
  change curvatureRelativeThreeForm SU2Model
      (canonicalCoverTensor S hS s 1 (S.order - 1) u.val 0 z.val)
      (nativeAlternatingProjection (actualCoverCurvature S hS s u z.val))
      (nativeAlternatingProjection
        (recoveredCoverTensor (referenceCoverCoefficients S hS s) z.val)) w =
    curvatureRelativeThreeForm (S.bundle.Fiber q)
      (canonicalBackground S hS u.val q) (actualCurvature S hS u q)
      (referenceCurvature S u q) (fun i => L (w i))
  apply curvatureRelativeThreeForm_pullback (S.bundle.Fiber q) SU2Model I L
    (orbifold_actualCommutator S.bundle (S.atlas.charts s) z)
  · intro X
    change nativeNormalTensorPullback S s (canonicalBackground S hS u.val) z.val ![X] = _
    rw [nativeNormalTensorPullback_offAxis S s (canonicalBackground S hS u.val) z]
    congr 1
  · intro X Y
    rw [nativeAlternatingProjection_pullback_eval I.toContinuousLinearMap L
      (actualCurvature S hS u q) _ (actualCoverCurvature_offAxis S hS s u z)]
    exact congrArg (fun v => I (actualCurvature S hS u q v)) (by
      funext i
      fin_cases i <;> rfl)
  · intro X Y
    rw [nativeAlternatingProjection_pullback_eval I.toContinuousLinearMap L
      (referenceCurvature S u q) _
      (recoveredReferenceCoverTensor_eq S.bundle (S.atlas.charts s) S.adjoint S.reference
        S.nativeAdjoint (referenceCoverCoefficients S hS s)
        (referenceCoverCoefficients_condition S hS s) (referenceCurvature S u)
        (referenceCurvature_represents S u) z)]
    exact congrArg (fun v => I (referenceCurvature S u q v)) (by
      funext i
      fin_cases i <;> rfl)

/-- The literal physical pullback, assigned zero only off the off-axis
domain so that its a.e. class can be stated on the full original source. -/
def physicalRelativeThreeFormPullback
    (s : Completion.Surface d)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z : Model 4) : Model 4 [⋀^Fin 3]→L[ℝ] ℝ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  classical
  exact if hz : z ∈ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart then
    let zz : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := ⟨z,hz⟩
    (relativeTransgressionThreeForm S.bundle
      (canonicalBackground S hS u.val) (canonicalDerivative S hS u.val)
      (referenceCurvature S u) (coverPoint nu (S.atlas.charts s).chart zz)).compContinuousLinearMap
        (coverTangent nu (S.atlas.charts s).chart zz)
    else 0

/-- The derived continuous full-source representative has exactly the
same physical a.e. class on every compact original chart region. -/
theorem actualCoverRelativeThreeForm_ae_physicalPullback
    (s : Completion.Surface d)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hsub : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    actualCoverRelativeThreeForm S hS s u =ᵐ[volume.restrict P]
      physicalRelativeThreeFormPullback S hS s u := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  have hAE := ae_restrict_of_ae_restrict_of_subset hsub
    (actualCoverRelativeThreeForm_ae S hS s u)
  have hOff := nativeNormalCover_ae_compact S hS (nativeOriginalComplementAnchor S.completion)
    s P hP hsub (fun _ => True) (Eventually.of_forall (fun _ => True.intro))
  filter_upwards [hAE, hOff] with z hz hzo
  obtain ⟨hzo,_⟩ := hzo
  rw [← hz]
  apply ContinuousAlternatingMap.ext
  intro w
  let zz : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := ⟨z,hzo⟩
  rw [canonicalCoverRelativeThreeForm_offAxis S hS s u zz]
  simp only [physicalRelativeThreeFormPullback, dif_pos hzo]
  rfl

#print axioms canonicalCoverRelativeThreeForm_offAxis
#print axioms actualCoverRelativeThreeForm_ae_physicalPullback
end KnotHolonomy.ContractRevision20261029.ActualCoverRelativeThreeFormPullback
end
