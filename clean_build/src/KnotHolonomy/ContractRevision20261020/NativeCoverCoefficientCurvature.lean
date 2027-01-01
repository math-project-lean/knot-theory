import KnotHolonomy.ContractRevision20261020.NativeAdjointCurvatureRecovery
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Module.Multilinear.Curry

set_option maxHeartbeats 8000000

/-! Curvature of the actual smooth cover connection coefficients. This
constructs their canonical smooth recovered adjoint-valued two-tensor on the
whole uniformizing source, including the axis. Identification with the same
physical F requires the native Cartan pullback identity; the last theorem
records the exact algebraic consumer of that identity, not an assumption
on the original contract or an independent curvature witness. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ContractRevision20261020.NativeCoverCoefficientCurvature
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open NativeWeakCurvatureConstruction NativeAdjointCurvatureRecovery
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

abbrev ModelEnd := AdjointModel →L[ℝ] AdjointModel
local instance modelEndNormedGroup : NormedAddCommGroup ModelEnd :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance modelEndNormedSpace : NormedSpace ℝ ModelEnd :=
  ContinuousLinearMap.toNormedSpace
local instance modelOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] AdjointModel) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance modelOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] AdjointModel) :=
  ContinuousLinearMap.toNormedSpace
local instance modelTwoNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] Model 4 →L[ℝ] AdjointModel) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance modelTwoNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] Model 4 →L[ℝ] AdjointModel) :=
  ContinuousLinearMap.toNormedSpace
abbrev CoverCoefficients := Model 4 → Model 4 →L[ℝ] ModelEnd

/-- Literal composition commutator of actual model endomorphisms. -/
def modelEndCommutator : ModelEnd →L[ℝ] ModelEnd →L[ℝ] ModelEnd :=
  ContinuousLinearMap.compL ℝ AdjointModel AdjointModel AdjointModel -
    (ContinuousLinearMap.compL ℝ AdjointModel AdjointModel AdjointModel).flip

theorem modelEndCommutator_apply (A B : ModelEnd) :
    modelEndCommutator A B = A.comp B-B.comp A := rfl

theorem modelEndCommutator_self (A : ModelEnd) : modelEndCommutator A A = 0 := sub_self _

/-- The actual Cartan expression dB+[B,B], on the fixed original cover
coordinates. Both derivatives and products use this same B. -/
def coverOperatorCurvature (B : CoverCoefficients) (z : Model 4) :
    Model 4 →L[ℝ] Model 4 →L[ℝ] ModelEnd :=
  fderiv ℝ B z - (fderiv ℝ B z).flip + modelEndCommutator.bilinearComp (B z) (B z)

theorem coverOperatorCurvature_apply (B : CoverCoefficients) (z v w : Model 4) :
    coverOperatorCurvature B z v w = fderiv ℝ B z v w - fderiv ℝ B z w v +
      (B z v).comp (B z w) - (B z w).comp (B z v) := by
  change fderiv ℝ B z v w - fderiv ℝ B z w v +
    ((B z v).comp (B z w) - (B z w).comp (B z v)) = _
  abel

theorem coverOperatorCurvature_self (B : CoverCoefficients) (z v : Model 4) :
    coverOperatorCurvature B z v v = 0 := by
  rw [coverOperatorCurvature_apply]
  abel

private theorem native_flip_contDiff (P Q R : Type*)
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup R] [NormedSpace ℝ R] :
    ContDiff ℝ ∞ (fun A : P →L[ℝ] Q →L[ℝ] R => A.flip) := by
  apply IsBoundedLinearMap.contDiff
  refine { map_add := fun A D => ContinuousLinearMap.flip_add A D
           map_smul := fun c A => ContinuousLinearMap.flip_smul c A
           bound := ⟨1, zero_lt_one, ?_⟩ }
  intro A
  simp only [ContinuousLinearMap.opNorm_flip, one_mul, le_refl]

private theorem modelEndCommutator_bilinearComp_contDiff :
    ContDiff ℝ ∞ (fun A : Model 4 →L[ℝ] ModelEnd => modelEndCommutator.bilinearComp A A) := by
  have h₁ : ContDiff ℝ ∞ (fun A : Model 4 →L[ℝ] ModelEnd => modelEndCommutator.comp A) :=
    contDiff_const.clm_comp contDiff_id
  have h₂ := (native_flip_contDiff (Model 4) ModelEnd ModelEnd).comp h₁
  have h₃ := h₂.clm_comp contDiff_id
  exact (native_flip_contDiff (Model 4) (Model 4) ModelEnd).comp h₃

/-- The actual smooth B supplies a smooth actual curvature operator on
the whole original source. No punctured-source extension is fabricated. -/
theorem coverOperatorCurvature_contDiffOn (B : CoverCoefficients)
    {U : Set (Model 4)} (hU : IsOpen U) (hB : ContDiffOn ℝ ∞ B U) :
    ContDiffOn ℝ ∞ (coverOperatorCurvature B) U := by
  have hDB : ContDiffOn ℝ ∞ (fderiv ℝ B) U := hB.fderiv_of_isOpen hU (by simp)
  have hflip := (native_flip_contDiff (Model 4) (Model 4) ModelEnd).comp_contDiffOn hDB
  exact (hDB.sub hflip).add (modelEndCommutator_bilinearComp_contDiff.comp_contDiffOn hB)

def recoveredCoverBilinear (B : CoverCoefficients) (z : Model 4) :
    Model 4 →L[ℝ] Model 4 →L[ℝ] AdjointModel :=
  (ContinuousLinearMap.compL ℝ (Model 4) ModelEnd AdjointModel curvatureRecovery).comp
    (coverOperatorCurvature B z)

theorem recoveredCoverBilinear_apply (B : CoverCoefficients) (z v w : Model 4) :
    recoveredCoverBilinear B z v w = curvatureRecovery (coverOperatorCurvature B z v w) := rfl

/-- The fixed two-variable uncurry operation in the actual original model. -/
def uncurryModelTwo (D : Model 4 →L[ℝ] Model 4 →L[ℝ] AdjointModel) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel :=
  (((continuousMultilinearCurryFin1 ℝ (Model 4) AdjointModel).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp D).uncurryLeft

theorem uncurryModelTwo_apply (D : Model 4 →L[ℝ] Model 4 →L[ℝ] AdjointModel)
    (v : Fin 2 → Model 4) : uncurryModelTwo D v = D (v 0) (v 1) := rfl

def recoveredCoverTensor (B : CoverCoefficients) (z : Model 4) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel :=
  uncurryModelTwo (recoveredCoverBilinear B z)

theorem recoveredCoverTensor_apply (B : CoverCoefficients) (z : Model 4)
    (v : Fin 2 → Model 4) :
    recoveredCoverTensor B z v = curvatureRecovery (coverOperatorCurvature B z (v 0) (v 1)) := rfl

theorem recoveredCoverTensor_contDiffOn (B : CoverCoefficients)
    {U : Set (Model 4)} (hU : IsOpen U) (hB : ContDiffOn ℝ ∞ B U) :
    ContDiffOn ℝ ∞ (recoveredCoverTensor B) U := by
  have hR := coverOperatorCurvature_contDiffOn B hU hB
  have hrec : ContDiffOn ℝ ∞ (recoveredCoverBilinear B) U :=
    contDiffOn_const.clm_comp hR
  have hcurried := (contDiffOn_const.clm_comp hrec : ContDiffOn ℝ ∞
    (fun z => (((continuousMultilinearCurryFin1 ℝ (Model 4) AdjointModel).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp (recoveredCoverBilinear B z))) U)
  exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => Model 4) AdjointModel).symm.contDiff.comp_contDiffOn hcurried

theorem recoveredCoverTensor_continuousOn (B : CoverCoefficients)
    {U : Set (Model 4)} (hU : IsOpen U) (hB : ContDiffOn ℝ ∞ B U) :
    ContinuousOn (recoveredCoverTensor B) U :=
  (recoveredCoverTensor_contDiffOn B hU hB).continuousOn

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) {ν : ℕ} {omega : ℝ}
  (C : OrbifoldChart E ν omega)

/-- Precise consumer of the same-F native Cartan pullback identity.
Once its operator equality is proved, the recovery map forces equality
with the literal C.fiberIsometry pullback of that SAME original F. -/
theorem recoveredCoverTensor_eq_same_curvature
    (B : CoverCoefficients) (F : ASDClosedGraph.TwoForm E)
    (z : OffAxisSource (G := G) ν C.chart) (v : Fin 2 → Model 4)
    (hCartan : coverOperatorCurvature B z.val (v 0) (v 1) =
      commutatorContinuous SU2Model (C.fiberIsometry z
        (F (coverPoint ν C.chart z) (fun i => coverTangent ν C.chart z (v i))))) :
    recoveredCoverTensor B z.val v = C.fiberIsometry z
      (F (coverPoint ν C.chart z) (fun i => coverTangent ν C.chart z (v i))) := by
  rw [recoveredCoverTensor_apply, hCartan, curvatureRecovery_adjoint]

variable (S : ASDSetup.Raw.{u} d ν omega) (hS : S.GeometryConditions)

/-- The coefficients are chosen from the ACTUAL original geometric
cover-connection compatibility; no new cover connection is introduced. -/
def referenceCoverCoefficients (p : Completion.Surface d) : CoverCoefficients :=
  Classical.choose (hS.coverConnection p)

theorem referenceCoverCoefficients_condition (p : Completion.Surface d) :
    CoverConnectionCondition S.bundle (S.atlas.charts p) S.adjoint S.reference.val.val
      S.nativeAdjoint (referenceCoverCoefficients S hS p) :=
  Classical.choose_spec (hS.coverConnection p)

/-- Smoothness of the recovered tensor across the full original chart,
using precisely the actual B above. Physical identification is supplied
by the Cartan pullback identity, separately from this regularity proof. -/
theorem referenceCoverTensor_contDiffOn (p : Completion.Surface d) :
    ContDiffOn ℝ ∞ (recoveredCoverTensor (referenceCoverCoefficients S hS p))
      (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts p).chart) := by
  exact recoveredCoverTensor_contDiffOn (referenceCoverCoefficients S hS p)
    (S.atlas.charts p).uniformizing_open (referenceCoverCoefficients_condition S hS p).1

#print axioms recoveredCoverTensor_contDiffOn
#print axioms recoveredCoverTensor_eq_same_curvature
#print axioms referenceCoverTensor_contDiffOn

end KnotHolonomy.ContractRevision20261020.NativeCoverCoefficientCurvature
