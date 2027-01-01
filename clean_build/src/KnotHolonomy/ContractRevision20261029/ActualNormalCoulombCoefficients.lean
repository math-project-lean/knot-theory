import KnotHolonomy.ContractRevision20261029.ActualNormalFirstJetCoordinates
import KnotHolonomy.ContractRevision20261029.ActualOffAxisCoulombLocalGain
import KnotHolonomy.ContractRevision20261029.ActualOneFormPrincipalFrame

/-! The original full normal metric supplies the precise variable
Coulomb coefficients, their smoothness and their frozen value. ONE fixed
inverse-Gram frame is used. The scalar equation is multiplied on both
sides by -1; the three other rows remain the original doubled selfdual
readout. This is a coordinate normalization, not a change of target.

The remaining physical obligation is the SAME whole-source finite-flux
weak equation. No frozen-symbol match or coefficient smallness is added
as an input to the original geometry. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix SchwartzMap LineDeriv

namespace KnotHolonomy.ContractRevision20261029.ActualNormalCoulombCoefficients
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFourierRegularity NativeNormalCoverHodge
open NativeNormalFullCoverOrientation
open KnotHolonomy.ContractRevision20261021.ActualNormalTraceHodgeCutoffs
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout
open KnotHolonomy.ContractRevision20261029.ActualCoulombPerturbationKernel
open KnotHolonomy.ContractRevision20261029.ActualCoulombCoordinateSymbol
open KnotHolonomy.ContractRevision20261029.ActualOffAxisCoulombLocalGain

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)

def actualCoulombTargetSign (r : Fin 4) : ℝ := if r = 0 then -1 else 1

def actualNormalOneFormPrincipalArray (s : Completion.Surface disk) (z₀ : Model 4)
    (j d i l : Fin 4) : ℝ :=
  nativeNormalFrozenFrameMatrix S s z₀ d i*(if l = j then 1 else 0)

def actualNormalCoulombCoefficient (s : Completion.Surface disk) (z₀ : Model 4)
    (r j d : Fin 4) (z : Model 4) : ℝ :=
  actualCoulombTargetSign r * normalFourJetReadout S s z₀ z
    (actualNormalOneFormPrincipalArray S s z₀ j d) r

theorem normalFourJetReadout_self
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    (s : Completion.Surface disk) (z₀ : Model 4)
    (hz₀ : z₀ ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (M : Fin 4 → Fin 4 → W) :
    normalFourJetReadout S s z₀ z₀ M = frozenFourJetReadout
      (actualNormalFullCoverOrientationSign S.completion nu (S.atlas.charts s).chart z₀) M := by
  have hz : normalFourJetDefect S s z₀ z₀ M = 0 := by
    funext r
    refine Fin.cases ?_ (fun r => ?_) r
    · simp [normalFourJetDefect,normalFrozenTraceDefectMatrix]
    · simp [normalFourJetDefect,nativeNormalFrozenHodgeDefectMatrix_self,
        nativeCoefficientMatrixAction]
  have h := normalFourJetReadout_add_defect S s z₀ z₀ hz₀ M
  rw [hz,add_zero] at h
  exact h.symm

theorem actualNormalCoulombCoefficient_self
    (s : Completion.Surface disk) (z₀ : Model 4)
    (hz₀ : z₀ ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (r j d : Fin 4) :
    actualNormalCoulombCoefficient S s z₀ r j d z₀ =
      actualCoulombCoordinateCoefficient (nativeNormalFrozenMetricFourierFrame S s z₀ hz₀)
        (actualNormalFullCoverOrientationSign S.completion nu (S.atlas.charts s).chart z₀) r j d := by
  have hdir (k : Fin 4) :
      actualCoulombDirections (nativeNormalFrozenMetricFourierFrame S s z₀ hz₀) k d =
        nativeNormalFrozenFrameMatrix S s z₀ d k := by
    rw [actualCoulombDirections,nativeNormalFrozenMetricFourierFrame_directions]
    simp [nativeConstantMatrixFrame,EuclideanSpace.basisFun_apply,Finset.sum_apply,
      Pi.single_apply]
  unfold actualNormalCoulombCoefficient
  rw [normalFourJetReadout_self S s z₀ hz₀,
    frozenFourJetReadout_formula]
  simp only [actualCoulombCoordinateCoefficient,hdir]
  fin_cases r <;> fin_cases j <;>
    simp [actualCoulombTargetSign,actualNormalOneFormPrincipalArray,
      actualCoulombRealCoefficient,Fin.sum_univ_succ] <;> ring

include hS in
theorem actualNormalCoulombCoefficient_contDiffOn
    (s : Completion.Surface disk) (z₀ : Model 4) (r j d : Fin 4) :
    ContDiffOn ℝ ∞ (actualNormalCoulombCoefficient S s z₀ r j d)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) := by
  apply contDiffOn_const.mul
  refine Fin.cases ?_ (fun r => ?_) r
  · change ContDiffOn ℝ ∞ (fun z => ∑ i : Fin 4, ∑ k : Fin 4,
      normalFrozenTraceMatrix S s z₀ z i k * actualNormalOneFormPrincipalArray S s z₀ j d i k) _
    apply ContDiffOn.sum
    intro i hi
    apply ContDiffOn.sum
    intro k hk
    exact (normalFrozenTraceMatrix_contDiffOn S hS s z₀ i k).mul contDiffOn_const
  · simp only [normalFourJetReadout,Fin.cases_succ,nativeCoefficientMatrixAction,
      Pi.add_apply,smul_eq_mul]
    apply ContDiffOn.sum
    intro k hk
    apply contDiffOn_const.mul
    apply contDiffOn_const.add
    apply ContDiffOn.sum
    intro l hl
    exact (actualNormalCoverHodgeCoefficient_contDiffOn S hS s k l).mul contDiffOn_const

include hS in
/-- Actual original normal geometry supplies ALL coefficient hypotheses
of the local H1 theorem. Only the actual finite-flux physical equation
and its SAME local L2 value/source remain to be passed by the caller. -/
theorem actualNormalCoulomb_local_gain_one
    (s : Completion.Surface disk) (z₀ : Model 4)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUc : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hz₀ : z₀ ∈ U) :
    ∃ Q : Set (Model 4), IsOpen Q ∧ z₀ ∈ Q ∧ Q ⊆ U ∧
      ∀ (f g : Fin 4 → Model 4 → ℝ),
        (∀ j, LocallyL2 U (f j)) → (∀ r, LocallyL2 U (g r)) →
        (∀ (r : Fin 4) (test : Model 4 → ℝ),
          ContDiff ℝ ∞ test → HasCompactSupport test →
          tsupport test ⊆ U ∩ {z | ASDGeometry.normalProjection z ≠ 0} →
          (∫ z, g r z*test z) = -(∑ p : Fin 4 × Fin 4,
            ∫ z, actualCoulombLocalFlux (actualNormalCoulombCoefficient S s z₀) f r p z*
              fderiv ℝ test z (actualCoulombFluxDirections p))) →
        ∀ j, nativeLocalFourierSobolev Q (f j) 1 := by
  let sigma := actualNormalFullCoverOrientationSign S.completion nu (S.atlas.charts s).chart z₀
  have hsigma : sigma = 1 ∨ sigma = -1 := by
    dsimp only [sigma,actualNormalFullCoverOrientationSign,nativeScalarOrientationSign]
    split <;> simp
  exact actualOffAxisCoulomb_local_gain_one
    (nativeNormalFrozenMetricFourierFrame S s z₀ (hUc hz₀)) sigma hsigma U hU
    (actualNormalCoulombCoefficient S s z₀)
    (fun r j d => (actualNormalCoulombCoefficient_contDiffOn S hS s z₀ r j d).mono hUc)
    z₀ hz₀ (actualNormalCoulombCoefficient_self S s z₀ (hUc hz₀))

#print axioms normalFourJetReadout_self
#print axioms actualNormalCoulombCoefficient_self
#print axioms actualNormalCoulombCoefficient_contDiffOn
#print axioms actualNormalCoulomb_local_gain_one
end KnotHolonomy.ContractRevision20261029.ActualNormalCoulombCoefficients
end
