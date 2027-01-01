import KnotHolonomy.ContractRevision20261029.ActualOneFormPrincipalFrame
import KnotHolonomy.ContractRevision20261029.ActualOffAxisCoulombLocalGain

/-! The original ordinary chart metric supplies the SAME four-row
principal system as the physical scalar / twice-selfdual derivative.
One fixed inverse-Gram frame is used for the one-form and target rows.
All coefficient smoothness and the frozen symbol identity are proved
from the actual metric; neither is a new analytic input. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix SchwartzMap LineDeriv

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryCoulombCoefficients
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeMetricCoordinates NativeFourierRegularity
open ActualOneFormPrincipalFrame ActualCoulombCoordinateSymbol
open ActualCoulombPerturbationKernel ActualOffAxisCoulombLocalGain

variable {K : Representative} {disk : ImmersedDisk K}
  (G : Completion.Geometry disk) (g : ASDGeometry.Metric G)

def actualOrdinaryCoulombCoefficient (q : ASDGeometry.Complement G) (z0 : Model 4)
    (r j d : Fin 4) (z : Model 4) : ℝ :=
  let P := nativeFrozenChartFrameMatrix G g q z0
  let Q := nativeFrozenChartFrameInverse G g q z0
  let v := actualOneFormPrincipalExterior Q j d
  Fin.cases (-(∑ b : Fin 4, (chartMetric g q z)⁻¹ d b * Q j b))
    (fun r => nativeCoefficientMatrixAction (nativeExteriorTwoMatrix P)
      (v + nativeCoefficientMatrixAction (nativeChartHodgeCoefficient G g q z) v)
      (Fin.castLE (by decide : 3 ≤ 6) r)) r

theorem actualOrdinaryCoulombCoefficient_contDiffOn
    (q : ASDGeometry.Complement G) (z0 : Model 4) (r j d : Fin 4) :
    ContDiffOn ℝ ∞ (actualOrdinaryCoulombCoefficient G g q z0 r j d)
      (extChartAt (𝓡 4) q).target := by
  unfold actualOrdinaryCoulombCoefficient
  refine Fin.cases ?_ (fun r => ?_) r
  · apply ContDiffOn.neg
    apply ContDiffOn.sum
    intro b _
    exact (nativeInverseChartMetricCoefficient_contDiffOn g q d b).mul contDiffOn_const
  · simp only [Fin.cases_succ,nativeCoefficientMatrixAction,Pi.add_apply,smul_eq_mul]
    apply ContDiffOn.sum
    intro k _
    apply contDiffOn_const.mul
    apply contDiffOn_const.add
    apply ContDiffOn.sum
    intro l _
    exact (nativeChartHodgeCoefficient_contDiffOn G g q k l).mul contDiffOn_const

theorem actualOrdinaryCoulombCoefficient_self
    (q : ASDGeometry.Complement G) (z0 : Model 4)
    (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target) (r j d : Fin 4) :
    actualOrdinaryCoulombCoefficient G g q z0 r j d z0 =
      actualCoulombCoordinateCoefficient (nativeFrozenMetricFourierFrame G g q z0 hz0)
        (nativeScalarOrientationSign (nativeComplementOrientationCoefficient G q z0)) r j d := by
  let P := nativeFrozenChartFrameMatrix G g q z0
  let Q := nativeFrozenChartFrameInverse G g q z0
  let sigma := nativeScalarOrientationSign (nativeComplementOrientationCoefficient G q z0)
  have hQP : Q*P = 1 := (nativeFrozenChartFrame_matrix_inverse G g q z0 hz0).2
  have hdir (k : Fin 4) :
      actualCoulombDirections (nativeFrozenMetricFourierFrame G g q z0 hz0) k d = P d k := by
    rw [actualCoulombDirections,nativeFrozenMetricFourierFrame_directions]
    simp [nativeConstantMatrixFrame,EuclideanSpace.basisFun_apply,Finset.sum_apply,
      Pi.single_apply,P]
  have htrace : (∑ b : Fin 4, (chartMetric g q z0)⁻¹ d b*Q j b) = P d j :=
    actualInverseGram_oneForm_contraction _ P Q
      (nativeChartMetric_inverse_frozenFrame G g q z0 hz0) hQP j d
  have htwo := actualOneFormPrincipal_selfdual_frame P Q
    (nativeChartHodgeCoefficient G g q z0) sigma hQP
    (nativeFrozenHodgeMatrix_intertwining G g q z0 hz0) j d
  unfold actualOrdinaryCoulombCoefficient
  change Fin.cases (motive := fun _ => ℝ) (-(∑ b : Fin 4, (chartMetric g q z0)⁻¹ d b*Q j b))
    (fun a => nativeCoefficientMatrixAction (nativeExteriorTwoMatrix P)
      (actualOneFormPrincipalExterior Q j d + nativeCoefficientMatrixAction
        (nativeChartHodgeCoefficient G g q z0) (actualOneFormPrincipalExterior Q j d))
      (Fin.castLE (by decide : 3 ≤ 6) a)) r = _
  rw [htrace,htwo]
  simp only [actualCoulombCoordinateCoefficient,hdir]
  refine Fin.cases ?_ (fun r => ?_) r
  · simp only [Fin.cases_zero]
    fin_cases j <;> simp [actualCoulombRealCoefficient,Fin.sum_univ_succ]
  · simp only [Fin.cases_succ]
    fin_cases r <;> fin_cases j <;>
      simp [Fin.castLE,actualCovectorWedge,actualCoulombRealCoefficient,ASDGeometry.pairFirst,
        ASDGeometry.pairSecond,ASDGeometry.complementaryPair,Fin.sum_univ_succ,sigma] <;> ring

/-- The local elliptic receiver now has no symbol or smooth-coefficient
premise beyond the original ordinary metric. The physical maximal weak
equation is a separate caller and is not claimed by this theorem. -/
theorem actualOrdinaryCoulomb_local_gain_one
    (q : ASDGeometry.Complement G) (z0 : Model 4)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUc : U ⊆ (extChartAt (𝓡 4) q).target) (hz0 : z0 ∈ U) :
    ∃ Q : Set (Model 4), IsOpen Q ∧ z0 ∈ Q ∧ Q ⊆ U ∧
      ∀ (f source : Fin 4 → Model 4 → ℝ),
        (∀ j, LocallyL2 U (f j)) → (∀ r, LocallyL2 U (source r)) →
        (∀ (r : Fin 4) (test : Model 4 → ℝ),
          ContDiff ℝ ∞ test → HasCompactSupport test → tsupport test ⊆ U →
          (∫ z, source r z*test z) = -(∑ p : Fin 4 × Fin 4,
            ∫ z, actualCoulombLocalFlux (actualOrdinaryCoulombCoefficient G g q z0) f r p z*
              fderiv ℝ test z (actualCoulombFluxDirections p))) →
        ∀ j, nativeLocalFourierSobolev Q (f j) 1 := by
  let sigma := nativeScalarOrientationSign (nativeComplementOrientationCoefficient G q z0)
  have hsigma : sigma = 1 ∨ sigma = -1 := by
    dsimp only [sigma,nativeScalarOrientationSign]
    split <;> simp
  obtain ⟨Q,hQ,hzQ,hQU,hgain⟩ := actualOffAxisCoulomb_local_gain_one
    (nativeFrozenMetricFourierFrame G g q z0 (hUc hz0)) sigma hsigma U hU
    (actualOrdinaryCoulombCoefficient G g q z0)
    (fun r j d => (actualOrdinaryCoulombCoefficient_contDiffOn G g q z0 r j d).mono hUc)
    z0 hz0 (actualOrdinaryCoulombCoefficient_self G g q z0 (hUc hz0))
  refine ⟨Q,hQ,hzQ,hQU,?_⟩
  intro f source hf hs hweak
  exact hgain f source hf hs (fun r test ht hc hsub => hweak r test ht hc
    (hsub.trans inter_subset_left))

#print axioms actualOrdinaryCoulombCoefficient_contDiffOn
#print axioms actualOrdinaryCoulombCoefficient_self
#print axioms actualOrdinaryCoulomb_local_gain_one
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryCoulombCoefficients
end
