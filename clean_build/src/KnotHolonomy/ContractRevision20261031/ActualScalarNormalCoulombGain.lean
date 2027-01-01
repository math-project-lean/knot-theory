import KnotHolonomy.ContractRevision20261031.ActualClosedScalarNormalCover
import KnotHolonomy.ContractRevision20261030.ActualCoulombCoupledLowerGain

/-!
Finite H3 on an actual patch where the original scalar-kernel suspension
has zero true forcing. The complete original connection and Christoffel
lower terms are retained in a smooth matrix. The patch/cutoff forcing
condition must be supplied from the same suspension, not from Input.
SOURCE ONLY until matching kernel-on and recursive-axiom verification.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators LinearPMap

namespace KnotHolonomy.ContractRevision20261031.ActualScalarNormalCoulombGain
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint EndpointIndexContracts
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeEndParameterGeometry NativeCanonicalNormalTensor NativeFredholm
open KnotHolonomy.ContractRevision20261029
open NativeFlatHessianCoreEnergy ActualSupportedEndSuspension ActualSignedNormalCoulombData
open ActualNormalFrozenScalarUnits ActualNormalCoulombDivergenceCorrection
open ActualNormalCoulombCoefficients ActualMaximalNormalFullCoverH1 ActualNormalFourSourceL2
open KnotHolonomy.ContractRevision20261030.ActualCoulombCoupledLowerGain
open ActualClosedScalarNormalCover

private theorem original_lower_matrix_algebra
    {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ] [DecidableEq κ]
    (out : κ) (B : ι → κ → ℝ) (dA : ι → δ → ℝ) (f : ι → κ → ℝ) (F : ℝ) :
    F - (∑ j, ∑ input, B j input * f j input) + (∑ j, ∑ d, dA j d * f j out) =
      F + ∑ i : ι × κ,
        ((if i.2 = out then ∑ d, dA i.1 d else 0) - B i.1 i.2) * f i.1 i.2 := by
  simp only [Fintype.sum_prod_type, sub_mul, Finset.sum_sub_distrib]
  have he (j : ι) : (∑ input : κ, (if input = out then ∑ d, dA j d else 0) * f j input) =
      ∑ d, dA j d * f j out := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul]
  simp only [he]
  ring

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)

def actualScalarNormalLowerMatrix (s : Completion.Surface disk) (z0 : Model 4)
    (r : Fin 4) (out : Fin ASDDomains.coefficientDimension) (j : Fin 4)
    (input : Fin ASDDomains.coefficientDimension) (z : Model 4) : ℝ :=
  (if input = out then ∑ d : Fin 4, actualNormalCoulombCoefficientPartial S s z0 r j d z else 0) -
    actualNormalLowerScalarMatrix S hS s z0 r out j input z

theorem actualScalarNormalLowerMatrix_contDiffOn
    (s : Completion.Surface disk) (z0 : Model 4)
    (r : Fin 4) (out : Fin ASDDomains.coefficientDimension) (j : Fin 4)
    (input : Fin ASDDomains.coefficientDimension) :
    ContDiffOn ℝ ∞ (actualScalarNormalLowerMatrix S hS s z0 r out j input)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) := by
  apply ContDiffOn.sub _ (actualNormalLowerScalarMatrix_contDiffOn S hS s z0 r out j input)
  by_cases h : input = out
  · simp only [actualScalarNormalLowerMatrix, h, if_true]
    apply ContDiffOn.sum
    intro d _
    exact actualNormalCoulombCoefficientPartial_contDiffOn S hS s z0 r j d
  · simpa only [h, if_false] using
      (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Model 4 => (0 : ℝ))
        (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart))

theorem actualSignedNormalCoulombSource_coupled
    (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (c : ℝ) (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (r : Fin 4) (out : Fin ASDDomains.coefficientDimension) (z : Model 4) :
    actualSignedNormalCoulombSource S hS s z0 c circle0 side anchor u w chi chiTime out r z =
      coupledLowerSource (actualScalarNormalLowerMatrix S hS s z0)
        (fun r out z => ASDDomains.coefficientBasis.repr
          (actualSignedEndNormalFourSource S s z0 c circle0 side anchor u w chi chiTime r z) out)
        (fun j out => actualSignedNormalValue S s z0 c circle0 side anchor u chi out j)
        r out z := by
  unfold actualSignedNormalCoulombSource actualSignedNormalLower
  rw [actualNormalLowerScalarMatrix_expansion S hS s z0 hz0 r out]
  exact original_lower_matrix_algebra out
    (fun j input => actualNormalLowerScalarMatrix S hS s z0 r out j input z)
    (fun j d => actualNormalCoulombCoefficientPartial S s z0 r j d z)
    (fun j input => actualSignedNormalValue S s z0 c circle0 side anchor u chi input j z) _

/-- Use only k=2 of the existing finite-order gain. The zero forcing
condition refers to the original physical suspension, including its
cutoff derivative. It has not been promoted to an input of the contract. -/
theorem actual_closedKernel_scalar_normal_H3_of_zero_forcing
    (hAb : AbelianBoundary S) (circle0 : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (s : Completion.Surface disk) (z0 : Model 4)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUc : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hz0 : z0 ∈ U) :
    ∃ Q : Set (Model 4), IsOpen Q ∧ z0 ∈ Q ∧ Q ⊆ U ∧
      ∀ (eta : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)),
        eta ∈ (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
          (Nat.cast_pos.mpr hS.metric.1) circle0
          (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2).ker →
        ∀ chi chiTime : ℝ → ℝ,
          (∀ t, HasDerivAt chi (chiTime t) t) → Continuous chiTime → HasCompactSupport chi →
          tsupport chi ⊆ Ioi (1 : ℝ) →
          (∀ (r : Fin 4) (out : Fin ASDDomains.coefficientDimension),
            (fun z => ASDDomains.coefficientBasis.repr
              (actualSignedEndNormalFourSource S s z0 (if side then 1 else -1)
                circle0 side anchor
                (nativeScalarHilbertProjection (ASDGeometry.endKnot (K := K) side) (nu : ℝ) eta)
                0 chi chiTime r z) out) =ᵐ[volume.restrict U] (fun _ => 0)) →
          ∀ (j : Fin 4) (out : Fin ASDDomains.coefficientDimension),
            nativeLocalFourierSobolev Q
              (actualSignedNormalValue S s z0 (if side then 1 else -1) circle0 side anchor
                (nativeScalarHilbertProjection (ASDGeometry.endKnot (K := K) side) (nu : ℝ) eta)
                chi out j) 3 := by
  obtain ⟨Q, hQ, hzQ, hQU, hgain⟩ :=
    actualNormalCoulomb_local_coupled_lower_gain S hS s z0 2 U hU hUc hz0
  refine ⟨Q, hQ, hzQ, hQU, ?_⟩
  intro eta heta chi chiTime hchi hct hc hsub hforce
  let c : ℝ := if side then 1 else -1
  have hc2 : c*c = 1 := by dsimp only [c]; cases side <;> norm_num
  let u := nativeScalarHilbertProjection (ASDGeometry.endKnot (K := K) side) (nu : ℝ) eta
  let f := fun j out => actualSignedNormalValue S s z0 c circle0 side anchor u chi out j
  let L := actualScalarNormalLowerMatrix S hS s z0
  have hp := actual_closedKernel_scalar_maximalGraph S hS hAb side circle0 eta heta
  have hf (j out) : CovariantWeakSobolev.LocallyL2 U (f j out) :=
    actualSignedNormalValue_locallyL2 S hS s z0 c hc2 circle0 side anchor u chi
      (continuous_iff_continuousAt.mpr (fun t => (hchi t).continuousAt)) hc U hUc out j
  have hflux (r : Fin 4) (out : Fin ASDDomains.coefficientDimension)
      (test : Model 4 → ℝ) (ht : ContDiff ℝ ∞ test) (htc : HasCompactSupport test)
      (hts : tsupport test ⊆ U ∩ {z | ASDGeometry.normalProjection z ≠ 0}) :
      (∫ z, coupledLowerSource L (fun _ _ _ => 0) f r out z*test z) =
        -(∑ p : Fin 4 × Fin 4, ∫ z,
          ActualOffAxisCoulombLocalGain.actualCoulombLocalFlux
            (actualNormalCoulombCoefficient S s z0) (fun j => f j out) r p z *
              fderiv ℝ test z (ActualOffAxisCoulombLocalGain.actualCoulombFluxDirections p)) := by
    have hh := actualMaximalNormalFullCover_flux S hS circle0 side anchor s z0 (hUc hz0)
      U hUc u 0 chi chiTime hchi hct hc hp hsub out r test ht htc (hts.trans inter_subset_left)
    have hF : ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ U →
        ASDDomains.coefficientBasis.repr
          (actualSignedEndNormalFourSource S s z0 c circle0 side anchor u 0 chi chiTime r z) out = 0 :=
      (ae_restrict_iff' hU.measurableSet).mp (hforce r out)
    calc
      _ = ∫ z, actualSignedNormalCoulombSource S hS s z0 c circle0 side anchor u 0
          chi chiTime out r z * test z := by
        apply integral_congr_ae
        filter_upwards [hF] with z hz
        by_cases hzt : z ∈ tsupport test
        · rw [actualSignedNormalCoulombSource_coupled S hS s z0 (hUc hz0)]
          simp only [coupledLowerSource, hz (hts hzt).1, L, f]
        · rw [image_eq_zero_of_notMem_tsupport hzt]
          simp
      _ = _ := hh
  have hh := hgain L (fun _ _ _ => 0) f
    (fun r out j input => (actualScalarNormalLowerMatrix_contDiffOn S hS s z0 r out j input).mono hUc)
    (fun _ _ => nativeLocalFourierSobolev_zero U 2) hf hflux
  intro j out
  convert hh j out using 1 <;> norm_num

#print axioms actualScalarNormalLowerMatrix_contDiffOn
#print axioms actualSignedNormalCoulombSource_coupled
#print axioms actual_closedKernel_scalar_normal_H3_of_zero_forcing
end KnotHolonomy.ContractRevision20261031.ActualScalarNormalCoulombGain
end
