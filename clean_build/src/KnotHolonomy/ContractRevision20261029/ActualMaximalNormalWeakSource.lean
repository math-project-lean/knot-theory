import KnotHolonomy.ContractRevision20261029.ActualMaximalNormalFullCoverH1
import KnotHolonomy.ContractRevision20261029.ActualFourierWeakDerivatives
import KnotHolonomy.ContractRevision20261029.ActualFiniteWeakSourceIdentification

/-! The SAME original signed normal source is the actual first-order
expression in genuine weak derivatives of the SAME frozen coefficients.
All weak partials are constructed from the proved full-cover H1, and the
complete reference/LC lower term remains in the a.e. identity. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators LinearPMap

namespace KnotHolonomy.ContractRevision20261029.ActualMaximalNormalWeakSource
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeEndParameterGeometry NativeFredholm
open ActualSupportedEndSuspension ActualSignedNormalCoulombData ActualSignedNormalFiniteFlux
open ActualNormalCoulombCoefficients ActualOffAxisCoulombLocalGain ActualNormalFourSourceL2
open ActualNormalScalarUnitComparison ActualNormalFrozenScalarUnits ActualFormalTransposeFiniteFlux
open ActualMaximalNormalFullCoverH1 ActualFourierWeakDerivatives ActualFiniteWeakSourceIdentification

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)

theorem actualNormalWeakFirstOrderValue_collapse
    (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (c : ℝ) (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi : ℝ → ℝ)
    (G : Fin 4 → Fin ASDDomains.coefficientDimension → Fin 4 → Model 4 → ℝ)
    (out : Fin ASDDomains.coefficientDimension) (r : Fin 4) (z : Model 4) :
    finiteWeakFirstOrderValue
      (fun (i : Fin 4 × Fin ASDDomains.coefficientDimension) =>
        actualNormalScalarPrincipalCoefficient S s z0 r out i.1 i.2)
      (fun i => actualNormalLowerScalarMatrix S hS s z0 r out i.1 i.2)
      (fun i => actualSignedNormalValue S s z0 c circle0 side anchor u chi i.2 i.1)
      (fun i => G i.1 i.2) z =
      (∑ j : Fin 4, ∑ d : Fin 4, actualNormalCoulombCoefficient S s z0 r j d z*G j out d z) +
        actualSignedNormalLower S hS s z0 c circle0 side anchor u chi out r z := by
  classical
  unfold finiteWeakFirstOrderValue
  rw [actualSignedNormalLower_scalar_sum S hS s z0 hz0]
  congr 1
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single out]
  · simp only [actualNormalScalarPrincipalCoefficient,if_true]
  · intro input _ hi
    simp only [actualNormalScalarPrincipalCoefficient,if_neg hi,zero_mul,Finset.sum_const_zero]
  · simp

theorem actualMaximalNormalFullCover_weak_source
    (s : Completion.Surface disk) (z0 : Model 4)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUcover : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hz0 : z0 ∈ U) :
    ∃ V : Set (Model 4), IsOpen V ∧ z0 ∈ V ∧ V ⊆ U ∧
      ∀ (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ),
        (∀ t, HasDerivAt chi (chiTime t) t) → Continuous chiTime → HasCompactSupport chi →
        (u,w) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) circle0
          (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph →
        tsupport chi ⊆ Ioi (1 : ℝ) →
        ∃ G : Fin 4 → Fin ASDDomains.coefficientDimension → Fin 4 → Model 4 → ℝ,
          (∀ j out d, MemLp (G j out d) 2 volume) ∧
          (∀ j out d (test : Model 4 → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
            tsupport test ⊆ V → (∫ z, G j out d z*test z) =
              -(∫ z, actualSignedNormalValue S s z0 (if side then 1 else -1)
                circle0 side anchor u chi out j z*fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ d))) ∧
          ∀ r out, ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ V →
            ASDDomains.coefficientBasis.repr
              (actualSignedEndNormalFourSource S s z0 (if side then 1 else -1)
                circle0 side anchor u w chi chiTime r z) out =
              (∑ j : Fin 4, ∑ d : Fin 4, actualNormalCoulombCoefficient S s z0 r j d z*G j out d z) +
                actualSignedNormalLower S hS s z0 (if side then 1 else -1)
                  circle0 side anchor u chi out r z := by
  obtain ⟨Q,hQ,hzQ,hQU,hgain⟩ := actualMaximalNormalFullCover_local_H1 S hS circle0 side anchor
    s z0 U hU hUcover hz0
  obtain ⟨V,hV,hzV,hVQ,hpart⟩ := actualLocalH1_exists_weak_partial_patch Q hQ z0 hzQ
  have hVU := hVQ.trans hQU
  have hVc := hVU.trans hUcover
  refine ⟨V,hV,hzV,hVU,?_⟩
  intro u w chi chiTime hchi hchiTime hcompact huw hschi
  have hc : (if side then (1 : ℝ) else -1) * (if side then (1 : ℝ) else -1) = 1 := by
    cases side <;> norm_num
  have hparts (j : Fin 4) (out : Fin ASDDomains.coefficientDimension) := hpart
    (actualSignedNormalValue S s z0 (if side then 1 else -1) circle0 side anchor u chi out j)
    (hgain u w chi chiTime hchi hchiTime hcompact huw hschi out j)
  choose G hG hweak using hparts
  refine ⟨G,hG,hweak,?_⟩
  intro r out
  have hchiC : Continuous chi := continuous_iff_continuousAt.mpr (fun t => (hchi t).continuousAt)
  have h := finiteWeakFirstOrder_source_ae V hV
    (fun (i : Fin 4 × Fin ASDDomains.coefficientDimension) =>
      actualNormalScalarPrincipalCoefficient S s z0 r out i.1 i.2)
    (fun i d => (actualNormalScalarPrincipalCoefficient_contDiffOn S hS s z0 r out i.1 i.2 d).mono hVc)
    (fun i => actualNormalLowerScalarMatrix S hS s z0 r out i.1 i.2)
    (fun i => actualSignedNormalValue S s z0 (if side then 1 else -1) circle0 side anchor u chi i.2 i.1)
    (fun i => (actualNormalLowerScalarMatrix_contDiffOn S hS s z0 r out i.1 i.2).continuousOn.mono hVc)
    (fun i => G i.1 i.2)
    (fun i => actualSignedNormalValue_locallyL2 S hS s z0 _ hc circle0 side anchor u chi hchiC hcompact V hVc i.2 i.1)
    (fun i d P _ _ => (hG i.1 i.2 d).restrict P)
    (EuclideanSpace.basisFun (Fin 4) ℝ)
    (fun i d => hweak i.1 i.2 d)
    (fun z => ASDDomains.coefficientBasis.repr
      (actualSignedEndNormalFourSource S s z0 (if side then 1 else -1)
        circle0 side anchor u w chi chiTime r z) out)
    (actualSignedEndNormalFourSource_scalar_locallyL2 S hS s z0 _ hc circle0 side anchor
      u w chi chiTime hchi hchiTime hcompact V hVc r out) (by
        intro psi hpsi hpc hps
        have hflux := actualMaximalNormalFullCover_flux S hS circle0 side anchor s z0 (hUcover hz0)
          V hVc u w chi chiTime hchi hchiTime hcompact huw hschi out r psi hpsi hpc hps
        simpa only [actualSignedNormalFiniteCorrectedSource S hS s z0 (hUcover hz0),
          actualNormalScalarPrincipal_flux_sum S s z0 r out
            (fun j input => actualSignedNormalValue S s z0 (if side then 1 else -1)
              circle0 side anchor u chi input j) psi,
          Fintype.sum_prod_type,actualCoulombLocalFlux,actualCoulombFluxDirections] using hflux)
  simpa only [actualNormalWeakFirstOrderValue_collapse S hS circle0 side anchor s z0 (hUcover hz0)] using h

#print axioms actualNormalWeakFirstOrderValue_collapse
#print axioms actualMaximalNormalFullCover_weak_source
end KnotHolonomy.ContractRevision20261029.ActualMaximalNormalWeakSource
end
