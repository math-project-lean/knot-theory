import KnotHolonomy.ContractRevision20261029.ActualMaximalNormalTensorH1
import KnotHolonomy.ContractRevision20261029.ActualNormalSignedZeroPatch

/-! ORIGINAL maximal graph local H1 on every original full normal cover.
Actual tail row tests and the original compact-cutoff zero germ cover all
off-axis points. Genuine L2 axis removal supplies every full-cover test.
No tail restriction, weak-equation input, or rough regularity assumption
is left in the caller. The H1 neighborhood is chosen before all maximal
pairs, time cutoffs and original coefficient components. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators LinearPMap

namespace KnotHolonomy.ContractRevision20261029.ActualMaximalNormalFullCoverH1
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeCanonicalNormalTensor NativeEndParameterGeometry NativeFredholm
open NativeNormalCoverAlmostEverywhere NativeNormalCoverPhysicalIntegration NativeNormalComplementChart
open ActualSupportedEndSuspension ActualSignedNormalCoulombData ActualSignedNormalFiniteFlux
open ActualMaximalNormalFormalPatch ActualNormalCoulombCoefficients ActualOffAxisCoulombLocalGain
open ActualLocalFluxLocality ActualNormalSignedZeroPatch ActualMaximalNormalTensorH1

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)

local instance modelTensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

theorem actualMaximalNormalFullCover_flux
    (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (U : Set (Model 4))
    (hUcover : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (hchi : ∀ t, HasDerivAt chi (chiTime t) t) (hchiTime : Continuous chiTime)
    (hcompact : HasCompactSupport chi)
    (huw : (u,w) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) circle0
      (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph)
    (hschi : tsupport chi ⊆ Ioi (1 : ℝ))
    (out : Fin ASDDomains.coefficientDimension) (r : Fin 4)
    (psi : Model 4 → ℝ) (hpsi : ContDiff ℝ ∞ psi) (hpc : HasCompactSupport psi)
    (hpsiU : tsupport psi ⊆ U) :
    (∫ z, actualSignedNormalCoulombSource S hS s z0 (if side then 1 else -1)
      circle0 side anchor u w chi chiTime out r z * psi z) =
      -(∑ p : Fin 4 × Fin 4, ∫ z,
        actualCoulombLocalFlux (actualNormalCoulombCoefficient S s z0)
          (actualSignedNormalValue S s z0 (if side then 1 else -1) circle0 side anchor u chi out) r p z *
            fderiv ℝ psi z (actualCoulombFluxDirections p)) := by
  have hc : (if side then (1 : ℝ) else -1) * (if side then (1 : ℝ) else -1) = 1 := by
    cases side <;> norm_num
  have hd := actualSignedNormalCoulomb_value_source_locallyL2 S hS s z0 _ hc circle0 side anchor
    u w chi chiTime hchi hchiTime hcompact U hUcover out
  let f := actualSignedNormalValue S s z0 (if side then 1 else -1) circle0 side anchor u chi out
  let g := actualSignedNormalCoulombSource S hS s z0 (if side then 1 else -1)
    circle0 side anchor u w chi chiTime out r
  let flux := actualCoulombLocalFlux (actualNormalCoulombCoefficient S s z0) f r
  have hf := actualCoulombLocalFlux_locallyL2 U (actualNormalCoulombCoefficient S s z0)
    (fun r j d => (actualNormalCoulombCoefficient_contDiffOn S hS s z0 r j d).mono hUcover)
    f hd.1 r
  apply actualOffAxisLocalFlux_full_test U flux g actualCoulombFluxDirections hf (hd.2 r)
    ?_ psi hpsi hpc hpsiU
  intro z hz
  let hzoff := actualOffAxisSource_mem_of_normalProjection_ne_zero S.completion nu
    (S.atlas.charts s).chart z (hUcover hz.1) hz.2
  let zz : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := ⟨z,hzoff⟩
  by_cases htail : coverPoint nu (S.atlas.charts s).chart zz ∈ actualPhysicalTailSet S side
  · obtain ⟨W,hW,hzW,hWoff,_,hformal⟩ :=
      exists_actualMaximalNormalFormalPatch S hS circle0 side anchor s z0 hz0 zz htail
    refine ⟨W,hW,hzW,?_⟩
    intro test htest htc hts
    have h := actualSignedNormalFormal_weak_flux S hS s z0 hz0 _ hc circle0 side anchor
      u w chi chiTime hchi hchiTime hcompact W hW (fun y hy => (hWoff hy).1)
      out r test htest htc (hts.trans inter_subset_right)
      (hformal u w chi chiTime hchi hchiTime hcompact huw hschi r out test htest htc
        (hts.trans inter_subset_right))
    simpa only [Fintype.sum_prod_type,actualCoulombLocalFlux,actualCoulombFluxDirections,f,g,flux] using h
  · obtain ⟨W,hW,hzW,hWoff,hzero⟩ := exists_actualNormalSignedData_zero_patch S hS s z0
      (if side then 1 else -1) circle0 side anchor chi chiTime hchi hcompact hschi zz htail
    refine ⟨W,hW,hzW,?_⟩
    intro test htest htc hts
    have hsource : (fun y => g y*test y) = fun _ => (0 : ℝ) := by
      funext y
      by_cases hy : y ∈ W
      · change actualSignedNormalCoulombSource S hS s z0 _ circle0 side anchor u w chi chiTime out r y*test y = 0
        rw [(hzero u w y hy).2 out r,zero_mul]
      · rw [image_eq_zero_of_notMem_tsupport (fun hh => hy (hts hh).2),mul_zero]
    have hflux (p : Fin 4 × Fin 4) :
        (fun y => flux p y*fderiv ℝ test y (actualCoulombFluxDirections p)) = fun _ => (0 : ℝ) := by
      funext y
      by_cases hy : y ∈ W
      · change (actualNormalCoulombCoefficient S s z0 r p.1 p.2 y *
          actualSignedNormalValue S s z0 _ circle0 side anchor u chi out p.1 y) * _ = 0
        rw [(hzero u w y hy).1 out p.1,mul_zero,zero_mul]
      · rw [fderiv_of_notMem_tsupport ℝ (fun hh => hy (hts hh).2)]
        simp only [ContinuousLinearMap.zero_apply,mul_zero]
    simp only [hsource,hflux,integral_zero,Finset.sum_const_zero,neg_zero]

/-- Actual geometry and the original maximal graph supply every
hypothesis of the full-cover local H1 gain. No displayed PDE premise is
retained. The center may lie on the original normal axis. -/
theorem actualMaximalNormalFullCover_local_H1
    (s : Completion.Surface disk) (z0 : Model 4)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUcover : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hz0 : z0 ∈ U) :
    ∃ Q : Set (Model 4), IsOpen Q ∧ z0 ∈ Q ∧ Q ⊆ U ∧
      ∀ (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ),
        (∀ t, HasDerivAt chi (chiTime t) t) → Continuous chiTime → HasCompactSupport chi →
        (u,w) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) circle0
          (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph →
        tsupport chi ⊆ Ioi (1 : ℝ) →
        ∀ (out : Fin ASDDomains.coefficientDimension) (j : Fin 4),
          nativeLocalFourierSobolev Q
            (actualSignedNormalValue S s z0 (if side then 1 else -1) circle0 side anchor u chi out j) 1 := by
  obtain ⟨Q,hQ,hzQ,hQU,hgain⟩ := actualNormalCoulomb_local_gain_one S hS s z0 U hU hUcover hz0
  refine ⟨Q,hQ,hzQ,hQU,?_⟩
  intro u w chi chiTime hchi hchiTime hcompact huw hschi out j
  have hc : (if side then (1 : ℝ) else -1) * (if side then (1 : ℝ) else -1) = 1 := by
    cases side <;> norm_num
  have hd := actualSignedNormalCoulomb_value_source_locallyL2 S hS s z0 _ hc circle0 side anchor
    u w chi chiTime hchi hchiTime hcompact U hUcover out
  apply hgain _ _ hd.1 hd.2 ?_ j
  intro r psi hpsi hpc hps
  exact actualMaximalNormalFullCover_flux S hS circle0 side anchor s z0 (hUcover hz0)
    U hUcover u w chi chiTime hchi hchiTime hcompact huw hschi out r psi hpsi hpc
    (hps.trans inter_subset_left)

theorem actualMaximalNormalFullCover_tensor_readouts_H1
    (s : Completion.Surface disk) (z0 : Model 4)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUcover : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hz0 : z0 ∈ U) :
    ∃ Q : Set (Model 4), IsOpen Q ∧ z0 ∈ Q ∧ Q ⊆ U ∧
      ∀ (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ),
        (∀ t, HasDerivAt chi (chiTime t) t) → Continuous chiTime → HasCompactSupport chi →
        (u,w) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) circle0
          (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph →
        tsupport chi ⊆ Ioi (1 : ℝ) →
        ∀ L : (ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel) →L[ℝ] ℝ,
          nativeLocalFourierSobolev Q (fun z => L
            (nativeNormalTensorPullback S s (actualSignedBoundarySuspension S (if side then 1 else -1)
              circle0 side anchor u chi) z)) 1 := by
  obtain ⟨Q,hQ,hzQ,hQU,hgain⟩ := actualMaximalNormalFullCover_local_H1 S hS circle0 side anchor s z0
    U hU hUcover hz0
  refine ⟨Q,hQ,hzQ,hQU,?_⟩
  intro u w chi chiTime hchi hchiTime hcompact huw hschi L
  exact actualNormalTensor_linearReadout_localSobolev S s z0 (hUcover hz0) Q hQ 1 _
    (fun j out => hgain u w chi chiTime hchi hchiTime hcompact huw hschi out j) L

#print axioms actualMaximalNormalFullCover_flux
#print axioms actualMaximalNormalFullCover_local_H1
#print axioms actualMaximalNormalFullCover_tensor_readouts_H1
end KnotHolonomy.ContractRevision20261029.ActualMaximalNormalFullCoverH1
end
