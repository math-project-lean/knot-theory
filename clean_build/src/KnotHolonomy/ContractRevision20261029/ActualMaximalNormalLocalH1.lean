import KnotHolonomy.ContractRevision20261029.ActualMaximalNormalFormalPatch
import KnotHolonomy.ContractRevision20261029.ActualSignedNormalFiniteFlux
import KnotHolonomy.ContractRevision20261029.ActualLocalFluxLocality

/-! Actual local regularity of the ORIGINAL maximal graph in a full
normal-cover region lying over the original physical tail. The rough
unknown has only its original Hilbert regularity. Actual compact row
tests supply the weak equation, local gluing and L2 axis removal extend
it across the axis, and the original normal symbol supplies the H1 gain.
The output neighborhood is fixed BEFORE every maximal pair and cutoff. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators LinearPMap

namespace KnotHolonomy.ContractRevision20261029.ActualMaximalNormalLocalH1
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeCanonicalNormalTensor NativeEndParameterGeometry
open NativeFredholm NativeNormalCoverAlmostEverywhere NativeNormalCoverPhysicalIntegration
open NativeNormalComplementChart
open ActualSupportedEndSuspension ActualSignedNormalCoulombData ActualSignedNormalFiniteFlux
open ActualMaximalNormalFormalPatch ActualNormalCoulombCoefficients ActualOffAxisCoulombLocalGain
open ActualLocalFluxLocality

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)

theorem actualMaximalNormalTail_full_flux
    (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (U : Set (Model 4))
    (hUcover : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hUtail : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ U → coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side)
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
  have hf := actualCoulombLocalFlux_locallyL2 U (actualNormalCoulombCoefficient S s z0)
    (fun r j d => (actualNormalCoulombCoefficient_contDiffOn S hS s z0 r j d).mono hUcover)
    f hd.1 r
  apply actualOffAxisLocalFlux_full_test U (actualCoulombLocalFlux (actualNormalCoulombCoefficient S s z0) f r)
    g actualCoulombFluxDirections hf (hd.2 r) ?_ psi hpsi hpc hpsiU
  intro z hz
  let hzoff := actualOffAxisSource_mem_of_normalProjection_ne_zero S.completion nu
    (S.atlas.charts s).chart z (hUcover hz.1) hz.2
  let zz : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := ⟨z,hzoff⟩
  obtain ⟨W,hW,hzW,hWoff,hWtail,hformal⟩ :=
    exists_actualMaximalNormalFormalPatch S hS circle0 side anchor s z0 hz0 zz (hUtail zz hz.1)
  refine ⟨W,hW,hzW,?_⟩
  intro test htest htc hts
  have h := actualSignedNormalFormal_weak_flux S hS s z0 hz0 _ hc circle0 side anchor
    u w chi chiTime hchi hchiTime hcompact W hW (fun y hy => (hWoff hy).1)
    out r test htest htc (hts.trans inter_subset_right)
    (hformal u w chi chiTime hchi hchiTime hcompact huw hschi r out test htest htc
      (hts.trans inter_subset_right))
  simpa only [Fintype.sum_prod_type,actualCoulombLocalFlux,actualCoulombFluxDirections,f,g] using h

/-- The original maximal graph alone supplies the local H1 gain in any
actual full normal region over the tail. Q is chosen before u,w,chi and
all coefficient components. Its definition does not remove the axis. -/
theorem actualMaximalNormalTail_local_H1
    (s : Completion.Surface disk) (z0 : Model 4)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUcover : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hz0 : z0 ∈ U)
    (hUtail : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ U → coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side) :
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
  exact actualMaximalNormalTail_full_flux S hS circle0 side anchor s z0 (hUcover hz0)
    U hUcover hUtail u w chi chiTime hchi hchiTime hcompact huw hschi out r psi hpsi hpc
    (hps.trans inter_subset_left)

#print axioms actualMaximalNormalTail_full_flux
#print axioms actualMaximalNormalTail_local_H1
end KnotHolonomy.ContractRevision20261029.ActualMaximalNormalLocalH1
end
