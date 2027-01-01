import KnotHolonomy.ContractRevision20261030.ActualBoundaryLocalL2Map
import KnotHolonomy.ContractRevision20261029.ActualMaximalOrdinaryTensorH1
import KnotHolonomy.ContractRevision20261020.NativeWeakGraphLocalizedRellich
import Mathlib.Analysis.Normed.Operator.Banach

set_option maxHeartbeats 8000000

/-!
Local compact value restrictions of the ORIGINAL boundary maximal graph.
The existing actual H1 membership and SAME-value bounded L2 readout give
the H1 map by the closed graph theorem; the existing native Bessel Rellich
inclusion then gives compactness. No quantitative PDE bound is assumed.
Full physical finite-cover gluing remains separate from these local maps.
SOURCE ONLY until a matching kernel-on verification receipt is available.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter TemperedDistribution
open scoped Topology ContDiff Manifold ENNReal BesselPotentialSpace SchwartzMap LinearPMap

namespace KnotHolonomy.ContractRevision20261030.ActualBoundaryLocalGraphRellich
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFourierRegularity NativeRellich NativeFredholm
open NativeEndParameterGeometry NativeCanonicalNormalTensor
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261029
open ActualSupportedEndSuspension ActualMaximalOrdinaryTensorH1 ActualMaximalNormalFullCoverH1
open KnotHolonomy.ContractRevision20261030.ActualBoundaryLocalL2Map

/-- The exact closed-graph argument already used for original completed
jets, restricted to the one H1 direction required for local compactness. -/
theorem exists_sameValueH1Map
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (F : X → Model 4 → ℝ) (L : X →L[ℝ] Lp ℂ 2 (volume : Measure (Model 4)))
    (hL : ∀ x, (L x : Model 4 → ℂ) =ᵐ[volume] (fun z => (F x z : ℂ)))
    (hm : ∀ x, MemLp (F x) 2 volume)
    (hH1 : ∀ x, MemSobolev 1 2 (nativeRealL2Distribution (F x) (hm x))) :
    ∃ R : X →L[ℝ] H^{1}(Model 4,ℂ), ∀ x, EuclideanDerivatives.value (R x) = L x := by
  let R0 := fun x => (hH1 x).toBesselPotentialSpace
  have hv (x : X) : EuclideanDerivatives.value (R0 x) = L x := by
    have he : (hm x).ofReal.toLp (fun z => (F x z : ℂ)) = L x :=
      Lp.ext ((hm x).ofReal.coeFn_toLp.trans (hL x).symm)
    apply LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot
      (F := ℂ) (μ := (volume : Measure (Model 4))) (p := 2))
    change (EuclideanDerivatives.value (R0 x) : 𝓢'(Model 4,ℂ)) = (L x : 𝓢'(Model 4,ℂ))
    rw [EuclideanDerivatives.value_toDistribution]
    change ((hm x).ofReal.toLp (fun z => (F x z : ℂ)) : 𝓢'(Model 4,ℂ)) = _
    rw [he]
  let A : X →ₗ[ℝ] H^{1}(Model 4,ℂ) :=
    { toFun := R0
      map_add' := by
        intro x y
        apply EuclideanDerivatives.value_injective
        rw [map_add, hv, hv, hv, map_add]
      map_smul' := by
        intro c x
        apply EuclideanDerivatives.value_injective
        simp only [RingHom.id_apply]
        change (EuclideanDerivatives.value.restrictScalars ℝ) _ =
          (EuclideanDerivatives.value.restrictScalars ℝ) (c • R0 x)
        rw [map_smul]
        change EuclideanDerivatives.value _ = c • EuclideanDerivatives.value _
        rw [hv, hv, map_smul] }
  have hA : Continuous A := by
    apply A.continuous_of_seq_closed_graph
    intro seq x y hx hy
    apply EuclideanDerivatives.value_injective
    have hya := (EuclideanDerivatives.value.continuous.tendsto y).comp hy
    have hxa := (L.continuous.tendsto x).comp hx
    have he : (fun n => EuclideanDerivatives.value (A (seq n))) = fun n => L (seq n) :=
      funext (fun n => hv (seq n))
    change Tendsto (fun n => EuclideanDerivatives.value (A (seq n))) atTop _ at hya
    rw [he] at hya
    change EuclideanDerivatives.value y = EuclideanDerivatives.value (R0 x)
    rw [hv]
    exact tendsto_nhds_unique hya hxa
  exact ⟨⟨A,hA⟩,hv⟩

theorem exists_sameCutoffCompactMap
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (F : X → Model 4 → ℝ) (U : Set (Model 4))
    (hF : ∀ x, nativeLocalFourierSobolev U (F x) 1)
    (psi : Model 4 → ℝ) (hpsi : ContDiff ℝ ∞ psi) (hcpsi : HasCompactSupport psi)
    (hsub : tsupport psi ⊆ U)
    (L : X →L[ℝ] Lp ℂ 2 (volume : Measure (Model 4)))
    (hL : ∀ x, (L x : Model 4 → ℂ) =ᵐ[volume] (fun z => ((psi z * F x z : ℝ) : ℂ)))
    (C : Set (Model 4)) (hC : IsCompact C) (hone : ∀ z ∈ C, psi z = 1) :
    ∃ J : X →L[ℝ] Lp ℂ 2 (nativeCompactSubsetVolume C),
      IsCompactOperator J ∧ ∀ x, (J x : C → ℂ) =ᵐ[nativeCompactSubsetVolume C]
        (fun z => (F x z.val : ℂ)) := by
  have hm (x) := nativeLocalFourierSobolev_cutoff_memLp (hF x) psi hpsi hcpsi hsub
  obtain ⟨R,hR⟩ := exists_sameValueH1Map (fun x z => psi z * F x z) L hL hm
    (fun x => (hF x).2 psi hpsi hcpsi hsub (hm x))
  refine ⟨nativeBesselLocalizedInclusion C hC ∘L R,
    (nativeBesselLocalizedInclusion_isCompact C hC).comp_clm R,?_⟩
  intro x
  have h1 := nativeBesselLocalizedInclusion_ae C hC (R x)
  have h2 := (ae_restrict_iff_subtype hC.measurableSet).mp
    (ae_restrict_of_ae (hL x))
  rw [nativeBesselInclusion_zero_value, hR] at h1
  filter_upwards [h1,h2] with z hz hz'
  exact hz.trans (hz'.trans (by rw [hone z.val z.property,one_mul]))

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (circle0 : Circle) (side : Bool)

abbrev ActualBoundaryMaximalGraph :=
  ↥((nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side) (Nat.cast_pos.mpr hS.metric.1)
    circle0 (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph)

instance : CompleteSpace (ActualBoundaryMaximalGraph S hS circle0 side) :=
  (LinearPMap.adjoint_isClosed (nativeClosedConeHessian_dense_domain _
    (Nat.cast_pos.mpr hS.metric.1) circle0 (S.boundary side).val
    (S.boundary side).property.1 (S.boundary side).property.2)).completeSpace_coe

def actualBoundaryMaximalValueMap :
    ActualBoundaryMaximalGraph S hS circle0 side →L[ℝ]
      H (ASDGeometry.endKnot (K := K) side) (nu : ℝ) :=
  ContinuousLinearMap.fst ℝ _ _ ∘L
    ((nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side) (Nat.cast_pos.mpr hS.metric.1)
      circle0 (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph).subtypeL

variable (anchor : physicalEndOpen S.completion side)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
local instance coverTensorNormedGroup : NormedAddCommGroup
    (ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance coverTensorNormedSpace : NormedSpace ℝ
    (ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

theorem exists_actualBoundaryOrdinaryGraph_localRellich
    (q : ASDGeometry.Complement S.completion) (hqtail : q ∈ actualPhysicalTailSet S side) :
    ∃ Q : Set (Model 4), IsOpen Q ∧ extChartAt (𝓡 4) q q ∈ Q ∧
      Q ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q ∧
      ∀ (chi chiTime : ℝ → ℝ), (∀ t, HasDerivAt chi (chiTime t) t) →
        Continuous chiTime → HasCompactSupport chi → tsupport chi ⊆ Ioi (1 : ℝ) →
        ∀ (index : Fin 1 → Fin 4) (out : Fin ASDDomains.coefficientDimension)
          (C : Set (Model 4)), IsCompact C → C ⊆ Q →
          ∃ J : ActualBoundaryMaximalGraph S hS circle0 side →L[ℝ]
              Lp ℂ 2 (nativeCompactSubsetVolume C),
            IsCompactOperator J ∧ ∀ x,
              (J x : C → ℂ) =ᵐ[nativeCompactSubsetVolume C] (fun z =>
                (tensorCoefficient AdjointModel ASDDomains.coefficientBasis
                  (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor
                    x.val.1 chi) q index out z.val : ℂ)) := by
  obtain ⟨Q,hQ,hqQ,hQQ,hQtail,hgain⟩ :=
    actualMaximalOrdinaryTail_original_coordinates_H1 S hS circle0 side anchor q hqtail
  refine ⟨Q,hQ,hqQ,hQQ,?_⟩
  intro chi chiTime hchi hchiTime hcchi hschi index out C hC hCQ
  have hcont : Continuous chi := continuous_iff_continuousAt.mpr (fun t => (hchi t).continuousAt)
  obtain ⟨psi,hpsi,hc,hsub,hone,_⟩ := nativeCompactCutoff_exists C Q hC hQ hCQ
  obtain ⟨L,hL⟩ := exists_actualBoundaryOrdinaryCutoffL2Map
    S hS circle0 side anchor chi hcont hcchi hschi q index out psi hpsi hc (hsub.trans hQQ)
  exact exists_sameCutoffCompactMap
    (fun x : ActualBoundaryMaximalGraph S hS circle0 side =>
      tensorCoefficient AdjointModel ASDDomains.coefficientBasis
        (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor x.val.1 chi)
        q index out) Q
    (fun x => hgain x.val.1 x.val.2 chi chiTime hchi hchiTime hcchi x.property hschi index out)
    psi hpsi hc hsub (L.comp (actualBoundaryMaximalValueMap S hS circle0 side))
    (fun x => hL x.val.1) C hC hone

theorem exists_actualBoundaryNormalGraph_localRellich
    (s : Completion.Surface disk) (z0 : Model 4)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUcover : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hz0 : z0 ∈ U) :
    ∃ Q : Set (Model 4), IsOpen Q ∧ z0 ∈ Q ∧ Q ⊆ U ∧
      ∀ (chi chiTime : ℝ → ℝ), (∀ t, HasDerivAt chi (chiTime t) t) →
        Continuous chiTime → HasCompactSupport chi → tsupport chi ⊆ Ioi (1 : ℝ) →
        ∀ (R : (ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel) →L[ℝ] ℝ)
          (C : Set (Model 4)), IsCompact C → C ⊆ Q →
          ∃ J : ActualBoundaryMaximalGraph S hS circle0 side →L[ℝ]
              Lp ℂ 2 (nativeCompactSubsetVolume C),
            IsCompactOperator J ∧ ∀ x,
              (J x : C → ℂ) =ᵐ[nativeCompactSubsetVolume C] (fun z =>
                (R (nativeNormalTensorPullback S s
                  (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor
                    x.val.1 chi) z.val) : ℂ)) := by
  obtain ⟨Q,hQ,hzQ,hQU,hgain⟩ :=
    actualMaximalNormalFullCover_tensor_readouts_H1 S hS circle0 side anchor s z0 U hU hUcover hz0
  refine ⟨Q,hQ,hzQ,hQU,?_⟩
  intro chi chiTime hchi hchiTime hcchi hschi R C hC hCQ
  have hcont : Continuous chi := continuous_iff_continuousAt.mpr (fun t => (hchi t).continuousAt)
  obtain ⟨psi,hpsi,hc,hsub,hone,_⟩ := nativeCompactCutoff_exists C Q hC hQ hCQ
  obtain ⟨L,hL⟩ := exists_actualBoundaryNormalCutoffL2Map
    S hS circle0 side anchor chi hcont hcchi hschi s R psi hpsi hc (hsub.trans (hQU.trans hUcover))
  exact exists_sameCutoffCompactMap
    (fun x : ActualBoundaryMaximalGraph S hS circle0 side => fun z =>
      R (nativeNormalTensorPullback S s
        (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor x.val.1 chi) z)) Q
    (fun x => hgain x.val.1 x.val.2 chi chiTime hchi hchiTime hcchi x.property hschi R)
    psi hpsi hc hsub (L.comp (actualBoundaryMaximalValueMap S hS circle0 side))
    (fun x => hL x.val.1) C hC hone

#print axioms exists_sameValueH1Map
#print axioms exists_actualBoundaryOrdinaryGraph_localRellich
#print axioms exists_actualBoundaryNormalGraph_localRellich
end KnotHolonomy.ContractRevision20261030.ActualBoundaryLocalGraphRellich
end
