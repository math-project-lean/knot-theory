import KnotHolonomy.ContractRevision20261029.ActualSignedOrdinaryFiniteFlux

/-! The original maximal boundary graph itself gives ordinary local H1.
The chart neighborhood is chosen from the actual geometry before every
maximal pair, time cutoff and coefficient component. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace LinearPMap

namespace KnotHolonomy.ContractRevision20261029.ActualMaximalOrdinaryLocalH1
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFredholm NativeEndParameterGeometry NativeFourierRegularity
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryCoulombCoefficients ActualSignedOrdinaryFiniteFlux ActualMaximalOrdinaryFormalPatch
open ActualOffAxisCoulombLocalGain ActualSupportedEndSuspension

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

theorem actualMaximalOrdinaryTail_local_H1
    (q : ASDGeometry.Complement S.completion) (hqtail : q ∈ actualPhysicalTailSet S side) :
    ∃ Q : Set (Model 4), IsOpen Q ∧ extChartAt (𝓡 4) q q ∈ Q ∧
      Q ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q ∧
      (∀ z ∈ Q, (extChartAt (𝓡 4) q).symm z ∈ actualPhysicalTailSet S side) ∧
      ∀ (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ),
        (∀ t, HasDerivAt chi (chiTime t) t) → Continuous chiTime → HasCompactSupport chi →
        (u,w) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) circle0
          (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph →
        tsupport chi ⊆ Ioi (1 : ℝ) →
        ∀ (out : Fin ASDDomains.coefficientDimension) (j : Fin 4),
          nativeLocalFourierSobolev Q
            (actualSignedOrdinaryValue S q (extChartAt (𝓡 4) q q) (if side then 1 else -1)
              circle0 side anchor u chi out j) 1 := by
  obtain ⟨U,hU,hqU,hUQ,hUtail,hformal⟩ :=
    exists_actualMaximalOrdinaryFormalPatch S hS circle0 side anchor q hqtail
  have htarget : U ⊆ (extChartAt (𝓡 4) q).target := fun _ hz => (hUQ hz).1
  obtain ⟨Q,hQ,hqQ,hQU,hgain⟩ := actualOrdinaryCoulomb_local_gain_one
    S.completion S.metricData.metric q (extChartAt (𝓡 4) q q) U hU htarget hqU
  refine ⟨Q,hQ,hqQ,hQU.trans hUQ,(fun z hz => hUtail z (hQU hz)),?_⟩
  intro u w chi chiTime hchi hchiTime hcompact huw hschi out j
  have hc : (if side then (1 : ℝ) else -1) * (if side then (1 : ℝ) else -1) = 1 := by
    cases side <;> norm_num
  have hd := actualSignedOrdinaryCoulomb_value_source_locallyL2 S hS q (extChartAt (𝓡 4) q q)
    _ hc circle0 side anchor u w chi chiTime hchi hchiTime hcompact U hU hUQ out
  apply hgain _ _ hd.1 hd.2 ?_ j
  intro r psi hpsi hpc hps
  have h := actualSignedOrdinaryFormal_weak_flux S hS q (extChartAt (𝓡 4) q q)
    _ hc circle0 side anchor u w chi chiTime hchi hchiTime hcompact U hU hUQ out r psi hpsi hpc hps
    (hformal (extChartAt (𝓡 4) q q) (htarget hqU) u w chi chiTime hchi hchiTime hcompact huw hschi
      r out psi hpsi hpc hps)
  simpa only [Fintype.sum_prod_type,actualCoulombLocalFlux,actualCoulombFluxDirections] using h

#print axioms actualMaximalOrdinaryTail_local_H1
end KnotHolonomy.ContractRevision20261029.ActualMaximalOrdinaryLocalH1
end
