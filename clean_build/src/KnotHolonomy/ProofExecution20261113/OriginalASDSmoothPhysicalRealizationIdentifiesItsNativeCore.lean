import KnotHolonomy.ProofExecution20261113.OriginalASDNativeRankWeakDerivativeIsUniqueAlmostEverywhere
import KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
import KnotHolonomy.ProofExecution20261113.AdjointHigherCovariantJets

noncomputable section

open Bundle Filter Manifold MeasureTheory
open scoped _root_.Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSmoothPhysicalRealizationIdentifiesItsNativeCore

universe u

open private actual_smooth_step_is_weak unweighted_tensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
open private pointTensorOfReadout pointTensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration

/-- A smooth orbifold tensor that realizes a closed jet class already belongs to
the native finite-norm core and represents that class. -/
theorem the_same_smooth_physical_realization_identifies_the_actual_native_core :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    S.GeometryConditions →
    ∀ (p k : ℕ) (x : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k)
      (T : ASDAdjoint.CovariantTensor S.bundle p),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas p T →
      ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k (fun _ => 1) x T →
      ∃ c : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p k,
        c.val.val = T ∧
        ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p k c = x := by
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let J := S.adjoint
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  intro hGeom p k x T hT hOrb hReal
  let ad := ASDAdjoint.AdjointModel
  let g := S.metricData.metric
  let μ := S.measure
  let A := S.reference.val.val
  let D := S.nativeAdjoint
  let basis := ASDDomains.coefficientBasis
  obtain ⟨W, hRead, _, _⟩ :=
    OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness.the_same_original_closed_adjoint_jets_are_actual_weak_jets
      S hGeom p k x

  let read {r : ℕ} (v : ASDAdjoint.CovariantTensor E r) :=
    CovariantWeakSobolev.weightedTensor ad g basis (fun _ => 1) v
  have hRealRead : read T =ᵐ[μ] (fun q => (x.val.ofLp 0) q) := by
    simpa only [ASDDomains.PhysicalRealization, ASDDomains.zeroJet, one_smul] using hReal
  have hBase : ∀ᵐ q ∂μ, W.val 0 q = T q := by
    filter_upwards [hRealRead] with q hq
    have hSame : read (W.val 0) q = read T q := (hRead 0 q).trans hq.symm
    change CovariantWeakSobolev.weightedTensor ad g basis (fun _ => 1) (W.val 0) q =
      CovariantWeakSobolev.weightedTensor ad g basis (fun _ => 1) T q at hSame
    rw [unweighted_tensor_readout basis g (W.val 0) q, unweighted_tensor_readout basis g T q] at hSame
    have h := congrArg (pointTensorOfReadout E J g q p) hSame
    exact (pointTensor_readout E J g q p (W.val 0 q)).symm.trans
      (h.trans (pointTensor_readout E J g q p (T q)))

  let smooth (j : ℕ) := AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT j
  have hStep (j : Fin k) :
      CovariantWeakSobolev.WeakCovariantDerivative ad g D.val basis
        (smooth j.castSucc.val) (smooth j.succ.val) := by
    change CovariantWeakSobolev.WeakCovariantDerivative ad g D.val basis
      (AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT j.val)
      (AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT (j.val + 1))
    rw [AdjointHigherCovariantJets.smoothJetTensor_succ]
    exact actual_smooth_step_is_weak S _
      (AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D T hT j.val)
  have hJets (j : Fin (k + 1)) : ∀ᵐ q ∂μ, W.val j q = smooth j.val q := by
    induction j using Fin.induction with
    | zero =>
      change ∀ᵐ q ∂μ, W.val 0 q = AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT 0 q
      rw [AdjointHigherCovariantJets.smoothJetTensor_zero]
      exact hBase
    | succ j ih =>
      exact OriginalASDNativeRankWeakDerivativeIsUniqueAlmostEverywhere.the_same_original_native_tensor_has_a_unique_weak_covariant_derivative_almost_everywhere
        S hGeom (CovariantSobolev.tensorRank p j.val)
        (W.val j.castSucc) (smooth j.castSucc.val) (W.val j.succ) (smooth j.succ.val)
        ih (W.property.2.1 j) (hStep j)

  let jet (j : ℕ) := CovariantSobolev.weightedJet ad g D.val basis (fun _ => 1) T j
  have hSmoothRead (j : ℕ) (q : P) : jet j q = read (smooth j) q := by
    unfold jet read smooth CovariantSobolev.weightedJet CovariantWeakSobolev.weightedTensor
    rw [AdjointHigherCovariantJets.smoothJetTensor_full_value E J g A D T hT j q]
  have hAgree (j : Fin (k + 1)) : read (W.val j) =ᵐ[μ] jet j.val := by
    filter_upwards [hJets j] with q hq
    rw [hSmoothRead j.val q]
    simp only [read, CovariantWeakSobolev.weightedTensor, hq]
  have hMem (j : Fin (k + 1)) : MemLp (jet j.val) 2 μ :=
    MemLp.ae_eq (hAgree j) (W.property.2.2 j)
  let c : ASDDomains.OrbifoldCore E J S.atlas g μ A D p k := ⟨⟨T, hT, hMem⟩, hOrb⟩
  refine ⟨c, rfl, Subtype.ext ?_⟩
  change ASDDomains.jetMap E J S.atlas g μ A D p k c = x.val
  apply WithLp.ofLp_injective
  funext j
  apply Lp.ext
  have hc : (fun q => ((ASDDomains.jetMap E J S.atlas g μ A D p k c).ofLp j) q) =ᵐ[μ]
      jet j.val := (hMem j).coeFn_toLp
  filter_upwards [hc, hAgree j] with q hq hEq
  exact hq.trans (hEq.symm.trans (hRead j q))

#print axioms the_same_smooth_physical_realization_identifies_the_actual_native_core

end KnotHolonomy.ProofExecution20261113.OriginalASDSmoothPhysicalRealizationIdentifiesItsNativeCore
