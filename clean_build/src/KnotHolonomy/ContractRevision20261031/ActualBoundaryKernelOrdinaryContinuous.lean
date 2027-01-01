import KnotHolonomy.ContractRevision20261031.ActualBoundaryOrdinaryZeroForcing
import KnotHolonomy.ContractRevision20261031.ActualScalarNormalPlateauPatch
import KnotHolonomy.ContractRevision20261030.ActualBoundaryNativeSelfAdjoint

/-!
The finite k=2 ordinary coupled gain for the SAME whole boundary kernel.
The actual chart/time plateau is chosen before eta; zero forcing and
maximal graph membership are supplied internally. The twelve frozen
readouts have H3 and continuous AE representatives in that same frame.
This covers arbitrary actual tail points, without claiming the normal
atlas covers all of the complement. Only this fixed H3 direction is used.
SOURCE_ONLY until matching native and recursive-axiom receipts pass.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators LinearPMap

namespace KnotHolonomy.ContractRevision20261031.ActualBoundaryKernelOrdinaryContinuous
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeEndParameterGeometry NativeProductEndSmoothOneForm
open NativeFredholm NativeEndTranslation PositiveWeightSupply
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261029
open ActualSupportedEndSuspension ActualSupportedEndSource ActualSignedOrdinaryFiniteFlux
open ActualOrdinaryCoulombCoefficients ActualOrdinaryMaximalL2 ActualMaximalOrdinaryFormalPatch
open ActualOffAxisCoulombLocalGain
open NativeClosedHessianKernelProjection
open KnotHolonomy.ContractRevision20261030.ActualCoulombCoupledLowerGain
open KnotHolonomy.ContractRevision20261030.ActualBoundaryNativeSelfAdjoint
open ActualBoundaryOrdinaryZeroForcing ActualScalarNormalPlateauPatch

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

theorem exists_actualBoundaryKernel_ordinary_continuous
    (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (q : ASDGeometry.Complement S.completion) (hqtail : q ∈ actualPhysicalTailSet S side) :
    ∃ chi chiTime : ℝ → ℝ, ContDiff ℝ ∞ chi ∧ HasCompactSupport chi ∧
      tsupport chi ⊆ Ioi (1 : ℝ) ∧
      (∀ t, HasDerivAt chi (chiTime t) t) ∧ Continuous chiTime ∧
      ∃ Q : Set (Model 4), IsOpen Q ∧ extChartAt (𝓡 4) q q ∈ Q ∧
        Q ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q ∧
        (∀ z ∈ Q, ∃ p : NativeEndProduct K side, 1 < p.2.val ∧
          nativeProductEndPoint S.completion side p = (extChartAt (𝓡 4) q).symm z ∧
          chi p.2.val = 1 ∧ chiTime p.2.val = 0) ∧
        ∀ eta : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ),
          eta ∈ (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
            (Nat.cast_pos.mpr hS.metric.1) circle0 (S.boundary side).val
            (S.boundary side).property.1 (S.boundary side).property.2).ker →
          (∀ (j : Fin 4) (out : Fin ASDDomains.coefficientDimension),
            nativeLocalFourierSobolev Q
              (actualSignedOrdinaryValue S q (extChartAt (𝓡 4) q q) (if side then 1 else -1)
                circle0 side anchor eta chi out j) 3) ∧
          ∃ g : Fin 4 → Fin ASDDomains.coefficientDimension → Model 4 → ℝ,
            (∀ j out, ContinuousOn (g j out) Q) ∧
            ∀ j out, actualSignedOrdinaryValue S q (extChartAt (𝓡 4) q q)
              (if side then 1 else -1) circle0 side anchor eta chi out j
                =ᵐ[volume.restrict Q] g j out := by
  obtain ⟨W,hW,hqW,hWQ,hWtail,hformal⟩ :=
    exists_actualMaximalOrdinaryFormalPatch S hS circle0 side anchor q hqtail
  let z0 := extChartAt (𝓡 4) q q
  let t0 := actualAttachedTime disk q.val
  have htail : ∃ p : NativeEndProduct K side, 1 < p.2.val ∧
      nativeProductEndPoint S.completion side p = q := hqtail
  let p0 : NativeEndProduct K side := Classical.choose htail
  have hp0 : 1 < p0.2.val ∧ nativeProductEndPoint S.completion side p0 = q :=
    Classical.choose_spec htail
  have htimePoint (p : NativeEndProduct K side) :
      actualAttachedTime disk (nativeProductEndPoint S.completion side p).val = p.2.val :=
    actualAttachedTime_openEnd_all disk side (p.1.val,p.2)
  have ht0 : 1 < t0 := by
    change 1 < actualAttachedTime disk q.val
    rw [← hp0.2,htimePoint]
    exact hp0.1
  let chiB := actualLocalTimeBump t0 ht0
  let chi : ℝ → ℝ := chiB
  let chiTime : ℝ → ℝ := deriv chi
  have hchiData := actualLocalTimeBump_data t0 ht0
  have hchi : ∀ t, HasDerivAt chi (chiTime t) t := hchiData.2.2.2.1
  have hct : Continuous chiTime := hchiData.2.2.2.2
  have hc : HasCompactSupport chi := hchiData.2.1
  have hsub : tsupport chi ⊆ Ioi (1 : ℝ) := hchiData.2.2.1
  let time : Model 4 → ℝ := fun z => actualAttachedTime disk ((extChartAt (𝓡 4) q).symm z).val
  have htime : ContinuousOn time W :=
    (actualAttachedTime_continuous disk).comp_continuousOn
      (continuous_subtype_val.comp_continuousOn
        ((continuousOn_extChartAt_symm q).mono (fun z hz => (hWQ hz).1)))
  let U := W ∩ time ⁻¹' Metric.ball t0 chiB.rIn
  have hU : IsOpen U := htime.isOpen_inter_preimage hW Metric.isOpen_ball
  have hzU : z0 ∈ U := by
    refine ⟨hqW,?_⟩
    change actualAttachedTime disk ((extChartAt (𝓡 4) q).symm (extChartAt (𝓡 4) q q)).val ∈
      Metric.ball t0 chiB.rIn
    rw [(extChartAt (𝓡 4) q).left_inv (mem_extChartAt_source q)]
    exact Metric.mem_ball_self chiB.rIn_pos
  have hUc : U ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q := inter_subset_left.trans hWQ
  have hpatch (z : Model 4) (hz : z ∈ U) :
      ∃ p : NativeEndProduct K side, 1 < p.2.val ∧
        nativeProductEndPoint S.completion side p = (extChartAt (𝓡 4) q).symm z ∧
        chi p.2.val = 1 ∧ chiTime p.2.val = 0 := by
    obtain ⟨p,hpt,hbase⟩ := hWtail z hz.1
    have hball : p.2.val ∈ Metric.ball t0 chiB.rIn := by
      rw [← htimePoint p,hbase]
      exact hz.2
    refine ⟨p,hpt,hbase,chiB.one_of_mem_closedBall (Metric.ball_subset_closedBall hball),?_⟩
    change deriv chiB p.2.val = 0
    rw [(chiB.eventuallyEq_one_of_mem_ball hball).deriv_eq]
    exact deriv_const _ _
  obtain ⟨Q,hQ,hzQ,hQU,hgain⟩ := actualOrdinaryCoulomb_local_coupled_lower_gain
    S.completion S.metricData.metric q z0 2 U hU (fun z hz => (hUc hz).1) hzU
  refine ⟨chi,chiTime,hchiData.1,hc,hsub,hchi,hct,Q,hQ,hzQ,hQU.trans hUc,
    (fun z hz => hpatch z (hQU hz)),?_⟩
  intro eta heta
  let c : ℝ := if side then 1 else -1
  have hc2 : c*c=1 := by dsimp only [c]; cases side <;> norm_num
  let f := fun j out => actualSignedOrdinaryValue S q z0 c circle0 side anchor eta chi out j
  let L := actualBoundaryOrdinaryLowerMatrix S q z0
  have hp : (eta,0) ∈ (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
      (Nat.cast_pos.mpr hS.metric.1) circle0 (S.boundary side).val
      (S.boundary side).property.1 (S.boundary side).property.2)†.graph := by
    rw [LinearPMap.isSelfAdjoint_def.mp
      (actualNativeClosedConeHessian_selfAdjoint S hS circle0 side)]
    exact (nativeClosedHessian_mem_kernel_iff _ _ _ _ _ _ _).mp heta
  have hf (j out) : LocallyL2 U (f j out) :=
    (actualSignedOrdinaryCoulomb_value_source_locallyL2 S hS q z0 c hc2 circle0 side anchor
      eta 0 chi chiTime hchi hct hc U hU hUc out).1 j
  have hforce := actualSignedEndOrdinarySourceRows_zero_ae S hS q z0 c circle0 side anchor
    eta chi chiTime U hU hUc (fun z hz => by
      obtain ⟨p,hpt,hbase,hplateau,hderiv⟩ := hpatch z hz
      exact ⟨p,hpt,hbase,hderiv⟩)
  have hflux (r : Fin 4) (out : Fin ASDDomains.coefficientDimension)
      (test : Model 4 → ℝ) (ht : ContDiff ℝ ∞ test) (htc : HasCompactSupport test)
      (hts : tsupport test ⊆ U) :
      (∫ z, coupledLowerSource L (fun _ _ _ => 0) f r out z*test z) =
        -(∑ p : Fin 4 × Fin 4, ∫ z,
          actualCoulombLocalFlux
            (actualOrdinaryCoulombCoefficient S.completion S.metricData.metric q z0)
            (fun j => f j out) r p z * fderiv ℝ test z (actualCoulombFluxDirections p)) := by
    have hh := actualSignedOrdinaryFormal_weak_flux S hS q z0 c hc2 circle0 side anchor
      eta 0 chi chiTime hchi hct hc U hU hUc out r test ht htc hts
      (hformal z0 (hWQ hqW).1 eta 0 chi chiTime hchi hct hc hp hsub r out
        test ht htc (hts.trans inter_subset_left))
    have hF := (ae_restrict_iff' hU.measurableSet).mp (hforce r out)
    calc
      _ = ∫ z, actualSignedOrdinaryCoulombSource S q z0 c circle0 side anchor eta 0
          chi chiTime out r z * test z := by
        apply integral_congr_ae
        filter_upwards [hF] with z hz
        by_cases hzt : z ∈ tsupport test
        · rw [actualSignedOrdinaryCoulombSource_coupled S q z0 c circle0 side anchor
            eta 0 chi chiTime r out z]
          simp only [coupledLowerSource,hz (hts hzt),L,f]
        · rw [image_eq_zero_of_notMem_tsupport hzt]
          simp
      _ = _ := by
        simpa only [Fintype.sum_prod_type,actualCoulombLocalFlux,actualCoulombFluxDirections,f] using hh
  have hh := hgain L (fun _ _ _ => 0) f
    (fun r out j input => (actualBoundaryOrdinaryLowerMatrix_contDiffOn S q z0 r out j input).mono hUc)
    (fun _ _ => nativeLocalFourierSobolev_zero U 2) hf hflux
  have h3 : ∀ (j : Fin 4) (out : Fin ASDDomains.coefficientDimension),
      nativeLocalFourierSobolev Q (f j out) 3 := by
    intro j out
    convert hh j out using 1 <;> norm_num
  refine ⟨h3,?_⟩
  have hrep (j : Fin 4) (out : Fin ASDDomains.coefficientDimension) :=
    nativeLocalFourierSobolev_continuous_representative Q hQ (f j out) 3 (by norm_num) (h3 j out)
  choose g hgc hge using hrep
  exact ⟨g,hgc,hge⟩

#print axioms exists_actualBoundaryKernel_ordinary_continuous
end KnotHolonomy.ContractRevision20261031.ActualBoundaryKernelOrdinaryContinuous
end
