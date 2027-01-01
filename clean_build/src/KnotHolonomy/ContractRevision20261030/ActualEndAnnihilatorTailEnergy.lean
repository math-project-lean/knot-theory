import KnotHolonomy.ContractRevision20261030.ActualEndAnnihilatorHilbertTime
import KnotHolonomy.ContractRevision20261030.PositiveTimeTransposeCutoff
import KnotHolonomy.ContractRevision20261030.ActualBoundaryTransposeTimeEnergy

set_option maxHeartbeats 8000000

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The original compact-core annihilator supplies the SAME shifted closed
boundary graph tests after one compact time localization.  The physical
end sign is sigma, the graph shift is sigma*delta, and the transpose
coefficient is -sigma.  Its sole forcing is chi' times the same target
readout.  No rough time derivative or boundary-operator value is an input.

The geometry epsilon is selected before delta, every approved Regular
profile, D0 and y.  The positive c(delta) is selected before the profile.
This is only the needed compact-cutoff energy caller, not Fredholmness,
finite cokernel, a high-order range lift, or a numerical index formula.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Bundle Manifold
open scoped Topology ContDiff Manifold InnerProductSpace ENNReal

namespace KnotHolonomy.ContractRevision20261030.ActualEndAnnihilatorTailEnergy
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open KnotHolonomy.ContractRevision20261020
open NativeFredholm NativeEndParameterGeometry NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261030
open ActualOriginalLowerClosure ActualRegularBackgroundDifference ActualReferenceCorePhysicalPairing
open ActualEndAnnihilatorHilbertTime ActualElectricCutoffTime PositiveTimeTransposeCutoff
open ClosedGraphSmallShift ActualBoundaryTransposeTimeEnergy ActualRegularUniformPhysicalTailEnergy

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

section Cutoff
variable {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas (fun _ => True) delta S.weight)

include hS hphi in
/-- The actual original-core annihilator yields the separated tests on
the SAME shifted closed boundary graph.  Only chi' U appears on the right. -/
theorem actualEndAnnihilator_cutoff_weak
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hD0 : actualGraphRealizes S (fun _ => 0) D0)
    (y : actualAuxiliaryTarget S) (hy : actualReferenceCoreOutputAnnihilator S D0 y)
    (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (chi : ℝ → ℝ) (hchi : ContDiff ℝ ∞ chi) (hc : HasCompactSupport chi)
    (hTail : tsupport chi ⊆ Ioi (1 : ℝ))
    (v w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (hvw : (v,w) ∈ actualBoundaryShiftedGraph S hS z0 side
      ((if side then (1 : ℝ) else -1) * delta side))
    (theta : ℝ → ℝ) (htheta : ContDiff ℝ ∞ theta) (hct : HasCompactSupport theta) :
    let U := actualAuxiliaryTargetEndTime S z0 side anchor y;
    let sigma : ℝ := if side then 1 else -1;
    -(∫ t, deriv theta t * inner ℝ (originalTimeCutoff chi U t) v) +
      (-sigma) * (∫ t, theta t * inner ℝ (originalTimeCutoff chi U t) w) =
        ∫ t, theta t * inner ℝ (originalTimeCutoff (deriv chi) U t) v := by
  let Kn := ASDGeometry.endKnot (K := K) side
  let E := H Kn (nu : ℝ)
  let U := actualAuxiliaryTargetEndTime S z0 side anchor y
  let sigma : ℝ := if side then 1 else -1
  let shift := sigma * delta side
  let C : Set (E × E) := Set.range
    (nativeCompactCoreGraphMap Kn (Nat.cast_pos.mpr hS.metric.1) z0
      (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)
  have hU : MemLp U 2 nativeEndTailTimeMeasure :=
    actualAuxiliaryTargetEndTime_memLp S hS z0 side anchor y
  have hclosure : (v,w+shift • v) ∈ closure C := by
    change (v,w+shift • v) ∈ closure (Set.range
      (nativeCompactCoreGraphMap Kn (Nat.cast_pos.mpr hS.metric.1) z0
        (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2))
    rw [nativeCompactCoreGraphMap_range]
    change (v,w+shift • v) ∈ closedCompactHessianGraph Kn
      (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
      (S.boundary side).property.1 (S.boundary side).property.2
    rw [←nativeClosedConeHessian_graph_coe]
    exact hvw
  have hcore : ∀ a b : E, (a,b) ∈ C →
      ∀ test : ℝ → ℝ, ContDiff ℝ ∞ test → HasCompactSupport test →
        tsupport test ⊆ Ioi (1 : ℝ) →
        -(∫ t, deriv test t.val * inner ℝ (U t) a ∂nativeEndTailTimeMeasure) +
          (-sigma) * (∫ t, test t.val * inner ℝ (U t) (b-shift • a)
            ∂nativeEndTailTimeMeasure) = 0 := by
    intro a b hab test ht htc hts
    obtain ⟨u,hu⟩ := hab
    have ha : nativeCompactCoreValueMap Kn (Nat.cast_pos.mpr hS.metric.1) z0 u = a :=
      congrArg Prod.fst hu
    have hb : nativeCompactCoreHessianMap Kn (Nat.cast_pos.mpr hS.metric.1) z0
        (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2 u = b :=
      congrArg Prod.snd hu
    have he := (actualNativeCompactEnd_annihilator_time_integral
      S hS hphi D0 hD0 y hy z0 side anchor u test ht htc hts).2.2
    change (∫ t, deriv test t.val * inner ℝ (U t)
        (nativeCompactCoreValueMap Kn (Nat.cast_pos.mpr hS.metric.1) z0 u)
          ∂nativeEndTailTimeMeasure) +
      sigma * (∫ t, test t.val * inner ℝ (U t)
        (nativeCompactCoreHessianMap Kn (Nat.cast_pos.mpr hS.metric.1) z0
          (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2 u -
            shift • nativeCompactCoreValueMap Kn (Nat.cast_pos.mpr hS.metric.1) z0 u)
          ∂nativeEndTailTimeMeasure) = 0 at he
    rw [ha,hb] at he
    linarith only [he]
  have h := originalTimeCutoff_transpose_graph_closure C U hU (-sigma) shift hcore
    chi hchi hc hTail v (w+shift • v) hclosure theta htheta hct
  simpa only [add_sub_cancel_right] using h
end Cutoff

include hS in
/-- The actual geometry epsilon precedes both end rates and all Regular
profiles.  c(delta) precedes phi, D0, y and every compact time cutoff. -/
theorem exists_actualEndAnnihilatorCutoffEnergy (z0 : Circle) :
    ∃ epsilon : ℝ, 0 < epsilon ∧
      ∀ delta : Bool → ℝ, (∀ side, 0 < delta side ∧ delta side < epsilon) →
        ∃ c : Bool → ℝ, (∀ side, 0 < c side) ∧
          ∀ (phi : ASDGeometry.Complement S.completion → ℝ)
            (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
              S.bundle S.atlas (fun _ => True) delta phi)
            (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S),
            actualGraphRealizes (withWeight S delta phi) (fun _ => 0) D0 →
            ∀ (y : actualAuxiliaryTarget S),
              actualReferenceCoreOutputAnnihilator (withWeight S delta phi) D0 y →
              ∀ (side : Bool) (anchor : physicalEndOpen S.completion side)
                (chi : ℝ → ℝ), ContDiff ℝ ∞ chi → HasCompactSupport chi →
                tsupport chi ⊆ Ioi (1 : ℝ) →
                c side * (eLpNorm (originalTimeCutoff chi
                  (actualAuxiliaryTargetEndTime S z0 side anchor y)) 2 volume).toReal ≤
                  (eLpNorm (originalTimeCutoff (deriv chi)
                    (actualAuxiliaryTargetEndTime S z0 side anchor y)) 2 volume).toReal := by
  obtain ⟨epsilon,hepsilon,hwindow⟩ := exists_actualBoundaryTransposeGapEnergy S hS z0
  refine ⟨epsilon,hepsilon,?_⟩
  intro delta hdelta
  obtain ⟨c,hc,henergy⟩ := hwindow delta hdelta
  refine ⟨c,hc,?_⟩
  intro phi hphi D0 hD0 y hy side anchor chi hchi hcompact hTail
  let sigma : ℝ := if side then 1 else -1
  have hsigma : |sigma| = 1 := by cases side <;> norm_num [sigma]
  have hshift : |sigma * delta side| = delta side := by
    rw [abs_mul,hsigma,one_mul,abs_of_pos (hdelta side).1]
  have htranspose : |-sigma| = 1 := by rw [abs_neg,hsigma]
  let U := actualAuxiliaryTargetEndTime S z0 side anchor y
  have hU : MemLp U 2 nativeEndTailTimeMeasure :=
    actualAuxiliaryTargetEndTime_memLp S hS z0 side anchor y
  have hUC := (originalTimeCutoff_memLp_norm chi hchi.continuous hcompact hTail U hU).1
  have hFC := (originalTimeCutoff_memLp_norm (deriv chi)
    (hchi.continuous_deriv (by simp)) hcompact.deriv
    (tsupport_deriv_subset.trans hTail) U hU).1
  apply henergy side (sigma * delta side) (-sigma) hshift htranspose
    (originalTimeCutoff chi U) (originalTimeCutoff (deriv chi) U) hUC hFC
    (originalTimeCutoff_hasCompactSupport chi U hcompact)
    (originalTimeCutoff_hasCompactSupport (deriv chi) U hcompact.deriv)
  intro v w hvw theta htheta hct
  exact actualEndAnnihilator_cutoff_weak (withWeight S delta phi)
    (actualGeometryConditions_withWeight S hS delta phi) hphi D0 hD0 y hy
    z0 side anchor chi hchi hcompact hTail v w hvw theta htheta hct

#print axioms actualEndAnnihilator_cutoff_weak
#print axioms exists_actualEndAnnihilatorCutoffEnergy
end KnotHolonomy.ContractRevision20261030.ActualEndAnnihilatorTailEnergy
end
