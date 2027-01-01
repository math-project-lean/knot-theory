import KnotHolonomy.ContractRevision20261030.ActualBoundaryGlobalGreen
import KnotHolonomy.ContractRevision20261030.ActualClosedGraphMaximalSymmetry
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.Set

set_option maxHeartbeats 8000000

/-!
Cancel one constructed positive compact time factor in the ACTUAL global
physical Green identity.  This gives symmetry of the original maximal
graph, then equality with the original closed minimal graph.  The original
complete H, original boundary connection and original compact core are
unchanged.  The auxiliary anchor and cutoff are constructed from existing
original objects, so neither is added to the contract assumptions.

No spectral, Fredholm or uniform estimate is asserted here.
SOURCE ONLY until all actual imports and this module have matching
kernel-on verification receipts.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace LinearPMap

namespace KnotHolonomy.ContractRevision20261030.ActualBoundaryNativeSelfAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone SU2HilbertTrace
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.ContractRevision20261029.ActualBoundarySuspensionPhysicalPairing
open KnotHolonomy.ContractRevision20261030.ActualBoundaryPhysicalGreenCurrent
open KnotHolonomy.ContractRevision20261030.ActualBoundaryGlobalGreen
open KnotHolonomy.ContractRevision20261030.ActualClosedGraphMaximalSymmetry

/-- The same numerical radius-one bump as the existing bandBump(-5),
constructed directly from mathlib to avoid importing unrelated weighted
jet bounds.  Its support lies in [2,4], and its square has positive integral. -/
private theorem exists_actualBoundaryGreenTimeCutoff :
    ∃ chi chiTime : ℝ → ℝ, (∀ t, HasDerivAt chi (chiTime t) t) ∧
      Continuous chiTime ∧ HasCompactSupport chi ∧
      tsupport chi ⊆ Ioi (1 : ℝ) ∧ 0 < ∫ t, chi t ^ 2 := by
  let b : ContDiffBump (3 : ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  let chi : ℝ → ℝ := b
  have hs : ContDiff ℝ ∞ chi := b.contDiff
  have hc : HasCompactSupport chi := b.hasCompactSupport
  have hcenter : chi 3 = 1 := by
    exact b.one_of_mem_closedBall (by simp [b])
  refine ⟨chi,deriv chi,fun t => (hs.differentiable (by simp) t).hasDerivAt,
    hs.continuous_deriv (by simp),hc,?_,?_⟩
  · intro t ht
    change t ∈ tsupport b at ht
    rw [ContDiffBump.tsupport_eq,Metric.mem_closedBall,Real.dist_eq] at ht
    change |t-3| ≤ 1 at ht
    have h := (abs_le.mp ht).1
    change 1 < t
    linarith
  · have hcsq : HasCompactSupport (fun t => chi t ^ 2) :=
      hc.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num)
    apply (hs.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
      hcsq (fun t => sq_nonneg (chi t)) (x := 3)
    change chi 3 ^ 2 ≠ 0
    rw [hcenter]
    norm_num

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)

/-- An auxiliary point of the SAME actual physical end; no new choice
of geometry, knot or boundary data is imposed. -/
def actualBoundaryGreenAnchor (side : Bool) : physicalEndOpen S.completion side := by
  let x := KnotHolonomy.Family.KnotComplement.chosenPoint (ASDGeometry.endKnot (K := K) side)
  let t : Completion.PositiveTime := ⟨2,by change (0 : ℝ) < 2; norm_num⟩
  exact ⟨nativeProductEndPoint S.completion side (x,t),⟨(x.val,t),rfl⟩⟩

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

set_option backward.isDefEq.respectTransparency true in
/-- Symmetry for TWO actual original maximal graph pairs, derived from
the actual physical Green theorem, with no maximal-symmetry premise. -/
theorem actualBoundaryMaximalGraph_symmetric
    (circle0 : Circle) (side : Bool)
    (u w v y : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (huw : (u,w) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) circle0
      (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph)
    (hvy : (v,y) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) circle0
      (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph) :
    inner ℝ w v = inner ℝ u y := by
  let anchor := actualBoundaryGreenAnchor S side
  obtain ⟨chi,chiTime,hchi,hchiTime,hcchi,hschi,hpositive⟩ := exists_actualBoundaryGreenTimeCutoff
  have hG := actualBoundaryTwoMaximal_globalGreen S hS circle0 side anchor
    u w v y chi chiTime hchi hchiTime hcchi huw hvy hschi
  have hp := actualBoundarySuspension_physical_pairings S hS circle0 side anchor
    u w v y chi chiTime hchi hchiTime hcchi hschi
  dsimp only [actualBoundaryPhysicalGreenDifference] at hG
  rw [integral_sub hp.1 hp.2.1,hp.2.2.1,hp.2.2.2] at hG
  have hsign : (if side then (1 : ℝ) else -1) ≠ 0 := by cases side <;> norm_num
  exact mul_left_cancel₀ (mul_ne_zero hsign hpositive.ne') (sub_eq_zero.mp hG)

/-- The SAME original closed minimal Hessian is self-adjoint.  The only
inputs are the original S and its original GeometryConditions. -/
theorem actualNativeClosedConeHessian_selfAdjoint (circle0 : Circle) (side : Bool) :
    IsSelfAdjoint (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
      (nu := (nu : ℝ)) (Nat.cast_pos.mpr hS.metric.1) circle0
      (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2) := by
  apply actualClosedOperator_selfAdjoint_of_maximal_pairing
  · exact nativeClosedConeHessian_dense_domain _ _ _ _ _ _
  · exact nativeClosedConeHessian_isClosed _ _ _ _ _ _
  · exact nativeClosedConeHessian_symmetric _ _ _ _ _ _
  · exact actualBoundaryMaximalGraph_symmetric S hS circle0 side

#print axioms actualBoundaryMaximalGraph_symmetric
#print axioms actualNativeClosedConeHessian_selfAdjoint
end KnotHolonomy.ContractRevision20261030.ActualBoundaryNativeSelfAdjoint
end
