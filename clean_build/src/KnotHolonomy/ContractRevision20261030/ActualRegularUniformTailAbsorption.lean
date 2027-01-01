import KnotHolonomy.ContractRevision20261030.ActualRegularUniformPhysicalTailEnergy
import KnotHolonomy.ContractRevision20261030.ActualOriginalCorePhysicalOutput

set_option maxHeartbeats 8000000

/-! Small actual Solution bracket absorption on the original InputCore,
with one geometry epsilon before delta and EVERY admitted Regular phi.
The actual conjugated physical output is kept, and the near-cutoff
derivative remains explicit. The tail position precedes all physical
representatives and core variations of the SAME original Solution.

SOURCE_ONLY pending kernel verification. The near term must subsequently
be controlled using the actual compact middle sublevel C_N, not one moving
unit slab. Original-order global coercivity, physical adjoint/cokernel,
first Fredholm and numerical index are separate remaining obligations.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory Bundle Manifold
open scoped Topology ContDiff Manifold ENNReal InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualRegularUniformTailAbsorption
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open KnotHolonomy.ContractRevision20261020.NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261029.ProductL2SliceHilbert
open KnotHolonomy.ContractRevision20261030
open ActualVariationWeakTime ActualVariationPhysicalTimeForcing ActualRegularUniformPhysicalTailEnergy
open ActualVariationPhysicalRows
open ActualSolutionPhysicalBracketTime ActualOriginalCorePhysicalOutput TimeTailCutoffGeometry

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

theorem actualCoreBracketPhysicalHilbert_withWeight (delta : Bool → ℝ)
    (phi : ASDGeometry.Complement S.completion → ℝ)
    (b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order)
    (a : CovariantTensor S.bundle 1) (z0 : Circle) (side : Bool) :
    actualCoreBracketPhysicalHilbert (withWeight S delta phi) b a z0 side =
      actualCoreBracketPhysicalHilbert S b a z0 side := rfl

include hS in
/-- Specialize only the variation order to the original InputCore. The
same earlier epsilon is retained while the physical source is unfolded
only enough to remove the auxiliary successor-order parameter. -/
theorem exists_actualRegularUniformOriginalCoreTailEnergy (z0 : Circle) :
    ∃ epsilon : ℝ, 0 < epsilon ∧
      ∀ delta : Bool → ℝ, (∀ side, 0 < delta side ∧ delta side < epsilon) →
        ∃ c : Bool → ℝ, (∀ side, 0 < c side) ∧
          ∀ (phi : ASDGeometry.Complement S.completion → ℝ)
            (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
              S.bundle S.atlas (fun _ => True) delta phi)
            (b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
              S.bundle S.adjoint S.atlas S.metricData.metric S.measure
              S.reference S.nativeAdjoint S.order)
            (a : CovariantTensor S.bundle 1) (side : Bool)
            (anchor : physicalEndOpen S.completion side) (R : ℕ),
            c side * (eLpNorm (fun t : Completion.PositiveTime =>
              timeTailCutoff R t.val • actualCoreVariationHilbert S S.order b z0 side t)
              2 nativeEndTailTimeMeasure).toReal ≤
            (eLpNorm (fun t : Completion.PositiveTime =>
              timeTailCutoff R t.val • actualOriginalCorePhysicalForcingHilbert
                (withWeight S delta phi) b a z0 side t)
              2 nativeEndTailTimeMeasure).toReal +
            (eLpNorm (fun t : Completion.PositiveTime =>
              deriv (timeTailCutoff R) t.val • actualCoreVariationHilbert S S.order b z0 side t)
              2 nativeEndTailTimeMeasure).toReal := by
  have horder : S.order-1+1=S.order := Nat.sub_add_cancel
    (le_trans (by norm_num : (1 : ℕ) ≤ 4) hS.order_admissible)
  obtain ⟨epsilon,hepsilon,henergy⟩ := exists_actualRegularUniformCorePhysicalTailEnergy S hS z0
  refine ⟨epsilon,hepsilon,?_⟩
  intro delta hdelta
  obtain ⟨c,hc,hall⟩ := henergy delta hdelta
  refine ⟨c,hc,?_⟩
  intro phi hphi
  let P (m : ℕ)
      (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 m)
      (a : CovariantTensor S.bundle 1) (side : Bool) :=
    productL2Slice (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
      (fun p => actualEndTensorPhysicalRows (withWeight S delta phi)
        (nativeConjugatedFirstTensor S.bundle S.adjoint S.metricData.metric
          S.reference S.nativeAdjoint a b.val.val b.val.property.1 phi) z0 side p -
        actualEndTensorPhysicalRows S (nativeMixedCommutatorTensor S.bundle a b.val.val) z0 side p)
  have hspec := hall phi hphi (S.order-1)
  change ∀ (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (S.order-1+1))
      (a : CovariantTensor S.bundle 1) (side : Bool)
      (anchor : physicalEndOpen S.completion side) (R : ℕ),
      c side * (eLpNorm (fun t : Completion.PositiveTime =>
        timeTailCutoff R t.val • actualCoreVariationHilbert S (S.order-1+1) b z0 side t)
        2 nativeEndTailTimeMeasure).toReal ≤
      (eLpNorm (fun t : Completion.PositiveTime =>
        timeTailCutoff R t.val • P (S.order-1+1) b a side t)
        2 nativeEndTailTimeMeasure).toReal +
      (eLpNorm (fun t : Completion.PositiveTime =>
        deriv (timeTailCutoff R) t.val • actualCoreVariationHilbert S (S.order-1+1) b z0 side t)
        2 nativeEndTailTimeMeasure).toReal at hspec
  rw [horder] at hspec
  exact hspec

include hS in
/-- The actual background bracket has been absorbed, without changing
the physical output or the final weight/profile/representative order. -/
theorem exists_actualRegularUniformSolutionTailEnergy (z0 : Circle) :
    ∃ epsilon : ℝ, 0 < epsilon ∧
      ∀ delta : Bool → ℝ, (∀ side, 0 < delta side ∧ delta side < epsilon) →
        ∃ c : Bool → ℝ, (∀ side, 0 < c side) ∧
          ∀ (phi : ASDGeometry.Complement S.completion → ℝ)
            (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
              S.bundle S.atlas (fun _ => True) delta phi)
            (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S),
            ∃ R : ℕ, ∀ (a : CovariantTensor S.bundle 1),
              KnotHolonomy.ContractRevision20261021.ASDLinearization.RepresentsBackground
                S.bundle S.adjoint S.atlas S.metricData.metric S.measure
                S.reference S.nativeAdjoint S.order u.val a →
              ∀ (b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
                S.bundle S.adjoint S.atlas S.metricData.metric S.measure
                S.reference S.nativeAdjoint S.order) (side : Bool)
                (anchor : physicalEndOpen S.completion side),
                c side * (eLpNorm (fun t : Completion.PositiveTime =>
                  timeTailCutoff R t.val • actualCoreVariationHilbert S S.order b z0 side t)
                  2 nativeEndTailTimeMeasure).toReal ≤
                (eLpNorm (fun t : Completion.PositiveTime =>
                  timeTailCutoff R t.val • actualOriginalCorePhysicalOutputHilbert
                    (withWeight S delta phi) b a z0 side t)
                  2 nativeEndTailTimeMeasure).toReal +
                (eLpNorm (fun t : Completion.PositiveTime =>
                  deriv (timeTailCutoff R) t.val • actualCoreVariationHilbert S S.order b z0 side t)
                  2 nativeEndTailTimeMeasure).toReal := by
  obtain ⟨epsilon,hepsilon,henergy⟩ := exists_actualRegularUniformOriginalCoreTailEnergy S hS z0
  refine ⟨epsilon,hepsilon,?_⟩
  intro delta hdelta
  obtain ⟨c,hc,hbase⟩ := henergy delta hdelta
  refine ⟨(fun side => c side/2),(fun side => div_pos (hc side) (by norm_num)),?_⟩
  intro phi hphi u
  let eta : ℝ := min (c false) (c true)/2
  have heta : 0 < eta := div_pos (lt_min (hc false) (hc true)) (by norm_num)
  have hetaside (side : Bool) : eta ≤ c side/2 := by
    cases side
    · exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    · exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  obtain ⟨R,hsmall⟩ := exists_actualSolutionTailCutoff_bracketTimeL2_small S hS hphi u eta heta z0
  refine ⟨R,?_⟩
  intro a ha b side anchor
  have he := hbase phi hphi b a side anchor R
  have ht := actualOriginalCorePhysicalForcing_tail_norm_le (withWeight S delta phi)
    (actualGeometryConditions_withWeight S hS delta phi) hphi u a ha b z0 side R
  rw [actualCoreBracketPhysicalHilbert_withWeight S delta phi] at ht
  have hb := hsmall a ha b side
  let A : ℝ := (eLpNorm (fun t : Completion.PositiveTime =>
    timeTailCutoff R t.val • actualCoreVariationHilbert S S.order b z0 side t)
    2 nativeEndTailTimeMeasure).toReal
  let P : ℝ := (eLpNorm (fun t : Completion.PositiveTime =>
    timeTailCutoff R t.val • actualOriginalCorePhysicalOutputHilbert
      (withWeight S delta phi) b a z0 side t) 2 nativeEndTailTimeMeasure).toReal
  let N : ℝ := (eLpNorm (fun t : Completion.PositiveTime =>
    deriv (timeTailCutoff R) t.val • actualCoreVariationHilbert S S.order b z0 side t)
    2 nativeEndTailTimeMeasure).toReal
  let B : ℝ := (eLpNorm (fun t : Completion.PositiveTime =>
    timeTailCutoff R t.val • actualCoreBracketPhysicalHilbert S b a z0 side t)
    2 nativeEndTailTimeMeasure).toReal
  let F : ℝ := (eLpNorm (fun t : Completion.PositiveTime =>
    timeTailCutoff R t.val • actualOriginalCorePhysicalForcingHilbert
      (withWeight S delta phi) b a z0 side t) 2 nativeEndTailTimeMeasure).toReal
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hetaA := mul_le_mul_of_nonneg_right (hetaside side) hA
  change c side*A ≤ F+N at he
  change F ≤ P+B at ht
  change B ≤ eta*A at hb
  change (c side/2)*A ≤ P+N
  nlinarith

#print axioms actualCoreBracketPhysicalHilbert_withWeight
#print axioms exists_actualRegularUniformOriginalCoreTailEnergy
#print axioms exists_actualRegularUniformSolutionTailEnergy
end KnotHolonomy.ContractRevision20261030.ActualRegularUniformTailAbsorption
end
