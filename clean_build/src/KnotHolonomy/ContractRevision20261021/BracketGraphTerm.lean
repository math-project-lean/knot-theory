import KnotHolonomy.ContractRevision20261021.BracketLinearMap
import KnotHolonomy.ContractRevision20261021.ASDSetup
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeConjugatedTensor

/-! SOURCE-ONLY E21 DRAFT. The actual ordinary deformation's rough background
term is represented by the same bounded map and the same whole-jet output.
The physical scalar phi multiplies the actual input tensor; pointwise linearity
of the exact coefficient equivalence proves the rescaled identity. This does
not assert a weighted multiplier or Fredholm theorem. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261021.BracketGraphTerm
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021.CompletedBracket
open KnotHolonomy.ContractRevision20261021.BracketLinearMap
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance nativeOriginalBracketGraphTermMeasurable : MeasurableSpace
    (ASDGeometry.Complement S.completion) := borel (ASDGeometry.Complement S.completion)

theorem originalCore_physical_self (p k : ℕ)
    (b : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k) :
    KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k (fun _ => 1)
        (KnotHolonomy.ContractRevision20261021.ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p k b) b.val.val := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have hc := nativeWeightedJet_order_zero S.bundle S.adjoint S.metricData.metric
    S.reference S.nativeAdjoint b.val.val
  filter_upwards [(b.val.property.2 (0 : Fin (k+1))).coeFn_toLp] with q hq
  change KnotHolonomy.ContractRevision20261021.CoreGraphSequence.nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric b.val.val q =
    (1 : ℝ) • ((b.val.property.2 (0 : Fin (k+1))).toLp
      (weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) b.val.val 0)) q
  rw [one_smul]
  exact (congrFun hc q).symm.trans hq.symm

/-- Only the physical representative changes. Every original completed
jet and its norm remain those of the same unscaled element. -/
theorem originalPhysical_rescale (p k : ℕ) (phi : ASDGeometry.Complement S.completion → ℝ)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k)
    (a : ASDAdjoint.CovariantTensor S.bundle p)
    (ha : KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k (fun _ => 1) u a) :
    KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k phi u (fun q => phi q • a q) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  filter_upwards [ha] with q hq
  change KnotHolonomy.ContractRevision20261021.CoreGraphSequence.nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
    (fun q => phi q • a q) q = phi q •
      KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k u q
  change KnotHolonomy.ContractRevision20261021.CoreGraphSequence.nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric a q =
    (1 : ℝ) • KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k u q at hq
  have hscale :
      KnotHolonomy.ContractRevision20261021.CoreGraphSequence.nativeTensorCoefficient
        S.bundle S.adjoint S.metricData.metric (fun x => phi x • a x) q =
      phi q • KnotHolonomy.ContractRevision20261021.CoreGraphSequence.nativeTensorCoefficient
        S.bundle S.adjoint S.metricData.metric a q := by
    exact congrFun
      (KnotHolonomy.ContractRevision20261021.TensorReconstruction.weightedTensor_smul
        ASDAdjoint.AdjointModel S.metricData.metric
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (fun _ => 1) (phi q) a) q
  rw [hscale,hq,one_smul]

theorem originalTensorCommutator_one_eq_mixed
    (a b : ASDAdjoint.CovariantTensor S.bundle 1) :
    nativeTensorCommutator S.bundle a b = nativeMixedCommutatorTensor S.bundle a b := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  funext q
  apply ContinuousMultilinearMap.ext
  intro v
  have hv : v = ![v 0,v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hv,nativeTensorCommutator_apply,nativeMixedCommutatorTensor_apply]
  congr 1
  · congr 1
    funext i
    fin_cases i
    rfl
  · congr 1
    funext i
    fin_cases i
    rfl

theorem originalMixedBracket_scalar_right
    (a b : ASDAdjoint.CovariantTensor S.bundle 1)
    (phi : ASDGeometry.Complement S.completion → ℝ) :
    nativeMixedCommutatorTensor S.bundle a (fun q => phi q • b q) =
      fun q => phi q • nativeMixedCommutatorTensor S.bundle a b q := by
  rw [← originalTensorCommutator_one_eq_mixed,
    ← originalTensorCommutator_one_eq_mixed]
  funext q
  exact congrFun (originalTensorBracket_smul_right S a b (phi q)) q

include hS in
/-- This is the genuine original rough-background term in
`nativeConjugatedFirstTensor`, with one bounded map and one output for
each input. Its rescaled representative is the term in `covariantAction`
after the original phi is multiplied before differentiation. -/
theorem originalBackgroundBracket_nativeTerm :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
      (a : ASDAdjoint.CovariantTensor S.bundle 1),
      KnotHolonomy.ContractRevision20261021.ASDLinearization.RepresentsBackground S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint S.order u a →
      ∃ L : OriginalTensorSobolevModule S 1 S.order →L[ℝ]
          OriginalTensorSobolevModule S 2 (S.order-1),
        (∀ b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference S.nativeAdjoint S.order,
          let v := KnotHolonomy.ContractRevision20261021.ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint 1 S.order b
          KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint 2 (S.order-1) (fun _ => 1) (L v)
              (nativeMixedCommutatorTensor S.bundle a b.val.val) ∧
          KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint 2 (S.order-1) S.weight (L v)
              (nativeMixedCommutatorTensor S.bundle a
                (KnotHolonomy.ContractRevision20261021.ASDLinearization.physicalVariation S.bundle S.adjoint S.atlas S.metricData.metric
                  S.measure S.reference S.nativeAdjoint S.order S.weight b))) ∧
        ∀ v, ‖L v‖ ≤ C*‖u.val‖*‖v‖ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have hm : (S.order-1)+1 = S.order := Nat.sub_add_cancel (by have := hS.order_admissible; omega)
  have hfull := originalCompletedBracket_boundedLinear_right S hS 1 1 (S.order-1)
    (by have := hS.order_admissible; omega)
  let P : ℕ → Prop := fun m =>
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : OriginalTensorSobolevModule S 1 (S.order-1))
        (a : ASDAdjoint.CovariantTensor S.bundle 1),
        KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint 1 (S.order-1) (fun _ => 1) u a →
        ∃ L : OriginalTensorSobolevModule S 1 m →L[ℝ]
            OriginalTensorSobolevModule S 2 (S.order-1),
          (∀ (v : OriginalTensorSobolevModule S 1 m)
            (b : ASDAdjoint.CovariantTensor S.bundle 1),
            KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
              S.measure S.reference.val.val S.nativeAdjoint 1 m (fun _ => 1) v b →
            KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
              S.measure S.reference.val.val S.nativeAdjoint 2 (S.order-1) (fun _ => 1) (L v)
                (nativeTensorCommutator S.bundle a b)) ∧
          ∀ v, ‖L v‖ ≤ C*‖u‖*‖v‖
  have hfull' : P S.order := Eq.mp (congrArg P hm) hfull
  obtain ⟨C,hC,hL⟩ := hfull'
  refine ⟨C,hC,?_⟩
  intro u a ha
  obtain ⟨L,hphysical,hbound⟩ := hL u a ha
  refine ⟨L,?_,hbound⟩
  intro b
  dsimp only
  let v := KnotHolonomy.ContractRevision20261021.ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint 1 S.order b
  have hp := hphysical v b.val.val (originalCore_physical_self S 1 S.order b)
  rw [originalTensorCommutator_one_eq_mixed] at hp
  refine ⟨hp,?_⟩
  change KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint 2 (S.order-1) S.weight (L v)
      (nativeMixedCommutatorTensor S.bundle a (fun q => S.weight q • b.val.val q))
  rw [originalMixedBracket_scalar_right]
  exact originalPhysical_rescale S 2 (S.order-1) S.weight (L v)
    (nativeMixedCommutatorTensor S.bundle a b.val.val) hp

#print axioms originalCore_physical_self
#print axioms originalPhysical_rescale
#print axioms originalTensorCommutator_one_eq_mixed
#print axioms originalMixedBracket_scalar_right
#print axioms originalBackgroundBracket_nativeTerm
end KnotHolonomy.ContractRevision20261021.BracketGraphTerm
