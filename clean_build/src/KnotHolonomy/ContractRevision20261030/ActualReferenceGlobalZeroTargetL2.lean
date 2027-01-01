import KnotHolonomy.ContractRevision20261030.ActualReferenceZeroTargetL2

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The verified exhaustive original two-end cover is reused with the
stronger SAME target zero-jet estimate. This gives global physical H0
control by the literal auxiliary L2 output and the original C4 zero-jet
restriction. It is not an H1 estimate and does not close base Fredholm.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory Bundle Manifold
open scoped Topology ContDiff Manifold ENNReal InnerProductSpace BigOperators

namespace KnotHolonomy.ContractRevision20261030.ActualReferenceGlobalZeroTargetL2
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeEndTranslation NativeEndParameterGeometry
open NativeProductEndSmoothOneForm PositiveWeightSupply
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261029.ActualPhysicalJetRestriction
open KnotHolonomy.ContractRevision20261030
open ActualVariationWeakTime ActualRegularBackgroundDifference ActualBackgroundBracketInterior
open ActualReferenceGraphTailL2 ActualReferenceGlobalZeroJetL2 ActualReferenceZeroTargetL2
open TimeTailCutoffGeometry

private theorem zeroTarget_global_arithmetic (A B D M : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hM : 0 ≤ M) :
    M+A*(2*D+B*M) ≤ (1+(2+B)*A)*(D+M) := by
  nlinarith [mul_nonneg hA hM,mul_nonneg (mul_nonneg hA hB) hD]

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

/-- Same core zero Lp class, before taking an auxiliary closure. -/
theorem actualReferenceCore_global_zeroJet_norm (b : actualReferenceCore S) :
    ‖(actualBracketCoreElement S 1 S.order b).val 0‖ =
      (eLpNorm (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric b.val.val)
        2 S.measure).toReal := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  have h : ((actualBracketCoreElement S 1 S.order b).val 0 :
      ASDGeometry.Complement S.completion → _) =ᵐ[S.measure]
      KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
        AdjointModel S.metricData.metric S.nativeAdjoint.val coefficientBasis
        (fun _ => 1) b.val.val 0 :=
    (b.val.property.2 (0 : Fin (S.order+1))).coeFn_toLp
  have he : ((actualBracketCoreElement S 1 S.order b).val 0 :
      ASDGeometry.Complement S.completion → _) =ᵐ[S.measure]
      nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric b.val.val := by
    simpa only [nativeWeightedJet_order_zero] using h
  rw [Lp.norm_def,eLpNorm_congr_ae he]

include hS in
/-- Original global zero-jet estimate for every realization of the same
reference graph, with the actual zero-jet target norm. C(delta) is fixed
before every Regular profile and every reference realization. -/
theorem exists_actualRegularUniformReferenceGlobalZeroTargetL2 (z0 : Circle) :
    ∃ epsilon : ℝ, 0 < epsilon ∧
      ∀ delta : Bool → ℝ, (∀ side, 0 < delta side ∧ delta side < epsilon) →
        ∃ C : ℝ, 0 < C ∧
          ∀ (phi : ASDGeometry.Complement S.completion → ℝ)
            (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
              S.bundle S.atlas (fun _ => True) delta phi)
            (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S),
            actualGraphRealizes (withWeight S delta phi) (fun _ => 0) D0 →
              ∀ b : actualReferenceCore S,
                (eLpNorm (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric b.val.val)
                  2 S.measure).toReal ≤
                C*(actualReferenceTargetZeroJetNorm S (D0 (actualBracketCoreElement S 1 S.order b))+
                  ‖actualPhysicalJetRestrict S 1 S.order 0 (actualBracketInterior S 4)
                    (actualBracketCoreElement S 1 S.order b)‖) := by
  classical
  obtain ⟨epsilon,B,hepsilon,hB,htail⟩ :=
    exists_actualRegularUniformReferenceZeroTargetTailL2 S hS z0
  refine ⟨epsilon,hepsilon,?_⟩
  intro delta hdelta
  obtain ⟨c,hc,hprofiles⟩ := htail delta hdelta
  let A : ℝ := ∑ side : Bool, (c side)⁻¹
  have hA : 0 ≤ A := Finset.sum_nonneg (fun side _ => inv_nonneg.mpr (hc side).le)
  refine ⟨1+(2+B)*A,by positivity,?_⟩
  intro phi hphi D0 hD0 b
  have henergy := hprofiles phi hphi D0 hD0
  let D : ℝ := actualReferenceTargetZeroJetNorm S (D0 (actualBracketCoreElement S 1 S.order b))
  let M : ℝ := lpNorm
    (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric b.val.val) 2
    (S.measure.restrict (actualBracketInterior S 4))
  let F : Bool → ℝ := fun side => lpNorm (actualReferenceFarScalar S b) 2
    (S.measure.restrict (actualReferenceEndTail S side))
  have hD : 0 ≤ D := norm_nonneg _
  have hM : 0 ≤ M := lpNorm_nonneg
  have hside (side : Bool) : F side ≤ (2*D+B*M)/(c side) := by
    by_cases hnonempty : (actualReferenceEndTail S side).Nonempty
    · obtain ⟨q,p,hp,rfl⟩ := hnonempty
      let anchor : physicalEndOpen S.completion side :=
        ⟨nativeProductEndPoint S.completion side p,by
          change ASDGeometry.openEndMap (d := d) side (p.1.val,p.2) ∈
            range (ASDGeometry.openEndMap (d := d) side)
          exact ⟨(p.1.val,p.2),rfl⟩⟩
      have h := henergy b side anchor
      have hn := actualReference_far_end_norm_eq_time S hS b z0 side
      have hcf : c side*F side ≤ 2*D+B*M := by
        change c side*lpNorm (actualReferenceFarScalar S b) 2
          (S.measure.restrict (actualReferenceEndTail S side)) ≤ _
        rw [hn]
        exact h
      apply (le_div_iff₀ (hc side)).mpr
      exact (mul_comm (F side) (c side)).trans_le hcf
    · have hempty : actualReferenceEndTail S side = ∅ := Set.not_nonempty_iff_eq_empty.mp hnonempty
      have hz : F side = 0 := by
        simp only [F,hempty,Measure.restrict_empty,lpNorm_measure_zero]
      rw [hz]
      exact div_nonneg (add_nonneg (mul_nonneg (by norm_num) hD) (mul_nonneg hB hM))
        (hc side).le
  have hsum : (∑ side : Bool, F side) ≤ A*(2*D+B*M) := by
    calc
      _ ≤ ∑ side : Bool, (2*D+B*M)/(c side) := Finset.sum_le_sum (fun side _ => hside side)
      _ = (2*D+B*M)*A := by simp only [A,div_eq_mul_inv,Finset.mul_sum]
      _ = _ := mul_comm _ _
  have hcover := actualReference_global_zeroJet_cover_bound S b
  have hglobal : lpNorm
      (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric b.val.val) 2 S.measure ≤
      (1+(2+B)*A)*(D+M) := by
    exact (hcover.trans (add_le_add le_rfl hsum)).trans
      (zeroTarget_global_arithmetic A B D M hA hB hD hM)
  rw [actualReference_middle_zeroJet_norm S b]
  exact hglobal

#print axioms actualReferenceCore_global_zeroJet_norm
#print axioms exists_actualRegularUniformReferenceGlobalZeroTargetL2
end KnotHolonomy.ContractRevision20261030.ActualReferenceGlobalZeroTargetL2
end
