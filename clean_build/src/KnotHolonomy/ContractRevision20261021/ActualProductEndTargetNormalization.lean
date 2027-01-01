import KnotHolonomy.ContractRevision20261021.ActualProductEndTrace
import KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
import KnotHolonomy.ContractRevision20261020.NativeProductEndAdjointFrame

/-!
Same actual scalar/self-dual target, same original boundary RealForm, and
literal ordered tensor Hilbert-Schmidt normalization. The electric readout
has factor 2, not an assumed exterior-norm convention. The actual orientation
sign is retained. These are pointwise physical-fiber statements; measurable
rough readout, product measure, onto inverse, completed-space maps and full
operator conjugacy remain separate obligations. DRAFT, not native validated.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261021.ActualProductEndTargetNormalization
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open SU2HilbertTrace SU2OneForm
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261020
open NativeProductEndTangentBasis NativeProductEndAdjointFrame NativeMetricCoordinates
open NativeCovariantCalculus

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (nu : ℕ) (z₀ : Circle) (side : Bool) (p : UnitS3 × Completion.PositiveTime)
  (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
  (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G nu D)
  (ht : 1 < p.2.val)

/-- This is the sign of the actual original orientation evaluated on the
actual product frame, with no choice that makes either end positive. -/
theorem actualProductEndOrientationSign_abs :
    |actualProductEndOrientationSign G nu z₀ side p hp| = 1 := by
  unfold actualProductEndOrientationSign nativeScalarOrientationSign
  split <;> norm_num

include hD ht in
/-- All sixteen ordered tensor entries of this same self-dual form equal
four times its three actual electric entries. -/
theorem actualSelfDual_productEnd_ordered_norm_sq
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : TangentSpace (𝓡 4) (ASDGeometry.endPoint G side p hp) [⋀^Fin 2]→L[ℝ] W)
    (hF : ASDGeometry.hodgeAt G D.metric (ASDGeometry.endPoint G side p hp) F = F) :
    (∑ i : Fin 4, ∑ j : Fin 4,
      ‖F ![actualProductEndFrame G nu z₀ side p hp i,
        actualProductEndFrame G nu z₀ side p hp j]‖^2) =
      4 * ∑ i : Fin 3,
        ‖F ![actualProductEndFrame G nu z₀ side p hp 0,
          actualProductEndFrame G nu z₀ side p hp i.succ]‖^2 := by
  let e := actualProductEndFrame G nu z₀ side p hp
  have hh := actualHodgeAt_productEndFrame G nu z₀ side p hp D hD ht F
  rw [hF] at hh
  have hcoef (k : Fin 6) :
      ‖actualTwoFormFrameCoefficient F e k‖^2 =
        ‖actualTwoFormFrameCoefficient F e (ASDGeometry.complementaryPair k)‖^2 := by
    have hk := congrArg (fun f : Fin 6 → W => ‖f k‖^2) hh
    simpa only [norm_smul, Real.norm_eq_abs,
      actualProductEndOrientationSign_abs, one_mul] using hk
  have h3 : ‖F ![e 2,e 3]‖^2 = ‖F ![e 0,e 1]‖^2 := by
    simpa only [actualTwoFormFrameCoefficient, ASDGeometry.complementaryPair,
      ASDGeometry.pairFirst, ASDGeometry.pairSecond, Matrix.cons_val] using hcoef 3
  have h4 : ‖F ![e 3,e 1]‖^2 = ‖F ![e 0,e 2]‖^2 := by
    simpa only [actualTwoFormFrameCoefficient, ASDGeometry.complementaryPair,
      ASDGeometry.pairFirst, ASDGeometry.pairSecond, Matrix.cons_val] using hcoef 4
  have h5 : ‖F ![e 1,e 2]‖^2 = ‖F ![e 0,e 3]‖^2 := by
    simpa only [actualTwoFormFrameCoefficient, ASDGeometry.complementaryPair,
      ASDGeometry.pairFirst, ASDGeometry.pairSecond, Matrix.cons_val] using hcoef 5
  change (∑ i : Fin 4, ∑ j : Fin 4, ‖F ![e i,e j]‖^2) =
    4 * ∑ i : Fin 3, ‖F ![e 0,e i.succ]‖^2
  rw [actualTwoForm_ordered_norm_sq]
  simp [Fin.sum_univ_succ, actualTwoFormFrameCoefficient, ASDGeometry.pairFirst,
    ASDGeometry.pairSecond, h3, h4, h5]
  ring

universe u
variable (E : FramedSU2Bundle.{u} d G)

/-- The target readout uses the same physical scalar and the same electric
entries of the same actual two-form, in the original HilbertSU2 model. -/
def actualProductEndTargetCoordinates
    (r0 : Fiber E (ASDGeometry.endPoint G side p hp))
    (F : TangentSpace (𝓡 4) (ASDGeometry.endPoint G side p hp) [⋀^Fin 2]→L[ℝ]
      Fiber E (ASDGeometry.endPoint G side p hp)) : RealForm :=
  WithLp.toLp 2 (Fin.cases
    (nativeProductEndHilbertFrame E side p hp r0)
    (fun i => nativeProductEndHilbertFrame E side p hp
      ((2 : ℝ) • F ![actualProductEndFrame G nu z₀ side p hp 0,
        actualProductEndFrame G nu z₀ side p hp i.succ])))

/-- This same physical readout is real-linear; no independent target witness
or replacement three-dimensional operator is selected. -/
def actualProductEndTargetCoordinatesLinear :
    (Fiber E (ASDGeometry.endPoint G side p hp) ×
      (TangentSpace (𝓡 4) (ASDGeometry.endPoint G side p hp) [⋀^Fin 2]→L[ℝ]
        Fiber E (ASDGeometry.endPoint G side p hp))) →ₗ[ℝ] RealForm where
  toFun a := actualProductEndTargetCoordinates G nu z₀ side p hp E a.1 a.2
  map_add' a b := by
    apply PiLp.ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [actualProductEndTargetCoordinates]
    · simp [actualProductEndTargetCoordinates, smul_add, map_add]
  map_smul' c a := by
    apply PiLp.ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [actualProductEndTargetCoordinates]
    · simp [actualProductEndTargetCoordinates, smul_smul, mul_comm]

include hD ht in
/-- Exact pointwise target norm in the original boundary coefficient carrier.
This is not yet a global Lp or higher-Sobolev isometry. -/
theorem actualProductEndTargetCoordinates_norm_sq
    (r0 : Fiber E (ASDGeometry.endPoint G side p hp))
    (F : TangentSpace (𝓡 4) (ASDGeometry.endPoint G side p hp) [⋀^Fin 2]→L[ℝ]
      Fiber E (ASDGeometry.endPoint G side p hp))
    (hF : ASDGeometry.hodgeAt G D.metric (ASDGeometry.endPoint G side p hp) F = F) :
    ‖actualProductEndTargetCoordinates G nu z₀ side p hp E r0 F‖^2 =
      ‖r0‖^2 + ∑ i : Fin 4, ∑ j : Fin 4,
        ‖F ![actualProductEndFrame G nu z₀ side p hp i,
          actualProductEndFrame G nu z₀ side p hp j]‖^2 := by
  rw [actualSelfDual_productEnd_ordered_norm_sq G nu z₀ side p hp D hD ht F hF]
  have hn :
      ‖actualProductEndTargetCoordinates G nu z₀ side p hp E r0 F‖^2 =
        ∑ i : Fin 4,
          ‖actualProductEndTargetCoordinates G nu z₀ side p hp E r0 F i‖^2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp only [real_inner_self_eq_norm_sq]
  rw [hn, Fin.sum_univ_succ]
  simp only [actualProductEndTargetCoordinates, PiLp.toLp_apply,
    Fin.cases_zero, Fin.cases_succ, LinearIsometryEquiv.norm_map, norm_smul]
  norm_num only [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

variable {omega : ℝ} (S : ASDSetup.Raw.{u} d nu omega)

/-- The same two-form's revised scalar tensor norm is the ordered norm in
the actual product frame. Only pointwise norm equality is transported. -/
theorem actualTwoForm_revised_norm_sq_productEnd
    (hS : S.GeometryConditions) (F : ASDClosedGraph.TwoForm S.bundle)
    (z₀ : Circle) (side : Bool) (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (ht : 1 < p.2.val) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1)
      (fun q => (F q).toContinuousMultilinearMap)
      (ASDGeometry.endPoint S.completion side p hp)‖^2 =
      ∑ i : Fin 4, ∑ j : Fin 4,
        ‖F (ASDGeometry.endPoint S.completion side p hp)
          ![actualProductEndFrame S.completion nu z₀ side p hp i,
            actualProductEndFrame S.completion nu z₀ side p hp j]‖^2 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  rw [KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor_norm_eq_original]
  have he := actualWeightedTwoTensor_norm_sq_in_basis S.metricData.metric
    AdjointModel ASDDomains.coefficientBasis
    (fun q => (F q).toContinuousMultilinearMap)
    (ASDGeometry.endPoint S.completion side p hp)
    (actualProductEndTangentBasis S.completion nu z₀ side p hp
      S.metricData hS.metric ht)
  rw [actualProductEndTangentBasis_gram, inv_one] at he
  calc
    _ = ∑ j : Fin 4, ∑ i : Fin 4,
        ‖F (ASDGeometry.endPoint S.completion side p hp)
          ![actualProductEndFrame S.completion nu z₀ side p hp i,
            actualProductEndFrame S.completion nu z₀ side p hp j]‖^2 := by
      rw [he]
      simp [actualProductEndTangentBasis_apply, Matrix.one_apply,
        real_inner_self_eq_norm_sq]
    _ = _ := Finset.sum_comm

#print axioms actualProductEndOrientationSign_abs
#print axioms actualSelfDual_productEnd_ordered_norm_sq
#print axioms actualProductEndTargetCoordinatesLinear
#print axioms actualProductEndTargetCoordinates_norm_sq
#print axioms actualTwoForm_revised_norm_sq_productEnd

end KnotHolonomy.ContractRevision20261021.ActualProductEndTargetNormalization
