import KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinaryRestrictedEnergy
import KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinarySmoothWeak

/-!
SOURCE_ONLY. No elaboration, kernel build or recursive axiom audit.

The original fixed ordinary frame is applied only as a finite constant
matrix to the SAME translated smooth one-form. The scalar H0 restricted
energy supplier and its original physical realization are reused. This
supplies the value part of the actual local weak carrier without any
higher jet of the pair or a repeated global norm.

The finite constant follows the fixed side/anchor/chart/Q/frame and
precedes every shift, original H0 element and smooth representative.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal Matrix

namespace KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinarySmoothValueEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.FullContracts20261013.CovariantSobolev (SmoothTensor)
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev (chartDomain)
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFourierRegularity NativeMetricCoordinates
open PositiveWeightSupply NativeEndReferenceCalculus
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261030
open ActualTranslatedOrdinaryTensorReadout ActualRegularTranslatedOrdinaryLog ActualOrdinaryEndGeometry
open ActualTranslatedOrdinaryRestrictedEnergy ActualTranslatedOrdinarySmoothWeak

private def fixedMatrixRows (P : Matrix (Fin 4) (Fin 4) ℝ) :
    (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi fun j =>
    ∑ b : Fin 4, P b j • ContinuousLinearMap.proj b

private theorem fixedMatrixRows_apply (P : Matrix (Fin 4) (Fin 4) ℝ)
    (x : Fin 4 → ℝ) (j : Fin 4) :
    fixedMatrixRows P x j = ∑ b : Fin 4, P b j*x b := by
  simp only [fixedMatrixRows,ContinuousLinearMap.pi_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.proj_apply,smul_eq_mul]

private theorem finitePi_enorm_sq_le
    {I : Type*} [Fintype I] [Nonempty I] {E : I → Type*}
    [∀ i, NormedAddCommGroup (E i)] (x : ∀ i, E i) (A : ℝ≥0∞)
    (h : ∀ i, ‖x i‖ₑ^(2 : ℕ) ≤ A) : ‖x‖ₑ^(2 : ℕ) ≤ A := by
  classical
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => ‖x i‖₊)
  have hn : ‖x‖₊ = ‖x i‖₊ := by
    rw [Pi.nnnorm_def]
    exact he
  simpa only [enorm,hn] using h i

private theorem matrixRow_enorm_sq_le (P : Matrix (Fin 4) (Fin 4) ℝ)
    (x : Fin 4 → ℝ) (j : Fin 4) :
    ‖∑ b : Fin 4, P b j*x b‖ₑ^(2 : ℕ) ≤
      ‖fixedMatrixRows P‖ₑ^(2 : ℕ)*(∑ b : Fin 4, ‖x b‖ₑ^(2 : ℕ)) := by
  have hj : ‖fixedMatrixRows P x j‖ₑ ≤ ‖fixedMatrixRows P x‖ₑ := by
    simpa only [ofReal_norm] using
      ENNReal.ofReal_le_ofReal (norm_le_pi_norm (fixedMatrixRows P x) j)
  have hx : ‖x‖ₑ^(2 : ℕ) ≤ ∑ b : Fin 4, ‖x b‖ₑ^(2 : ℕ) :=
    finitePi_enorm_sq_le x _ (fun b =>
      Finset.single_le_sum (f := fun b : Fin 4 => ‖x b‖ₑ^(2 : ℕ))
        (fun _ _ => bot_le) (Finset.mem_univ b))
  rw [← fixedMatrixRows_apply]
  calc
    _ ≤ (‖fixedMatrixRows P‖ₑ*‖x‖ₑ)^(2 : ℕ) :=
      pow_le_pow_left₀ bot_le (hj.trans ((fixedMatrixRows P).le_opENorm x)) 2
    _ = ‖fixedMatrixRows P‖ₑ^2*‖x‖ₑ^2 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul le_rfl hx bot_le bot_le

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) :=
  S.adjoint.smoothBundle

variable (side : Bool) (anchor : endSource (G := S.completion) side)
  (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
  (Q : Set (Model 4)) (hQ : IsCompact Q)
  (hsub : Q ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
  (hend : ∀ z ∈ Q, ((extChartAt (𝓡 4) q).symm z).val ∈ actualEndOpen S.completion side)
  (ht : ∀ z ∈ Q, 1 < actualAttachedTime disk ((extChartAt (𝓡 4) q).symm z).val)

include hS hQ hsub hend ht in
/-- The exact smooth representative of the original H0 class supplies
both local L2 and its restricted value bound. The same H0 zero jet is
integrated on the SAME actual translated Q image. -/
theorem actualTranslatedOrdinaryFrozenValue_H0_restricted_energy :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (c : ℝ) (hc : 0 ≤ c)
      (v : OriginalTensorSobolevModule S 1 0)
      (T : CovariantTensor S.bundle 1) (hT : SmoothTensor AdjointModel T),
      PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 0 (fun _ => 1) v T →
      ∀ (j : Fin 4) (out : Fin coefficientDimension),
        MemLp (actualTranslatedOrdinaryFrozenScalarValue S side anchor c hc q z0 T j out)
          2 (volume.restrict Q) ∧
        eLpNorm (actualTranslatedOrdinaryFrozenScalarValue S side anchor c hc q z0 T j out)
          2 (volume.restrict Q) ^ (2 : ℕ) ≤
          C*∫⁻ a in actualTranslatedOrdinaryBase S side anchor c hc q '' Q,
            ‖v.val 0 a‖ₑ^(2 : ℕ) ∂S.measure := by
  classical
  have hrow (out : Fin coefficientDimension) := actualTranslatedOrdinaryScalar_H0_restricted_energy
    S hS side anchor q Q hQ hsub hend ht 1 out
  choose D hD hbound using hrow
  let P := nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0
  let M : ℝ≥0∞ := ‖fixedMatrixRows P‖ₑ^(2 : ℕ)
  let A : ℝ≥0∞ := ∑ _b : Fin 4, ∑ out : Fin coefficientDimension, D out
  have hM : M < ⊤ := ENNReal.pow_lt_top enorm_lt_top
  have hA : A < ⊤ := ENNReal.sum_lt_top.mpr (fun _ _ =>
    ENNReal.sum_lt_top.mpr (fun out _ => hD out))
  refine ⟨M*A,ENNReal.mul_lt_top hM hA,?_⟩
  intro c hc v T hT hphysical j out
  let f := actualTranslatedOrdinaryFrozenScalarValue S side anchor c hc q z0 T j out
  let a (b : Fin 4) := actualTranslatedOrdinaryScalar S side anchor c hc q T (fun _ => b) out
  let E := ∫⁻ z in actualTranslatedOrdinaryBase S side anchor c hc q '' Q,
    ‖v.val 0 z‖ₑ^(2 : ℕ) ∂S.measure
  have hf : MemLp f 2 (volume.restrict Q) := nativeContinuousOn_compact_memLp Q hQ f
    (actualTranslatedOrdinaryFrozenScalar_contDiffOn S side anchor c hc q z0 Q hsub hend
      T hT j out).continuousOn
  have ha (b : Fin 4) : MemLp (a b) 2 (volume.restrict Q) :=
    nativeContinuousOn_compact_memLp Q hQ _
      (actualTranslatedOrdinaryScalar_contDiffOn S side anchor c hc q Q hsub hend T hT
        (fun _ => b) out).continuousOn
  refine ⟨hf,?_⟩
  have hnorm : eLpNorm f 2 (volume.restrict Q)^(2 : ℕ) =
      ∫⁻ z in Q, ‖f z‖ₑ^(2 : ℕ) := by
    simpa only [ENNReal.coe_ofNat,NNReal.coe_ofNat,ENNReal.rpow_two] using
      eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num) hf.aestronglyMeasurable
  rw [hnorm]
  calc
    _ ≤ ∫⁻ z in Q, M*(∑ b : Fin 4, ‖a b z‖ₑ^(2 : ℕ)) := by
      apply lintegral_mono
      intro z
      dsimp only [f]
      rw [actualTranslatedOrdinaryFrozenScalarValue_formula]
      exact matrixRow_enorm_sq_le P (fun b => a b z) j
    _ = M*(∑ b : Fin 4, ∫⁻ z in Q, ‖a b z‖ₑ^(2 : ℕ)) := by
      rw [lintegral_const_mul' _ _ hM.ne,
        lintegral_finsetSum' Finset.univ (fun b _ => (ha b).aestronglyMeasurable.enorm.pow_const (2 : ℕ))]
    _ ≤ M*(∑ _b : Fin 4, D out*E) := by
      apply _root_.mul_le_mul_right
      exact Finset.sum_le_sum (fun b _ =>
        hbound out c hc v T hT hphysical (fun _ => b) Q hQ.measurableSet subset_rfl)
    _ = (M*(∑ _b : Fin 4, D out))*E := by rw [← Finset.sum_mul,mul_assoc]
    _ ≤ (M*A)*E := by
      apply _root_.mul_le_mul_left
      apply _root_.mul_le_mul_right
      exact Finset.sum_le_sum (fun _ _ =>
        Finset.single_le_sum (f := D) (fun _ _ => bot_le) (Finset.mem_univ out))

#print axioms actualTranslatedOrdinaryFrozenValue_H0_restricted_energy
end KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinarySmoothValueEnergy
end
