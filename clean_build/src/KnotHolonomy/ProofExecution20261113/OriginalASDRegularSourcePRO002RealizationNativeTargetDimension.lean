import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeOrientation
import KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeTarget
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeOrientation
open scoped Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open private alternating_pair_expansion pairSign from
  KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationNativeTargetDimension

universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} disk ν omega)

private abbrev lowPair (i : Fin 3) : Fin 6 := Fin.castAdd 3 i

/-- The actual self-dual readout is determined by its first three original
wedge slots. The other three are recovered with the original orientation sign. -/
theorem native_selfdual_zero_of_first_three_pairs
    (q : ASDGeometry.Complement S.completion) (v : NativeTwoValue)
    (hv : v ∈ nativeSelfDualValues S q)
    (hLow : ∀ (i : Fin 3) (c : Fin ASDDomains.coefficientDimension),
      nativePairCoefficient v (lowPair i) c = 0) : v = 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  have hAll (l : Fin 6) (c : Fin ASDDomains.coefficientDimension) :
      nativePairCoefficient v l c = 0 := by
    refine Fin.addCases (m := 3) (n := 3) (fun i => hLow i c) (fun i => ?_) l
    have h := original_selfdual_zero_value_has_same_orientation_pair_relation
      S q v hv (Fin.natAdd 3 i) c
    have hc : ASDGeometry.complementaryPair (Fin.natAdd 3 i) = lowPair i := by
      fin_cases i <;> rfl
    rw [hc, hLow, mul_zero] at h
    exact h
  obtain ⟨F, _hF, rfl⟩ := hv
  let e := CovariantSobolev.metricFrame S.metricData.metric q
  let I := CFCMetricReadout.originalFiberIsometry
    (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel q ASDDomains.coefficientBasis
  have hPair (l : Fin 6) :
      I (F ![e (ASDGeometry.pairFirst l), e (ASDGeometry.pairSecond l)]) = 0 := by
    apply PiLp.ext
    intro c
    have hp := hAll l c
    change I (F (fun j : Fin 2 =>
      e (![ASDGeometry.pairFirst l, ASDGeometry.pairSecond l] j))) c = 0 at hp
    have he : (fun j : Fin 2 =>
        e (![ASDGeometry.pairFirst l, ASDGeometry.pairSecond l] j)) =
        ![e (ASDGeometry.pairFirst l), e (ASDGeometry.pairSecond l)] := by
      funext j
      fin_cases j <;> rfl
    simpa only [he, PiLp.zero_apply] using hp
  have hValue (i j : Fin 4) : I (F ![e i, e j]) = 0 := by
    rw [alternating_pair_expansion F e i j, map_sum]
    simp only [map_smul, hPair, smul_zero, Finset.sum_const_zero]
  apply PiLp.ext
  rintro ⟨w, c⟩
  change (Fin 2 → Fin 4) at w
  change I (F (fun j => e (w j))) c = 0
  have hw : (fun j => e (w j)) = ![e (w 0), e (w 1)] := by
    funext j
    fin_cases j <;> rfl
  rw [hw, hValue]
  rfl

def nativeSelfDualLowRead (q : ASDGeometry.Complement S.completion) :
    nativeSelfDualValues S q →ₗ[ℝ]
      (Fin 3 × Fin ASDDomains.coefficientDimension → ℝ) where
  toFun v z := nativePairCoefficient v.val (lowPair z.1) z.2
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem nativeSelfDualLowRead_injective (q : ASDGeometry.Complement S.completion) :
    Function.Injective (nativeSelfDualLowRead S q) := by
  intro v w h
  have hz : nativeSelfDualLowRead S q (v - w) = 0 := by
    rw [map_sub, h, sub_self]
  have hv : ((v - w : nativeSelfDualValues S q) : NativeTwoValue) = 0 :=
    native_selfdual_zero_of_first_three_pairs S q (v - w).val (v - w).property
      (fun i c => congrFun hz (i, c))
  exact sub_eq_zero.mp (Subtype.ext hv)

private theorem original_coefficient_dimension_eq_three :
    ASDDomains.coefficientDimension = 3 := by
  change Module.finrank ℝ ASDAdjoint.AdjointModel = 3
  rw [AdjointModelIdentification.modelIdentification.val.toLinearEquiv.finrank_eq]
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℂ)).finrank_eq]
  simp [Module.finrank_prod, Complex.finrank_real_complex]

theorem nativeSelfDualValues_finrank_le_nine
    (q : ASDGeometry.Complement S.completion) :
    Module.finrank ℝ (nativeSelfDualValues S q) ≤ 9 := by
  have h := LinearMap.finrank_le_finrank_of_injective (nativeSelfDualLowRead_injective S q)
  simpa [Module.finrank_fintype_fun_eq_card, original_coefficient_dimension_eq_three] using h

abbrev NativeZeroValue :=
  CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0

abbrev NativeTargetValue := WithLp 2 (NativeZeroValue × NativeTwoValue)

/-- The original scalar plus self-dual target fiber, in exactly its prescribed
zero-row CFC coordinates. -/
def nativeTargetValues (q : ASDGeometry.Complement S.completion) :
    Submodule ℝ NativeTargetValue where
  carrier := {v | (WithLp.ofLp v).2 ∈ nativeSelfDualValues S q}
  zero_mem' := (nativeSelfDualValues S q).zero_mem
  add_mem' := fun hv hw => (nativeSelfDualValues S q).add_mem hv hw
  smul_mem' := fun a v hv => (nativeSelfDualValues S q).smul_mem a hv

def nativeTargetLowRead (q : ASDGeometry.Complement S.completion) :
    nativeTargetValues S q →ₗ[ℝ]
      (NativeZeroValue × (Fin 3 × Fin ASDDomains.coefficientDimension → ℝ)) where
  toFun v := ((WithLp.ofLp v.val).1,
    fun z => nativePairCoefficient (WithLp.ofLp v.val).2 (lowPair z.1) z.2)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem nativeTargetLowRead_injective (q : ASDGeometry.Complement S.completion) :
    Function.Injective (nativeTargetLowRead S q) := by
  intro v w h
  have h0 := congrArg Prod.fst h
  change (WithLp.ofLp v.val).1 = (WithLp.ofLp w.val).1 at h0
  have h2 : (WithLp.ofLp v.val).2 = (WithLp.ofLp w.val).2 := by
    have he := congrArg Prod.snd h
    change nativeSelfDualLowRead S q ⟨(WithLp.ofLp v.val).2, v.property⟩ =
        nativeSelfDualLowRead S q ⟨(WithLp.ofLp w.val).2, w.property⟩ at he
    exact congrArg Subtype.val (nativeSelfDualLowRead_injective S q he)
  apply Subtype.ext
  exact (WithLp.equiv 2 (NativeZeroValue × NativeTwoValue)).injective (Prod.ext h0 h2)

theorem nativeTargetValues_finrank_le_twelve
    (q : ASDGeometry.Complement S.completion) :
    Module.finrank ℝ (nativeTargetValues S q) ≤ 12 := by
  have h0 : Module.finrank ℝ NativeZeroValue = 3 := by
    change Module.finrank ℝ (EuclideanSpace ℝ
      ((Fin 0 → Fin 4) × Fin ASDDomains.coefficientDimension)) = 3
    simp [original_coefficient_dimension_eq_three]
  have h := LinearMap.finrank_le_finrank_of_injective (nativeTargetLowRead_injective S q)
  simpa [Module.finrank_prod, h0, Module.finrank_fintype_fun_eq_card,
    original_coefficient_dimension_eq_three] using h

/-- Any prescribed twelve-dimensional isometric frame lying in the actual
native target fiber spans that very fiber. -/
theorem same_twelve_frame_range_is_the_native_target_fiber
    (q : ASDGeometry.Complement S.completion)
    (frame : EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativeTargetValue)
    (hFrame : ∀ v, (WithLp.ofLp (frame v)).2 ∈ nativeSelfDualValues S q) :
    Set.range frame = (nativeTargetValues S q : Set NativeTargetValue) := by
  have hle : LinearMap.range frame.toLinearMap ≤ nativeTargetValues S q := by
    rintro v ⟨w, rfl⟩
    exact hFrame w
  have hDim : Module.finrank ℝ (nativeTargetValues S q) ≤
      Module.finrank ℝ (LinearMap.range frame.toLinearMap) := by
    rw [← (LinearEquiv.ofInjective frame.toLinearMap frame.injective).finrank_eq]
    simpa using nativeTargetValues_finrank_le_twelve S q
  exact congrArg (fun V : Submodule ℝ NativeTargetValue => (V : Set NativeTargetValue))
    (Submodule.eq_of_le_of_finrank_le hle hDim)

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationNativeTargetDimension
