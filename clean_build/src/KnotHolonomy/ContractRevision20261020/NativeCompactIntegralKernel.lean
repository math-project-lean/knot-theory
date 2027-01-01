import KnotHolonomy.ContractRevision20261020.NativeCompactHilbertKernel
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.ContinuousMap.Star
import Mathlib.Topology.CompactOpen

/-! The actual continuous integral kernel on two compact sets is a
compact L2 operator. The Hilbert representation uses the conjugate of
the SAME kernel and is identified with its literal integral. This is
the compact part of the truncated Fourier localization construction. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter MeasureTheory
open scoped Topology BoundedContinuousFunction ComplexInnerProductSpace

namespace KnotHolonomy.ContractRevision20261020.NativeRellich

variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
  [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  (nu : Measure Y) [IsFiniteMeasure nu]

def nativeIntegralKernelFamily (K : C(X × Y,ℂ)) : X →ᵇ Lp ℂ 2 nu :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun x => ContinuousMap.toLp 2 nu ℂ ((star K).curry x),
      (ContinuousMap.toLp 2 nu ℂ).continuous.comp (star K).curry.continuous⟩

def nativeIntegralKernelOperator (K : C(X × Y,ℂ)) :
    Lp ℂ 2 nu →L[ℂ] (X →ᵇ ℂ) :=
  nativeHilbertKernelOperator (nativeIntegralKernelFamily nu K)

theorem nativeIntegralKernelOperator_apply (K : C(X × Y,ℂ))
    (u : Lp ℂ 2 nu) (x : X) :
    nativeIntegralKernelOperator nu K u x = ∫ y, K (x,y) * u y ∂nu := by
  change inner ℂ (ContinuousMap.toLp 2 nu ℂ ((star K).curry x)) u = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) nu ((star K).curry x)] with y hy
  rw [hy]
  simp [mul_comm]

theorem nativeIntegralKernelOperator_isCompact (K : C(X × Y,ℂ)) :
    IsCompactOperator (nativeIntegralKernelOperator nu K) :=
  nativeHilbertKernelOperator_isCompact (nativeIntegralKernelFamily nu K)

variable [MeasurableSpace X] [BorelSpace X]
  (mu : Measure X) [IsFiniteMeasure mu]

def nativeIntegralKernelLpOperator (K : C(X × Y,ℂ)) :
    Lp ℂ 2 nu →L[ℂ] Lp ℂ 2 mu :=
  BoundedContinuousFunction.toLp 2 mu ℂ ∘L nativeIntegralKernelOperator nu K

theorem nativeIntegralKernelLpOperator_isCompact (K : C(X × Y,ℂ)) :
    IsCompactOperator (nativeIntegralKernelLpOperator nu mu K) :=
  (nativeIntegralKernelOperator_isCompact nu K).clm_comp
    (BoundedContinuousFunction.toLp 2 mu ℂ)

theorem nativeIntegralKernelLpOperator_ae (K : C(X × Y,ℂ)) (u : Lp ℂ 2 nu) :
    (nativeIntegralKernelLpOperator nu mu K u : X → ℂ) =ᵐ[mu]
      (fun x => ∫ y, K (x,y)*u y ∂nu) := by
  have h := BoundedContinuousFunction.coeFn_toLp 2 mu ℂ (nativeIntegralKernelOperator nu K u)
  exact h.trans (Eventually.of_forall (nativeIntegralKernelOperator_apply nu K u))

end KnotHolonomy.ContractRevision20261020.NativeRellich
