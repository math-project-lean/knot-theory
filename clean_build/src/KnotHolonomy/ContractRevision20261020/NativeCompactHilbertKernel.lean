import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-! A continuous family of actual Hilbert-space kernel vectors on a
compact parameter set defines a compact operator by the literal inner
product. This will be applied to the original truncated Fourier kernel;
compactness is proved from its actual modulus, rather than postulated. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Topology BoundedContinuousFunction ComplexInnerProductSpace

namespace KnotHolonomy.ContractRevision20261020.NativeRellich

variable {X H : Type*} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def nativeHilbertKernelValue (k : X →ᵇ H) (u : H) : X →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun x => inner ℂ (k x) u,k.continuous.inner continuous_const⟩

@[simp]
theorem nativeHilbertKernelValue_apply (k : X →ᵇ H) (u : H) (x : X) :
    nativeHilbertKernelValue k u x = inner ℂ (k x) u := rfl

theorem nativeHilbertKernelValue_norm_le (k : X →ᵇ H) (u : H) :
    ‖nativeHilbertKernelValue k u‖ ≤ ‖k‖*‖u‖ := by
  apply (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  intro x
  exact (norm_inner_le_norm (k x) u).trans
    (mul_le_mul_of_nonneg_right (k.norm_coe_le_norm x) (norm_nonneg u))

def nativeHilbertKernelLinear (k : X →ᵇ H) : H →ₗ[ℂ] (X →ᵇ ℂ) where
  toFun := nativeHilbertKernelValue k
  map_add' u v := by
    ext x
    exact inner_add_right (k x) u v
  map_smul' c u := by
    ext x
    exact inner_smul_right (k x) u c

def nativeHilbertKernelOperator (k : X →ᵇ H) : H →L[ℂ] (X →ᵇ ℂ) :=
  (nativeHilbertKernelLinear k).mkContinuous ‖k‖ (nativeHilbertKernelValue_norm_le k)

@[simp]
theorem nativeHilbertKernelOperator_apply (k : X →ᵇ H) (u : H) (x : X) :
    nativeHilbertKernelOperator k u x = inner ℂ (k x) u := rfl

theorem nativeHilbertKernelOperator_isCompact (k : X →ᵇ H) :
    IsCompactOperator (nativeHilbertKernelOperator k) := by
  let T := nativeHilbertKernelOperator k
  let A : Set (X →ᵇ ℂ) := T '' Metric.closedBall (0 : H) 1
  have hu_norm {u : H} (hu : u ∈ Metric.closedBall (0 : H) 1) : ‖u‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using hu
  have hrange (f : X →ᵇ ℂ) (x : X) (hf : f ∈ A) :
      f x ∈ Metric.closedBall (0 : ℂ) ‖k‖ := by
    obtain ⟨u,hu,rfl⟩ := hf
    change dist (inner ℂ (k x) u) 0 ≤ ‖k‖
    rw [dist_zero_right]
    calc
      ‖inner ℂ (k x) u‖ ≤ ‖k x‖*‖u‖ := norm_inner_le_norm _ _
      _ ≤ ‖k‖*1 := mul_le_mul (k.norm_coe_le_norm x) (hu_norm hu)
        (norm_nonneg u) (norm_nonneg k)
      _ = ‖k‖ := mul_one _
  have hequi : Equicontinuous ((↑) : A → X → ℂ) := by
    intro x
    apply Metric.equicontinuousAt_of_continuity_modulus
      (fun y => dist (k x) (k y))
    · have h : Continuous (fun y : X => dist (k x) (k y)) :=
        continuous_const.dist k.continuous
      simpa only [dist_self] using h.tendsto x
    · exact Eventually.of_forall (fun y f => by
        obtain ⟨u,hu,huf⟩ := f.property
        change dist (f.val x) (f.val y) ≤ dist (k x) (k y)
        rw [← huf]
        change dist (inner ℂ (k x) u) (inner ℂ (k y) u) ≤ dist (k x) (k y)
        rw [dist_eq_norm,← inner_sub_left,dist_eq_norm]
        exact (norm_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_left (hu_norm hu) (norm_nonneg _)).trans_eq (mul_one _)))
  have hcompact : IsCompact (closure A) := BoundedContinuousFunction.arzela_ascoli
    (Metric.closedBall (0 : ℂ) ‖k‖) (isCompact_closedBall _ _) A hrange hequi
  exact (isCompactOperator_iff_isCompact_closure_image_closedBall
    T.toLinearMap zero_lt_one).mpr hcompact

end KnotHolonomy.ContractRevision20261020.NativeRellich
