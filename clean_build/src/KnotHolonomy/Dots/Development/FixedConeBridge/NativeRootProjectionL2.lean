import KnotHolonomy.Dots.Development.FixedConeBridge.NativeAngularMultiplierBound
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeAngularEnergyRows
import Mathlib.MeasureTheory.Function.L2Space

/-! The actual root projection is a contractive real linear projection on the
unchanged physical Hilbert carrier. It commutes with the actual moving-frame
rotation; no diagonal inverse-radius estimate is asserted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology MeasureTheory
open scoped InnerProductSpace

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open SingularAnalysis SU2OneForm SU2HilbertTrace

theorem nativeRootProjection_add (u v : RealForm) :
    nativeRootProjection (u+v) = nativeRootProjection u + nativeRootProjection v := by
  apply PiLp.ext
  intro j
  apply WithLp.ofLp_injective 2
  simp [nativeRootProjection,root]

theorem nativeRootProjection_smul (r : ℝ) (u : RealForm) :
    nativeRootProjection (r • u) = r • nativeRootProjection u := by
  apply PiLp.ext
  intro j
  apply WithLp.ofLp_injective 2
  simp [nativeRootProjection,root]

theorem nativeRootProjection_norm_le (u : RealForm) : ‖nativeRootProjection u‖ ≤ ‖u‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [nativeRootProjection_norm_sq,PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_le_sum (fun j _ =>
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (WithLp.norm_snd_le ℝ (u j)))

/-- The literal root projection as a genuine continuous linear map. -/
def nativeRootProjectionCLM : RealForm →L[ℝ] RealForm :=
  LinearMap.mkContinuous
    { toFun := nativeRootProjection
      map_add' := nativeRootProjection_add
      map_smul' := nativeRootProjection_smul }
    1 (fun u => by
      change ‖nativeRootProjection u‖ ≤ 1 * ‖u‖
      simpa only [one_mul] using nativeRootProjection_norm_le u)

@[simp] theorem nativeRootProjectionCLM_apply (u : RealForm) :
    nativeRootProjectionCLM u = nativeRootProjection u := rfl

theorem nativeRootProjection_rotation (u : RealForm) :
    nativeRootProjection (nativeAngularRotation u) = nativeAngularRotation (nativeRootProjection u) := by
  apply PiLp.ext
  intro j
  apply WithLp.ofLp_injective 2
  fin_cases j <;> simp [nativeRootProjection,nativeAngularRotationVector,root]

theorem nativeRootProjectionCLM_compLp_norm_le {X : Type*} [MeasurableSpace X]
    (mu : Measure X) (U : Lp RealForm 2 mu) :
    ‖nativeRootProjectionCLM.compLp U‖ ≤ ‖U‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [nativeRootProjectionCLM.coeFn_compLp U] with x hx
  rw [hx]
  exact nativeRootProjection_norm_le _

theorem nativeAngularRotation_compLp_norm_le {X : Type*} [MeasurableSpace X]
    (mu : Measure X) (U : Lp RealForm 2 mu) :
    ‖nativeAngularRotation.compLp U‖ ≤ ‖U‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [nativeAngularRotation.coeFn_compLp U] with x hx
  rw [hx]
  exact nativeAngularRotationVector_norm_le _

/-- Squared norm of a genuine finite L2 representative, in the real Hilbert
norm used throughout the native compact-core calculation. -/
theorem native_memLp_toLp_norm_sq {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (mu : Measure X) (f : X → F) (hf : MemLp f 2 mu) :
    ‖hf.toLp f‖^2 = ∫ x, ‖f x‖^2 ∂mu := by
  rw [← real_inner_self_eq_norm_sq (hf.toLp f),L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx,real_inner_self_eq_norm_sq]

end KnotHolonomy.Dots.Development.FixedConeBridge
