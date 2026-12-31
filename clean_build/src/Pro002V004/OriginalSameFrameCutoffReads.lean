import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
open Set Function Filter MeasureTheory
open scoped ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 200000

namespace Pro002V004.OriginalSameFrameCutoffReads

/-- Undo only the supplied finite index equivalence. The original native
zero slot is recovered from the given indexed value equality; no frame or
source carrier is selected. -/
theorem same_indexed_value_cutoff_has_its_literal_native_zero_slot
    {P X I J : Type*} [MeasurableSpace P] [Fintype I] [Fintype J]
    (mu : Measure P) (index : I ≃ J)
    (value : X → Lp (EuclideanSpace ℝ J) 2 mu)
    (native : X → P → EuclideanSpace ℝ I)
    (hValue : ∀ x : X, (fun q => value x q) =ᵐ[mu]
      fun q => (WithLp.toLp 2 (fun j : J => native x q (index.symm j)) :
        EuclideanSpace ℝ J))
    (chi : P → ℝ) (M : X → X)
    (hCutoff : ∀ x : X, (fun q => value (M x) q) =ᵐ[mu]
      fun q => chi q • value x q) :
    ∀ x : X, (fun q => native (M x) q) =ᵐ[mu]
      fun q => chi q • native x q := by
  intro x
  filter_upwards [hValue (M x),hValue x,hCutoff x] with q hMX hX hM
  have hIndexed :
      (WithLp.toLp 2 (fun j : J => native (M x) q (index.symm j)) :
        EuclideanSpace ℝ J) =
      chi q • (WithLp.toLp 2 (fun j : J => native x q (index.symm j)) :
        EuclideanSpace ℝ J) :=
    hMX.symm.trans (hM.trans (congrArg (fun a => chi q • a) hX))
  apply PiLp.ext
  intro i
  have hi := congrArg (fun a : EuclideanSpace ℝ J => a (index i)) hIndexed
  change native (M x) q (index.symm (index i)) =
    chi q • native x q (index.symm (index i)) at hi
  simpa only [index.symm_apply_apply,WithLp.ofLp_smul,Pi.smul_apply] using hi

/-- The same supplied target frame is linear on each fiber. Its original
AE read therefore transports the actual scalar cutoff to the original
native target row. No measurable frame replacement is involved. -/
theorem same_given_linear_frame_cutoff_has_its_literal_native_target_row
    {P E F : Type*} [MeasurableSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup F] [Module ℝ F]
    (mu : Measure P) (frame : P → E →ₗ[ℝ] F)
    (native : Lp E 2 mu → P → F)
    (hNative : ∀ y : Lp E 2 mu, native y =ᵐ[mu] fun q => frame q (y q))
    (chi : P → ℝ) (M : Lp E 2 mu → Lp E 2 mu)
    (hCutoff : ∀ y : Lp E 2 mu, (fun q => M y q) =ᵐ[mu]
      fun q => chi q • y q) :
    ∀ y : Lp E 2 mu, native (M y) =ᵐ[mu] fun q => chi q • native y q := by
  intro y
  filter_upwards [hNative (M y),hNative y,hCutoff y] with q hMY hY hM
  rw [hMY,hM,map_smul,← hY]

end Pro002V004.OriginalSameFrameCutoffReads
