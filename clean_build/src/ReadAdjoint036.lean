import Synthesis
import LocalPair

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option maxRecDepth 11900
open Set
open Filter
open Topology
open MeasureTheory
open scoped ContDiff RealInnerProductSpace Matrix
namespace Knot036.Harmonic
open Knot036.Chart
open KnotHolonomy.ContractRevision20261030

theorem synthesis_adj_read {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (U : Set Plane) (hu : IsOpen U)
    (R : H →L[ℝ] Lp Fibre 2 (volume.restrict U)) (x : H) :
    ((synthesis volume U R).adjoint x : Plane → Fibre) =ᵐ[volume.restrict U]
      (R x : Plane → Fibre) := by
  let μ : Measure Plane := volume
  let f : Plane → Fibre := R x
  let F : Plane → Fibre := U.indicator f
  have hU : MeasurableSet U := hu.measurableSet
  have hF : MemLp F 2 μ := (memLp_indicator_iff_restrict hU).mpr (Lp.memLp (R x))
  let v : Lp Fibre 2 μ := hF.toLp F
  have hv : (v : Plane → Fibre) =ᵐ[μ] F := hF.coeFn_toLp
  have hEq : (synthesis μ U R).adjoint x = v := by
    apply ext_inner_right ℝ
    intro w
    have hPair : (fun z => inner ℝ (F z) (w z)) =
        U.indicator (fun z => inner ℝ (f z) (w z)) := by
      funext z
      by_cases hz : z ∈ U <;> simp [F, hz]
    calc
      inner ℝ ((synthesis μ U R).adjoint x) w = inner ℝ x (synthesis μ U R w) :=
        ContinuousLinearMap.adjoint_inner_left (synthesis μ U R) w x
      _ = ∫ z in U, inner ℝ (f z) (w z) ∂μ :=
        (synthesis_test μ U R x w f (w : Plane → Fibre)
          Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl).2
      _ = ∫ z, U.indicator (fun z => inner ℝ (f z) (w z)) z ∂μ :=
        (integral_indicator hU).symm
      _ = ∫ z, inner ℝ (v z) (w z) ∂μ := by
        rw [← hPair]
        apply integral_congr_ae
        filter_upwards [hv] with z hz
        rw [hz]
      _ = inner ℝ v w := (L2.inner_def v w).symm
  have hvU : (v : Plane → Fibre) =ᵐ[μ.restrict U] F :=
    ae_mono Measure.restrict_le_self hv
  have hFU : F =ᵐ[μ.restrict U] f := by
    filter_upwards [ae_restrict_mem hU] with z hz
    exact indicator_of_mem hz f
  change ((synthesis μ U R).adjoint x : Plane → Fibre) =ᵐ[μ.restrict U] f
  rw [hEq]
  exact hvU.trans hFU

#print axioms synthesis_adj_read

end Knot036.Harmonic
end
