import RetainedMassRead
import CutBySlots
import RawProjection
import ActualRegular036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000

namespace Knot036.Tail
open Set Filter Function MeasureTheory Topology
open scoped ContDiff Topology BigOperators Matrix RealInnerProductSpace
open Knot036.Chart Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace KnotHolonomy.P007I13.OperatorNormalization
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets NativeInvariantSmoothing P038Geometry

theorem regular_dual {d : ℕ} (hd : d = 4) (U : Set (NativeE d)) (hu : IsOpen U)
    (L : (NativeE d → Fibre) → NativeE d → Fibre) (hL : regularOp hd U L)
    (v : Lp Fibre 2 (volume.restrict U))
    (hv : ∀ g, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
      ∫ z in U, inner ℝ (v z) (L g z) = 0) :
    ∃ f : NativeE d → Fibre, ContDiffOn ℝ ∞ f U ∧
      (v : NativeE d → Fibre) =ᵐ[volume.restrict U] f ∧
      ∀ g, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
        ∫ z in U, inner ℝ (f z) (L g z) = 0 := by
  subst d
  unfold regularOp at hL
  obtain ⟨R, B, hR, hB, hOp⟩ := hL
  let A : FirstMatrix := frameSymbol primary (frameMap R)
  have hA (j : Fin 4) : ContDiffOn ℝ ∞ (A j) U := frame_symbol_smooth hR primary j
  have hSymb (j : Fin 4) : EqOn (A j) (frameSymbol primary (frameMap R) j) U :=
    fun _ _ => rfl
  let V : Plane → Fibre := U.indicator (v : Plane → Fibre)
  have hV : MemLp V 2 (volume : Measure Plane) :=
    (memLp_indicator_iff_restrict hu.measurableSet).mpr (Lp.memLp v)
  let w : LocalL2 := hV.toLp V
  have hRead : (w : Plane → Fibre) =ᵐ[volume.restrict U] (v : Plane → Fibre) := by
    have hw : (w : Plane → Fibre) =ᵐ[(volume : Measure Plane).restrict U] V :=
      ae_restrict_of_ae hV.coeFn_toLp
    have hVU : V =ᵐ[volume.restrict U] (v : Plane → Fibre) := by
      filter_upwards [ae_restrict_mem hu.measurableSet] with z hz
      exact indicator_of_mem hz (v : Plane → Fibre)
    exact hw.trans hVU
  have hWeak (g : Plane → Fibre) (hg : TestIn U g) :
      inner ℝ w (bin (operate A B g)) = 0 := by
    have hTest := hg.forward A B hu hA hB
    calc
      _ = ∫ z, inner ℝ (w z) ((bin (operate A B g)) z) := L2.inner_def _ _
      _ = ∫ z, inner ℝ (w z) (operate A B g z) :=
        integral_congr_ae (hTest.rep.mono fun z hz => congrArg (inner ℝ (w z)) hz)
      _ = ∫ z in U, inner ℝ (w z) (operate A B g z) := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro z hz
        rw [image_eq_zero_of_notMem_tsupport (fun hm => hz (hTest.2.2 hm)), inner_zero_right]
      _ = ∫ z in U, inner ℝ (v z) (L g z) := by
        apply integral_congr_ae
        filter_upwards [hRead, ae_restrict_mem hu.measurableSet] with z hwz hz
        rw [hwz, hOp g hg.1.contDiffOn z hz]
      _ = 0 := hv g hg.1 hg.2.1 hg.2.2
  obtain ⟨f, hf, _⟩ := Knot036.Harmonic.strong_target_zero hu hA hB hR hSymb w hWeak
  have hEq : (v : Plane → Fibre) =ᵐ[volume.restrict U] f := hRead.symm.trans hf.2
  refine ⟨f, hf.1, hEq, ?_⟩
  intro g hg hc hs
  calc
    _ = ∫ z in U, inner ℝ (v z) (L g z) :=
      integral_congr_ae (hEq.symm.mono fun z hz =>
        congrArg (fun u : Fibre => inner ℝ u (L g z)) hz)
    _ = 0 := hv g hg hc hs

#print axioms regular_dual

end Knot036.Tail
end