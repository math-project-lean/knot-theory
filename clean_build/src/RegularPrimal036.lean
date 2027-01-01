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
open Knot036.Chart Knot036.Cutoff Knot036.Harmonic
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace KnotHolonomy.P007I13.OperatorNormalization
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets NativeInvariantSmoothing P038Geometry

theorem regular_primal {d : ℕ} (hd : d = 4) (U : Set (NativeE d)) (hu : IsOpen U)
    (L : (NativeE d → Fibre) → NativeE d → Fibre) (hL : regularOp hd U L)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {J : Type*}
    (u : J → X) (hdense : DenseRange u)
    (S T : X →L[ℝ] Lp Fibre 2 (volume.restrict U))
    (a b : J → NativeE d → Fibre)
    (ha : ∀ j, ContDiffOn ℝ ∞ (a j) U)
    (hs : ∀ j, (S (u j) : NativeE d → Fibre) =ᵐ[volume.restrict U] a j)
    (ht : ∀ j, (T (u j) : NativeE d → Fibre) =ᵐ[volume.restrict U] b j)
    (hop : ∀ j, EqOn (L (a j)) (b j) U)
    (x : X) (f : NativeE d → Fibre) (hf : ContDiffOn ℝ ∞ f U)
    (hx : (T x : NativeE d → Fibre) =ᵐ[volume.restrict U] f) :
    ∃ g : NativeE d → Fibre, ContDiffOn ℝ ∞ g U ∧
      (S x : NativeE d → Fibre) =ᵐ[volume.restrict U] g ∧ EqOn (L g) f U := by
  subst d
  unfold regularOp at hL
  obtain ⟨R, B, hR, hB, hOp⟩ := hL
  let A : FirstMatrix := frameSymbol primary (frameMap R)
  have hA (j : Fin 4) : ContDiffOn ℝ ∞ (A j) U := frame_symbol_smooth hR primary j
  have hSymbol (j : Fin 4) : EqOn (A j) (frameSymbol primary (frameMap R) j) U := by
    intro z hz
    rfl
  let H := Lp Fibre 2 ((volume : Measure Plane).restrict U)
  let I : H →L[ℝ] H := ContinuousLinearMap.id ℝ H
  let E : LocalL2 →L[ℝ] H := synthesis (volume : Measure Plane) U I
  have hPair (y : H) (p t : Plane → Fibre)
      (hp : (y : Plane → Fibre) =ᵐ[volume.restrict U] p) (hTest : TestIn U t) :
      inner ℝ (E.adjoint y) (bin t) = ∫ z in U, inner ℝ (p z) (t z) := by
    rw [ContinuousLinearMap.adjoint_inner_left]
    have hId : (I y : Plane → Fibre) =ᵐ[volume.restrict U] p := hp
    exact (synthesis_test (volume : Measure Plane) U I y (bin t) p t hId hTest.read).2
  have hWeak : ∀ t, TestIn U t →
      inner ℝ (E.adjoint (S x)) (bin (reverseOp A B t)) =
        ∫ z in U, inner ℝ (f z) (t z) := by
    intro t hTest
    have hRev : TestIn U (reverseOp A B t) := hTest.reverse A B hu hA hB
    let left (y : X) := inner ℝ (E.adjoint (S y)) (bin (reverseOp A B t))
    let right (y : X) := inner ℝ (E.adjoint (T y)) (bin t)
    have hLeft : Continuous left := (E.adjoint.continuous.comp S.continuous).inner continuous_const
    have hRight : Continuous right := (E.adjoint.continuous.comp T.continuous).inner continuous_const
    have hCore (j : J) : left (u j) = right (u j) := by
      calc
        _ = ∫ z in U, inner ℝ (a j z) (reverseOp A B t z) :=
          hPair (S (u j)) (a j) _ (hs j) hRev
        _ = ∫ z in U, inner ℝ (operate A B (a j) z) (t z) :=
          (plane_adjoint A B (a j) t U hu hA hB (ha j) hTest.1 hTest.2.1 hTest.2.2).symm
        _ = ∫ z in U, inner ℝ (b j z) (t z) := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem hu.measurableSet] with z hz
          exact congrArg (fun v : Fibre => inner ℝ v (t z))
            ((hOp (a j) (ha j) z hz).symm.trans (hop j hz))
        _ = right (u j) := (hPair (T (u j)) (b j) t (ht j) hTest).symm
    have hAll : left = right := hdense.equalizer hLeft hRight (funext hCore)
    exact (congrFun hAll x).trans (hPair (T x) f t hx hTest)
  obtain ⟨g, hg, hStrong⟩ :=
    strong_source_load (R := R) hu hA hB hR hSymbol (E.adjoint (S x)) f hf hWeak
  have hRead : (E.adjoint (S x) : Plane → Fibre) =ᵐ[volume.restrict U]
      (S x : Plane → Fibre) :=
    synthesis_adj_read U hu I (S x)
  exact ⟨g, hg.1, hRead.symm.trans hg.2,
    fun z hz => (hOp g hg.1 z hz).trans (hStrong hz)⟩

#print axioms regular_primal

end Knot036.Tail
end
