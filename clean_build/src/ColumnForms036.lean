import ColumnPair036
import LocalSheet036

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
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace KnotHolonomy.P007I13.OperatorNormalization
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets NativeInvariantSmoothing P038Geometry
open SC01 Manifold
open scoped Manifold

universe u v w

variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M]
local notation "eu" => 𝓘(ℝ, Plane)

variable [IsManifold eu ∞ M] {ι : Type v}
variable (C : ι → Patch M) (ρ : ι → Plane → ℝ)
variable (R : ι → Plane → Frame4)
variable {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

local notation "O" => NativeOrdered 4 1 W
local notation "AA" => NativeAlternating 4 2 W
local notation "TT" => W × NativeAlternating 4 2 W

/-- The pairing of the dual column with a projected complex form reads the
top-form pairing in the same chart. -/
theorem column_forms (h : energy_book C ρ R) (b : ι → Plane → TT)
    (J : ℂ →L[ℝ] W) (L : W →L[ℝ] ℂ)
    (had : ∀ v w, inner ℝ (J v) w = inner ℝ v (L w))
    (a g : NForm M 2) (ha : chart_field C a (fun i z ↦ view2 L (b i z).2))
    (i : ι) (z : Plane) (hz : z ∈ (C i).target)
    (H : Plane → AA →L[ℝ] AA) (P : (Plane → O) → Plane → TT)
    (T : Plane → TT →L[ℝ] Fibre) (Γ : TangentConn)
    (d : flat_patch (C i).target (ρ i) (R i) Γ H P T)
    (hb : H z (b i z).2 = (b i z).2) :
    let t := J.compContinuousAlternatingMap (coord (C i) g.val z)
    inner ℝ (T z (b i z)) (T z (0, Real.sqrt 2 • ((1 / 2 : ℝ) • (t + H z t)))) =
      Real.sqrt 2 * cross C ρ g a ((C i).symm z) := by
  let e := frameVector (R i z)
  let B := b i z
  let G := coord (C i) g.val z
  let t : AA := J.compContinuousAlternatingMap G
  let lift : AA := Real.sqrt 2 • ((1 / 2 : ℝ) • (t + H z t))
  have hSlot := (d.2 z hz).2.2.1
  have hFixed : H z lift = lift := by
    dsimp only [lift]
    rw [map_smul, map_smul, map_add, hSlot.2.2.1 t, add_comm (H z t) t]
  have hFrame (s : AA) (k : Fin 6) :
      H z s ![e (pairFirst k), e (pairSecond k)] =
        s ![e (pairFirst (complementaryPair k)), e (pairSecond (complementaryPair k))] :=
    (d.2 z hz).2.2.2 s k
  have hB (k : Fin 6) :
      B.2 ![e (pairFirst (complementaryPair k)), e (pairSecond (complementaryPair k))] =
        B.2 ![e (pairFirst k), e (pairSecond k)] := by
    rw [← hFrame B.2 k]
    exact congrArg (fun s : AA ↦ s ![e (pairFirst k), e (pairSecond k)]) hb
  have hT (k : Fin 6) :
      H z t ![e (pairFirst k), e (pairSecond k)] =
        J (components e G (complementaryPair k)) :=
    hFrame t k
  change inner ℝ (T z B) (T z (0, lift)) = _
  calc
    _ = (1 / 2 : ℝ) * ∑ k : Fin 2 → Fin 4,
        inner ℝ (B.2 (fun j ↦ e (k j))) (lift (fun j ↦ e (k j))) := by
      simpa only [inner_zero_right, zero_add] using hSlot.2.2.2 B (0, lift) hb hFixed
    _ = Real.sqrt 2 * qSix (components e G) (components e (view2 L B.2)) :=
      column_pair e J L had G B.2 (H z t) hB hT
    _ = _ := by
      have ha' : coord (C i) a.val z = view2 L B.2 := ha i z hz
      rw [cross_chart C ρ R h g a i z hz, blocks, blocks, ha']

#print axioms column_forms

end Knot036.Tail
end
