import ActualRead036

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

open scoped BigOperators

namespace Knot036.Tail

open Knot036.Chart
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open NativeFiniteJets Geometry.GG37 P036OriginalTargetDensity

universe u v

variable (D : OriginalNativeAnalyticChannel.{u,v})

local instance (i : D.atlas.Chart) : FiniteDimensional ℝ (D.colour i) :=
  D.adjoint.finiteDimensional i

local notation "Target" i:arg =>
  (NativeOrdered D.atlas.dimension 0 (D.colour i) ×
    NativeAlternating D.atlas.dimension 2 (D.colour i))

theorem target_frame_inner (h : positiveStar D) (i : D.atlas.Chart) (z : D.atlas.Model)
    (hz : z ∈ D.atlas.domain i) (a b : Target i)
    (ha : D.hodge.star i z a.2 = a.2) (hb : D.hodge.star i z b.2 = b.2) :
    inner ℝ (tFrame D i z (a.1 Fin.elim0, a.2)) (tFrame D i z (b.1 Fin.elim0, b.2)) =
      P053.DeckPhysicalPairing.genuineTargetPairingCLM D.atlas D.colour D.metric i z a b := by
  let frame := nativeMetricFrame D.atlas D.metric i z
  let readTarget (s : Target i) := tFrame D i z (s.1 Fin.elim0, s.2)
  let readSlot (s : Target i) (p : Fin 2 → Fin D.atlas.dimension) :=
    s.2 (fun j => frame (p j))
  have hab : D.hodge.star i z (a + b).2 = (a + b).2 := by
    change D.hodge.star i z (a.2 + b.2) = a.2 + b.2
    rw [map_add, ha, hb]
  have hReadAdd : readTarget (a + b) = readTarget a + readTarget b :=
    (tFrame D i z).map_add (a.1 Fin.elim0, a.2) (b.1 Fin.elim0, b.2)
  have hZeroAdd : (a + b).1 Fin.elim0 = a.1 Fin.elim0 + b.1 Fin.elim0 := rfl
  have hSlotAdd (p : Fin 2 → Fin D.atlas.dimension) :
      readSlot (a + b) p = readSlot a p + readSlot b p := rfl
  have hNorm (s : Target i) (hs : D.hodge.star i z s.2 = s.2) :
      ‖readTarget s‖ ^ 2 =
        ‖s.1 Fin.elim0‖ ^ 2 + (1 / 2 : ℝ) * ∑ p, ‖readSlot s p‖ ^ 2 :=
    (tFrame_norm D h i z hz (s.1 Fin.elim0, s.2) hs).1
  have hSum :
      (∑ p, ‖readSlot (a + b) p‖ ^ 2) =
        (∑ p, ‖readSlot a p‖ ^ 2) +
          2 * (∑ p, inner ℝ (readSlot a p) (readSlot b p)) + (∑ p, ‖readSlot b p‖ ^ 2) := by
    simp only [hSlotAdd, norm_add_sq_real, Finset.sum_add_distrib, Finset.mul_sum]
  have hPolar := hNorm (a + b) hab
  rw [hReadAdd, norm_add_sq_real, hNorm a ha, hNorm b hb, hZeroAdd, norm_add_sq_real, hSum] at hPolar
  have hInner :
      inner ℝ (readTarget a) (readTarget b) =
        inner ℝ (a.1 Fin.elim0) (b.1 Fin.elim0) +
          (1 / 2 : ℝ) * ∑ p, inner ℝ (readSlot a p) (readSlot b p) := by
    linarith only [hPolar]
  have hZero :
      inner ℝ (a.1 Fin.elim0) (b.1 Fin.elim0) =
        nativeOrderedPairing D.metric i z a.1 b.1 := by
    refine Eq.trans ?_ (nativeOrderedPairing_eq_frame (V := D.colour) (q := 0)
      D.metric i z hz a.1 b.1)
    symm
    refine (Fintype.sum_subsingleton _ (Fin.elim0 : Fin 0 → Fin D.atlas.dimension)).trans ?_
    exact congrArg (fun w : Fin 0 → D.atlas.Model => inner ℝ (a.1 w) (b.1 w))
      (Subsingleton.elim _ _)
  have hTwo :
      (∑ p, inner ℝ (readSlot a p) (readSlot b p)) =
        nativeOrderedPairing D.metric i z a.2.toContinuousMultilinearMap
          b.2.toContinuousMultilinearMap :=
    nativeOrderedPairing_eq_frame (V := D.colour) (q := 2) D.metric i z hz
      a.2.toContinuousMultilinearMap b.2.toContinuousMultilinearMap
  rw [P053.DeckPhysicalPairing.genuineTargetPairingCLM_eq D.atlas D.colour D.metric i z hz a b]
  exact hInner.trans (congrArg₂ (fun α β : ℝ => α + (1 / 2 : ℝ) * β) hZero hTwo)

end Knot036.Tail

end

#print axioms Knot036.Tail.target_frame_inner
