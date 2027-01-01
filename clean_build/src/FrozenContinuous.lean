import SquareContinuous
import WindowJoint
import WaveCut
import K036PhysicalAlgebra

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1050000

open Set Topology
open scoped ContDiff

namespace Knot036.Chart.Window

variable {U : Set Plane} {R : Plane → Frame4} {b : Plane → ℝ} (d : Window U R b)

local notation "e" j:arg => EuclideanSpace.single j (1 : ℝ)

theorem frozen_continuous (A : FirstMatrix) (B : ZeroMatrix) (a : FirstMatrix) (c : ZeroMatrix)
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U) (hB : ContDiffOn ℝ ∞ B U)
    (ha : ∀ j, ContDiffOn ℝ ∞ (a j) U) (hc : ContDiffOn ℝ ∞ c U)
    (p : Plane → WavePoly) (hp : ∀ m i, Gaussian.ParamPoly d.V (fun y => p y m i)) :
    ContinuousOn (fun q : ℝ × Plane × Plane =>
      operate (changeA a (R q.2.1) q.2.1) (changeB c (R q.2.1) q.2.1)
        (cutWave d.η (p q.2.1) q.1) q.2.2) (Ioi (0 : ℝ) ×ˢ (d.V ×ˢ d.box)) ∧
    ContinuousOn (fun q : ℝ × Plane × Plane =>
      operate (changeA A (R q.2.1) q.2.1) (changeB B (R q.2.1) q.2.1)
        (operate (changeA a (R q.2.1) q.2.1) (changeB c (R q.2.1) q.2.1)
          (cutWave d.η (p q.2.1) q.1)) q.2.2) (Ioi (0 : ℝ) ×ˢ (d.V ×ˢ d.box)) := by
  let W : Set (ℝ × Plane × Plane) := Ioi (0 : ℝ) ×ˢ (d.V ×ˢ d.box)
  let AN (q : ℝ × Plane × Plane) := changeA A (R q.2.1) q.2.1
  let BN (q : ℝ × Plane × Plane) := changeB B (R q.2.1) q.2.1
  let an (q : ℝ × Plane × Plane) := changeA a (R q.2.1) q.2.1
  let cn (q : ℝ × Plane × Plane) := changeB c (R q.2.1) q.2.1
  let F (q : ℝ × Plane × Plane) := cutWave d.η (p q.2.1) q.1
  let X (q : ℝ × Plane × Plane) := q.2.2
  have hX : MapsTo X W d.box := fun _ hq => hq.2.2
  have hTail : MapsTo (fun q : ℝ × Plane × Plane => q.2) W (d.V ×ˢ d.box) := fun _ hq => hq.2
  have hProj : ContinuousOn (fun q : ℝ × Plane × Plane => q.2) W := continuous_snd.continuousOn
  have hWide : W ⊆ Ioi (0 : ℝ) ×ˢ (d.V ×ˢ (univ : Set Plane)) :=
    fun _ hq => ⟨hq.1, hq.2.1, mem_univ _⟩
  have han (q : ℝ × Plane × Plane) (hq : q ∈ W) (j : Fin 4) :
      ContDiffOn ℝ ∞ (an q j) d.box :=
    d.change_first_at a ha q.2.1 hq.2.1 j
  have hcn (q : ℝ × Plane × Plane) (hq : q ∈ W) : ContDiffOn ℝ ∞ (cn q) d.box :=
    d.change_zero_at c hc q.2.1 hq.2.1
  have hF (q : ℝ × Plane × Plane) (hq : q ∈ W) : ContDiff ℝ ∞ (F q) :=
    cutWave_smooth d.η d.smooth (p q.2.1) q.1 hq.1
  have hAN (j : Fin 4) : ContinuousOn (fun q => AN q j (X q)) W :=
    (d.change_first A hA j).continuousOn.comp hProj hTail
  have hBN : ContinuousOn (fun q => BN q (X q)) W :=
    (d.change_zero B hB).continuousOn.comp hProj hTail
  have hca (j : Fin 4) : ContinuousOn (fun q => an q j (X q)) W :=
    (d.change_first a ha j).continuousOn.comp hProj hTail
  have hcc : ContinuousOn (fun q => cn q (X q)) W :=
    (d.change_zero c hc).continuousOn.comp hProj hTail
  have hda (j k : Fin 4) : ContinuousOn (fun q => fderiv ℝ (an q k) (X q) (e j)) W :=
    (d.change_first_deriv a ha j k).comp hProj hTail
  have hdc (j : Fin 4) : ContinuousOn (fun q => fderiv ℝ (cn q) (X q) (e j)) W :=
    (d.change_zero_deriv c hc j).comp hProj hTail
  have hF₀ : ContinuousOn (fun q => F q (X q)) W :=
    (cut_joint d.η d.smooth d.V p hp).mono hWide
  have hF₁ (j : Fin 4) : ContinuousOn (fun q => slotD j (F q) (X q)) W :=
    (cut_first_joint d.η d.smooth d.V p hp j).mono hWide
  have hF₂ (j k : Fin 4) : ContinuousOn (fun q => slotD j (slotD k (F q)) (X q)) W :=
    (cut_second_joint d.η d.smooth d.V p hp j k).mono hWide
  exact square_continuous W d.box d.open_box AN BN an cn F X hX han hcn hF
    hAN hBN hca hcc hda hdc hF₀ hF₁ hF₂

#print axioms frozen_continuous

end Knot036.Chart.Window
end
