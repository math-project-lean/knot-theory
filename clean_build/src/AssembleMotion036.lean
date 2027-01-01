import TransferMotion036
import SumMotion036
import RootBalance036
import TransportPhase036

noncomputable section

open Set Filter MeasureTheory Topology
open scoped ContDiff BigOperators

namespace Knot036.Chart

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

def phaseCompatible (a d e h : Axis2 → ℝ) (f g P : Axis2 → Axis2) (x : Axis2) : Prop :=
  ∃ Q : Axis2 → Axis2 →L[ℝ] Axis2,
    DifferentiableAt ℝ Q x ∧
    (∀ᶠ y in 𝓝 x, g (P y) = Q y (f y)) ∧
    normTwo (Q x (f x)) = normTwo (f x) ∧
    (Q x).det * (Q x).det = 1 ∧
    (Q x).det * (fderiv ℝ P x).det = |(fderiv ℝ P x).det| ∧
    ∀ v z, fderiv ℝ Q x v z +
        pairRead e h (P x) (fderiv ℝ P x v) • planeTurn (Q x z) =
      Q x (pairRead a d x v • planeTurn z)

theorem motion_balance {ι : Type*} [Fintype ι] (U : ι → Set Axis2)
    (b a d : ι → Axis2 → ℝ) (f : ι → Axis2 → Axis2) (Z : ι → Finset Axis2)
    (hu : ∀ i, IsOpen (U i)) (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hk : ∀ i, HasCompactSupport (b i)) (hK : ∀ i, tsupport (b i) ⊆ U i)
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) (U i)) (hd : ∀ i, ContDiffOn ℝ ∞ (d i) (U i))
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (U i))
    (hZ : ∀ i, ∀ z ∈ Z i, z ∈ U i ∧ f i z = 0 ∧ Function.Bijective (fderiv ℝ (f i) z))
    (hs : ∀ i, ∀ z ∈ tsupport (b i), f i z = 0 → z ∈ Z i)
    (w : ι → ι → Axis2 → ℝ) (O : ι → ι → Set Axis2) (P : ι → ι → Axis2 → Axis2)
    (hO : ∀ i j, IsOpen (O i j)) (hoU : ∀ i j, O i j ⊆ U i)
    (hw : ∀ i j, ContDiffOn ℝ ∞ (w i j) (U i)) (hw0 : ∀ i j y, 0 ≤ w i j y)
    (hw1 : ∀ i, ∀ x ∈ U i, ∑ j, w i j x = 1)
    (hOw : ∀ i j, ∀ x ∈ U i, w i j x ≠ 0 → x ∈ O i j)
    (hP : ∀ i j, Set.BijOn (P i j) (O i j) (O j i))
    (hdP : ∀ i j, ∀ x ∈ O i j, DifferentiableAt ℝ (P i j) x)
    (hwp : ∀ i j, ∀ x ∈ O i j, b i x = w j i (P i j x) ∧ w i j x = b j (P i j x))
    (hpc : ∀ i j, ∀ x ∈ O i j,
      phaseCompatible (a i) (d i) (a j) (d j) (f i) (f j) (P i j) x) :
    (∑ i, ∫ x, movingBoundary (b i) (a i) (d i) x / (-2 * Real.pi)) =
      ∑ i, ∑ z ∈ Z i, b i z * jacSign (f i) z := by
  apply root_balance U b a d f Z hu hb hk hK ha hd hf hZ hs
  intro t ht
  let A (i : ι) : Axis2 → ℝ := adjustedSlot t (f i) (a i) 0
  let D (i : ι) : Axis2 → ℝ := adjustedSlot t (f i) (d i) 1
  have hA (i : ι) : ContDiffOn ℝ ∞ (A i) (U i) :=
    adjusted_smooth (hu i) (hf i) (ha i) ht 0
  have hD (i : ι) : ContDiffOn ℝ ∞ (D i) (U i) :=
    adjusted_smooth (hu i) (hf i) (hd i) ht 1
  have hW (i j : ι) : DifferentiableOn ℝ (w i j) (U i) :=
    (hw i j).differentiableOn (by simp)
  have hF (i : ι) (x : Axis2) (hx : x ∈ U i) : DifferentiableAt ℝ (f i) x :=
    ((hf i).contDiffAt ((hu i).mem_nhds hx)).differentiableAt (by simp)
  have hI (i j : ι) :
      Integrable (fun x => w i j x * movingBoundary (b i) (A i) (D i) x) volume ∧
      Integrable (fun x => b i x * movingBoundary (w i j) (A i) (D i) x) volume :=
    motion_integrables (hu i) (hb i) (hk i) (hK i) (hA i) (hD i) (hw i j)
  refine summed_motion U b A D w hu hK hW hw1 (fun i j => (hI i j).1)
    (fun i j => (hI i j).2) ?_
  intro i j
  refine motion_transfer (U i) (U j) (O i j) (O j i)
    (b i) (b j) (A i) (D i) (A j) (D j) (w i j) (w j i) (P i j)
    (hO i j) (hO j i) (hoU i j) (hoU j i) (hK i) (hK j)
    (hOw i j) (hOw j i) (hw0 j i)
    (fun y hy => (hW j i).differentiableAt ((hu j).mem_nhds hy))
    (hP i j) (hdP i j) (hwp i j) ?_
  intro x hx
  have hCompat := hpc i j x hx
  unfold phaseCompatible at hCompat
  obtain ⟨Q, hQ, he, hn, hdet, hOrient, hConn⟩ := hCompat
  have hy : P i j x ∈ U j := hoU j i ((hP i j).mapsTo hx)
  exact transport_phase t (a i) (d i) (a j) (d j) (f i) (f j) (P i j) Q x
    (hF j (P i j x) hy) (hF i x (hoU i j hx)) (hdP i j x hx)
    hQ he hn hdet hOrient hConn

#print axioms phaseCompatible
#print axioms motion_balance

end Knot036.Chart
end
