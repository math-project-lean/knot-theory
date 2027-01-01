import OperatorSquare

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 850000

open Set
open scoped ContDiff BigOperators

namespace Knot036.Chart

local notation "e" j:arg => EuclideanSpace.single j (1 : ℝ)

theorem square_continuous {Y : Type*} [TopologicalSpace Y]
    (S : Set Y) (U : Set Plane) (hu : IsOpen U)
    (A : Y → FirstMatrix) (B : Y → ZeroMatrix)
    (a : Y → FirstMatrix) (b : Y → ZeroMatrix)
    (f : Y → Plane → Fibre) (x : Y → Plane) (hx : MapsTo x S U)
    (ha : ∀ y ∈ S, ∀ j, ContDiffOn ℝ ∞ (a y j) U)
    (hb : ∀ y ∈ S, ContDiffOn ℝ ∞ (b y) U)
    (hf : ∀ y ∈ S, ContDiff ℝ ∞ (f y))
    (hA : ∀ j, ContinuousOn (fun y => A y j (x y)) S)
    (hB : ContinuousOn (fun y => B y (x y)) S)
    (hca : ∀ j, ContinuousOn (fun y => a y j (x y)) S)
    (hcb : ContinuousOn (fun y => b y (x y)) S)
    (hda : ∀ j k, ContinuousOn (fun y => fderiv ℝ (a y k) (x y) (e j)) S)
    (hdb : ∀ j, ContinuousOn (fun y => fderiv ℝ (b y) (x y) (e j)) S)
    (hf0 : ContinuousOn (fun y => f y (x y)) S)
    (hf1 : ∀ j, ContinuousOn (fun y => slotD j (f y) (x y)) S)
    (hf2 : ∀ j k, ContinuousOn (fun y => slotD j (slotD k (f y)) (x y)) S) :
    ContinuousOn (fun y => operate (a y) (b y) (f y) (x y)) S ∧
    ContinuousOn (fun y => operate (A y) (B y) (operate (a y) (b y) (f y)) (x y)) S := by
  constructor
  · change ContinuousOn
      (fun y => b y (x y) (f y (x y)) + ∑ j, a y j (x y) (slotD j (f y) (x y))) S
    exact (hcb.clm_apply hf0).add
      (continuousOn_finsetSum _ (fun j _ => (hca j).clm_apply (hf1 j)))
  · have hZero : ContinuousOn (fun y =>
        B y (x y) (b y (x y) (f y (x y))) +
          ∑ j, A y j (x y) (fderiv ℝ (b y) (x y) (e j) (f y (x y)))) S :=
      (hB.clm_apply (hcb.clm_apply hf0)).add
        (continuousOn_finsetSum _ (fun j _ => (hA j).clm_apply ((hdb j).clm_apply hf0)))
    have hOne (k : Fin 4) : ContinuousOn (fun y =>
        B y (x y) (a y k (x y) (slotD k (f y) (x y))) +
          A y k (x y) (b y (x y) (slotD k (f y) (x y))) +
          ∑ j, A y j (x y) (fderiv ℝ (a y k) (x y) (e j) (slotD k (f y) (x y)))) S :=
      ((hB.clm_apply ((hca k).clm_apply (hf1 k))).add
        ((hA k).clm_apply (hcb.clm_apply (hf1 k)))).add
        (continuousOn_finsetSum _ (fun j _ => (hA j).clm_apply ((hda j k).clm_apply (hf1 k))))
    have hTwo (j k : Fin 4) : ContinuousOn (fun y =>
        A y j (x y) (a y k (x y) (slotD j (slotD k (f y)) (x y)))) S :=
      (hA j).clm_apply ((hca k).clm_apply (hf2 j k))
    have hOneSum := continuousOn_finsetSum Finset.univ (fun k _ => hOne k)
    have hTwoSum :=
      continuousOn_finsetSum Finset.univ (fun j _ =>
        continuousOn_finsetSum Finset.univ (fun k _ => hTwo j k))
    exact ((hZero.add hOneSum).add hTwoSum).congr
      (fun y hy => operate_operate (A y) (B y) (a y) (b y) U hu (ha y hy)
        (hb y hy) (f y) (hf y hy).contDiffOn (x y) (hx hy))

#print axioms square_continuous

end Knot036.Chart
