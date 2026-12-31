import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# An actual circle map from an integer Cech cocycle and a partition of unity

SOURCE ONLY: this draft has not been executed in Lean.  The input is an honest
open cover and integer constants with the pointwise triple-overlap cocycle law.
No circle map, path-lifting provider, winding identity, or geometric framing is
assumed.  The arbitrary and independent universes of X and I are preserved.

The sign convention is a_i = sum_k phi_k * d_ik.  Hence a_i - a_j = d_ij on
U_i intersect U_j.  The actual quotient classes glue to AddCircle (1 : R).
-/

noncomputable section

set_option autoImplicit false

open Set Function
open scoped BigOperators Topology

universe u v

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualCechPartitionCircle

/-- The actual globally continuous weighted real potential, not a provider. -/
def localPotential (X : Type u) (I : Type v) [TopologicalSpace X]
    (phi : PartitionOfUnity I X Set.univ) (d : I → I → ℤ) (i : I) : C(X, ℝ) where
  toFun x := ∑ᶠ k, phi k x * (d i k : ℝ)
  continuous_toFun := by
    simpa only [smul_eq_mul] using
      (phi.continuous_finsum_smul
        (g := fun k (_ : X) => (d i k : ℝ))
        (fun _ _ _ => continuousAt_const))

/-- At a point of a cover member the triple law forces the diagonal to vanish. -/
theorem transition_diagonal :
    ∀ (X : Type u) (I : Type v) (U : I → Set X) (d : I → I → ℤ)
      (hcocycle : ∀ (i j k : I) (x : X), x ∈ U i → x ∈ U j → x ∈ U k →
        d i j + d j k = d i k)
      (i : I) (x : X), x ∈ U i → d i i = 0 := by
  intro X I U d hcocycle i x hxi
  apply add_left_cancel (a := d i i)
  simpa only [add_zero] using hcocycle i i i x hxi hxi hxi

/-- At an overlap the same triple law forces the two ordered transitions to sum to zero. -/
theorem transition_skew_sum :
    ∀ (X : Type u) (I : Type v) (U : I → Set X) (d : I → I → ℤ)
      (hcocycle : ∀ (i j k : I) (x : X), x ∈ U i → x ∈ U j → x ∈ U k →
        d i j + d j k = d i k)
      (i j : I) (x : X), x ∈ U i → x ∈ U j → d i j + d j i = 0 := by
  intro X I U d hcocycle i j x hxi hxj
  exact (hcocycle i j i x hxi hxj hxi).trans
    (transition_diagonal X I U d hcocycle i x hxi)

/-- The exact real difference, using only genuine subordinate POU support and the triple law. -/
theorem localPotential_sub :
    ∀ (X : Type u) (I : Type v) [TopologicalSpace X]
      (U : I → Set X) (d : I → I → ℤ)
      (hcocycle : ∀ (i j k : I) (x : X), x ∈ U i → x ∈ U j → x ∈ U k →
        d i j + d j k = d i k)
      (phi : PartitionOfUnity I X Set.univ) (hsub : phi.IsSubordinate U)
      (i j : I) (x : X), x ∈ U i → x ∈ U j →
      localPotential X I phi d i x - localPotential X I phi d j x = (d i j : ℝ) := by
  intro X I _ U d hcocycle phi hsub i j x hxi hxj
  have hphi : Function.HasFiniteSupport (fun k => phi k x) :=
    phi.locallyFinite.point_finite x
  have hi : Function.HasFiniteSupport (fun k => phi k x * (d i k : ℝ)) :=
    hphi.mul_left (fun k => (d i k : ℝ))
  have hj : Function.HasFiniteSupport (fun k => phi k x * (d j k : ℝ)) :=
    hphi.mul_left (fun k => (d j k : ℝ))
  change (∑ᶠ k, phi k x * (d i k : ℝ)) -
    (∑ᶠ k, phi k x * (d j k : ℝ)) = (d i j : ℝ)
  calc
    (∑ᶠ k, phi k x * (d i k : ℝ)) - (∑ᶠ k, phi k x * (d j k : ℝ)) =
        ∑ᶠ k, (phi k x * (d i k : ℝ) - phi k x * (d j k : ℝ)) :=
      (finsum_sub_distrib hi hj).symm
    _ = ∑ᶠ k, phi k x * (d i j : ℝ) := by
      apply finsum_congr
      intro k
      by_cases hk : phi k x = 0
      · simp only [hk, zero_mul, sub_self]
      · have hxk : x ∈ U k :=
          hsub k (subset_closure (show x ∈ Function.support (phi k) from hk))
        have hc : (d i j : ℝ) + (d j k : ℝ) = (d i k : ℝ) := by
          simpa only [Int.cast_add] using
            congrArg (fun n : ℤ => (n : ℝ)) (hcocycle i j k x hxi hxj hxk)
        have hd : (d i k : ℝ) - (d j k : ℝ) = (d i j : ℝ) :=
          sub_eq_iff_eq_add.mpr hc.symm
        rw [← mul_sub, hd]
    _ = (∑ᶠ k, phi k x) * (d i j : ℝ) :=
      (finsum_mul (fun k => phi k x) (d i j : ℝ)).symm
    _ = (d i j : ℝ) := by
      rw [phi.sum_eq_one (Set.mem_univ x), one_mul]

private def localCircleMap (X : Type u) (I : Type v) [TopologicalSpace X]
    (U : I → Set X) (phi : PartitionOfUnity I X Set.univ)
    (d : I → I → ℤ) (i : I) : C(U i, AddCircle (1 : ℝ)) where
  toFun x := (localPotential X I phi d i x : AddCircle (1 : ℝ))
  continuous_toFun :=
    (AddCircle.continuous_mk' (1 : ℝ)).comp
      ((localPotential X I phi d i).continuous.comp continuous_subtype_val)

private theorem localCircleMap_agree (X : Type u) (I : Type v) [TopologicalSpace X]
    (U : I → Set X) (d : I → I → ℤ)
    (hcocycle : ∀ (i j k : I) (x : X), x ∈ U i → x ∈ U j → x ∈ U k →
      d i j + d j k = d i k)
    (phi : PartitionOfUnity I X Set.univ) (hsub : phi.IsSubordinate U) :
    ∀ (i j : I) (x : X) (hxi : x ∈ U i) (hxj : x ∈ U j),
      localCircleMap X I U phi d i ⟨x, hxi⟩ =
        localCircleMap X I U phi d j ⟨x, hxj⟩ := by
  intro i j x hxi hxj
  change (localPotential X I phi d i x : AddCircle (1 : ℝ)) =
    (localPotential X I phi d j x : AddCircle (1 : ℝ))
  apply sub_eq_zero.mp
  rw [← AddCircle.coe_sub, localPotential_sub X I U d hcocycle phi hsub i j x hxi hxj]
  exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨d i j, by simp⟩

private theorem cover_nhds (X : Type u) (I : Type v) [TopologicalSpace X]
    (U : I → Set X) (hopen : ∀ i, IsOpen (U i))
    (hcover : ∀ x : X, ∃ i : I, x ∈ U i) :
    ∀ x : X, ∃ i : I, U i ∈ 𝓝 x := by
  intro x
  rcases hcover x with ⟨i, hxi⟩
  exact ⟨i, (hopen i).mem_nhds hxi⟩

/-- The actual global continuous map is the glued quotient of the weighted potentials. -/
def circleMap (X : Type u) (I : Type v) [TopologicalSpace X]
    (U : I → Set X) (hopen : ∀ i, IsOpen (U i))
    (hcover : ∀ x : X, ∃ i : I, x ∈ U i) (d : I → I → ℤ)
    (hcocycle : ∀ (i j k : I) (x : X), x ∈ U i → x ∈ U j → x ∈ U k →
      d i j + d j k = d i k)
    (phi : PartitionOfUnity I X Set.univ) (hsub : phi.IsSubordinate U) :
    C(X, AddCircle (1 : ℝ)) :=
  ContinuousMap.liftCover U (localCircleMap X I U phi d)
    (localCircleMap_agree X I U d hcocycle phi hsub)
    (cover_nhds X I U hopen hcover)

/-- On every original cover member the glued map equals the actual local quotient class. -/
theorem circleMap_local_formula :
    ∀ (X : Type u) (I : Type v) [TopologicalSpace X]
      (U : I → Set X) (hopen : ∀ i, IsOpen (U i))
      (hcover : ∀ x : X, ∃ i : I, x ∈ U i) (d : I → I → ℤ)
      (hcocycle : ∀ (i j k : I) (x : X), x ∈ U i → x ∈ U j → x ∈ U k →
        d i j + d j k = d i k)
      (phi : PartitionOfUnity I X Set.univ) (hsub : phi.IsSubordinate U)
      (i : I) (x : X), x ∈ U i →
      circleMap X I U hopen hcover d hcocycle phi hsub x =
        (localPotential X I phi d i x : AddCircle (1 : ℝ)) := by
  intro X I _ U hopen hcover d hcocycle phi hsub i x hxi
  exact ContinuousMap.liftCover_coe
    (S := U) (φ := localCircleMap X I U phi d)
    (hφ := localCircleMap_agree X I U d hcocycle phi hsub)
    (hS := cover_nhds X I U hopen hcover) (i := i) ⟨x, hxi⟩

/-- A normal paracompact space admits this construction for every honest indexed open cover.
The output includes an actual subordinate POU, exact real differences, and an actual circle map.
No assertion about winding, a character chi, polar normal charts, or a framing is made. -/
theorem exists_integer_cech_circle_realization :
    ∀ (X : Type u) (I : Type v) [TopologicalSpace X] [NormalSpace X] [ParacompactSpace X]
      (U : I → Set X) (hopen : ∀ i, IsOpen (U i))
      (hcover : ∀ x : X, ∃ i : I, x ∈ U i) (d : I → I → ℤ)
      (hcocycle : ∀ (i j k : I) (x : X), x ∈ U i → x ∈ U j → x ∈ U k →
        d i j + d j k = d i k),
      ∃ phi : PartitionOfUnity I X Set.univ, phi.IsSubordinate U ∧
        ∃ F : C(X, AddCircle (1 : ℝ)),
          (∀ (i : I) (x : X), x ∈ U i →
            F x = (localPotential X I phi d i x : AddCircle (1 : ℝ))) ∧
          (∀ (i j : I) (x : X), x ∈ U i → x ∈ U j →
            localPotential X I phi d i x - localPotential X I phi d j x = (d i j : ℝ)) := by
  intro X I _ _ _ U hopen hcover d hcocycle
  have hU : (Set.univ : Set X) ⊆ ⋃ i, U i := by
    intro x _
    rcases hcover x with ⟨i, hxi⟩
    exact Set.mem_iUnion.mpr ⟨i, hxi⟩
  rcases PartitionOfUnity.exists_isSubordinate isClosed_univ U hopen hU with ⟨phi, hsub⟩
  refine ⟨phi, hsub, circleMap X I U hopen hcover d hcocycle phi hsub, ?_, ?_⟩
  · exact circleMap_local_formula X I U hopen hcover d hcocycle phi hsub
  · exact localPotential_sub X I U d hcocycle phi hsub

-- Full bare-type Props for every public DATA declaration.  There is no ambient
-- section variable hiding either universe, the topology, cover, or cocycle input.
theorem localPotential_full_data_guard : ((@localPotential.{u, v} :
    ∀ (X : Type u) (I : Type v) [TopologicalSpace X]
      (phi : PartitionOfUnity I X Set.univ) (d : I → I → ℤ) (i : I), C(X, ℝ)) =
      @localPotential.{u, v}) := rfl

theorem circleMap_full_data_guard : ((@circleMap.{u, v} :
    ∀ (X : Type u) (I : Type v) [TopologicalSpace X]
      (U : I → Set X) (hopen : ∀ i, IsOpen (U i))
      (hcover : ∀ x : X, ∃ i : I, x ∈ U i) (d : I → I → ℤ)
      (hcocycle : ∀ (i j k : I) (x : X), x ∈ U i → x ∈ U j → x ∈ U k →
        d i j + d j k = d i k)
      (phi : PartitionOfUnity I X Set.univ) (hsub : phi.IsSubordinate U),
      C(X, AddCircle (1 : ℝ))) = @circleMap.{u, v}) := rfl

end KnotHolonomy.ProofExecution20261021.Task0304ActualCechPartitionCircle