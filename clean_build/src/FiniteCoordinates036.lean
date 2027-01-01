import RootBalance036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped BigOperators

namespace Knot036.Chart

theorem finite_coordinates {ι M : Type*} [Fintype ι] (U : ι → Set Axis2)
    (p : ι → Axis2 → M) (hp : ∀ i, Set.InjOn (p i) (U i))
    (b : ι → Axis2 → ℝ) (w : ι → M → ℝ)
    (hb : ∀ i, ∀ z ∈ U i, b i z = w i (p i z))
    (F : ι → Axis2 → Axis2) (K : Finset M) (sign : M → ℝ)
    (hS : ∀ y ∈ K, ∑ i, w i y = 1)
    (hU : ∀ i, ∀ y ∈ K, w i y ≠ 0 → y ∈ p i '' U i)
    (hF : ∀ i, ∀ z ∈ U i, F i z = 0 ↔ p i z ∈ K)
    (hJ : ∀ i, ∀ z ∈ U i, F i z = 0 →
      Function.Bijective (fderiv ℝ (F i) z) ∧ jacSign (F i) z = sign (p i z)) :
    ∃ Z : ι → Finset Axis2,
      (∀ i, ∀ z ∈ Z i, z ∈ U i ∧ F i z = 0 ∧ Function.Bijective (fderiv ℝ (F i) z)) ∧
      (∀ i, ∀ z ∈ U i, F i z = 0 → z ∈ Z i) ∧
      (∑ i, ∑ z ∈ Z i, b i z * jacSign (F i) z) = ∑ y ∈ K, sign y := by
  classical
  let T (i : ι) : Set Axis2 := {z | z ∈ U i ∧ F i z = 0}
  have hSub (i : ι) : T i ⊆ U i := fun _ hz => hz.1
  have hMap (i : ι) : MapsTo (p i) (T i) (K : Set M) :=
    fun z hz => (hF i z hz.1).mp hz.2
  have hFinite (i : ι) : (T i).Finite :=
    Set.Finite.of_injOn (hMap i) ((hp i).mono (hSub i)) K.finite_toSet
  let Z (i : ι) : Finset Axis2 := (hFinite i).toFinset
  have hMem (i : ι) (z : Axis2) : z ∈ Z i ↔ z ∈ U i ∧ F i z = 0 :=
    (hFinite i).mem_toFinset
  let r (i : ι) (z : ↥(Z i)) : ↥K :=
    ⟨p i z, (hMap i) ((hMem i z).mp z.property)⟩
  have hr (i : ι) : Function.Injective (r i) := by
    intro x y hxy
    apply Subtype.ext
    exact hp i ((hMem i x).mp x.property).1 ((hMem i y).mp y.property).1
      (congrArg Subtype.val hxy)
  have hRead (i : ι) (z : ↥(Z i)) :
      b i z = w i (r i z) ∧ jacSign (F i) z = sign (r i z) := by
    obtain ⟨hzi, hz0⟩ := (hMem i z).mp z.property
    exact ⟨hb i z hzi, (hJ i z hzi hz0).2⟩
  have hSupp (i : ι) (y : ↥K) (hy : w i y ≠ 0) : y ∈ Set.range (r i) := by
    obtain ⟨z,hzi,hzy⟩ := hU i y y.property hy
    have hz0 : F i z = 0 := (hF i z hzi).mpr (by rw [hzy]; exact y.property)
    exact ⟨⟨z,(hMem i z).mpr ⟨hzi,hz0⟩⟩,Subtype.ext hzy⟩
  refine ⟨Z, ?_, ?_, ?_⟩
  · intro i z hz
    obtain ⟨hzi,hz0⟩ := (hMem i z).mp hz
    exact ⟨hzi,hz0,(hJ i z hzi hz0).1⟩
  · intro i z hzi hz0
    exact (hMem i z).mpr ⟨hzi,hz0⟩
  · calc
      _ = ∑ y : ↥K, sign y :=
        combine_roots b F Z r hr (fun i y => w i y) (fun y => sign y)
          hRead hSupp (fun y => hS y y.property)
      _ = _ := Finset.sum_finset_coe sign K

#print axioms finite_coordinates

end Knot036.Chart
