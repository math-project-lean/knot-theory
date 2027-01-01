import P009HomologyWitnesses

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false

open CategoryTheory CategoryTheory.Limits

namespace P022Homological

universe u
variable {R : Type u} [Ring R]

/-- A cycle modulo the image of a degreewise injective quasi-isomorphism
is the sum of an image and an actual boundary. The target chain and the
comparison map are retained literally. -/
theorem relative_cycle_lift_of_quasiIso
    {K L : ChainComplex (ModuleCat.{u} R) ℕ} (f : K ⟶ L) [QuasiIso f]
    (hf : ∀ n, Function.Injective (f.f n).hom)
    (q : ℕ) (y : L.X q)
    (hy : ∃ a : K.X (q-1), (L.d q (q-1)).hom y = (f.f (q-1)).hom a) :
    ∃ (x : K.X q) (b : L.X (q+1)),
      y = (f.f q).hom x + (L.d (q+1) q).hom b := by
  cases q with
  | zero =>
      have hz : (L.d 0 (0-1)).hom y = 0 := by simp
      obtain ⟨x, hx, b, hb⟩ := P009Bridge.cycle_lift_of_quasiIso f 0 y hz
      exact ⟨x, b, by rw [← hb]; abel⟩
  | succ q =>
      obtain ⟨a, ha⟩ := hy
      have ha' : (L.d (q+1) q).hom y = (f.f q).hom a := by simpa using ha
      have hac : (K.d q (q-1)).hom a = 0 := by
        apply hf (q-1)
        rw [map_zero]
        calc
          (f.f (q-1)).hom ((K.d q (q-1)).hom a) =
              (L.d q (q-1)).hom ((f.f q).hom a) :=
            (ConcreteCategory.congr_hom (f.comm q (q-1)) a).symm
          _ = (L.d q (q-1)).hom ((L.d (q+1) q).hom y) := by rw [ha']
          _ = 0 := ConcreteCategory.congr_hom (L.d_comp_d (q+1) q (q-1)) y
      obtain ⟨c, hc⟩ := P009Bridge.filling_lift_of_quasiIso f q a hac y ha'
      have hzc : (L.d (q+1) ((q+1)-1)).hom
          (y - (f.f (q+1)).hom c) = 0 := by
        have he := ConcreteCategory.congr_hom (f.comm (q+1) q) c
        change (L.d (q+1) q).hom ((f.f (q+1)).hom c) =
          (f.f q).hom ((K.d (q+1) q).hom c) at he
        change (L.d (q+1) q).hom (y - (f.f (q+1)).hom c) = 0
        rw [map_sub, he, hc, ha', sub_self]
      obtain ⟨z, hz, b, hb⟩ := P009Bridge.cycle_lift_of_quasiIso f (q+1)
        (y - (f.f (q+1)).hom c) hzc
      refine ⟨c + z, b, ?_⟩
      rw [map_add, ← hb]
      abel

/-- Categorical monomorphism version of the same relative lifting statement. -/
theorem relative_cycle_lift_of_mono_quasiIso
    {K L : ChainComplex (ModuleCat.{u} R) ℕ} (f : K ⟶ L) [QuasiIso f]
    [∀ n, Mono (f.f n)] (q : ℕ) (y : L.X q)
    (hy : ∃ a : K.X (q-1), (L.d q (q-1)).hom y = (f.f (q-1)).hom a) :
    ∃ (x : K.X q) (b : L.X (q+1)),
      y = (f.f q).hom x + (L.d (q+1) q).hom b :=
  relative_cycle_lift_of_quasiIso f
    (fun n => (ModuleCat.mono_iff_injective (f.f n)).mp inferInstance) q y hy

end P022Homological
