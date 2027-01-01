import P009HomologyWitnesses
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits

namespace P022Homological

universe u
variable {k : Type u} [Field k]

section Cone

variable {C D : ChainComplex (ModuleCat.{u} k) ℕ} (f : C ⟶ D)

/-- The unshifted nonnegative mapping cone of the literal chain map f.
Its degree zero is D₀ and its degree n+1 is Cₙ × Dₙ₊₁. -/
def coneX (_f : C ⟶ D) : ℕ → ModuleCat.{u} k
  | 0 => D.X 0
  | n+1 => ModuleCat.of k (C.X n × D.X (n+1))

/-- Standard signed cone differential (-d_C, f+d_D). -/
def coneD : ∀ n, coneX f (n+1) ⟶ coneX f n
  | 0 => ModuleCat.ofHom ((f.f 0).hom.coprod (D.d 1 0).hom)
  | n+1 => ModuleCat.ofHom
      (((-(C.d (n+1) n).hom).comp (LinearMap.fst k _ _)).prod
        ((f.f (n+1)).hom.coprod (D.d (n+2) (n+1)).hom))

theorem coneD_sq (n : ℕ) : coneD f (n+1) ≫ coneD f n = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  cases n with
  | zero =>
      change (f.f 0).hom (- (C.d 1 0).hom z.1) +
        (D.d 1 0).hom ((f.f 1).hom z.1 + (D.d 2 1).hom z.2) = 0
      have hc := ConcreteCategory.congr_hom (f.comm 1 0) z.1
      have hd := ConcreteCategory.congr_hom (D.d_comp_d 2 1 0) z.2
      change (D.d 1 0).hom ((f.f 1).hom z.1) =
        (f.f 0).hom ((C.d 1 0).hom z.1) at hc
      change (D.d 1 0).hom ((D.d 2 1).hom z.2) = 0 at hd
      rw [map_neg, map_add, hc, hd, add_zero, neg_add_cancel]
  | succ n =>
      apply Prod.ext
      · change - (C.d (n+1) n).hom (- (C.d (n+2) (n+1)).hom z.1) = 0
        have hd := ConcreteCategory.congr_hom (C.d_comp_d (n+2) (n+1) n) z.1
        change (C.d (n+1) n).hom ((C.d (n+2) (n+1)).hom z.1) = 0 at hd
        rw [map_neg, neg_neg, hd]
      · change (f.f (n+1)).hom (- (C.d (n+2) (n+1)).hom z.1) +
          (D.d (n+2) (n+1)).hom
            ((f.f (n+2)).hom z.1 + (D.d (n+3) (n+2)).hom z.2) = 0
        have hc := ConcreteCategory.congr_hom (f.comm (n+2) (n+1)) z.1
        have hd := ConcreteCategory.congr_hom (D.d_comp_d (n+3) (n+2) (n+1)) z.2
        change (D.d (n+2) (n+1)).hom ((f.f (n+2)).hom z.1) =
          (f.f (n+1)).hom ((C.d (n+2) (n+1)).hom z.1) at hc
        change (D.d (n+2) (n+1)).hom ((D.d (n+3) (n+2)).hom z.2) = 0 at hd
        rw [map_neg, map_add, hc, hd, add_zero, neg_add_cancel]

def cone : ChainComplex (ModuleCat.{u} k) ℕ :=
  ChainComplex.of (coneX f) (coneD f) (coneD_sq f)

@[simp] theorem cone_d (n : ℕ) : (cone f).d (n+1) n = coneD f n :=
  ChainComplex.of_d _ _ n

theorem cone_cycle_components (n : ℕ) (z : (cone f).X (n+1))
    (hz : ((cone f).d (n+1) ((n+1)-1)).hom z = 0) :
    (C.d n (n-1)).hom z.1 = 0 ∧
      (f.f n).hom z.1 + (D.d (n+1) n).hom z.2 = 0 := by
  have hz' : ((cone f).d (n+1) n).hom z = 0 := by
    change ((cone f).d (n+1) n).hom z = 0 at hz
    exact hz
  rw [cone_d] at hz'
  cases n with
  | zero =>
      exact ⟨by simp, hz'⟩
  | succ n =>
      change (- (C.d (n+1) n).hom z.1,
        (f.f (n+1)).hom z.1 + (D.d (n+2) (n+1)).hom z.2) = (0,0) at hz'
      constructor
      · simpa using congrArg Prod.fst hz'
      · exact congrArg Prod.snd hz'

/-- A genuine cycle of the actual signed cone is a genuine boundary,
using both injectivity and surjectivity on homology supplied by QuasiIso. -/
theorem cone_cycle_filling [QuasiIso f] (q : ℕ) (z : (cone f).X q)
    (hz : ((cone f).d q (q-1)).hom z = 0) :
    ∃ w : (cone f).X (q+1), ((cone f).d (q+1) q).hom w = z := by
  cases q with
  | zero =>
      obtain ⟨x, hx, b, hb⟩ := P009Bridge.cycle_lift_of_quasiIso f 0 z (by simp)
      refine ⟨(x,b), ?_⟩
      rw [cone_d]
      change (f.f 0).hom x + (D.d 1 0).hom b = z
      exact (eq_add_of_sub_eq hb).trans (add_comm _ _) |>.symm
  | succ n =>
      obtain ⟨ha, hb⟩ := cone_cycle_components f n z hz
      have hb' : (D.d (n+1) n).hom (-z.2) = (f.f n).hom z.1 := by
        rw [map_neg]
        exact (eq_neg_of_add_eq_zero_left hb).symm
      obtain ⟨c, hc⟩ := P009Bridge.filling_lift_of_quasiIso f n z.1 ha (-z.2) hb'
      have hcy : (D.d (n+1) ((n+1)-1)).hom
          (z.2 + (f.f (n+1)).hom c) = 0 := by
        have he := ConcreteCategory.congr_hom (f.comm (n+1) n) c
        change (D.d (n+1) n).hom ((f.f (n+1)).hom c) =
          (f.f n).hom ((C.d (n+1) n).hom c) at he
        change (D.d (n+1) n).hom (z.2 + (f.f (n+1)).hom c) = 0
        rw [map_add, he, hc]
        simpa only [add_comm] using hb
      obtain ⟨x, hx, b, he⟩ := P009Bridge.cycle_lift_of_quasiIso f (n+1)
        (z.2 + (f.f (n+1)).hom c) hcy
      have hx' : (C.d (n+1) n).hom x = 0 := by
        change (C.d (n+1) n).hom x = 0 at hx
        exact hx
      refine ⟨(x-c,b), ?_⟩
      rw [cone_d]
      apply Prod.ext
      · change - (C.d (n+1) n).hom (x-c) = z.1
        rw [map_sub, hx', hc, zero_sub, neg_neg]
      · change (f.f (n+1)).hom (x-c) + (D.d (n+2) (n+1)).hom b = z.2
        rw [map_sub, ← he]
        abel

end Cone

section Splitting

variable (C : ChainComplex (ModuleCat.{u} k) ℕ)

abbrev cycleSpace (n : ℕ) := LinearMap.ker (C.d n (n-1)).hom

def boundaryToCycles (n : ℕ) : C.X (n+1) →ₗ[k] cycleSpace C n :=
  (C.d (n+1) n).hom.codRestrict _
    (fun x => ConcreteCategory.congr_hom (C.d_comp_d (n+1) n (n-1)) x)

variable (fill : ∀ (n : ℕ) (z : C.X n), (C.d n (n-1)).hom z = 0 →
  ∃ w : C.X (n+1), (C.d (n+1) n).hom w = z)

include fill

theorem boundaryToCycles_surjective (n : ℕ) :
    Function.Surjective (boundaryToCycles C n) := by
  intro z
  obtain ⟨w, hw⟩ := fill n z.val z.property
  exact ⟨w, Subtype.ext hw⟩

/-- A chosen linear section of the literal boundary onto the literal cycles. -/
def cycleSection (n : ℕ) : cycleSpace C n →ₗ[k] C.X (n+1) :=
  Classical.choose ((boundaryToCycles C n).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (boundaryToCycles_surjective C fill n)))

theorem cycleSection_boundary (n : ℕ) (z : cycleSpace C n) :
    (C.d (n+1) n).hom (cycleSection C fill n z) = z.val := by
  exact congrArg Subtype.val (LinearMap.congr_fun
    (Classical.choose_spec ((boundaryToCycles C n).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr (boundaryToCycles_surjective C fill n)))) z)

/-- The split cycle projection x ↦ x-s(dx), including the actual degree zero. -/
def cycleProjection : ∀ n, C.X n →ₗ[k] cycleSpace C n
  | 0 => LinearMap.id.codRestrict _ (fun x => by simp)
  | n+1 =>
      (LinearMap.id - (cycleSection C fill n).comp (boundaryToCycles C n)).codRestrict _
        (by
          intro x
          change (C.d (n+1) ((n+1)-1)).hom
            (x - cycleSection C fill n (boundaryToCycles C n x)) = 0
          change (C.d (n+1) n).hom
            (x - cycleSection C fill n (boundaryToCycles C n x)) = 0
          rw [map_sub, cycleSection_boundary]
          exact sub_self _)

theorem cycleProjection_cycle (n : ℕ) (z : cycleSpace C n) :
    cycleProjection C fill n z.val = z := by
  apply Subtype.ext
  cases n with
  | zero => rfl
  | succ n =>
      have hz : boundaryToCycles C n z.val = 0 := by
        apply Subtype.ext
        change (C.d (n+1) n).hom z.val = 0
        exact z.property
      change z.val - cycleSection C fill n (boundaryToCycles C n z.val) = z.val
      rw [hz, map_zero, sub_zero]

def contractingLinear (n : ℕ) : C.X n →ₗ[k] C.X (n+1) :=
  (cycleSection C fill n).comp (cycleProjection C fill n)

theorem contractingLinear_zero (x : C.X 0) :
    (C.d 1 0).hom (contractingLinear C fill 0 x) = x :=
  cycleSection_boundary C fill 0 (cycleProjection C fill 0 x)

theorem contractingLinear_succ (n : ℕ) (x : C.X (n+1)) :
    contractingLinear C fill n ((C.d (n+1) n).hom x) +
      (C.d (n+2) (n+1)).hom (contractingLinear C fill (n+1) x) = x := by
  change cycleSection C fill n
      (cycleProjection C fill n (boundaryToCycles C n x).val) +
    (C.d (n+2) (n+1)).hom
      (cycleSection C fill (n+1) (cycleProjection C fill (n+1) x)) = x
  rw [cycleProjection_cycle, cycleSection_boundary]
  change cycleSection C fill n (boundaryToCycles C n x) +
    (x - cycleSection C fill n (boundaryToCycles C n x)) = x
  abel

def contractingHomotopy : Homotopy (𝟙 C) 0 where
  hom i j := if h : i+1 = j then
    ModuleCat.ofHom (contractingLinear C fill i) ≫ eqToHom (by rw [h]) else 0
  zero i j h := dif_neg h
  comm i := by
    cases i with
    | zero =>
        rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex]
        simp only [HomologicalComplex.id_f, HomologicalComplex.zero_f, add_zero,
          zero_add, dif_pos rfl, eqToHom_refl, Category.comp_id]
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact (contractingLinear_zero C fill x).symm
    | succ i =>
        rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex]
        simp only [HomologicalComplex.id_f, HomologicalComplex.zero_f, add_zero,
          dif_pos rfl, eqToHom_refl, Category.comp_id]
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact (contractingLinear_succ C fill i x).symm

end Splitting

/-- The actual signed cone is split acyclic, with a linear contraction
constructed from its original cycle and boundary operators. -/
def splitAcyclicCone {C D : ChainComplex (ModuleCat.{u} k) ℕ}
    (f : C ⟶ D) [QuasiIso f] : Homotopy (𝟙 (cone f)) 0 :=
  contractingHomotopy (cone f) (cone_cycle_filling f)

end P022Homological
