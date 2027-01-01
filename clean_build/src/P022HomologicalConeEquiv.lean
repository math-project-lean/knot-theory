import P022HomologicalCone
import P022HomologicalDual

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits

namespace P022Homological

universe u
variable {k : Type u} [Field k]

section Components

variable {C D : ChainComplex (ModuleCat.{u} k) ℕ} (f : C ⟶ D)
variable (H : Homotopy (𝟙 (cone f)) 0)

def coneInr : ∀ n, D.X n →ₗ[k] (cone f).X n
  | 0 => LinearMap.id
  | n+1 => LinearMap.inr k _ _

def coneInl (n : ℕ) : C.X n →ₗ[k] (cone f).X (n+1) := LinearMap.inl k _ _

theorem cone_d_inr (n : ℕ) (y : D.X (n+1)) :
    ((cone f).d (n+1) n).hom (coneInr f (n+1) y) =
      coneInr f n ((D.d (n+1) n).hom y) := by
  rw [cone_d]
  cases n with
  | zero =>
      change (f.f 0).hom 0 + (D.d 1 0).hom y = (D.d 1 0).hom y
      rw [map_zero, zero_add]
  | succ n =>
      change (- (C.d (n+1) n).hom 0,
        (f.f (n+1)).hom 0 + (D.d (n+2) (n+1)).hom y) =
        (0, (D.d (n+2) (n+1)).hom y)
      rw [map_zero, map_zero, neg_zero, zero_add]

theorem cone_contraction_zero (z : (cone f).X 0) :
    ((cone f).d 1 0).hom ((H.hom 0 1).hom z) = z := by
  have h := H.comm 0
  rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex] at h
  simp only [HomologicalComplex.id_f, HomologicalComplex.zero_f,
    zero_add, add_zero] at h
  have hz := ConcreteCategory.congr_hom h z
  change z = ((cone f).d 1 0).hom ((H.hom 0 1).hom z) at hz
  exact hz.symm

theorem cone_contraction_succ (n : ℕ) (z : (cone f).X (n+1)) :
    (H.hom n (n+1)).hom (((cone f).d (n+1) n).hom z) +
      ((cone f).d (n+2) (n+1)).hom ((H.hom (n+1) (n+2)).hom z) = z := by
  have h := H.comm (n+1)
  rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at h
  simp only [HomologicalComplex.id_f, HomologicalComplex.zero_f, add_zero] at h
  have hz := ConcreteCategory.congr_hom h z
  change z = (H.hom n (n+1)).hom (((cone f).d (n+1) n).hom z) +
    ((cone f).d (n+2) (n+1)).hom ((H.hom (n+1) (n+2)).hom z) at hz
  exact hz.symm

/-- The chain inverse is read from the first component of the actual cone
contraction applied to the ordinary-chain summand. -/
def coneInverseComponent (n : ℕ) : D.X n →ₗ[k] C.X n :=
  (LinearMap.fst k _ _).comp ((H.hom n (n+1)).hom.comp (coneInr f n))

def coneTargetHomotopyComponent (n : ℕ) : D.X n →ₗ[k] D.X (n+1) :=
  (LinearMap.snd k _ _).comp ((H.hom n (n+1)).hom.comp (coneInr f n))

def coneSourceHomotopyComponent (n : ℕ) : C.X n →ₗ[k] C.X (n+1) :=
  (LinearMap.fst k _ _).comp ((H.hom (n+1) (n+2)).hom.comp (coneInl f n))

theorem coneInverseComponent_comm (n : ℕ) (y : D.X (n+1)) :
    (C.d (n+1) n).hom (coneInverseComponent f H (n+1) y) =
      coneInverseComponent f H n ((D.d (n+1) n).hom y) := by
  have h := cone_contraction_succ f H n (coneInr f (n+1) y)
  rw [cone_d_inr, cone_d] at h
  have he := congrArg Prod.fst h
  change coneInverseComponent f H n ((D.d (n+1) n).hom y) +
    - (C.d (n+1) n).hom (coneInverseComponent f H (n+1) y) = 0 at he
  exact (eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using he)).symm

def coneInverse : D ⟶ C :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (coneInverseComponent f H n)) (by
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact coneInverseComponent_comm f H n)

theorem coneTargetHomotopy_zero (y : D.X 0) :
    y = (D.d 1 0).hom (coneTargetHomotopyComponent f H 0 y) +
      (f.f 0).hom (coneInverseComponent f H 0 y) := by
  have h := cone_contraction_zero f H y
  rw [cone_d] at h
  change (f.f 0).hom (coneInverseComponent f H 0 y) +
    (D.d 1 0).hom (coneTargetHomotopyComponent f H 0 y) = y at h
  exact h.symm.trans (add_comm _ _)

theorem coneTargetHomotopy_succ (n : ℕ) (y : D.X (n+1)) :
    y = coneTargetHomotopyComponent f H n ((D.d (n+1) n).hom y) +
      (D.d (n+2) (n+1)).hom (coneTargetHomotopyComponent f H (n+1) y) +
      (f.f (n+1)).hom (coneInverseComponent f H (n+1) y) := by
  have h := cone_contraction_succ f H n (coneInr f (n+1) y)
  rw [cone_d_inr, cone_d] at h
  have he := congrArg Prod.snd h
  change coneTargetHomotopyComponent f H n ((D.d (n+1) n).hom y) +
    ((f.f (n+1)).hom (coneInverseComponent f H (n+1) y) +
      (D.d (n+2) (n+1)).hom (coneTargetHomotopyComponent f H (n+1) y)) = y at he
  calc
    y = _ := he.symm
    _ = _ := by abel

theorem coneSourceHomotopy_zero (x : C.X 0) :
    coneInverseComponent f H 0 ((f.f 0).hom x) =
      (C.d 1 0).hom (coneSourceHomotopyComponent f H 0 x) + x := by
  have h := cone_contraction_succ f H 0 (coneInl f 0 x)
  rw [cone_d, cone_d] at h
  have he := congrArg Prod.fst h
  change ((H.hom 0 1).hom ((f.f 0).hom x + (D.d 1 0).hom 0)).1
      + - (C.d 1 0).hom (coneSourceHomotopyComponent f H 0 x) = x at he
  simp only [map_zero, add_zero, ← sub_eq_add_neg] at he
  change coneInverseComponent f H 0 ((f.f 0).hom x) -
    (C.d 1 0).hom (coneSourceHomotopyComponent f H 0 x) = x at he
  exact (eq_add_of_sub_eq he).trans (add_comm _ _)

theorem coneSourceHomotopy_succ (n : ℕ) (x : C.X (n+1)) :
    coneInverseComponent f H (n+1) ((f.f (n+1)).hom x) =
      coneSourceHomotopyComponent f H n ((C.d (n+1) n).hom x) +
      (C.d (n+2) (n+1)).hom (coneSourceHomotopyComponent f H (n+1) x) + x := by
  have h := cone_contraction_succ f H (n+1) (coneInl f (n+1) x)
  rw [cone_d, cone_d] at h
  have he := congrArg Prod.fst h
  change ((H.hom (n+1) (n+2)).hom
      (- (C.d (n+1) n).hom x,
        (f.f (n+1)).hom x + (D.d (n+2) (n+1)).hom 0)).1 +
    - (C.d (n+2) (n+1)).hom (coneSourceHomotopyComponent f H (n+1) x) = x at he
  simp only [map_zero, add_zero] at he
  have hp : (- (C.d (n+1) n).hom x, (f.f (n+1)).hom x) =
      coneInr f (n+1) ((f.f (n+1)).hom x) -
        coneInl f n ((C.d (n+1) n).hom x) := by
    change (- (C.d (n+1) n).hom x, (f.f (n+1)).hom x) =
      (0 - (C.d (n+1) n).hom x, (f.f (n+1)).hom x - 0)
    rw [zero_sub, sub_zero]
  rw [hp, map_sub] at he
  simp only [Prod.fst_sub, ← sub_eq_add_neg] at he
  change coneInverseComponent f H (n+1) ((f.f (n+1)).hom x) -
    coneSourceHomotopyComponent f H n ((C.d (n+1) n).hom x) -
    (C.d (n+2) (n+1)).hom (coneSourceHomotopyComponent f H (n+1) x) = x at he
  calc
    coneInverseComponent f H (n+1) ((f.f (n+1)).hom x) =
        (coneInverseComponent f H (n+1) ((f.f (n+1)).hom x) -
          coneSourceHomotopyComponent f H n ((C.d (n+1) n).hom x) -
          (C.d (n+2) (n+1)).hom (coneSourceHomotopyComponent f H (n+1) x)) +
        coneSourceHomotopyComponent f H n ((C.d (n+1) n).hom x) +
        (C.d (n+2) (n+1)).hom (coneSourceHomotopyComponent f H (n+1) x) := by abel
    _ = _ := by rw [he]; abel

end Components

/-- Assemble degree operators into an actual chain homotopy. -/
def chainHomotopyOfComponents
    {C D : ChainComplex (ModuleCat.{u} k) ℕ} (f g : C ⟶ D)
    (h : ∀ n, C.X n →ₗ[k] D.X (n+1))
    (h0 : ∀ x, (f.f 0).hom x = (D.d 1 0).hom (h 0 x) + (g.f 0).hom x)
    (hs : ∀ n x, (f.f (n+1)).hom x = h n ((C.d (n+1) n).hom x) +
      (D.d (n+2) (n+1)).hom (h (n+1) x) + (g.f (n+1)).hom x) :
    Homotopy f g where
  hom i j := if hij : i+1 = j then
    ModuleCat.ofHom (h i) ≫ eqToHom (by rw [hij]) else 0
  zero i j hij := dif_neg hij
  comm i := by
    cases i with
    | zero =>
        rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex]
        simp only [zero_add, dif_pos rfl, eqToHom_refl, Category.comp_id]
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        exact h0
    | succ i =>
        rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex]
        simp only [dif_pos rfl, eqToHom_refl, Category.comp_id]
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        exact hs i

/-- A contraction of the actual cone yields a homotopy equivalence whose
forward chain map is exactly f and whose inverse is read from that contraction. -/
def coneHomotopyEquiv {C D : ChainComplex (ModuleCat.{u} k) ℕ} (f : C ⟶ D)
    (H : Homotopy (𝟙 (cone f)) 0) : HomotopyEquiv C D where
  hom := f
  inv := coneInverse f H
  homotopyHomInvId := chainHomotopyOfComponents (f ≫ coneInverse f H) (𝟙 C)
    (coneSourceHomotopyComponent f H)
    (coneSourceHomotopy_zero f H) (coneSourceHomotopy_succ f H)
  homotopyInvHomId := (chainHomotopyOfComponents (𝟙 D) (coneInverse f H ≫ f)
    (coneTargetHomotopyComponent f H)
    (coneTargetHomotopy_zero f H) (coneTargetHomotopy_succ f H)).symm

/-- The canonical cone-based chain equivalence of the given quasi-isomorphism. -/
def equivalenceFromSplitCone {C D : ChainComplex (ModuleCat.{u} k) ℕ}
    (f : C ⟶ D) [QuasiIso f] : HomotopyEquiv C D :=
  coneHomotopyEquiv f (splitAcyclicCone f)

@[simp] theorem equivalenceFromSplitCone_hom
    {C D : ChainComplex (ModuleCat.{u} k) ℕ} (f : C ⟶ D) [QuasiIso f] :
    (equivalenceFromSplitCone f).hom = f := rfl

/-- Contravariant cochain equivalence through the explicit split cone. -/
def cochainEquivalenceFromSplitCone {C D : ChainComplex (ModuleCat.{u} k) ℕ}
    (f : C ⟶ D) [QuasiIso f] (E : ModuleCat.{u} k) :
    HomotopyEquiv (dualComplex D E) (dualComplex C E) :=
  dualHomotopyEquiv (equivalenceFromSplitCone f) E

@[simp] theorem cochainEquivalenceFromSplitCone_hom
    {C D : ChainComplex (ModuleCat.{u} k) ℕ}
    (f : C ⟶ D) [QuasiIso f] (E : ModuleCat.{u} k) :
    (cochainEquivalenceFromSplitCone f E).hom = dualMap f E := rfl

/-- The cohomology isomorphism genuinely depends on the explicit cone
splitting and has the original contravariant precomposition as its forward map. -/
def cohomologyIsoFromSplitCone {C D : ChainComplex (ModuleCat.{u} k) ℕ}
    (f : C ⟶ D) [QuasiIso f] (E : ModuleCat.{u} k) (n : ℕ) :
    (dualComplex D E).homology n ≅ (dualComplex C E).homology n :=
  (cochainEquivalenceFromSplitCone f E).toHomologyIso n

@[simp] theorem cohomologyIsoFromSplitCone_hom
    {C D : ChainComplex (ModuleCat.{u} k) ℕ}
    (f : C ⟶ D) [QuasiIso f] (E : ModuleCat.{u} k) (n : ℕ) :
    (cohomologyIsoFromSplitCone f E n).hom =
      HomologicalComplex.homologyMap (dualMap f E) n := rfl

@[simp] theorem cohomologyIsoFromSplitCone_inv
    {C D : ChainComplex (ModuleCat.{u} k) ℕ}
    (f : C ⟶ D) [QuasiIso f] (E : ModuleCat.{u} k) (n : ℕ) :
    (cohomologyIsoFromSplitCone f E n).inv =
      HomologicalComplex.homologyMap
        (dualMap (equivalenceFromSplitCone f).inv E) n := rfl

/-- An ordinary representative of the inverse cohomology class, produced
by the first component of the same split cone contraction. -/
def inverseCochainFromSplitCone
    {C D : ChainComplex (ModuleCat.{u} k) ℕ}
    (f : C ⟶ D) [QuasiIso f] (E : ModuleCat.{u} k) (n : ℕ)
    (a : C.X n ⟶ E) : D.X n ⟶ E :=
  (equivalenceFromSplitCone f).inv.f n ≫ a

theorem inverseCochainFromSplitCone_closed
    {C D : ChainComplex (ModuleCat.{u} k) ℕ}
    (f : C ⟶ D) [QuasiIso f] (E : ModuleCat.{u} k) (n : ℕ)
    (a : C.X n ⟶ E) (ha : C.d (n+1) n ≫ a = 0) :
    D.d (n+1) n ≫ inverseCochainFromSplitCone f E n a = 0 := by
  unfold inverseCochainFromSplitCone
  rw [← Category.assoc, ← (equivalenceFromSplitCone f).inv.comm (n+1) n,
    Category.assoc, ha, comp_zero]

/-- The exact difference between an admissible closed representative and
the pullback of its cone-defined ordinary inverse is the displayed coboundary. -/
theorem inverseCochainFromSplitCone_coboundary
    {C D : ChainComplex (ModuleCat.{u} k) ℕ}
    (f : C ⟶ D) [QuasiIso f] (E : ModuleCat.{u} k) (n : ℕ)
    (a : C.X (n+1) ⟶ E) (ha : C.d (n+2) (n+1) ≫ a = 0) :
    a - f.f (n+1) ≫ inverseCochainFromSplitCone f E (n+1) a =
      C.d (n+1) n ≫
        ((equivalenceFromSplitCone f).homotopyHomInvId.symm.hom n (n+1) ≫ a) := by
  simpa only [inverseCochainFromSplitCone, HomologicalComplex.comp_f,
    equivalenceFromSplitCone_hom, Category.assoc]
    using closed_homotopy_coboundary
      (equivalenceFromSplitCone f).homotopyHomInvId.symm E n a ha

theorem inverseCochainFromSplitCone_zero
    {C D : ChainComplex (ModuleCat.{u} k) ℕ}
    (f : C ⟶ D) [QuasiIso f] (E : ModuleCat.{u} k)
    (a : C.X 0 ⟶ E) (ha : C.d 1 0 ≫ a = 0) :
    a = f.f 0 ≫ inverseCochainFromSplitCone f E 0 a := by
  simpa only [inverseCochainFromSplitCone, HomologicalComplex.comp_f,
    equivalenceFromSplitCone_hom, Category.assoc]
    using closed_homotopy_zero (equivalenceFromSplitCone f).homotopyHomInvId.symm E a ha

/-- The other composite has an exact coboundary readback on the original
ordinary closed representative. -/
theorem pullback_inverseCochainFromSplitCone_coboundary
    {C D : ChainComplex (ModuleCat.{u} k) ℕ}
    (f : C ⟶ D) [QuasiIso f] (E : ModuleCat.{u} k) (n : ℕ)
    (b : D.X (n+1) ⟶ E) (hb : D.d (n+2) (n+1) ≫ b = 0) :
    b - inverseCochainFromSplitCone f E (n+1) (f.f (n+1) ≫ b) =
      D.d (n+1) n ≫
        ((equivalenceFromSplitCone f).homotopyInvHomId.symm.hom n (n+1) ≫ b) := by
  simpa only [inverseCochainFromSplitCone, HomologicalComplex.comp_f,
    equivalenceFromSplitCone_hom, Category.assoc]
    using closed_homotopy_coboundary
      (equivalenceFromSplitCone f).homotopyInvHomId.symm E n b hb

theorem pullback_inverseCochainFromSplitCone_zero
    {C D : ChainComplex (ModuleCat.{u} k) ℕ}
    (f : C ⟶ D) [QuasiIso f] (E : ModuleCat.{u} k)
    (b : D.X 0 ⟶ E) (hb : D.d 1 0 ≫ b = 0) :
    b = inverseCochainFromSplitCone f E 0 (f.f 0 ≫ b) := by
  simpa only [inverseCochainFromSplitCone, HomologicalComplex.comp_f,
    equivalenceFromSplitCone_hom, Category.assoc]
    using closed_homotopy_zero (equivalenceFromSplitCone f).homotopyInvHomId.symm E b hb

end P022Homological
