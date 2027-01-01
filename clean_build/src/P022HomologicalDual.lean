import P009HomologyWitnesses
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits

namespace P022Homological

universe u
variable {k : Type u} [Field k]

/-- Linear extension along the actual differential. This is the elementary
field-linear factorization used for coboundary representatives. -/
theorem factor_of_ker_le {A B E : Type u}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup E]
    [Module k A] [Module k B] [Module k E]
    (d : A →ₗ[k] B) (a : A →ₗ[k] E) (h : d.ker ≤ a.ker) :
    ∃ b : B →ₗ[k] E, b.comp d = a := by
  let z : d.range →ₗ[k] E :=
    (d.ker.liftQ a h).comp d.quotKerEquivRange.symm.toLinearMap
  obtain ⟨b, hb⟩ := z.exists_extend
  refine ⟨b, ?_⟩
  ext x
  have hx := LinearMap.congr_fun hb (d.rangeRestrict x)
  change b (d x) = z (d.rangeRestrict x) at hx
  change b (d x) = a x
  rw [hx]
  change (d.ker.liftQ a h) (d.quotKerEquivRange.symm ⟨d x, ⟨x, rfl⟩⟩) = a x
  rw [LinearMap.quotKerEquivRange_symm_apply_image]
  rfl

/-- A closed functional on the source of an actual quasi-isomorphism is
the pullback of a closed target functional modulo an actual coboundary. -/
theorem dual_short_cycle_lift_of_quasiIso
    {S T : ShortComplex (ModuleCat.{u} k)} (f : S ⟶ T)
    [ShortComplex.QuasiIso f] (E : ModuleCat.{u} k)
    (a : S.X₂ ⟶ E) (ha : S.f ≫ a = 0) :
    ∃ b : T.X₂ ⟶ E, T.f ≫ b = 0 ∧
      ∃ e : S.X₃ ⟶ E, a - f.τ₂ ≫ b = S.g ≫ e := by
  let aZ : LinearMap.ker S.g.hom →ₗ[k] E :=
    a.hom.comp (LinearMap.ker S.g.hom).subtype
  have haZ : S.moduleCatToCycles.range ≤ aZ.ker := by
    rintro z ⟨w, rfl⟩
    exact ConcreteCategory.congr_hom ha w
  let aH := S.moduleCatToCycles.range.liftQ aZ haZ
  let eH := LinearEquiv.ofBijective (P009Bridge.quotientMap f)
    (P009Bridge.quotientMap_bijective f)
  let bZ : LinearMap.ker T.g.hom →ₗ[k] E :=
    (aH.comp eH.symm.toLinearMap).comp T.moduleCatToCycles.range.mkQ
  obtain ⟨b, hb⟩ := bZ.exists_extend
  have hbZ (z : LinearMap.ker T.g.hom) : b z.val = bZ z :=
    LinearMap.congr_fun hb z
  have hbClosed : T.f ≫ ModuleCat.ofHom b = 0 := by
    ext w
    change b (T.moduleCatToCycles w).val = 0
    rw [hbZ (T.moduleCatToCycles w)]
    change aH (eH.symm (T.moduleCatToCycles.range.mkQ (T.moduleCatToCycles w))) = 0
    have hz : T.moduleCatToCycles.range.mkQ (T.moduleCatToCycles w) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨w, rfl⟩
    rw [hz, map_zero, map_zero]
  have hdiff : S.g.hom.ker ≤ (a.hom - b.comp f.τ₂.hom).ker := by
    intro x hx
    change a.hom x - b (f.τ₂.hom x) = 0
    apply sub_eq_zero.mpr
    symm
    calc
      b (f.τ₂.hom x) = bZ (P009Bridge.cycleMap f ⟨x, hx⟩) :=
        hbZ (P009Bridge.cycleMap f ⟨x, hx⟩)
      _ = aH (eH.symm
          (P009Bridge.quotientMap f (S.moduleCatToCycles.range.mkQ ⟨x, hx⟩))) := rfl
      _ = a.hom x := by
        change aH (eH.symm (eH (S.moduleCatToCycles.range.mkQ ⟨x, hx⟩))) = a.hom x
        rw [eH.symm_apply_apply]
        rfl
  obtain ⟨e, he⟩ := factor_of_ker_le S.g.hom (a.hom - b.comp f.τ₂.hom) hdiff
  refine ⟨ModuleCat.ofHom b, hbClosed, ModuleCat.ofHom e, ?_⟩
  apply ModuleCat.hom_ext
  exact he.symm

/-- A target cocycle whose literal pullback is a coboundary was already a
coboundary. The output is a functional on the actual next chain object. -/
theorem dual_short_filling_lift_of_quasiIso
    {S T : ShortComplex (ModuleCat.{u} k)} (f : S ⟶ T)
    [ShortComplex.QuasiIso f] (E : ModuleCat.{u} k)
    (b : T.X₂ ⟶ E) (hb : T.f ≫ b = 0)
    (a : S.X₃ ⟶ E) (ha : S.g ≫ a = f.τ₂ ≫ b) :
    ∃ e : T.X₃ ⟶ E, T.g ≫ e = b := by
  have hker : T.g.hom.ker ≤ b.hom.ker := by
    intro y hy
    obtain ⟨x, hx, z, hz⟩ := P009Bridge.short_cycle_lift_of_quasiIso f y hy
    have hbx : b.hom (f.τ₂.hom x) = 0 := by
      have h := ConcreteCategory.congr_hom ha x
      change a.hom (S.g.hom x) = b.hom (f.τ₂.hom x) at h
      rw [hx, map_zero] at h
      exact h.symm
    have hbz : b.hom (T.f.hom z) = 0 := ConcreteCategory.congr_hom hb z
    have h := congrArg b.hom hz
    rw [map_sub, hbx, hbz, sub_zero] at h
    exact h
  obtain ⟨e, he⟩ := factor_of_ker_le T.g.hom b.hom hker
  exact ⟨ModuleCat.ofHom e, ModuleCat.hom_ext he⟩

/-- The original cochain carrier: degree n is Hom(C_n,E), and its
differential is precomposition with the actual chain differential. -/
def dualComplex (C : ChainComplex (ModuleCat.{u} k) ℕ) (E : ModuleCat.{u} k) :
    CochainComplex (ModuleCat.{u} k) ℕ where
  X n := ModuleCat.of k (C.X n ⟶ E)
  d i j := ModuleCat.ofHom (CategoryTheory.Linear.leftComp k E (C.d j i))
  shape i j hij := by
    have hji : ¬ (ComplexShape.down ℕ).Rel j i := hij
    rw [C.shape j i hji]
    ext a x
    simp
  d_comp_d' i j l _ _ := by
    ext a x
    change a.hom ((C.d j i).hom ((C.d l j).hom x)) = 0
    have h := ConcreteCategory.congr_hom (C.d_comp_d l j i) x
    change (C.d j i).hom ((C.d l j).hom x) = 0 at h
    rw [h, map_zero]

/-- Literal contravariant precomposition, with no replacement of chain or
cochain degrees by their homology. -/
def dualMap {C D : ChainComplex (ModuleCat.{u} k) ℕ} (f : C ⟶ D)
    (E : ModuleCat.{u} k) : dualComplex D E ⟶ dualComplex C E where
  f n := ModuleCat.ofHom (CategoryTheory.Linear.leftComp k E (f.f n))
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change a.hom ((f.f i).hom ((C.d j i).hom x)) =
      a.hom ((D.d j i).hom ((f.f j).hom x))
    exact congrArg a.hom (ConcreteCategory.congr_hom (f.comm j i) x).symm

@[simp] theorem dualMap_id (C : ChainComplex (ModuleCat.{u} k) ℕ) (E : ModuleCat.{u} k) :
    dualMap (𝟙 C) E = 𝟙 (dualComplex C E) := by
  ext n a x
  rfl

@[simp] theorem dualMap_comp {A B C : ChainComplex (ModuleCat.{u} k) ℕ}
    (f : A ⟶ B) (g : B ⟶ C) (E : ModuleCat.{u} k) :
    dualMap (f ≫ g) E = dualMap g E ≫ dualMap f E := by
  ext n a x
  rfl

/-- Literal precomposition carries a chain homotopy to a cochain homotopy.
The same degree operators are used, with their indices transposed. -/
def dualHomotopy {C D : ChainComplex (ModuleCat.{u} k) ℕ}
    {f g : C ⟶ D} (H : Homotopy f g) (E : ModuleCat.{u} k) :
    Homotopy (dualMap f E) (dualMap g E) where
  hom i j := ModuleCat.ofHom (CategoryTheory.Linear.leftComp k E (H.hom j i))
  zero i j h := by
    rw [H.zero j i h]
    ext a x
    simp
  comm n := by
    cases n with
    | zero =>
        rw [Homotopy.dNext_cochainComplex, Homotopy.prevD_zero_cochainComplex]
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        have he := H.comm 0
        rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex] at he
        simp only [zero_add] at he
        have hx := ConcreteCategory.congr_hom he x
        change (f.f 0).hom x = (D.d 1 0).hom ((H.hom 0 1).hom x) + (g.f 0).hom x at hx
        change a.hom ((f.f 0).hom x) =
          a.hom ((D.d 1 0).hom ((H.hom 0 1).hom x)) + 0 + a.hom ((g.f 0).hom x)
        rw [hx, map_add, add_zero]
    | succ n =>
        rw [Homotopy.dNext_cochainComplex, Homotopy.prevD_succ_cochainComplex]
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        have he := H.comm (n+1)
        rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at he
        have hx := ConcreteCategory.congr_hom he x
        change (f.f (n+1)).hom x =
          (H.hom n (n+1)).hom ((C.d (n+1) n).hom x) +
          (D.d (n+2) (n+1)).hom ((H.hom (n+1) (n+2)).hom x) +
          (g.f (n+1)).hom x at hx
        change a.hom ((f.f (n+1)).hom x) =
          a.hom ((D.d (n+2) (n+1)).hom ((H.hom (n+1) (n+2)).hom x)) +
          a.hom ((H.hom n (n+1)).hom ((C.d (n+1) n).hom x)) +
          a.hom ((g.f (n+1)).hom x)
        rw [hx, map_add, map_add]
        abel

def dualHomotopyEquiv {C D : ChainComplex (ModuleCat.{u} k) ℕ}
    (e : HomotopyEquiv C D) (E : ModuleCat.{u} k) :
    HomotopyEquiv (dualComplex D E) (dualComplex C E) where
  hom := dualMap e.hom E
  inv := dualMap e.inv E
  homotopyHomInvId := by
    simpa only [dualMap_comp, dualMap_id] using dualHomotopy e.homotopyInvHomId E
  homotopyInvHomId := by
    simpa only [dualMap_comp, dualMap_id] using dualHomotopy e.homotopyHomInvId E

/-- The cochain correction is exactly precomposition with the supplied
chain homotopy, not a new existence assumption. -/
theorem closed_homotopy_coboundary
    {C : ChainComplex (ModuleCat.{u} k) ℕ} {g : C ⟶ C}
    (H : Homotopy (𝟙 C) g) (E : ModuleCat.{u} k) (n : ℕ)
    (a : C.X (n+1) ⟶ E) (ha : C.d (n+2) (n+1) ≫ a = 0) :
    a - g.f (n+1) ≫ a = C.d (n+1) n ≫ (H.hom n (n+1) ≫ a) := by
  have h := H.comm (n+1)
  rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at h
  have he := congrArg (fun t => t ≫ a) h
  simp only [HomologicalComplex.id_f, Category.id_comp, Preadditive.add_comp,
    Category.assoc, ha, comp_zero, add_zero] at he
  exact sub_eq_iff_eq_add.mpr he

theorem closed_homotopy_zero
    {C : ChainComplex (ModuleCat.{u} k) ℕ} {g : C ⟶ C}
    (H : Homotopy (𝟙 C) g) (E : ModuleCat.{u} k)
    (a : C.X 0 ⟶ E) (ha : C.d 1 0 ≫ a = 0) :
    a = g.f 0 ≫ a := by
  have h := H.comm 0
  rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex] at h
  have he := congrArg (fun t => t ≫ a) h
  simpa only [HomologicalComplex.id_f, Category.id_comp, Preadditive.add_comp,
    Category.assoc, ha, comp_zero, zero_comp, zero_add] using he

theorem dualMap_quasiIso
    {C D : ChainComplex (ModuleCat.{u} k) ℕ} (f : C ⟶ D) [QuasiIso f]
    (E : ModuleCat.{u} k) : QuasiIso (dualMap f E) := by
  constructor
  intro n
  rw [quasiIsoAt_iff' (dualMap f E) (n-1) n (n+1)
    (by cases n <;> simp) (by simp)]
  let g := (HomologicalComplex.shortComplexFunctor' (ModuleCat.{u} k)
    (ComplexShape.down ℕ) (n+1) n (n-1)).map f
  haveI : ShortComplex.QuasiIso g :=
    (quasiIsoAt_iff' f (n+1) n (n-1) (by simp) (by cases n <;> simp)).mp inferInstance
  apply P009Bridge.short_quasiIso_of_witnesses
  · intro a ha
    exact dual_short_cycle_lift_of_quasiIso g E a ha
  · intro b hb a ha
    exact dual_short_filling_lift_of_quasiIso g E b hb a ha

/-- The induced cohomology isomorphism has the actual precomposition map
as its forward morphism. -/
def dualHomologyIso
    {C D : ChainComplex (ModuleCat.{u} k) ℕ} (f : C ⟶ D) [QuasiIso f]
    (E : ModuleCat.{u} k) (n : ℕ) :
    (dualComplex D E).homology n ≅ (dualComplex C E).homology n := by
  letI := dualMap_quasiIso f E
  exact isoOfQuasiIsoAt (dualMap f E) n

end P022Homological
