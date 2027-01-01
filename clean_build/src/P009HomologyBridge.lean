import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.QuasiIso

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false

open CategoryTheory CategoryTheory.Limits

namespace P009Bridge

universe u
variable {R : Type u} [Ring R]

def cycleMap {S T : ShortComplex (ModuleCat.{u} R)} (f : S ⟶ T) :
    LinearMap.ker S.g.hom →ₗ[R] LinearMap.ker T.g.hom :=
  (f.τ₂.hom.comp (LinearMap.ker S.g.hom).subtype).codRestrict _ (by
    intro x
    change T.g.hom (f.τ₂.hom x.val) = 0
    calc
      T.g.hom (f.τ₂.hom x.val) = f.τ₃.hom (S.g.hom x.val) :=
        ConcreteCategory.congr_hom f.comm₂₃ x.val
      _ = 0 := by rw [x.property, map_zero])

theorem cycleMap_boundaries {S T : ShortComplex (ModuleCat.{u} R)} (f : S ⟶ T) :
    S.moduleCatToCycles.range ≤ T.moduleCatToCycles.range.comap (cycleMap f) := by
  rintro x ⟨b, rfl⟩
  refine ⟨f.τ₁.hom b, ?_⟩
  apply Subtype.ext
  exact ConcreteCategory.congr_hom f.comm₁₂ b

def quotientMap {S T : ShortComplex (ModuleCat.{u} R)} (f : S ⟶ T) :
    (LinearMap.ker S.g.hom ⧸ S.moduleCatToCycles.range) →ₗ[R]
      (LinearMap.ker T.g.hom ⧸ T.moduleCatToCycles.range) :=
  S.moduleCatToCycles.range.mapQ T.moduleCatToCycles.range (cycleMap f)
    (cycleMap_boundaries f)

def quotientMapData {S T : ShortComplex (ModuleCat.{u} R)} (f : S ⟶ T) :
    ShortComplex.LeftHomologyMapData f S.moduleCatLeftHomologyData
      T.moduleCatLeftHomologyData where
  φK := ModuleCat.ofHom (cycleMap f)
  φH := ModuleCat.ofHom (quotientMap f)
  commi := by ext x; rfl
  commf' := by
    ext x
    apply Subtype.ext
    exact (ConcreteCategory.congr_hom f.comm₁₂ x).symm
  commπ := by ext x; rfl

theorem short_quasiIso_of_witnesses {S T : ShortComplex (ModuleCat.{u} R)}
    (f : S ⟶ T)
    (onto : ∀ (y : T.X₂), T.g.hom y = 0 →
      ∃ (x : S.X₂), S.g.hom x = 0 ∧ ∃ (b : T.X₁), y - f.τ₂.hom x = T.f.hom b)
    (fill : ∀ (x : S.X₂), S.g.hom x = 0 → ∀ (b : T.X₁),
      T.f.hom b = f.τ₂.hom x → ∃ (a : S.X₁), S.f.hom a = x) :
    ShortComplex.QuasiIso f := by
  apply (quotientMapData f).quasiIso_iff.mpr
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  change Function.Bijective (quotientMap f)
  constructor
  · have hzero : ∀ z, quotientMap f z = 0 → z = 0 := by
      intro z hz
      obtain ⟨x, rfl⟩ := S.moduleCatToCycles.range.mkQ_surjective z
      change T.moduleCatToCycles.range.mkQ ((cycleMap f) x) = 0 at hz
      have hzmem : (cycleMap f) x ∈ T.moduleCatToCycles.range := by
        exact (Submodule.Quotient.mk_eq_zero _).mp hz
      obtain ⟨b, hb⟩ := hzmem
      obtain ⟨a, ha⟩ := fill x.val x.property b (congrArg Subtype.val hb)
      change x ∈ LinearMap.ker S.moduleCatToCycles.range.mkQ
      rw [Submodule.ker_mkQ]
      exact ⟨a, Subtype.ext ha⟩
    intro x y hxy
    apply sub_eq_zero.mp
    apply hzero
    rw [map_sub, hxy, sub_self]
  · intro z
    obtain ⟨y, rfl⟩ := T.moduleCatToCycles.range.mkQ_surjective z
    obtain ⟨x, hx, b, hb⟩ := onto y.val y.property
    refine ⟨S.moduleCatToCycles.range.mkQ ⟨x, hx⟩, ?_⟩
    change T.moduleCatToCycles.range.mkQ ((cycleMap f) ⟨x, hx⟩) =
      T.moduleCatToCycles.range.mkQ y
    symm
    apply (Submodule.Quotient.eq _).mpr
    exact ⟨b, Subtype.ext hb.symm⟩

theorem quasiIso_of_cycle_boundary_witnesses
    {K L : ChainComplex (ModuleCat.{u} R) ℕ} (f : K ⟶ L)
    (onto : ∀ (n : ℕ) (y : L.X n), (L.d n (n-1)).hom y = 0 →
      ∃ (x : K.X n), (K.d n (n-1)).hom x = 0 ∧
        ∃ (b : L.X (n+1)), y - (f.f n).hom x = (L.d (n+1) n).hom b)
    (fill : ∀ (n : ℕ) (x : K.X n), (K.d n (n-1)).hom x = 0 →
      ∀ (b : L.X (n+1)), (L.d (n+1) n).hom b = (f.f n).hom x →
        ∃ (a : K.X (n+1)), (K.d (n+1) n).hom a = x) :
    QuasiIso f := by
  constructor
  intro n
  rw [quasiIsoAt_iff' f (n+1) n (n-1) (by simp) (by cases n <;> simp)]
  apply short_quasiIso_of_witnesses
  · exact onto n
  · exact fill n

end P009Bridge
