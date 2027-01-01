import TauCeti.Algebra.Homology.Homotopy
import Mathlib.LinearAlgebra.Quotient.Basic

/-! The literal quotient of the original chain groups by an invariant family
of submodules.  Used for the finite sum of actual inclusion images. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2500
set_option maxHeartbeats 1500000

open CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD07.ImageQuotient

variable (C : ChainComplex (ModuleCat.{0} ℚ) ℕ)
  (S : ∀ i, Submodule ℚ (C.X i))

/-- The original differential preserves exactly these submodules. -/
def DifferentialStable : Prop :=
  ∀ i j, S i ≤ Submodule.comap (C.d i j).hom (S j)

variable (hD : DifferentialStable C S)

/-- The original degreewise module quotient, with the induced original
differential.  No chain generator or relation is replaced. -/
def complex : ChainComplex (ModuleCat.{0} ℚ) ℕ where
  X i := ModuleCat.of ℚ (C.X i ⧸ S i)
  d i j := ModuleCat.ofHom ((S i).mapQ (S j) (C.d i j).hom (hD i j))
  shape i j hij := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨z⟩
    change (S j).mkQ (C.d i j z) = 0
    rw [C.shape i j hij]
    exact map_zero _
  d_comp_d' i j k _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨z⟩
    change (S k).mkQ (C.d j k (C.d i j z)) = 0
    have h := congrArg (fun L : C.X i ⟶ C.X k => L z) (C.d_comp_d i j k)
    change C.d j k (C.d i j z) = 0 at h
    rw [h, map_zero]

/-- Literal quotient projection, on the original complex. -/
def π : C ⟶ complex C S hD where
  f i := ModuleCat.ofHom (S i).mkQ
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    rfl

theorem π_surjective (i : ℕ) : Function.Surjective ((π C S hD).f i) := by
  rintro ⟨z⟩
  exact ⟨z, rfl⟩

/-- A chain map descends if it preserves this same family of image sums. -/
def map (f : C ⟶ C) (hf : ∀ i, S i ≤ Submodule.comap (f.f i).hom (S i)) :
    complex C S hD ⟶ complex C S hD where
  f i := ModuleCat.ofHom ((S i).mapQ (S i) (f.f i).hom (hf i))
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨z⟩
    change (S j).mkQ (C.d i j (f.f i z)) = (S j).mkQ (f.f j (C.d i j z))
    exact congrArg (S j).mkQ (congrArg (fun L : C.X i ⟶ C.X j => L z) (f.comm i j))

@[reassoc]
theorem π_map (f : C ⟶ C) (hf : ∀ i, S i ≤ Submodule.comap (f.f i).hom (S i)) :
    π C S hD ≫ map C S hD f hf = f ≫ π C S hD := by
  apply HomologicalComplex.Hom.ext
  funext i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  rfl

theorem map_id (h : ∀ i, S i ≤ Submodule.comap ((𝟙 C : C ⟶ C).f i).hom (S i)) :
    map C S hD (𝟙 C) h = 𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨z⟩
  rfl

/-- The same degree-shifting operator, passed to the literal quotient. -/
def operator (i j : ℕ) (T : C.X i ⟶ C.X j)
    (hT : S i ≤ Submodule.comap T.hom (S j)) :
    (complex C S hD).X i ⟶ (complex C S hD).X j :=
  ModuleCat.ofHom ((S i).mapQ (S j) T.hom hT)

@[reassoc]
theorem π_operator (i j : ℕ) (T : C.X i ⟶ C.X j)
    (hT : S i ≤ Submodule.comap T.hom (S j)) :
    (π C S hD).f i ≫ operator C S hD i j T hT = T ≫ (π C S hD).f j := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  rfl

/-- An actual homotopy descends if its actual components preserve the image
sums.  No naturality hypothesis is imposed on the endomorphisms. -/
def homotopy (f g : C ⟶ C)
    (hf : ∀ i, S i ≤ Submodule.comap (f.f i).hom (S i))
    (hg : ∀ i, S i ≤ Submodule.comap (g.f i).hom (S i))
    (h : Homotopy f g)
    (hh : ∀ i j, S i ≤ Submodule.comap (h.hom i j).hom (S j)) :
    Homotopy (map C S hD f hf) (map C S hD g hg) where
  hom i j := operator C S hD i j (h.hom i j) (hh i j)
  zero i j hij := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨z⟩
    change (S j).mkQ (h.hom i j z) = 0
    rw [h.zero i j hij]
    exact map_zero _
  comm i := by
    cases i with
    | zero =>
      rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, zero_add]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      rintro ⟨z⟩
      change (S 0).mkQ (f.f 0 z) =
        (S 0).mkQ (C.d 1 0 (h.hom 0 1 z)) + (S 0).mkQ (g.f 0 z)
      simpa only [map_add] using congrArg (S 0).mkQ (h.comm_zero_apply z)
    | succ i =>
      rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      rintro ⟨z⟩
      change (S (i+1)).mkQ (f.f (i+1) z) =
        (S (i+1)).mkQ (h.hom i (i+1) (C.d (i+1) i z)) +
        (S (i+1)).mkQ (C.d (i+2) (i+1) (h.hom (i+1) (i+2) z)) +
        (S (i+1)).mkQ (g.f (i+1) z)
      simpa only [map_add] using congrArg (S (i+1)).mkQ (h.comm_succ_apply i z)

theorem homotopy_operator (f g : C ⟶ C)
    (hf : ∀ i, S i ≤ Submodule.comap (f.f i).hom (S i))
    (hg : ∀ i, S i ≤ Submodule.comap (g.f i).hom (S i))
    (h : Homotopy f g)
    (hh : ∀ i j, S i ≤ Submodule.comap (h.hom i j).hom (S j)) (i j : ℕ) :
    (homotopy C S hD f g hf hg h hh).hom i j =
      operator C S hD i j (h.hom i j) (hh i j) := rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD07.ImageQuotient
