import KnotHolonomy.Topology.SingularLoopClass
import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence
import Mathlib.AlgebraicTopology.DoldKan.Degeneracies

/-!
# Normalization of the original rational simplicial chains

Every map below is an endomorphism of the existing coproduct chain complex
with the original `ULift ℚ` coefficient.  The finite product removes the
highest positive face first.  The homotopy is the finite degreewise sum of
the standard degeneracy homotopies; it is natural in every simplicial map.
-/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2500
set_option maxHeartbeats 1500000

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Preadditive
open AlgebraicTopology AlgebraicTopology.DoldKan
open scoped Simplicial DoldKan

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD07.Normalization

open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass

/-! Naturality of the actual Dold--Kan homotopy, not only of its endpoints. -/
section GenericHomotopy
variable {C : Type*} [Category* C] [Preadditive C]
  {X Y : SimplicialObject C}

private theorem hσ_hom_naturality (f : X ⟶ Y) (q i j : ℕ) :
    f.app (Opposite.op ⦋i⦌) ≫ (homotopyHσToZero (X := Y) q).hom i j =
      (homotopyHσToZero (X := X) q).hom i j ≫ f.app (Opposite.op ⦋j⦌) := by
  by_cases hij : (ComplexShape.down ℕ).Rel j i
  · simp only [homotopyHσToZero, Homotopy.nullHomotopy'_hom, dite_eq_left hij]
    exact hσ'_naturality q i j hij f
  · rw [(homotopyHσToZero (X := Y) q).zero i j hij,
      (homotopyHσToZero (X := X) q).zero i j hij, comp_zero, zero_comp]

theorem homotopyPToId_naturality (f : X ⟶ Y) (q i j : ℕ) :
    f.app (Opposite.op ⦋i⦌) ≫ (homotopyPToId Y q).hom i j =
      (homotopyPToId X q).hom i j ≫ f.app (Opposite.op ⦋j⦌) := by
  induction q with
  | zero => simp [homotopyPToId, Homotopy.refl]
  | succ q ih =>
    simp only [homotopyPToId, Homotopy.trans_hom, Homotopy.ofEq_hom,
      Homotopy.add_hom, Homotopy.compLeft_hom, Pi.zero_apply, zero_add, add_zero,
      comp_add, add_comp, ih]
    rw [← Category.assoc, P_f_naturality, Category.assoc,
      hσ_hom_naturality, ← Category.assoc]

theorem homotopyPInftyToId_naturality (f : X ⟶ Y) (i j : ℕ) :
    f.app (Opposite.op ⦋i⦌) ≫ (homotopyPInftyToId Y).hom i j =
      (homotopyPInftyToId X).hom i j ≫ f.app (Opposite.op ⦋j⦌) :=
  homotopyPToId_naturality f (j + 1) i j
end GenericHomotopy

/-- The actual coefficient linearization already used by `SSet.chainComplex`. -/
abbrev linearization (X : SSet.{0}) : SimplicialObject (ModuleCat.{0} ℚ) :=
  X ⋙ sigmaConst.obj rationalCoefficient

/-- The actual positive or zero face, linearly extended on the original chains. -/
abbrev face (X : SSet.{0}) (n : ℕ) (i : Fin (n + 2)) :
    (X.chainComplex rationalCoefficient).X (n + 1) ⟶
      (X.chainComplex rationalCoefficient).X n :=
  (linearization X).δ i

/-- The actual degeneracy, linearly extended on the original chains. -/
abbrev degeneracy (X : SSet.{0}) (n : ℕ) (i : Fin (n + 1)) :
    (X.chainComplex rationalCoefficient).X n ⟶
      (X.chainComplex rationalCoefficient).X (n + 1) :=
  (linearization X).σ i

/-- Face operators act on the original simplex basis by the original face. -/
theorem face_on_generator (X : SSet.{0}) (n : ℕ) (i : Fin (n + 2))
    (s : X _⦋n + 1⦌) : X.ιChainComplex s ≫ face X n i = X.ιChainComplex (X.δ i s) := by
  simp [face, linearization, SSet.ιChainComplex, SimplicialObject.δ, sigmaConst]

/-- Degeneracy operators act on the original simplex basis by the original degeneracy. -/
theorem degeneracy_on_generator (X : SSet.{0}) (n : ℕ) (i : Fin (n + 1))
    (s : X _⦋n⦌) : X.ιChainComplex s ≫ degeneracy X n i = X.ιChainComplex (X.σ i s) := by
  simp [degeneracy, linearization, SSet.ιChainComplex, SimplicialObject.σ, sigmaConst]

/-- The normalizing chain-map endomorphism of the unchanged chain complex. -/
def p (X : SSet.{0}) : X.chainComplex rationalCoefficient ⟶ X.chainComplex rationalCoefficient :=
  PInfty (X := linearization X)

/-- The actual degeneracy homotopy from the identity to normalization. -/
def homotopy (X : SSet.{0}) : Homotopy (𝟙 (X.chainComplex rationalCoefficient)) (p X) :=
  (homotopyPInftyToId (linearization X)).symm

/-- All components, including the identically zero off-diagonal components. -/
def H (X : SSet.{0}) (i j : ℕ) :
    (X.chainComplex rationalCoefficient).X i ⟶ (X.chainComplex rationalCoefficient).X j :=
  (homotopy X).hom i j

@[simp] theorem p_zero (X : SSet.{0}) : (p X).f 0 = 𝟙 _ := PInfty_f_0

theorem p_idempotent (X : SSet.{0}) : p X ≫ p X = p X := PInfty_idem

theorem p_f_idempotent (X : SSet.{0}) (n : ℕ) : (p X).f n ≫ (p X).f n = (p X).f n :=
  PInfty_f_idem n

theorem p_naturality {X Y : SSet.{0}} (f : X ⟶ Y) :
    SSet.chainComplexMap f rationalCoefficient ≫ p Y =
      p X ≫ SSet.chainComplexMap f rationalCoefficient := by
  ext n : 1
  exact PInfty_f_naturality n (Functor.whiskerRight f (sigmaConst.obj rationalCoefficient))

theorem H_naturality {X Y : SSet.{0}} (f : X ⟶ Y) (i j : ℕ) :
    (SSet.chainComplexMap f rationalCoefficient).f i ≫ H Y i j =
      H X i j ≫ (SSet.chainComplexMap f rationalCoefficient).f j := by
  change (Functor.whiskerRight f (sigmaConst.obj rationalCoefficient)).app (Opposite.op ⦋i⦌) ≫
    (-(homotopyPInftyToId (linearization Y)).hom i j) =
    (-(homotopyPInftyToId (linearization X)).hom i j) ≫
      (Functor.whiskerRight f (sigmaConst.obj rationalCoefficient)).app (Opposite.op ⦋j⦌)
  rw [comp_neg, neg_comp, homotopyPInftyToId_naturality]

theorem H_zero (X : SSet.{0}) (i j : ℕ) (hij : i + 1 ≠ j) : H X i j = 0 :=
  (homotopy X).zero i j hij

/-- The chain-level equation `id - p = d H + H d` with the original differential. -/
theorem homotopy_identity (X : SSet.{0}) :
    𝟙 (X.chainComplex rationalCoefficient) - p X = Homotopy.nullHomotopicMap (H X) :=
  (homotopy X).sub_eq_nullHomotopicMap

theorem homotopy_identity_zero (X : SSet.{0}) :
    𝟙 (X.chainComplex rationalCoefficient).X 0 - (p X).f 0 =
      H X 0 1 ≫ (X.chainComplex rationalCoefficient).d 1 0 := by
  have h := (homotopy X).comm 0
  rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, zero_add] at h
  exact sub_eq_iff_eq_add.mpr h

theorem homotopy_identity_succ (X : SSet.{0}) (n : ℕ) :
    𝟙 (X.chainComplex rationalCoefficient).X (n + 1) - (p X).f (n + 1) =
      (X.chainComplex rationalCoefficient).d (n + 1) n ≫ H X n (n + 1) +
        H X (n + 1) (n + 2) ≫ (X.chainComplex rationalCoefficient).d (n + 2) (n + 1) := by
  have h := (homotopy X).comm (n + 1)
  rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at h
  exact sub_eq_iff_eq_add.mpr h

/-! The exact factor order, from the highest positive face down to the first. -/

/-- After `q` steps in degree `n+1`, the factors for the `q` highest faces
have been applied.  Since `a ≫ b` applies `a` first, this is the conventional
product `(1-s_{n-q+1}d_{n-q+2}) ... (1-s_n d_{n+1})`. -/
def partialProduct (X : SSet.{0}) (n q : ℕ) :
    q ≤ n + 1 →
      ((X.chainComplex rationalCoefficient).X (n + 1) ⟶
        (X.chainComplex rationalCoefficient).X (n + 1)) :=
  match q with
  | 0 => fun _ => 𝟙 _
  | q + 1 => fun hq =>
    partialProduct X n q (by omega) ≫
      (𝟙 _ - face X n ⟨n - q + 1, by omega⟩ ≫ degeneracy X n ⟨n - q, by omega⟩)

@[simp] theorem partialProduct_zero (X : SSet.{0}) (n : ℕ) :
    partialProduct X n 0 (Nat.zero_le _) = 𝟙 _ := rfl

theorem partialProduct_step (X : SSet.{0}) (n q : ℕ) (hq : q + 1 ≤ n + 1) :
    partialProduct X n (q + 1) hq = partialProduct X n q (by omega) ≫
      (𝟙 _ - face X n ⟨n - q + 1, by omega⟩ ≫ degeneracy X n ⟨n - q, by omega⟩) := rfl

theorem P_partialProduct (X : SSet.{0}) (n q : ℕ) (hq : q ≤ n + 1) :
    (P q (X := linearization X)).f (n + 1) = partialProduct X n q hq := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [partialProduct_step, ← ih (by omega)]
    simp only [P_succ, HomologicalComplex.comp_f, HomologicalComplex.add_f_apply,
      HomologicalComplex.id_f, comp_add, comp_id, comp_sub]
    have hfaces := HigherFacesVanish.of_P (X := linearization X) q n
    rw [hfaces.comp_Hσ_eq (a := n - q) (by omega)]
    simp only [face, degeneracy, neg_comp, sub_eq_add_neg, Category.assoc]

/-- The stipulated `(1-s₀d₁) ... (1-sₙdₙ₊₁)` in degree `n+1`,
with the rightmost factor acting first. -/
theorem p_product_formula (X : SSet.{0}) (n : ℕ) :
    (p X).f (n + 1) = partialProduct X n (n + 1) (le_refl _) :=
  P_partialProduct X n (n + 1) (le_refl _)

/-- The image is killed by every strictly positive actual face. -/
theorem p_positive_face (X : SSet.{0}) (n : ℕ) (i : Fin (n + 1)) :
    (p X).f (n + 1) ≫ face X n i.succ = 0 :=
  HigherFacesVanish.of_P (X := linearization X) (n + 1) n i (by omega)

/-- Identity on the actual common kernel, stated intrinsically for its maps. -/
theorem p_fixes_normalized (X : SSet.{0}) (n : ℕ) {T : ModuleCat.{0} ℚ}
    (φ : T ⟶ (X.chainComplex rationalCoefficient).X (n + 1))
    (hφ : ∀ i : Fin (n + 1), φ ≫ face X n i.succ = 0) :
    φ ≫ (p X).f (n + 1) = φ := by
  exact HigherFacesVanish.comp_P_eq_self (X := linearization X)
    (q := n + 1) (n := n) (fun i _ => hφ i)

/-- Every actual degeneracy is annihilated, without changing chain generators. -/
theorem p_kills_degeneracy (X : SSet.{0}) (n : ℕ) (i : Fin (n + 1)) :
    degeneracy X n i ≫ (p X).f (n + 1) = 0 :=
  σ_comp_PInfty (linearization X) i

/-- The actual common kernel of all positive faces in each degree. -/
def normalizedPart (X : SSet.{0}) (n : ℕ) :
    Submodule ℚ ((X.chainComplex rationalCoefficient).X n) :=
  match n with
  | 0 => ⊤
  | n + 1 => ⨅ i : Fin (n + 1), LinearMap.ker (face X n i.succ).hom

/-- The actual submodule generated by all images of degeneracies. -/
def degeneratePart (X : SSet.{0}) (n : ℕ) :
    Submodule ℚ ((X.chainComplex rationalCoefficient).X n) :=
  match n with
  | 0 => ⊥
  | n + 1 => ⨆ i : Fin (n + 1), LinearMap.range (degeneracy X n i).hom

theorem p_mem_normalizedPart (X : SSet.{0}) (n : ℕ)
    (z : (X.chainComplex rationalCoefficient).X n) : (p X).f n z ∈ normalizedPart X n := by
  cases n with
  | zero => exact Submodule.mem_top
  | succ n =>
    change (p X).f (n + 1) z ∈ ⨅ i : Fin (n + 1), LinearMap.ker (face X n i.succ).hom
    rw [Submodule.mem_iInf]
    intro i
    change face X n i.succ ((p X).f (n + 1) z) = 0
    exact congrArg (fun m => m z) (p_positive_face X n i)

theorem p_fixes_normalizedPart (X : SSet.{0}) (n : ℕ)
    (z : (X.chainComplex rationalCoefficient).X n) (hz : z ∈ normalizedPart X n) :
    (p X).f n z = z := by
  cases n with
  | zero => rw [p_zero]; rfl
  | succ n =>
    have hz' (i : Fin (n + 1)) : face X n i.succ z = 0 :=
      (Submodule.mem_iInf _).mp hz i
    let φ : ModuleCat.of ℚ ℚ ⟶ (X.chainComplex rationalCoefficient).X (n + 1) :=
      ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ z)
    have hφ : φ ≫ (p X).f (n + 1) = φ := p_fixes_normalized X n φ (by
      intro i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      change face X n i.succ (a • z) = 0
      rw [map_smul, hz' i, smul_zero])
    have h := congrArg (fun m : ModuleCat.of ℚ ℚ ⟶
      (X.chainComplex rationalCoefficient).X (n + 1) => m.hom 1) hφ
    change ((p X).f (n + 1)).hom ((LinearMap.toSpanSingleton ℚ _ z) 1) =
      (LinearMap.toSpanSingleton ℚ _ z) 1 at h
    rw [LinearMap.toSpanSingleton_apply_one] at h
    exact h

theorem p_kills_degeneratePart (X : SSet.{0}) (n : ℕ)
    (z : (X.chainComplex rationalCoefficient).X n) (hz : z ∈ degeneratePart X n) :
    (p X).f n z = 0 := by
  cases n with
  | zero =>
    have hz0 : z = 0 := hz
    rw [hz0, map_zero]
  | succ n =>
    change z ∈ ⨆ i : Fin (n + 1), LinearMap.range (degeneracy X n i).hom at hz
    refine Submodule.iSup_induction _ (motive := fun w => (p X).f (n + 1) w = 0) hz ?_ ?_ ?_
    · intro i w hw
      rcases hw with ⟨u, rfl⟩
      exact congrArg (fun m => m u) (p_kills_degeneracy X n i)
    · exact map_zero _
    · intro a b ha hb
      rw [map_add, ha, hb, add_zero]

/-- The fixed universal chain on the standard simplicial `n`-simplex.
Its pushforward is the homotopy of every actual singular `n`-simplex. -/
def universalH (n : ℕ) : rationalCoefficient ⟶ ((Δ[n] : SSet.{0}).chainComplex rationalCoefficient).X (n + 1) :=
  (Δ[n] : SSet.{0}).ιChainComplex (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{0}))) ≫
    H (Δ[n] : SSet.{0}) n (n + 1)

/-- Explicit universal-simplex realization of the constructed homotopy. -/
theorem H_on_simplex (X : SSet.{0}) (n : ℕ) (s : X _⦋n⦌) :
    X.ιChainComplex s ≫ H X n (n + 1) =
      universalH n ≫ (SSet.chainComplexMap (SSet.yonedaEquiv.symm s) rationalCoefficient).f (n + 1) := by
  unfold universalH
  rw [Category.assoc, ← H_naturality, ← Category.assoc, SSet.ι_chainComplexMap_f]
  rw [SSet.yonedaEquiv_symm_app_id]

/-- This is literally the original singular chain complex, with its original
coefficient and differential, for every target space. -/
theorem singular_chain_readback (X : Type) [TopologicalSpace X] :
    (singularSet X).chainComplex rationalCoefficient = chainComplexQ X := rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD07.Normalization
