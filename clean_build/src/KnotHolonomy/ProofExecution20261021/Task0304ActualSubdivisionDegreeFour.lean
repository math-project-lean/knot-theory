import KnotHolonomy.ProofExecution20261021.Task0304ActualIteratedSubdivisionChainSmallness
import Batteries.Tactic.OpenPrivate

/-! Degree-four actual subdivision and degree-three local homotopy.
The old M628 witness tuple is retained; B4/P3 are separate new outputs.
Native verification is separate and recorded by the execution pipeline.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open CategoryTheory Limits AlgebraicTopology Convexity
open scoped BigOperators Simplicial

open private subdivisionHom subdivision_boundary subdivision_natural
  basis_subdivision basis zsign
  from KnotHolonomy.ProofExecution20261021.Task0304ActualSingularBarycentricSubdivisionLowDegrees
open private universalSimplex universalDomain universalCoefficient universalChainFunctor
  universalChains chainPush liftSimplex simplexGenerator generatorExtension
  generatorExtension_on_simplex generatorExtension_naturality
  generatorExtension_preserves_subtype_range chain_linear_ext_on_iota1
  universalSimplexUnit chainPush_universal_simplex push_boundary_along_linear_maps
  chainPush_comm_linear
  from KnotHolonomy.ProofExecution20261021.Task0304ActualLocalSubdivisionChainHomotopy
open private actualDelta actualR actualC actualChains actualIota actual_generator_span
  actualSmall actualIota_mem_actualSmall weights_family_unique actualWord_hNil
  eventually_pow_mem_of_long_words m628_eventual_of_span_eq_top m628_end_pow_succ_apply
  from KnotHolonomy.ProofExecution20261021.Task0304ActualIteratedSubdivisionChainSmallness

namespace M664Internal

private theorem m664_intertwines_powers
    {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module ℚ M] [Module ℚ N]
    (A : Module.End ℚ M) (B : Module.End ℚ N) (D : M →ₗ[ℚ] N)
    (h : D.comp A = B.comp D) (k : ℕ) :
    D.comp (A ^ k) = (B ^ k).comp D := by
  have hpoint (z : M) : D (A z) = B (D z) :=
    LinearMap.congr_fun h z
  apply LinearMap.ext
  intro z
  change D ((A ^ k) z) = (B ^ k) (D z)
  induction k with
  | zero => simp
  | succ k ih =>
      rw [m628_end_pow_succ_apply, m628_end_pow_succ_apply]
      rw [hpoint, ih]

/-- The new degree-four operator consumes the actual all-length word cover result. -/
private theorem m664_basis_eventually_small4
    (β : ∀ n : ℕ, Equiv.Perm (Fin (n + 1)) → C(actualDelta n, actualDelta n))
    (word : ∀ n : ℕ, List (Equiv.Perm (Fin (n + 1))) →
      C(actualDelta n, actualDelta n))
    (hnil : ∀ (n : ℕ) (x : actualDelta n), word n [] x = x)
    (hcons : ∀ (n : ℕ) (π : Equiv.Perm (Fin (n + 1)))
      (w : List (Equiv.Perm (Fin (n + 1)))) (x : actualDelta n),
      word n (π :: w) x = word n w (β n π x))
    (B4 : ∀ (X : Type u) [TopologicalSpace X],
      (actualChains X).X 4 →ₗ[ℚ] (actualChains X).X 4)
    (hFormula : ∀ (X : Type u) [TopologicalSpace X] (σ : C(actualDelta 4, X)),
      B4 X (actualIota X 4 σ) =
        ∑ π : Equiv.Perm (Fin 5),
          ((((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℚ)) •
            actualIota X 4 (σ.comp (β 4 π)))
    (hlong : ∀ (n : ℕ) (Y : Type u) [TopologicalSpace Y]
      (τ : C(actualDelta n, Y)) (𝒱 : Set (Set Y)),
      (∀ U ∈ 𝒱, IsOpen U) → (∀ y : Y, ∃ U ∈ 𝒱, y ∈ U) →
      ∃ N : ℕ, ∀ w : List (Equiv.Perm (Fin (n + 1))),
        N ≤ w.length → ∃ U ∈ 𝒱, Set.range (τ.comp (word n w)) ⊆ U)
    (X : Type u) [TopologicalSpace X] (𝒰 : Set (Set X))
    (hOpen : ∀ U ∈ 𝒰, IsOpen U) (hCover : ∀ x : X, ∃ U ∈ 𝒰, x ∈ U)
    (σ : C(actualDelta 4, X)) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      ((B4 X) ^ k) (actualIota X 4 σ) ∈ actualSmall X 𝒰 4 := by
  let M : Type u := ↥((actualChains X).X 4)
  let c : Equiv.Perm (Fin 5) → ℚ :=
    fun π => ((((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℚ))
  let W : List (Equiv.Perm (Fin 5)) → M :=
    fun w => actualIota X 4 (σ.comp (word 4 w))
  have hNil : W [] = actualIota X 4 σ :=
    actualWord_hNil word hnil X 4 σ
  have hStep : ∀ w : List (Equiv.Perm (Fin 5)),
      B4 X (W w) = ∑ π : Equiv.Perm (Fin 5), c π • W (π :: w) := by
    intro w
    change B4 X (actualIota X 4 (σ.comp (word 4 w))) = _
    rw [hFormula X (σ.comp (word 4 w))]
    apply Finset.sum_congr rfl
    intro π _
    apply congrArg (fun τ : C(actualDelta 4, X) => c π • actualIota X 4 τ)
    ext x
    change σ (word 4 w (β 4 π x)) = σ (word 4 (π :: w) x)
    rw [hcons 4 π w x]
  have hLongW : ∃ N : ℕ, ∀ w : List (Equiv.Perm (Fin 5)),
      N ≤ w.length → W w ∈ actualSmall X 𝒰 4 := by
    obtain ⟨N, hN⟩ := hlong 4 X σ 𝒰 hOpen hCover
    refine ⟨N, ?_⟩
    intro w hw
    obtain ⟨U, hU, hRange⟩ := hN w hw
    exact actualIota_mem_actualSmall X 𝒰 4 (σ.comp (word 4 w)) ⟨U, hU, hRange⟩
  exact eventually_pow_mem_of_long_words
    (M := M) (A := Equiv.Perm (Fin 5))
    (B4 X) c (actualIota X 4 σ) W hNil hStep (actualSmall X 𝒰 4) hLongW


/- AUTHOR fragment for M664; intended for inlining after the agreed open-private API.
   This fragment supplies canonical B4 and identifies canonical B3 with the selected old B3.
   No native/import/probe/printer/test execution accompanies this source draft. -/
private theorem m664_construct_B4
    (β : ∀ n : ℕ, Equiv.Perm (Fin (n + 1)) →
      C(universalSimplex n, universalSimplex n))
    (hβ : ∀ (n : ℕ) (π : Equiv.Perm (Fin (n + 1))) (x : universalSimplex n),
      (β n π x).weights =
        ∑ k : Fin (n + 1), x.weights k •
          (((Finset.Iic k).image π).sum (fun v =>
            Finsupp.single v ((((Finset.Iic k).image π).card : ℝ)⁻¹))))
    (oldB3 : ∀ (X : Type u) [TopologicalSpace X],
      (universalChains X).X 3 →ₗ[ℚ] (universalChains X).X 3)
    (hOldB3 : ∀ (X : Type u) [TopologicalSpace X]
      (σ : C(universalSimplex 3, X)),
      oldB3 X (simplexGenerator X 3 σ) =
        ∑ π : Equiv.Perm (Fin 4),
          ((((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℚ)) •
            simplexGenerator X 3 (σ.comp (β 3 π))) :
    ∃ B4 : ∀ (X : Type u) [TopologicalSpace X],
        (universalChains X).X 4 →ₗ[ℚ] (universalChains X).X 4,
      (∀ (X : Type u) [TopologicalSpace X]
        (σ : C(universalSimplex 4, X)),
        B4 X (simplexGenerator X 4 σ) =
          ∑ π : Equiv.Perm (Fin 5),
            ((((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℚ)) •
              simplexGenerator X 4 (σ.comp (β 4 π))) ∧
      (∀ (X : Type u) [TopologicalSpace X],
        ((universalChains X).d 4 3).hom.comp (B4 X) =
          (oldB3 X).comp ((universalChains X).d 4 3).hom) ∧
      (∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
        (f : C(X, Y)),
        (chainPush X Y f 4).comp (B4 X) =
          (B4 Y).comp (chainPush X Y f 4)) ∧
      (∀ (X : Type u) [TopologicalSpace X] (S : Set X),
        let j : C(↥S, X) := ⟨Subtype.val, continuous_subtype_val⟩
        let j4 := chainPush ↥S X j 4
        ∀ z, z ∈ LinearMap.range j4 → B4 X z ∈ LinearMap.range j4) := by
  classical
  obtain ⟨γ, _hAffine, hγ, _hVertices, _hZero, _hFaces, hInner, hLast⟩ :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualSimplexBarycentricMaps.actual_simplex_barycentric_maps
  have hSame : γ = β :=
    weights_family_unique γ β (fun n π x => (hγ n π x).trans (hβ n π x).symm)
  subst γ
  let B4 : ∀ (X : Type u) [TopologicalSpace X],
      (universalChains X).X 4 →ₗ[ℚ] (universalChains X).X 4 :=
    fun X _ => (subdivisionHom β (TopCat.of X) 4).hom
  have hCanonical3 : ∀ (X : Type u) [TopologicalSpace X],
      (subdivisionHom β (TopCat.of X) 3).hom = oldB3 X := by
    intro X instX
    apply chain_linear_ext_on_iota1 X 3
    intro σ
    have h := basis_subdivision β (TopCat.of X) 3 σ
    change
      (subdivisionHom β (TopCat.of X) 3).hom (simplexGenerator X 3 σ) =
        ∑ π : Equiv.Perm (Fin 4),
          ((((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℚ)) •
            simplexGenerator X 3 (σ.comp (β 3 π)) at h
    exact h.trans (hOldB3 X σ).symm
  refine ⟨B4, ?_, ?_, ?_, ?_⟩
  · intro X instX σ
    change
      (subdivisionHom β (TopCat.of X) 4).hom (basis (TopCat.of X) 4 σ) =
        ∑ π : Equiv.Perm (Fin 5), ((zsign π : ℤ) : ℚ) •
          basis (TopCat.of X) 4 (σ.comp (β 4 π))
    exact basis_subdivision β (TopCat.of X) 4 σ
  · intro X instX
    calc
      ((universalChains X).d 4 3).hom.comp (B4 X) =
          ((subdivisionHom β (TopCat.of X) 3).hom).comp
            ((universalChains X).d 4 3).hom := by
        exact congrArg
          (fun f : (universalChains X).X 4 ⟶ (universalChains X).X 3 => f.hom)
          (subdivision_boundary β hInner hLast (TopCat.of X) 3)
      _ = (oldB3 X).comp ((universalChains X).d 4 3).hom := by
        rw [hCanonical3 X]
  · intro X Y instX instY f
    exact congrArg
      (fun g : (universalChains X).X 4 ⟶ (universalChains Y).X 4 => g.hom)
      (subdivision_natural β (X := TopCat.of X) (Y := TopCat.of Y) f 4)
  · intro X instX S
    dsimp only
    intro z hz
    obtain ⟨y, rfl⟩ := hz
    refine ⟨B4 ↥S y, ?_⟩
    have h := congrArg
      (fun f : (universalChains ↥S).X 4 ⟶ (universalChains X).X 4 => f.hom y)
      (subdivision_natural β (X := TopCat.of ↥S) (Y := TopCat.of X)
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥S, X)) 4)
    exact h

/-! Author helper fragment for M664.  Inlined by the source owner.
The actual M613 private aliases/helpers named in the handoff are in scope.
No native/import/printer/probe/test verification has been performed here. -/

private theorem m664_construct_P3
    (B : ∀ (X : Type u) [TopologicalSpace X] (n : ℕ),
      (universalChains X).X n →ₗ[ℚ] (universalChains X).X n)
    (P : ∀ (X : Type u) [TopologicalSpace X] (n : ℕ),
      (universalChains X).X n →ₗ[ℚ] (universalChains X).X (n + 1))
    (hChain3 : ∀ (X : Type u) [TopologicalSpace X],
      ((universalChains X).d 3 2).hom.comp (B X 3) =
        (B X 2).comp ((universalChains X).d 3 2).hom)
    (hHom2 : ∀ (X : Type u) [TopologicalSpace X],
      ((universalChains X).d 3 2).hom.comp (P X 2) +
        (P X 1).comp ((universalChains X).d 2 1).hom =
          LinearMap.id (R := ℚ) (M := (universalChains X).X 2) - B X 2)
    (hNatB3 : ∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
        (f : C(X, Y)),
      (chainPush X Y f 3).comp (B X 3) =
        (B Y 3).comp (chainPush X Y f 3))
    (hNatP2 : ∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
        (f : C(X, Y)),
      (chainPush X Y f 3).comp (P X 2) =
        (P Y 2).comp (chainPush X Y f 2)) :
    ∃ P3 : ∀ (X : Type u) [TopologicalSpace X],
        (universalChains X).X 3 →ₗ[ℚ] (universalChains X).X 4,
      (∀ (X : Type u) [TopologicalSpace X],
        ((universalChains X).d 4 3).hom.comp (P3 X) +
          (P X 2).comp ((universalChains X).d 3 2).hom =
            LinearMap.id (R := ℚ) (M := (universalChains X).X 3) - B X 3) ∧
      (∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
          (f : C(X, Y)),
        (chainPush X Y f 4).comp (P3 X) =
          (P3 Y).comp (chainPush X Y f 3)) ∧
      (∀ (X : Type u) [TopologicalSpace X] (S : Set X),
        let j : C(↥S, X) := ⟨Subtype.val, continuous_subtype_val⟩
        let j3 := chainPush ↥S X j 3
        let j4 := chainPush ↥S X j 4
        ∀ z, z ∈ LinearMap.range j3 → P3 X z ∈ LinearMap.range j4) := by
  let V3 : Type u := universalDomain.{u} 3
  let v3 : (universalChains V3).X 3 := universalSimplexUnit.{u} 3
  let z3 : (universalChains V3).X 3 :=
    v3 - B V3 3 v3 - P V3 2 (((universalChains V3).d 3 2).hom v3)
  have hBv :
      ((universalChains V3).d 3 2).hom (B V3 3 v3) =
        B V3 2 (((universalChains V3).d 3 2).hom v3) := by
    simpa only [LinearMap.comp_apply] using
      (LinearMap.congr_fun (hChain3 V3) v3)
  have hdd :
      ((universalChains V3).d 2 1).hom
        (((universalChains V3).d 3 2).hom v3) = 0 := by
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_zero, LinearMap.zero_apply] using
      (congrArg
        (fun f : (universalChains V3).X 3 ⟶ (universalChains V3).X 1 => f.hom v3)
        ((universalChains V3).d_comp_d 3 2 1))
  have hPpoint :
      ((universalChains V3).d 3 2).hom
          (P V3 2 (((universalChains V3).d 3 2).hom v3)) =
        ((universalChains V3).d 3 2).hom v3 -
          B V3 2 (((universalChains V3).d 3 2).hom v3) := by
    simpa only [LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.sub_apply, LinearMap.id_apply, hdd, map_zero, add_zero] using
      (LinearMap.congr_fun (hHom2 V3)
        (((universalChains V3).d 3 2).hom v3))
  have hz3 : ((universalChains V3).d 3 2).hom z3 = 0 := by
    dsimp only [z3]
    simp only [map_sub]
    rw [hBv, hPpoint, sub_self]
  obtain ⟨_, hbound3⟩ :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualSimplexCycleBounding.actual_simplex_positive_homology_and_cycle_bounding.{u}
      3 3 (by decide)
  obtain ⟨b3, hb3⟩ := hbound3 z3 hz3
  let E3 : ∀ (X : Type u) [TopologicalSpace X],
      (universalChains X).X 3 →ₗ[ℚ] (universalChains X).X 4 :=
    generatorExtension 3 b3
  refine ⟨E3, ?_, ?_, ?_⟩
  · intro X _
    apply chain_linear_ext_on_iota1 X 3
    intro σ
    change ((universalChains X).d 4 3).hom
        (generatorExtension 3 b3 X (simplexGenerator X 3 σ)) +
        P X 2 (((universalChains X).d 3 2).hom (simplexGenerator X 3 σ)) =
      simplexGenerator X 3 σ - B X 3 (simplexGenerator X 3 σ)
    rw [generatorExtension_on_simplex]
    let f : C(V3, X) := liftSimplex X 3 σ
    have hb : ((universalChains V3).d 4 3).hom b3 =
        v3 - B V3 3 v3 - P V3 2 (((universalChains V3).d 3 2).hom v3) := by
      simpa only [z3] using hb3
    have h := push_boundary_along_linear_maps
      ((universalChains V3).d 4 3).hom ((universalChains V3).d 3 2).hom
      ((universalChains X).d 4 3).hom ((universalChains X).d 3 2).hom
      (chainPush V3 X f 4) (chainPush V3 X f 3) (chainPush V3 X f 2)
      (P V3 2) (P X 2) (B V3 3) (B X 3)
      (chainPush_comm_linear V3 X f 4 3) (chainPush_comm_linear V3 X f 3 2)
      (hNatB3 V3 X f) (hNatP2 V3 X f) v3 b3 hb
    simpa only [V3, f, v3, chainPush_universal_simplex] using h
  · intro X Y _ _ f
    simpa only [E3] using (generatorExtension_naturality 3 b3 X Y f)
  · intro X _ S
    simpa only [E3] using (generatorExtension_preserves_subtype_range 3 b3 X S)

end M664Internal

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualSubdivisionDegreeFour
open M664Internal

theorem actual_subdivision_degree_four_extension :
    let Δ : ℕ → Type := fun n => Convexity.StdSimplex ℝ (Fin (n + 1))
    let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
    let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
      (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
    let ι : ∀ (X : Type u) [TopologicalSpace X] (n : ℕ),
        C(Δ n, X) → (C.obj (TopCat.of X)).X n :=
      fun X _ n σ =>
        (((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := R)
          ((TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌)).symm σ)).hom (ULift.up (1 : ℚ)))
    ∃ β : ∀ n : ℕ, Equiv.Perm (Fin (n + 1)) → C(Δ n, Δ n),
      (∀ (n : ℕ) (π : Equiv.Perm (Fin (n + 1))) (x : Δ n),
        (β n π x).weights =
          ∑ k : Fin (n + 1), x.weights k •
            (((Finset.Iic k).image π).sum (fun v =>
              Finsupp.single v ((((Finset.Iic k).image π).card : ℝ)⁻¹)))) ∧
      ∃ B : ∀ (X : Type u) [TopologicalSpace X] (n : ℕ),
          (C.obj (TopCat.of X)).X n →ₗ[ℚ] (C.obj (TopCat.of X)).X n,
        (∀ (X : Type u) [TopologicalSpace X] (n : ℕ), n ≤ 3 →
          ∀ σ : C(Δ n, X), B X n (ι X n σ) =
            ∑ π : Equiv.Perm (Fin (n + 1)),
              ((((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℚ)) • ι X n (σ.comp (β n π))) ∧
        (∀ (X : Type u) [TopologicalSpace X], B X 0 = LinearMap.id) ∧
        (∀ (X : Type u) [TopologicalSpace X] (n : ℕ), n < 3 →
          (((C.obj (TopCat.of X)).d (n + 1) n).hom).comp (B X (n + 1)) =
            (B X n).comp (((C.obj (TopCat.of X)).d (n + 1) n).hom)) ∧
        (∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
            (f : C(X, Y)) (n : ℕ), n ≤ 3 →
          (((C.map (TopCat.ofHom f)).f n).hom).comp (B X n) =
            (B Y n).comp (((C.map (TopCat.ofHom f)).f n).hom)) ∧
        (∀ (X : Type u) [TopologicalSpace X] (S : Set X) (n : ℕ), n ≤ 3 →
          let j : C(↥S, X) := ⟨Subtype.val, continuous_subtype_val⟩
          let jn := ((C.map (TopCat.ofHom j)).f n).hom
          ∀ z, z ∈ LinearMap.range jn → B X n z ∈ LinearMap.range jn) ∧
        (∀ (X : Type u) [TopologicalSpace X] (n : ℕ), n ≤ 3 →
          ∀ (π : Equiv.Perm (Fin (n + 1))) (σ : C(Δ n, X)),
            Set.range (σ.comp (β n π)) ⊆ Set.range σ)    ∧ ∃ P : ∀ (X : Type u) [TopologicalSpace X] (n : ℕ),
            (C.obj (TopCat.of X)).X n →ₗ[ℚ] (C.obj (TopCat.of X)).X (n + 1),
          (∀ (X : Type u) [TopologicalSpace X], P X 0 = 0) ∧
          (∀ (X : Type u) [TopologicalSpace X],
            (((C.obj (TopCat.of X)).d 1 0).hom).comp (P X 0) =
              LinearMap.id (R := ℚ) (M := (C.obj (TopCat.of X)).X 0) - B X 0) ∧
          (∀ (X : Type u) [TopologicalSpace X] (n : ℕ), n < 2 →
            (((C.obj (TopCat.of X)).d (n + 2) (n + 1)).hom).comp (P X (n + 1)) +
              (P X n).comp (((C.obj (TopCat.of X)).d (n + 1) n).hom) =
                LinearMap.id (R := ℚ) (M := (C.obj (TopCat.of X)).X (n + 1)) - B X (n + 1)) ∧
          (∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
              (f : C(X, Y)) (n : ℕ), n ≤ 2 →
            (((C.map (TopCat.ofHom f)).f (n + 1)).hom).comp (P X n) =
              (P Y n).comp (((C.map (TopCat.ofHom f)).f n).hom)) ∧
          (∀ (X : Type u) [TopologicalSpace X] (S : Set X) (n : ℕ), n ≤ 2 →
            let j : C(↥S, X) := ⟨Subtype.val, continuous_subtype_val⟩
            let jn := ((C.map (TopCat.ofHom j)).f n).hom
            let jn1 := ((C.map (TopCat.ofHom j)).f (n + 1)).hom
            ∀ z, z ∈ LinearMap.range jn → P X n z ∈ LinearMap.range jn1) ∧
        (
          let Small : ∀ (X : Type u) [TopologicalSpace X] (𝒰 : Set (Set X)) (n : ℕ),
              Submodule ℚ ((C.obj (TopCat.of X)).X n) :=
            fun X _ 𝒰 n =>
              Submodule.span ℚ ((ι X n) ''
                (Set.ofPred (fun σ : C(Δ n, X) => ∃ U ∈ 𝒰, Set.range σ ⊆ U)))
          ∀ (X : Type u) [TopologicalSpace X] (𝒰 : Set (Set X)),
            (∀ U ∈ 𝒰, IsOpen U) →
            (∀ x : X, ∃ U ∈ 𝒰, x ∈ U) →
            ∀ (n : ℕ), n ≤ 3 → ∀ z : (C.obj (TopCat.of X)).X n,
              ∃ N : ℕ, ∀ k : ℕ, N ≤ k → ((B X n) ^ k) z ∈ Small X 𝒰 n
        ) ∧
        ∃ B4 : ∀ (X : Type u) [TopologicalSpace X],
            (C.obj (TopCat.of X)).X 4 →ₗ[ℚ] (C.obj (TopCat.of X)).X 4,
          (∀ (X : Type u) [TopologicalSpace X] (σ : C(Δ 4, X)),
            B4 X (ι X 4 σ) =
              ∑ π : Equiv.Perm (Fin 5),
                ((((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℚ)) • ι X 4 (σ.comp (β 4 π))) ∧
          (∀ (X : Type u) [TopologicalSpace X],
            (((C.obj (TopCat.of X)).d 4 3).hom).comp (B4 X) =
              (B X 3).comp (((C.obj (TopCat.of X)).d 4 3).hom)) ∧
          (∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)),
            (((C.map (TopCat.ofHom f)).f 4).hom).comp (B4 X) =
              (B4 Y).comp (((C.map (TopCat.ofHom f)).f 4).hom)) ∧
          (∀ (X : Type u) [TopologicalSpace X] (T : Set X),
            let j : C(↥T, X) := ⟨Subtype.val, continuous_subtype_val⟩
            let j4 := ((C.map (TopCat.ofHom j)).f 4).hom
            ∀ z, z ∈ LinearMap.range j4 → B4 X z ∈ LinearMap.range j4) ∧
          (∀ (X : Type u) [TopologicalSpace X] (k : ℕ),
            (((C.obj (TopCat.of X)).d 4 3).hom).comp ((B4 X) ^ k) =
              ((B X 3) ^ k).comp (((C.obj (TopCat.of X)).d 4 3).hom)) ∧
          (let Small4 : ∀ (X : Type u) [TopologicalSpace X] (𝒰 : Set (Set X)),
              Submodule ℚ ((C.obj (TopCat.of X)).X 4) :=
            fun X _ 𝒰 => Submodule.span ℚ ((ι X 4) ''
              (Set.ofPred (fun σ : C(Δ 4, X) => ∃ U ∈ 𝒰, Set.range σ ⊆ U)))
           ∀ (X : Type u) [TopologicalSpace X] (𝒰 : Set (Set X)),
             (∀ U ∈ 𝒰, IsOpen U) → (∀ x : X, ∃ U ∈ 𝒰, x ∈ U) →
             ∀ z : (C.obj (TopCat.of X)).X 4,
               ∃ N : ℕ, ∀ k : ℕ, N ≤ k → ((B4 X) ^ k) z ∈ Small4 X 𝒰) ∧
          ∃ P3 : ∀ (X : Type u) [TopologicalSpace X],
              (C.obj (TopCat.of X)).X 3 →ₗ[ℚ] (C.obj (TopCat.of X)).X 4,
            (∀ (X : Type u) [TopologicalSpace X],
              (((C.obj (TopCat.of X)).d 4 3).hom).comp (P3 X) +
                (P X 2).comp (((C.obj (TopCat.of X)).d 3 2).hom) =
                  LinearMap.id (R := ℚ) (M := (C.obj (TopCat.of X)).X 3) - B X 3) ∧
            (∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)),
              (((C.map (TopCat.ofHom f)).f 4).hom).comp (P3 X) =
                (P3 Y).comp (((C.map (TopCat.ofHom f)).f 3).hom)) ∧
            (∀ (X : Type u) [TopologicalSpace X] (T : Set X),
              let j : C(↥T, X) := ⟨Subtype.val, continuous_subtype_val⟩
              let j3 := ((C.map (TopCat.ofHom j)).f 3).hom
              let j4 := ((C.map (TopCat.ofHom j)).f 4).hom
              ∀ z, z ∈ LinearMap.range j3 → P3 X z ∈ LinearMap.range j4) := by
  classical
  dsimp only
  obtain ⟨β, hβ, B, hBformula, hBzero, hBchain, hBnatural, hBsupport, hBrange,
      P, hPzero, hPbase, hPhigher, hPnatural, hPsupport, hSmall⟩ :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualIteratedSubdivisionChainSmallness.actual_iterated_subdivision_chain_smallness.{u}
  have hOldB3 : ∀ (X : Type u) [TopologicalSpace X]
      (σ : C(universalSimplex 3, X)),
      B X 3 (simplexGenerator X 3 σ) =
        ∑ π : Equiv.Perm (Fin 4),
          ((((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℚ)) •
            simplexGenerator X 3 (σ.comp (β 3 π)) := by
    intro X _ σ
    exact hBformula X 3 (by decide) σ
  obtain ⟨B4, h4Formula, h4Chain, h4Natural, h4Support⟩ :=
    m664_construct_B4 β hβ (fun X _ => B X 3) hOldB3
  have h4Powers : ∀ (X : Type u) [TopologicalSpace X] (k : ℕ),
      (((actualChains X).d 4 3).hom).comp ((B4 X) ^ k) =
        ((B X 3) ^ k).comp (((actualChains X).d 4 3).hom) := by
    intro X _ k
    exact m664_intertwines_powers (B4 X) (B X 3)
      (((actualChains X).d 4 3).hom) (h4Chain X) k
  obtain ⟨γ, hγ, _Bunused, _hFormulaUnused, _hZeroUnused, _hChainUnused,
      _hNaturalUnused, _hSupportUnused, _hRangeUnused, word, hnil, hcons, hlong⟩ :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualBarycentricWordOpenCoverSmallness.actual_barycentric_word_open_cover_smallness.{u}
  have hSame : γ = β :=
    weights_family_unique γ β (fun n π x => (hγ n π x).trans (hβ n π x).symm)
  have hconsSame : ∀ (n : ℕ) (π : Equiv.Perm (Fin (n + 1)))
      (w : List (Equiv.Perm (Fin (n + 1)))) (x : actualDelta n),
      word n (π :: w) x = word n w (β n π x) := by
    intro n π w x
    simpa only [hSame] using hcons n π w x
  have h4FormulaActual : ∀ (X : Type u) [TopologicalSpace X]
      (σ : C(actualDelta 4, X)), B4 X (actualIota X 4 σ) =
        ∑ π : Equiv.Perm (Fin 5),
          ((((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℚ)) • actualIota X 4 (σ.comp (β 4 π)) := by
    intro X _ σ
    exact h4Formula X σ
  have hSmall4 : ∀ (X : Type u) [TopologicalSpace X] (𝒰 : Set (Set X)),
      (∀ U ∈ 𝒰, IsOpen U) → (∀ x : X, ∃ U ∈ 𝒰, x ∈ U) →
      ∀ z : (actualChains X).X 4,
        ∃ N : ℕ, ∀ k : ℕ, N ≤ k → ((B4 X) ^ k) z ∈ actualSmall X 𝒰 4 := by
    intro X _ 𝒰 hOpen hCover z
    apply m628_eventual_of_span_eq_top (B4 X) (actualSmall X 𝒰 4)
      (Set.range (actualIota X 4)) ?_ (actual_generator_span X 4) z
    rintro _ ⟨σ, rfl⟩
    exact m664_basis_eventually_small4 β word hnil hconsSame B4 h4FormulaActual hlong
      X 𝒰 hOpen hCover σ
  obtain ⟨P3, hP3, hP3Natural, hP3Support⟩ :=
    m664_construct_P3 B P
      (fun X _ => hBchain X 2 (by decide))
      (fun X _ => hPhigher X 1 (by decide))
      (fun X Y _ _ f => hBnatural X Y f 3 (by decide))
      (fun X Y _ _ f => hPnatural X Y f 2 (by decide))
  exact ⟨β, hβ, B, hBformula, hBzero, hBchain, hBnatural, hBsupport, hBrange,
    P, hPzero, hPbase, hPhigher, hPnatural, hPsupport, hSmall,
    B4, h4FormulaActual, h4Chain, h4Natural, h4Support, h4Powers, hSmall4,
    P3, hP3, hP3Natural, hP3Support⟩

end KnotHolonomy.ProofExecution20261021.Task0304ActualSubdivisionDegreeFour
