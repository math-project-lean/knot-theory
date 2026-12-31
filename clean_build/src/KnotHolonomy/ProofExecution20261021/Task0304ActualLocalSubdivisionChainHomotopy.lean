import KnotHolonomy.ProofExecution20261021.Task0304ActualSimplexCycleBounding
import KnotHolonomy.ProofExecution20261021.Task0304ActualSingularBarycentricSubdivisionLowDegrees
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Module.ULift
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Topology.Category.TopCat.Basic

/-! Actual local low-degree homotopy for ONE same barycentric subdivision family.
SOURCE ONLY candidate. M606 actual artifact is pending; no native/import/printer/
probe/tests or kernel credit. This is not a mesh or full-H2 comparison theorem. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open CategoryTheory Limits AlgebraicTopology Convexity
open scoped Simplicial

namespace M613Internal

private abbrev universalSimplex (n : ℕ) : Type :=
  StdSimplex ℝ (Fin (n + 1))

private abbrev universalDomain (n : ℕ) : Type u :=
  ULift.{u} (universalSimplex n)

private abbrev universalCoefficient : ModuleCat.{u} ℚ :=
  ModuleCat.of ℚ (ULift.{u} ℚ)

private abbrev universalChainFunctor :
    TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj universalCoefficient.{u}

private abbrev universalChains (X : Type u) [TopologicalSpace X] :
    ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  universalChainFunctor.obj (TopCat.of X)

private abbrev universalSingularSet (X : Type u) [TopologicalSpace X] : SSet.{u} :=
  TopCat.toSSet.obj (TopCat.of X)

private def chainPush (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (k : ℕ) :
    (universalChains X).X k →ₗ[ℚ] (universalChains Y).X k :=
  ((universalChainFunctor.map (TopCat.ofHom f)).f k).hom

/-- Lift the actual continuous simplex by precomposing with ULift.down. -/
private def liftSimplex (X : Type u) [TopologicalSpace X] (n : ℕ)
    (σ : C(universalSimplex n, X)) : C(universalDomain.{u} n, X) :=
  σ.comp ⟨ULift.down, continuous_uliftDown⟩

/-- This is literally the coproduct generator fixed in the M606 contract. -/
private def simplexGenerator (X : Type u) [TopologicalSpace X] (n : ℕ)
    (σ : C(universalSimplex n, X)) : (universalChains X).X n :=
  (((universalSingularSet X).ιChainComplex (R := universalCoefficient.{u})
    ((TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌)).symm σ)).hom
      (ULift.up (1 : ℚ)))

private def coefficientAction {V : ModuleCat.{u} ℚ} (v : V) :
    universalCoefficient.{u} →ₗ[ℚ] V where
  toFun r := r.down • v
  map_add' r s := by
    change (r.down + s.down) • v = r.down • v + s.down • v
    exact add_smul r.down s.down v
  map_smul' q r := by
    change (q * r.down) • v = q • (r.down • v)
    exact mul_smul q r.down v

private def universalGeneratorImage (n : ℕ)
    (b : (universalChains (universalDomain.{u} n)).X (n + 1))
    (X : Type u) [TopologicalSpace X]
    (s : (universalSingularSet X) _⦋n⦌) : (universalChains X).X (n + 1) :=
  chainPush (universalDomain.{u} n) X
    (liftSimplex X n (TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌) s))
    (n + 1) b

/-- Actual universal extension: Sigma.desc over the same chain-degree coproduct. -/
private def generatorExtension (n : ℕ)
    (b : (universalChains (universalDomain.{u} n)).X (n + 1))
    (X : Type u) [TopologicalSpace X] :
    (universalChains X).X n →ₗ[ℚ] (universalChains X).X (n + 1) :=
  (Sigma.desc (fun s : (universalSingularSet X) _⦋n⦌ =>
    ModuleCat.ofHom (coefficientAction (universalGeneratorImage n b X s))) :
      (∐ fun _ : (universalSingularSet X) _⦋n⦌ => universalCoefficient.{u}) ⟶
        (universalChains X).X (n + 1)).hom

private theorem generatorExtension_coefficient (n : ℕ)
    (b : (universalChains (universalDomain.{u} n)).X (n + 1))
    (X : Type u) [TopologicalSpace X]
    (s : (universalSingularSet X) _⦋n⦌) (r : universalCoefficient.{u}) :
    generatorExtension n b X
        (((universalSingularSet X).ιChainComplex (R := universalCoefficient.{u}) s).hom r) =
      r.down • universalGeneratorImage n b X s := by
  have h := congrArg
    (fun k : universalCoefficient.{u} ⟶ (universalChains X).X (n + 1) => k.hom r)
    (Sigma.ι_comp_desc
      (fun t : (universalSingularSet X) _⦋n⦌ =>
        ModuleCat.ofHom (coefficientAction (universalGeneratorImage n b X t))) s)
  exact h

private theorem generatorExtension_on_simplex (n : ℕ)
    (b : (universalChains (universalDomain.{u} n)).X (n + 1))
    (X : Type u) [TopologicalSpace X] (σ : C(universalSimplex n, X)) :
    generatorExtension n b X (simplexGenerator X n σ) =
      chainPush (universalDomain.{u} n) X (liftSimplex X n σ) (n + 1) b := by
  change generatorExtension n b X
    (((universalSingularSet X).ιChainComplex (R := universalCoefficient.{u})
      ((TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌)).symm σ)).hom
        (ULift.up (1 : ℚ))) = _
  rw [generatorExtension_coefficient]
  change (1 : ℚ) •
    chainPush (universalDomain.{u} n) X
      (liftSimplex X n
        ((TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌))
          ((TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌)).symm σ))) (n + 1) b = _
  rw [Equiv.apply_symm_apply, one_smul]

private theorem chainPush_comp
    (X Y Z : Type u) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) (k : ℕ) (z : (universalChains X).X k) :
    chainPush Y Z g k (chainPush X Y f k z) =
      chainPush X Z (g.comp f) k z := by
  have h := congrArg
    (fun h : universalChains X ⟶ universalChains Z => (h.f k).hom z)
    (universalChainFunctor.map_comp (TopCat.ofHom f) (TopCat.ofHom g))
  simpa only [chainPush, TopCat.ofHom_comp, HomologicalComplex.comp_f,
    ModuleCat.hom_comp, LinearMap.comp_apply] using h.symm

private theorem chainPush_coefficient
    (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (s : (universalSingularSet X) _⦋n⦌)
    (r : universalCoefficient.{u}) :
    chainPush X Y f n
      (((universalSingularSet X).ιChainComplex (R := universalCoefficient.{u}) s).hom r) =
    (((universalSingularSet Y).ιChainComplex (R := universalCoefficient.{u})
      ((TopCat.toSSet.map (TopCat.ofHom f)).app _ s)).hom r) := by
  have h := congrArg
    (fun k : universalCoefficient.{u} ⟶ (universalChains Y).X n => k.hom r)
    (SSet.ι_chainComplexMap_f (universalSingularSet X) (universalSingularSet Y)
      (TopCat.toSSet.map (TopCat.ofHom f)) universalCoefficient.{u} s)
  exact h

/-- Naturality of actual toSSetObjEquiv; postcomposition is the underlying Yoneda map. -/
private theorem liftSimplex_index_naturality
    (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (s : (universalSingularSet X) _⦋n⦌) :
    liftSimplex Y n
      (TopCat.toSSetObjEquiv (TopCat.of Y) (Opposite.op ⦋n⦌)
        ((TopCat.toSSet.map (TopCat.ofHom f)).app _ s)) =
      f.comp (liftSimplex X n (TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌) s)) := by
  ext z
  rfl

private theorem universalGeneratorImage_naturality (n : ℕ)
    (b : (universalChains (universalDomain.{u} n)).X (n + 1))
    (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (s : (universalSingularSet X) _⦋n⦌) :
    chainPush X Y f (n + 1) (universalGeneratorImage n b X s) =
      universalGeneratorImage n b Y ((TopCat.toSSet.map (TopCat.ofHom f)).app _ s) := by
  unfold universalGeneratorImage
  rw [liftSimplex_index_naturality X Y f n s]
  exact chainPush_comp (universalDomain.{u} n) X Y
    (liftSimplex X n (TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌) s))
    f (n + 1) b

/-- All continuous maps, all n: naturality is proved from actual coproduct extensionality. -/
private theorem generatorExtension_naturality (n : ℕ)
    (b : (universalChains (universalDomain.{u} n)).X (n + 1))
    (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    (chainPush X Y f (n + 1)).comp (generatorExtension n b X) =
      (generatorExtension n b Y).comp (chainPush X Y f n) := by
  have h :
      ModuleCat.ofHom ((chainPush X Y f (n + 1)).comp (generatorExtension n b X)) =
        ModuleCat.ofHom ((generatorExtension n b Y).comp (chainPush X Y f n)) := by
    apply SSet.chainComplex_hom_ext
      (X := universalSingularSet X) (R := universalCoefficient.{u})
    intro s
    apply ModuleCat.hom_ext
    ext r
    change chainPush X Y f (n + 1)
      (generatorExtension n b X
        (((universalSingularSet X).ιChainComplex (R := universalCoefficient.{u}) s).hom r)) =
      generatorExtension n b Y
        (chainPush X Y f n
          (((universalSingularSet X).ιChainComplex (R := universalCoefficient.{u}) s).hom r))
    calc
      chainPush X Y f (n + 1)
          (generatorExtension n b X
            (((universalSingularSet X).ιChainComplex (R := universalCoefficient.{u}) s).hom r)) =
          chainPush X Y f (n + 1) (r.down • universalGeneratorImage n b X s) := by
            rw [generatorExtension_coefficient]
      _ = r.down • chainPush X Y f (n + 1) (universalGeneratorImage n b X s) := by
            rw [map_smul]
      _ = r.down • universalGeneratorImage n b Y
            ((TopCat.toSSet.map (TopCat.ofHom f)).app _ s) :=
          congrArg (fun v => r.down • v) (universalGeneratorImage_naturality n b X Y f s)
      _ = generatorExtension n b Y
            (((universalSingularSet Y).ιChainComplex (R := universalCoefficient.{u})
              ((TopCat.toSSet.map (TopCat.ofHom f)).app _ s)).hom r) :=
          (generatorExtension_coefficient n b Y _ r).symm
      _ = generatorExtension n b Y
            (chainPush X Y f n
              (((universalSingularSet X).ιChainComplex (R := universalCoefficient.{u}) s).hom r)) :=
          congrArg (generatorExtension n b Y) (chainPush_coefficient X Y f n s r).symm
  exact congrArg
    (fun k : (universalChains X).X n ⟶ (universalChains Y).X (n + 1) => k.hom) h

/-- Actual subtype-image preservation follows from the proved naturality square. -/
private theorem generatorExtension_preserves_subtype_range (n : ℕ)
    (b : (universalChains (universalDomain.{u} n)).X (n + 1))
    (X : Type u) [TopologicalSpace X] (S : Set X) :
    let j : C(↥S, X) := ⟨Subtype.val, continuous_subtype_val⟩
    let jn := chainPush ↥S X j n
    let jnext := chainPush ↥S X j (n + 1)
    ∀ z, z ∈ LinearMap.range jn →
      generatorExtension n b X z ∈ LinearMap.range jnext := by
  dsimp only
  intro z hz
  obtain ⟨w, rfl⟩ := hz
  refine ⟨generatorExtension n b ↥S w, ?_⟩
  have h := LinearMap.congr_fun
    (generatorExtension_naturality n b ↥S X
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥S, X))) w
  exact h


/-- A degree-n chain map is determined by the actual unit coproduct generators. -/
private theorem chain_linear_ext_on_iota1
    (X : Type u) [TopologicalSpace X] (n : ℕ) {V : ModuleCat.{u} ℚ}
    (L M : (universalChains X).X n →ₗ[ℚ] V)
    (h : ∀ σ : C(universalSimplex n, X),
      L (simplexGenerator X n σ) = M (simplexGenerator X n σ)) :
    L = M := by
  have hcat : ModuleCat.ofHom L = ModuleCat.ofHom M := by
    apply SSet.chainComplex_hom_ext
      (X := universalSingularSet X) (R := universalCoefficient.{u})
    intro s
    apply ModuleCat.hom_ext
    ext r
    change
      L (((universalSingularSet X).ιChainComplex
        (R := universalCoefficient.{u}) s).hom r) =
      M (((universalSingularSet X).ιChainComplex
        (R := universalCoefficient.{u}) s).hom r)
    have hr : r = r.down • (ULift.up (1 : ℚ) : universalCoefficient.{u}) := by
      apply ULift.ext
      change r.down = r.down * (1 : ℚ)
      exact (mul_one r.down).symm
    have hunit :
        simplexGenerator X n (TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌) s) =
          (((universalSingularSet X).ιChainComplex
            (R := universalCoefficient.{u}) s).hom (ULift.up (1 : ℚ))) := by
      unfold simplexGenerator
      rw [Equiv.symm_apply_apply]
    have hs :
        (((universalSingularSet X).ιChainComplex
          (R := universalCoefficient.{u}) s).hom r) =
        r.down • simplexGenerator X n
          (TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌) s) := by
      rw [hunit]
      calc
        (((universalSingularSet X).ιChainComplex
            (R := universalCoefficient.{u}) s).hom r) =
            (((universalSingularSet X).ιChainComplex
              (R := universalCoefficient.{u}) s).hom
                (r.down • (ULift.up (1 : ℚ) : universalCoefficient.{u}))) :=
          congrArg
            (((universalSingularSet X).ιChainComplex
              (R := universalCoefficient.{u}) s).hom) hr
        _ = r.down •
            (((universalSingularSet X).ιChainComplex
              (R := universalCoefficient.{u}) s).hom (ULift.up (1 : ℚ))) := by
          rw [map_smul]
    rw [hs, map_smul, map_smul,
      h (TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌) s)]
  exact congrArg (fun k : (universalChains X).X n ⟶ V => k.hom) hcat

/-- Actual continuous-simplex version of coproduct-inclusion naturality. -/
private theorem simplexGenerator_naturality
    (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (σ : C(universalSimplex n, X)) :
    chainPush X Y f n (simplexGenerator X n σ) =
      simplexGenerator Y n (f.comp σ) := by
  have hs :
      (TopCat.toSSet.map (TopCat.ofHom f)).app _
        ((TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌)).symm σ) =
      (TopCat.toSSetObjEquiv (TopCat.of Y) (Opposite.op ⦋n⦌)).symm (f.comp σ) := by
    apply (TopCat.toSSetObjEquiv (TopCat.of Y) (Opposite.op ⦋n⦌)).injective
    rw [Equiv.apply_symm_apply]
    ext x
    have h := congrArg
      (fun k : C(universalDomain.{u} n, Y) => k (ULift.up x))
      (liftSimplex_index_naturality X Y f n
        ((TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌)).symm σ))
    change
      (TopCat.toSSetObjEquiv (TopCat.of Y) (Opposite.op ⦋n⦌)
        ((TopCat.toSSet.map (TopCat.ofHom f)).app _
          ((TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌)).symm σ))) x =
      f (((TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌))
        ((TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌)).symm σ)) x) at h
    rw [Equiv.apply_symm_apply] at h
    exact h
  unfold simplexGenerator
  rw [chainPush_coefficient, hs]

private def simplexUp (n : ℕ) : C(universalSimplex n, universalDomain.{u} n) :=
  ⟨ULift.up, continuous_uliftUp⟩

private def universalSimplexUnit (n : ℕ) :
    (universalChains (universalDomain.{u} n)).X n :=
  simplexGenerator (universalDomain.{u} n) n (simplexUp n)

/-- Push the actual universal unit simplex along lifted sigma to recover iota(sigma). -/
private theorem chainPush_universal_simplex
    (X : Type u) [TopologicalSpace X] (n : ℕ)
    (σ : C(universalSimplex n, X)) :
    chainPush (universalDomain.{u} n) X (liftSimplex X n σ) n
        (universalSimplexUnit n) =
      simplexGenerator X n σ := by
  change chainPush (universalDomain.{u} n) X (liftSimplex X n σ) n
    (simplexGenerator (universalDomain.{u} n) n (simplexUp n)) = _
  rw [simplexGenerator_naturality]
  have h : (liftSimplex X n σ).comp (simplexUp n) = σ := by
    ext x
    rfl
  rw [h]

private theorem m613_universal_degree_one_cycle
    (C : ChainComplex (ModuleCat.{u} ℚ) ℕ)
    (B0 : C.X 0 →ₗ[ℚ] C.X 0)
    (B1 : C.X 1 →ₗ[ℚ] C.X 1)
    (hB0 : B0 = LinearMap.id)
    (hcomm10 : (C.d 1 0).hom.comp B1 = B0.comp (C.d 1 0).hom)
    (v1 : C.X 1) :
    (C.d 1 0).hom (v1 - B1 v1) = 0 := by
  have hcomm : (C.d 1 0).hom (B1 v1) = (C.d 1 0).hom v1 := by
    simpa only [LinearMap.comp_apply, hB0, LinearMap.id_apply] using
      (congrArg (fun f : C.X 1 →ₗ[ℚ] C.X 0 => f v1) hcomm10)
  simp only [map_sub, hcomm, sub_self]

private theorem m613_universal_degree_two_cycle
    (C : ChainComplex (ModuleCat.{u} ℚ) ℕ)
    (B1 : C.X 1 →ₗ[ℚ] C.X 1)
    (B2 : C.X 2 →ₗ[ℚ] C.X 2)
    (hcomm21 : (C.d 2 1).hom.comp B2 = B1.comp (C.d 2 1).hom)
    (P0 : C.X 0 →ₗ[ℚ] C.X 1)
    (P1 : C.X 1 →ₗ[ℚ] C.X 2)
    (h1 : ∀ x : C.X 1,
      x - B1 x = (C.d 2 1).hom (P1 x) + P0 ((C.d 1 0).hom x))
    (v2 : C.X 2) :
    (C.d 2 1).hom
      (v2 - B2 v2 - P1 ((C.d 2 1).hom v2)) = 0 := by
  have hcomm :
      (C.d 2 1).hom (B2 v2) = B1 ((C.d 2 1).hom v2) := by
    simpa only [LinearMap.comp_apply] using
      (congrArg (fun f : C.X 2 →ₗ[ℚ] C.X 1 => f v2) hcomm21)
  have hdd : (C.d 1 0).hom ((C.d 2 1).hom v2) = 0 := by
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_zero, LinearMap.zero_apply] using
      (congrArg (fun f : C.X 2 ⟶ C.X 0 => f.hom v2)
        (C.d_comp_d 2 1 0))
  have hstep :
      (C.d 2 1).hom v2 - B1 ((C.d 2 1).hom v2) =
        (C.d 2 1).hom (P1 ((C.d 2 1).hom v2)) := by
    simpa only [hdd, map_zero, add_zero] using
      (h1 ((C.d 2 1).hom v2))
  simp only [map_sub]
  rw [hcomm, ← hstep, sub_self]

private theorem m613_universal_degree_two_cycle_zero_P0
    (C : ChainComplex (ModuleCat.{u} ℚ) ℕ)
    (B1 : C.X 1 →ₗ[ℚ] C.X 1)
    (B2 : C.X 2 →ₗ[ℚ] C.X 2)
    (hcomm21 : (C.d 2 1).hom.comp B2 = B1.comp (C.d 2 1).hom)
    (P1 : C.X 1 →ₗ[ℚ] C.X 2)
    (h1 : ∀ x : C.X 1, x - B1 x = (C.d 2 1).hom (P1 x))
    (v2 : C.X 2) :
    (C.d 2 1).hom
      (v2 - B2 v2 - P1 ((C.d 2 1).hom v2)) = 0 := by
  exact m613_universal_degree_two_cycle C B1 B2 hcomm21
    (0 : C.X 0 →ₗ[ℚ] C.X 1) P1
    (fun x => by
      simpa only [LinearMap.zero_apply, add_zero] using (h1 x))
    v2

/-- Push a chosen local bounding chain along a chain map, in one degree only.
No chain-complex morphism structure on `BU` or `BX` is assumed. -/
private theorem push_boundary_along_linear_maps
    {Uprev : Type u} {U : Type u} {Unext : Type u}
    {Xprev : Type u} {X : Type u} {Xnext : Type u}
    [AddCommGroup Uprev] [AddCommGroup U] [AddCommGroup Unext]
    [AddCommGroup Xprev] [AddCommGroup X] [AddCommGroup Xnext]
    [Module ℚ Uprev] [Module ℚ U] [Module ℚ Unext]
    [Module ℚ Xprev] [Module ℚ X] [Module ℚ Xnext]
    (dU : Unext →ₗ[ℚ] U) (dUprev : U →ₗ[ℚ] Uprev)
    (dX : Xnext →ₗ[ℚ] X) (dXprev : X →ₗ[ℚ] Xprev)
    (Fnext : Unext →ₗ[ℚ] Xnext) (F : U →ₗ[ℚ] X)
    (Fprev : Uprev →ₗ[ℚ] Xprev)
    (PU : Uprev →ₗ[ℚ] U) (PX : Xprev →ₗ[ℚ] X)
    (BU : U →ₗ[ℚ] U) (BX : X →ₗ[ℚ] X)
    (hnext : dX.comp Fnext = F.comp dU)
    (hprev : dXprev.comp F = Fprev.comp dUprev)
    (hB : F.comp BU = BX.comp F)
    (hP : F.comp PU = PX.comp Fprev)
    (v : U) (b : Unext)
    (hb : dU b = v - BU v - PU (dUprev v)) :
    dX (Fnext b) + PX (dXprev (F v)) = F v - BX (F v) := by
  have hnext_b : dX (Fnext b) = F (dU b) :=
    congrArg (fun L : Unext →ₗ[ℚ] X => L b) hnext
  have hprev_v : dXprev (F v) = Fprev (dUprev v) :=
    congrArg (fun L : U →ₗ[ℚ] Xprev => L v) hprev
  have hB_v : F (BU v) = BX (F v) :=
    congrArg (fun L : U →ₗ[ℚ] X => L v) hB
  have hP_v : F (PU (dUprev v)) = PX (Fprev (dUprev v)) :=
    congrArg (fun L : Uprev →ₗ[ℚ] X => L (dUprev v)) hP
  calc
    dX (Fnext b) + PX (dXprev (F v)) =
        F (dU b) + PX (Fprev (dUprev v)) := by
      rw [hnext_b, hprev_v]
    _ = F (v - BU v - PU (dUprev v)) + PX (Fprev (dUprev v)) := by
      rw [hb]
    _ = (F v - BX (F v) - PX (Fprev (dUprev v))) +
        PX (Fprev (dUprev v)) := by
      rw [F.map_sub, F.map_sub, hB_v, hP_v]
    _ = F v - BX (F v) :=
      sub_add_cancel (F v - BX (F v)) (PX (Fprev (dUprev v)))

private def m613_assembled_low_P
    (C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ)
    (E1 : ∀ (X : Type u) [TopologicalSpace X],
      (C.obj (TopCat.of X)).X 1 →ₗ[ℚ] (C.obj (TopCat.of X)).X 2)
    (E2 : ∀ (X : Type u) [TopologicalSpace X],
      (C.obj (TopCat.of X)).X 2 →ₗ[ℚ] (C.obj (TopCat.of X)).X 3)
    (X : Type u) [TopologicalSpace X] (n : ℕ) :
    (C.obj (TopCat.of X)).X n →ₗ[ℚ] (C.obj (TopCat.of X)).X (n + 1) :=
  match n with
  | 0 => 0
  | 1 => E1 X
  | 2 => E2 X
  | _ + 3 => 0

private theorem m613_assemble_low_family_tail
    (C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ)
    (B : ∀ (X : Type u) [TopologicalSpace X] (n : ℕ),
      (C.obj (TopCat.of X)).X n →ₗ[ℚ] (C.obj (TopCat.of X)).X n)
    (E1 : ∀ (X : Type u) [TopologicalSpace X],
      (C.obj (TopCat.of X)).X 1 →ₗ[ℚ] (C.obj (TopCat.of X)).X 2)
    (E2 : ∀ (X : Type u) [TopologicalSpace X],
      (C.obj (TopCat.of X)).X 2 →ₗ[ℚ] (C.obj (TopCat.of X)).X 3)
    (hB0 : ∀ (X : Type u) [TopologicalSpace X], B X 0 = LinearMap.id)
    (h1 : ∀ (X : Type u) [TopologicalSpace X],
      (((C.obj (TopCat.of X)).d 2 1).hom).comp (E1 X) =
        LinearMap.id - B X 1)
    (h2 : ∀ (X : Type u) [TopologicalSpace X],
      (((C.obj (TopCat.of X)).d 3 2).hom).comp (E2 X) +
        (E1 X).comp (((C.obj (TopCat.of X)).d 2 1).hom) =
          LinearMap.id - B X 2)
    (hE1 : ∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
        (f : C(X, Y)),
      (((C.map (TopCat.ofHom f)).f 2).hom).comp (E1 X) =
        (E1 Y).comp (((C.map (TopCat.ofHom f)).f 1).hom))
    (hE2 : ∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
        (f : C(X, Y)),
      (((C.map (TopCat.ofHom f)).f 3).hom).comp (E2 X) =
        (E2 Y).comp (((C.map (TopCat.ofHom f)).f 2).hom)) :
  ∃ P : ∀ (X : Type u) [TopologicalSpace X] (n : ℕ),
        (C.obj (TopCat.of X)).X n →ₗ[ℚ] (C.obj (TopCat.of X)).X (n + 1),
      (∀ (X : Type u) [TopologicalSpace X], P X 0 = 0) ∧
      (∀ (X : Type u) [TopologicalSpace X],
        (((C.obj (TopCat.of X)).d 1 0).hom).comp (P X 0) =
          LinearMap.id - B X 0) ∧
      (∀ (X : Type u) [TopologicalSpace X] (n : ℕ), n < 2 →
        (((C.obj (TopCat.of X)).d (n + 2) (n + 1)).hom).comp (P X (n + 1)) +
          (P X n).comp (((C.obj (TopCat.of X)).d (n + 1) n).hom) =
            LinearMap.id - B X (n + 1)) ∧
      (∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
          (f : C(X, Y)) (n : ℕ), n ≤ 2 →
        (((C.map (TopCat.ofHom f)).f (n + 1)).hom).comp (P X n) =
          (P Y n).comp (((C.map (TopCat.ofHom f)).f n).hom)) ∧
      (∀ (X : Type u) [TopologicalSpace X] (S : Set X) (n : ℕ), n ≤ 2 →
        let j : C(↥S, X) := ⟨Subtype.val, continuous_subtype_val⟩
        let jn := ((C.map (TopCat.ofHom j)).f n).hom
        let jn1 := ((C.map (TopCat.ofHom j)).f (n + 1)).hom
        ∀ z, z ∈ LinearMap.range jn → P X n z ∈ LinearMap.range jn1) := by
  let P : ∀ (X : Type u) [TopologicalSpace X] (n : ℕ),
      (C.obj (TopCat.of X)).X n →ₗ[ℚ] (C.obj (TopCat.of X)).X (n + 1) :=
    m613_assembled_low_P C E1 E2
  have hnat : ∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
      (f : C(X, Y)) (n : ℕ), n ≤ 2 →
      (((C.map (TopCat.ofHom f)).f (n + 1)).hom).comp (P X n) =
        (P Y n).comp (((C.map (TopCat.ofHom f)).f n).hom) := by
    intro X Y _ _ f n _
    cases n with
    | zero =>
        simp only [P, m613_assembled_low_P,
          LinearMap.comp_zero, LinearMap.zero_comp]
    | succ n =>
        cases n with
        | zero =>
            simpa only [P, m613_assembled_low_P] using (hE1 X Y f)
        | succ n =>
            cases n with
            | zero =>
                simpa only [P, m613_assembled_low_P] using (hE2 X Y f)
            | succ n =>
                simp only [P, m613_assembled_low_P,
                  LinearMap.comp_zero, LinearMap.zero_comp]
  refine ⟨P, ?_, ?_, ?_, hnat, ?_⟩
  · intro X _
    rfl
  · intro X _
    change (((C.obj (TopCat.of X)).d 1 0).hom).comp 0 =
      LinearMap.id - B X 0
    rw [LinearMap.comp_zero, hB0 X, sub_self]
  · intro X _ n hn
    cases n with
    | zero =>
        simpa only [P, m613_assembled_low_P,
          LinearMap.zero_comp, add_zero] using (h1 X)
    | succ n =>
        cases n with
        | zero =>
            simpa only [P, m613_assembled_low_P] using (h2 X)
        | succ n =>
            have hfalse : n < 0 :=
              Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hn)
            exact (Nat.not_lt_zero n hfalse).elim
  · intro X _ S n hn
    let j : C(↥S, X) := ⟨Subtype.val, continuous_subtype_val⟩
    change ∀ z,
      z ∈ LinearMap.range (((C.map (TopCat.ofHom j)).f n).hom) →
        P X n z ∈ LinearMap.range (((C.map (TopCat.ofHom j)).f (n + 1)).hom)
    intro z hz
    rcases LinearMap.mem_range.mp hz with ⟨w, rfl⟩
    refine LinearMap.mem_range.mpr ⟨P (↥S) n w, ?_⟩
    simpa only [LinearMap.comp_apply] using
      (congrArg
        (fun f : (C.obj (TopCat.of (↥S))).X n →ₗ[ℚ]
          (C.obj (TopCat.of X)).X (n + 1) => f w)
        (hnat (↥S) X j n hn))

private theorem chainPush_comm_linear
    (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (i j : ℕ) :
    ((universalChains Y).d i j).hom.comp (chainPush X Y f i) =
      (chainPush X Y f j).comp ((universalChains X).d i j).hom := by
  exact congrArg
    (fun k : (universalChains X).X i ⟶ (universalChains Y).X j => k.hom)
    ((universalChainFunctor.map (TopCat.ofHom f)).comm i j)

private theorem construct_local_low_homotopy
    (B : ∀ (X : Type u) [TopologicalSpace X] (n : ℕ),
      (universalChains X).X n →ₗ[ℚ] (universalChains X).X n)
    (hB0 : ∀ (X : Type u) [TopologicalSpace X], B X 0 = LinearMap.id)
    (hChain : ∀ (X : Type u) [TopologicalSpace X] (n : ℕ), n < 3 →
      ((universalChains X).d (n + 1) n).hom.comp (B X (n + 1)) =
        (B X n).comp ((universalChains X).d (n + 1) n).hom)
    (hNat : ∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
        (f : C(X, Y)) (n : ℕ), n ≤ 3 →
      (chainPush X Y f n).comp (B X n) =
        (B Y n).comp (chainPush X Y f n)) :
    let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
      universalChainFunctor.{u}
    ∃ P : ∀ (X : Type u) [TopologicalSpace X] (n : ℕ),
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
            ∀ z, z ∈ LinearMap.range jn → P X n z ∈ LinearMap.range jn1) := by
  dsimp only
  -- Both bounding chains are chosen once in fixed actual universal simplices.
  let V1 : Type u := universalDomain.{u} 1
  let v1 : (universalChains V1).X 1 := universalSimplexUnit.{u} 1
  have hz1 : ((universalChains V1).d 1 0).hom (v1 - B V1 1 v1) = 0 :=
    m613_universal_degree_one_cycle (universalChains V1)
      (B V1 0) (B V1 1) (hB0 V1) (hChain V1 0 (by decide)) v1
  obtain ⟨_, hbound1⟩ :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualSimplexCycleBounding.actual_simplex_positive_homology_and_cycle_bounding.{u}
      1 1 (by decide)
  obtain ⟨b1, hb1⟩ := hbound1 (v1 - B V1 1 v1) hz1
  let E1 : ∀ (X : Type u) [TopologicalSpace X],
      (universalChains X).X 1 →ₗ[ℚ] (universalChains X).X 2 :=
    generatorExtension 1 b1
  have h1 : ∀ (X : Type u) [TopologicalSpace X],
      ((universalChains X).d 2 1).hom.comp (E1 X) =
        LinearMap.id - B X 1 := by
    intro X _
    apply chain_linear_ext_on_iota1 X 1
    intro σ
    change ((universalChains X).d 2 1).hom
      (generatorExtension 1 b1 X (simplexGenerator X 1 σ)) =
        simplexGenerator X 1 σ - B X 1 (simplexGenerator X 1 σ)
    rw [generatorExtension_on_simplex]
    let f : C(V1, X) := liftSimplex X 1 σ
    have hP :
        (chainPush V1 X f 1).comp (0 : (universalChains V1).X 0 →ₗ[ℚ] (universalChains V1).X 1) =
          (0 : (universalChains X).X 0 →ₗ[ℚ] (universalChains X).X 1).comp
            (chainPush V1 X f 0) := by simp
    have hb : ((universalChains V1).d 2 1).hom b1 =
        v1 - B V1 1 v1 -
          (0 : (universalChains V1).X 0 →ₗ[ℚ] (universalChains V1).X 1)
            (((universalChains V1).d 1 0).hom v1) := by
      simpa only [LinearMap.zero_apply, sub_zero] using hb1
    have h := push_boundary_along_linear_maps
      ((universalChains V1).d 2 1).hom ((universalChains V1).d 1 0).hom
      ((universalChains X).d 2 1).hom ((universalChains X).d 1 0).hom
      (chainPush V1 X f 2) (chainPush V1 X f 1) (chainPush V1 X f 0)
      (0 : (universalChains V1).X 0 →ₗ[ℚ] (universalChains V1).X 1)
      (0 : (universalChains X).X 0 →ₗ[ℚ] (universalChains X).X 1)
      (B V1 1) (B X 1)
      (chainPush_comm_linear V1 X f 2 1) (chainPush_comm_linear V1 X f 1 0)
      (hNat V1 X f 1 (by decide)) hP v1 b1 hb
    simpa only [V1, f, v1, LinearMap.zero_apply, add_zero,
      chainPush_universal_simplex] using h
  let V2 : Type u := universalDomain.{u} 2
  let v2 : (universalChains V2).X 2 := universalSimplexUnit.{u} 2
  have h1point : ∀ x : (universalChains V2).X 1,
      x - B V2 1 x = ((universalChains V2).d 2 1).hom (E1 V2 x) := by
    intro x
    simpa only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply] using
      (LinearMap.congr_fun (h1 V2) x).symm
  have hz2 : ((universalChains V2).d 2 1).hom
      (v2 - B V2 2 v2 - E1 V2 (((universalChains V2).d 2 1).hom v2)) = 0 :=
    m613_universal_degree_two_cycle_zero_P0 (universalChains V2)
      (B V2 1) (B V2 2) (hChain V2 1 (by decide)) (E1 V2) h1point v2
  obtain ⟨_, hbound2⟩ :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualSimplexCycleBounding.actual_simplex_positive_homology_and_cycle_bounding.{u}
      2 2 (by decide)
  obtain ⟨b2, hb2⟩ := hbound2
    (v2 - B V2 2 v2 - E1 V2 (((universalChains V2).d 2 1).hom v2)) hz2
  let E2 : ∀ (X : Type u) [TopologicalSpace X],
      (universalChains X).X 2 →ₗ[ℚ] (universalChains X).X 3 :=
    generatorExtension 2 b2
  have h2 : ∀ (X : Type u) [TopologicalSpace X],
      ((universalChains X).d 3 2).hom.comp (E2 X) +
        (E1 X).comp ((universalChains X).d 2 1).hom =
          LinearMap.id - B X 2 := by
    intro X _
    apply chain_linear_ext_on_iota1 X 2
    intro σ
    change ((universalChains X).d 3 2).hom
      (generatorExtension 2 b2 X (simplexGenerator X 2 σ)) +
        E1 X (((universalChains X).d 2 1).hom (simplexGenerator X 2 σ)) =
          simplexGenerator X 2 σ - B X 2 (simplexGenerator X 2 σ)
    rw [generatorExtension_on_simplex]
    let f : C(V2, X) := liftSimplex X 2 σ
    have hP : (chainPush V2 X f 2).comp (E1 V2) =
        (E1 X).comp (chainPush V2 X f 1) := by
      simpa only [E1] using (generatorExtension_naturality 1 b1 V2 X f)
    have h := push_boundary_along_linear_maps
      ((universalChains V2).d 3 2).hom ((universalChains V2).d 2 1).hom
      ((universalChains X).d 3 2).hom ((universalChains X).d 2 1).hom
      (chainPush V2 X f 3) (chainPush V2 X f 2) (chainPush V2 X f 1)
      (E1 V2) (E1 X) (B V2 2) (B X 2)
      (chainPush_comm_linear V2 X f 3 2) (chainPush_comm_linear V2 X f 2 1)
      (hNat V2 X f 2 (by decide)) hP v2 b2 hb2
    simpa only [V2, f, v2, chainPush_universal_simplex] using h
  exact m613_assemble_low_family_tail universalChainFunctor.{u} B E1 E2
    hB0 h1 h2
    (fun X Y _ _ f => by
      simpa only [E1, chainPush] using (generatorExtension_naturality 1 b1 X Y f))
    (fun X Y _ _ f => by
      simpa only [E2, chainPush] using (generatorExtension_naturality 2 b2 X Y f))

end M613Internal

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualLocalSubdivisionChainHomotopy
open M613Internal

theorem actual_local_subdivision_chain_homotopy_low_degrees :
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
        ∀ z, z ∈ LinearMap.range jn → P X n z ∈ LinearMap.range jn1) := by
  obtain ⟨β, hβ, B, hFormula, hB0, hChain, hNat, hSmall, hRange⟩ :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualSingularBarycentricSubdivisionLowDegrees.actual_singular_barycentric_subdivision_low_degrees.{u}
  refine ⟨β, hβ, B, hFormula, hB0, hChain, hNat, hSmall, hRange, ?_⟩
  exact construct_local_low_homotopy B hB0 hChain hNat

end KnotHolonomy.ProofExecution20261021.Task0304ActualLocalSubdivisionChainHomotopy
