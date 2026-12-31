import KnotHolonomy.Geometry.SurfaceHomology
import KnotHolonomy.ProofExecution20261021.Task0304SingularMidpointSubdivisionOne
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.EpiMono

noncomputable section
set_option autoImplicit false
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualH0BoundaryLift

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Simplicial
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.ProofExecution20261021.Task0304SingularMidpointSubdivisionOne

private abbrev p0 (X : TopCat.{u}) :
    (rationalSingularChains X).X 0 ⟶ (rationalSingularChains X).homology 0 :=
  inv ((rationalSingularChains X).iCycles 0) ≫
    (rationalSingularChains X).homologyπ 0

private abbrev chainEpsilon (X : TopCat.{u}) :
    (rationalSingularChains X).X 0 ⟶ rationalCoefficient.{u} :=
  p0 X ≫ X.singularHomology₀ε rationalCoefficient.{u}

private lemma chainEpsilon_generator (X : TopCat.{u})
    (x : (TopCat.toSSet.obj X) _⦋0⦌) :
    (TopCat.toSSet.obj X).ιChainComplex
        (R := rationalCoefficient.{u}) x ≫ chainEpsilon X = 𝟙 _ := by
  let S : SSet.{u} := TopCat.toSSet.obj X
  let R := rationalCoefficient.{u}
  let K := S.chainComplex R
  let a : R ⟶ K.X 0 := S.ιChainComplex (R := R) x
  let ε : K.homology 0 ⟶ R := S.homology₀ε R
  letI : IsIso (K.iCycles 0) := ChainComplex.isIso_iCycles₀ K

  have hd00 : K.d 0 0 = 0 :=
    K.shape 0 0 (by simp)
  have ha0 : a ≫ K.d 0 0 = 0 := by
    calc
      a ≫ K.d 0 0 = a ≫ (0 : K.X 0 ⟶ K.X 0) :=
        congrArg (fun t : K.X 0 ⟶ K.X 0 => a ≫ t) hd00
      _ = (0 : R ⟶ K.X 0) := CategoryTheory.Limits.comp_zero

  let ℓ : R ⟶ K.cycles 0 :=
    K.liftCycles a 0 (by simp) ha0
  have hℓ : ℓ ≫ K.iCycles 0 = a :=
    K.liftCycles_i a 0 (by simp) ha0

  have h : a ≫ inv (K.iCycles 0) = ℓ := by
    apply (cancel_mono (K.iCycles 0)).1
    calc
      (a ≫ inv (K.iCycles 0)) ≫ K.iCycles 0 =
          a ≫ (inv (K.iCycles 0) ≫ K.iCycles 0) :=
        Category.assoc a (inv (K.iCycles 0)) (K.iCycles 0)
      _ = a ≫ 𝟙 (K.X 0) :=
        congrArg (fun t : K.X 0 ⟶ K.X 0 => a ≫ t)
          (IsIso.inv_hom_id (K.iCycles 0))
      _ = a := Category.comp_id a
      _ = ℓ ≫ K.iCycles 0 := hℓ.symm

  have hgen : ℓ ≫ K.homologyπ 0 ≫ ε = 𝟙 R :=
    SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε S R x

  change a ≫ ((inv (K.iCycles 0) ≫ K.homologyπ 0) ≫ ε) = 𝟙 R
  calc
    a ≫ ((inv (K.iCycles 0) ≫ K.homologyπ 0) ≫ ε) =
        a ≫ (inv (K.iCycles 0) ≫ (K.homologyπ 0 ≫ ε)) :=
      congrArg (fun t : K.X 0 ⟶ R => a ≫ t)
        (Category.assoc (inv (K.iCycles 0)) (K.homologyπ 0) ε)
    _ = (a ≫ inv (K.iCycles 0)) ≫ (K.homologyπ 0 ≫ ε) :=
      (Category.assoc a (inv (K.iCycles 0)) (K.homologyπ 0 ≫ ε)).symm
    _ = ℓ ≫ (K.homologyπ 0 ≫ ε) :=
      congrArg (fun t : R ⟶ K.cycles 0 => t ≫ (K.homologyπ 0 ≫ ε)) h
    _ = 𝟙 R := hgen

private lemma chainEpsilon_naturality {I U : TopCat.{u}} (f : I ⟶ U) :
    (rationalSingularChainMap f).f 0 ≫ chainEpsilon U = chainEpsilon I := by
  apply SSet.chainComplex_hom_ext
    (X := TopCat.toSSet.obj I) (R := rationalCoefficient.{u})
  intro x
  let a : rationalCoefficient.{u} ⟶ (rationalSingularChains I).X 0 :=
    (TopCat.toSSet.obj I).ιChainComplex (R := rationalCoefficient.{u}) x
  let t : (rationalSingularChains I).X 0 ⟶ (rationalSingularChains U).X 0 :=
    (rationalSingularChainMap f).f 0
  let eU : (rationalSingularChains U).X 0 ⟶ rationalCoefficient.{u} :=
    chainEpsilon U
  let eI : (rationalSingularChains I).X 0 ⟶ rationalCoefficient.{u} :=
    chainEpsilon I
  let b : rationalCoefficient.{u} ⟶ (rationalSingularChains U).X 0 :=
    (TopCat.toSSet.obj U).ιChainComplex (R := rationalCoefficient.{u})
      ((TopCat.toSSet.map f).app _ x)
  have ht : a ≫ t = b :=
    SSet.ι_chainComplexMap_f
      (X := TopCat.toSSet.obj I) (Y := TopCat.toSSet.obj U)
      (f := TopCat.toSSet.map f) (R := rationalCoefficient.{u}) (n := 0) x
  have hU : b ≫ eU = 𝟙 (rationalCoefficient.{u}) :=
    chainEpsilon_generator U ((TopCat.toSSet.map f).app _ x)
  have hI : a ≫ eI = 𝟙 (rationalCoefficient.{u}) :=
    chainEpsilon_generator I x
  exact
    calc
      a ≫ (t ≫ eU) = (a ≫ t) ≫ eU := (Category.assoc a t eU).symm
      _ = b ≫ eU :=
        congrArg
          (fun k : rationalCoefficient.{u} ⟶ (rationalSingularChains U).X 0 =>
            k ≫ eU) ht
      _ = 𝟙 (rationalCoefficient.{u}) := hU
      _ = a ≫ eI := hI.symm

private theorem d_comp_p0 (X : TopCat.{u}) :
    (rationalSingularChains X).d 1 0 ≫ p0 X = 0 := by
  let K := rationalSingularChains X
  change K.d 1 0 ≫ (inv (K.iCycles 0) ≫ K.homologyπ 0) = 0
  have hret :
      K.iCycles 0 ≫ (inv (K.iCycles 0) ≫ K.homologyπ 0) =
        K.homologyπ 0 := by
    rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
  calc
    K.d 1 0 ≫ (inv (K.iCycles 0) ≫ K.homologyπ 0) =
        (K.toCycles 1 0 ≫ K.iCycles 0) ≫
          (inv (K.iCycles 0) ≫ K.homologyπ 0) := by
            rw [K.toCycles_i 1 0]
    _ = K.toCycles 1 0 ≫
        (K.iCycles 0 ≫ (inv (K.iCycles 0) ≫ K.homologyπ 0)) :=
      Category.assoc _ _ _
    _ = K.toCycles 1 0 ≫ K.homologyπ 0 :=
      congrArg (fun a : K.cycles 0 ⟶ K.homology 0 => K.toCycles 1 0 ≫ a) hret
    _ = 0 := K.toCycles_comp_homologyπ 1 0

private theorem boundary_of_p0_zero
    (X : TopCat.{u}) (z : (rationalSingularChains X).X 0)
    (hz : (p0 X).hom z = 0) :
    ∃ b : (rationalSingularChains X).X 1,
      ((rationalSingularChains X).d 1 0).hom b = z := by
  let K := rationalSingularChains X
  let zc : K.cycles 0 := (inv (K.iCycles 0)).hom z
  have hzCycles : (K.homologyπ 0).hom zc = 0 := by
    change (p0 X).hom z = 0
    exact hz
  have hzc : (K.iCycles 0).hom zc = z :=
    congrArg (fun a : K.X 0 ⟶ K.X 0 => a.hom z)
      (IsIso.inv_hom_id (K.iCycles 0))
  let S₀ := CategoryTheory.ShortComplex.mk
    (K.toCycles 1 0) (K.homologyπ 0) (K.toCycles_comp_homologyπ 1 0)
  have hExact : S₀.Exact :=
    CategoryTheory.ShortComplex.exact_of_g_is_cokernel
      (S := S₀)
      (K.homologyIsCokernel 1 0 (by simpa using (ChainComplex.prev ℕ 0)))
  obtain ⟨b, hb⟩ :=
    (CategoryTheory.ShortComplex.moduleCat_exact_iff S₀).mp hExact zc hzCycles
  have hbCycles : (K.toCycles 1 0).hom b = zc := hb
  refine ⟨(b : K.X 1), ?_⟩
  calc
    (K.d 1 0).hom b = (K.iCycles 0).hom ((K.toCycles 1 0).hom b) :=
      congrArg (fun a : K.X 1 ⟶ K.X 0 => a.hom b) (K.toCycles_i 1 0).symm
    _ = (K.iCycles 0).hom zc :=
      congrArg (fun a : K.cycles 0 => (K.iCycles 0).hom a) hbCycles
    _ = z := hzc

/-- An original zero-chain which bounds after a continuous map already bounds
in the source when explicit paths from a source base point are supplied. -/
theorem actual_c0_boundary_lift {I U : TopCat.{u}} (f : I ⟶ U)
    (x0 : I) (hpath : ∀ x : I, Nonempty (Path x0 x))
    (z : (rationalSingularChains I).X 0)
    (cU : (rationalSingularChains U).X 1)
    (hz : ((rationalSingularChainMap f).f 0).hom z =
      ((rationalSingularChains U).d 1 0).hom cU) :
    ∃ b : (rationalSingularChains I).X 1,
      ((rationalSingularChains I).d 1 0).hom b = z := by
  classical
  letI : PathConnectedSpace I :=
    { nonempty := ⟨x0⟩
      joined := fun x y =>
        ⟨(Classical.choice (hpath x)).symm.trans (Classical.choice (hpath y))⟩ }
  have hd : (rationalSingularChains U).d 1 0 ≫ chainEpsilon U = 0 := by
    let d : (rationalSingularChains U).X 1 ⟶
        (rationalSingularChains U).X 0 :=
      (rationalSingularChains U).d 1 0
    let p : (rationalSingularChains U).X 0 ⟶
        (rationalSingularChains U).homology 0 := p0 U
    let εtyped : (rationalSingularChains U).homology 0 ⟶
        rationalCoefficient.{u} :=
      U.singularHomology₀ε rationalCoefficient.{u}
    have hdp : d ≫ p = 0 := d_comp_p0 U
    exact
      calc
        d ≫ (p ≫ εtyped) = (d ≫ p) ≫ εtyped :=
          (Category.assoc d p εtyped).symm
        _ = (0 : (rationalSingularChains U).X 1 ⟶
            (rationalSingularChains U).homology 0) ≫ εtyped :=
          congrArg
            (fun k : (rationalSingularChains U).X 1 ⟶
                (rationalSingularChains U).homology 0 => k ≫ εtyped) hdp
        _ = 0 := CategoryTheory.Limits.zero_comp
  have hn := congrArg
    (fun a : (rationalSingularChains I).X 0 ⟶ rationalCoefficient.{u} => a.hom z)
    (chainEpsilon_naturality f)
  change (chainEpsilon U).hom (((rationalSingularChainMap f).f 0).hom z) =
    (chainEpsilon I).hom z at hn
  rw [hz] at hn
  have hb := congrArg
    (fun a : (rationalSingularChains U).X 1 ⟶ rationalCoefficient.{u} => a.hom cU) hd
  change (chainEpsilon U).hom (((rationalSingularChains U).d 1 0).hom cU) = 0 at hb
  have he : (chainEpsilon I).hom z = 0 := hn.symm.trans hb
  have hinj : Function.Injective
      ((I.singularHomology₀ε rationalCoefficient.{u}).hom) :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  have hp : (p0 I).hom z = 0 := by
    apply hinj
    change (I.singularHomology₀ε rationalCoefficient.{u}).hom ((p0 I).hom z) =
      (I.singularHomology₀ε rationalCoefficient.{u}).hom 0
    change (I.singularHomology₀ε rationalCoefficient.{u}).hom ((p0 I).hom z) = 0 at he
    simpa only [map_zero] using he
  exact boundary_of_p0_zero I z hp

end KnotHolonomy.ProofExecution20261021.Task0304ActualH0BoundaryLift
