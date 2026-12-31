import KnotHolonomy.ProofExecution20261021.Task0304ActualIteratedSubdivisionChainSmallness
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Module.ULift
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.Abel

/-! Source-only: actual two-open small-image inclusion in degree-two homology.
The parent M628 supplies ONE subdivision/homotopy family internally. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open CategoryTheory Limits AlgebraicTopology Convexity
open scoped BigOperators Simplicial

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualSmallFullH2Comparison

private abbrev actualDelta (n : ℕ) : Type := StdSimplex ℝ (Fin (n + 1))
private abbrev actualR : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
private abbrev actualC : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj actualR.{u}
private abbrev actualChains (X : Type u) [TopologicalSpace X] :=
  actualC.obj (TopCat.of X)
private abbrev actualSSet (X : Type u) [TopologicalSpace X] : SSet.{u} :=
  TopCat.toSSet.obj (TopCat.of X)
private def actualIota (X : Type u) [TopologicalSpace X] (n : ℕ)
    (σ : C(actualDelta n, X)) : (actualChains X).X n :=
  (((actualSSet X).ιChainComplex (R := actualR.{u})
    ((TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌)).symm σ)).hom
      (ULift.up (1 : ℚ)))
private def actualInclusion (X : Type u) [TopologicalSpace X] (S : Set X) :
    TopCat.of ↥S ⟶ TopCat.of X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
private abbrev inclusionDegree (X : Type u) [TopologicalSpace X]
    (S : Set X) (n : ℕ) := ((actualC.map (actualInclusion X S)).f n).hom

private theorem actualIota_map (X Y : Type u)
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y)) (n : ℕ)
    (σ : C(actualDelta n, X)) :
    ((actualC.map (TopCat.ofHom f)).f n).hom (actualIota X n σ) =
      actualIota Y n (f.comp σ) := by
  let τ := (TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌)).symm σ
  have hτ : (TopCat.toSSet.map (TopCat.ofHom f)).app (Opposite.op ⦋n⦌) τ =
      (TopCat.toSSetObjEquiv (TopCat.of Y) (Opposite.op ⦋n⦌)).symm (f.comp σ) := by
    apply (TopCat.toSSetObjEquiv (TopCat.of Y) (Opposite.op ⦋n⦌)).injective
    ext x
    rfl
  have h := congrArg
    (fun k : actualR.{u} ⟶ (actualChains Y).X n => k.hom (ULift.up (1 : ℚ)))
    (SSet.ι_chainComplexMap_f (actualSSet X) (actualSSet Y)
      (TopCat.toSSet.map (TopCat.ofHom f)) actualR.{u} τ)
  change ((actualC.map (TopCat.ofHom f)).f n).hom (actualIota X n σ) =
    (((actualSSet Y).ιChainComplex (R := actualR.{u})
      ((TopCat.toSSet.map (TopCat.ofHom f)).app _ τ)).hom (ULift.up (1 : ℚ))) at h
  simpa only [hτ,actualIota] using h

private theorem actual_generator_span
    (X : Type u) [TopologicalSpace X] (n : ℕ) :
    Submodule.span ℚ (Set.range (actualIota X n)) = ⊤ := by
  let S : Submodule ℚ ((actualChains X).X n) :=
    Submodule.span ℚ (Set.range (actualIota X n))
  let V : ModuleCat.{u} ℚ :=
    ModuleCat.of ℚ (((actualChains X).X n) ⧸ S)
  let q : (actualChains X).X n →ₗ[ℚ] V := S.mkQ
  have hqcat : ModuleCat.ofHom q =
      ModuleCat.ofHom (0 : (actualChains X).X n →ₗ[ℚ] V) := by
    apply SSet.chainComplex_hom_ext (X := actualSSet X) (R := actualR.{u})
    intro s
    apply ModuleCat.hom_ext
    ext r
    change q (((actualSSet X).ιChainComplex (R := actualR.{u}) s).hom r) = 0
    have hunit :
        actualIota X n (TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌) s) =
          (((actualSSet X).ιChainComplex (R := actualR.{u}) s).hom
            (ULift.up (1 : ℚ))) := by
      unfold actualIota
      rw [Equiv.symm_apply_apply]
    have hu :
        q (((actualSSet X).ιChainComplex (R := actualR.{u}) s).hom
          (ULift.up (1 : ℚ))) = 0 := by
      rw [← hunit]
      change (Submodule.Quotient.mk
        (actualIota X n (TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌) s)) :
          ((actualChains X).X n) ⧸ S) = 0
      apply (Submodule.Quotient.mk_eq_zero S).mpr
      exact Submodule.subset_span ⟨_, rfl⟩
    have hr : r = r.down • (ULift.up (1 : ℚ) : actualR.{u}) := by
      apply ULift.ext
      change r.down = r.down * (1 : ℚ)
      exact (mul_one r.down).symm
    rw [hr, map_smul, map_smul, hu, smul_zero]
  have hq : q = (0 : (actualChains X).X n →ₗ[ℚ] V) :=
    congrArg (fun k : (actualChains X).X n ⟶ V => k.hom) hqcat
  change S = ⊤
  apply top_unique
  intro z _hz
  apply (Submodule.Quotient.mk_eq_zero S).mp
  change q z = 0
  exact congrArg (fun L : (actualChains X).X n →ₗ[ℚ] V => L z) hq


private def actualSmall (X : Type u) [TopologicalSpace X]
    (𝒰 : Set (Set X)) (n : ℕ) : Submodule ℚ ((actualChains X).X n) :=
  Submodule.span ℚ ((actualIota X n) ''
    Set.ofPred (fun σ : C(actualDelta n, X) => ∃ S ∈ 𝒰, Set.range σ ⊆ S))

private theorem actualIota_range_inclusion (X : Type u) [TopologicalSpace X]
    (S : Set X) (n : ℕ) (σ : C(actualDelta n, X))
    (hσ : Set.range σ ⊆ S) :
    actualIota X n σ ∈ LinearMap.range (inclusionDegree X S n) := by
  let σS : C(actualDelta n, ↥S) :=
    ⟨fun x => ⟨σ x, hσ ⟨x,rfl⟩⟩,
      σ.continuous.subtype_mk (fun x => hσ ⟨x,rfl⟩)⟩
  refine ⟨actualIota ↥S n σS, ?_⟩
  have hσS : (⟨Subtype.val,continuous_subtype_val⟩ : C(↥S,X)).comp σS = σ := by
    ext x
    rfl
  have h := actualIota_map ↥S X ⟨Subtype.val,continuous_subtype_val⟩ n σS
  simpa only [hσS,inclusionDegree,actualInclusion] using h

private theorem inclusion_range_le_small (X : Type u) [TopologicalSpace X]
    (𝒰 : Set (Set X)) (S : Set X) (hS : S ∈ 𝒰) (n : ℕ) :
    LinearMap.range (inclusionDegree X S n) ≤ actualSmall X 𝒰 n := by
  rintro z ⟨a,rfl⟩
  have ha : a ∈ Submodule.span ℚ (Set.range (actualIota ↥S n)) := by
    rw [actual_generator_span]
    trivial
  apply Submodule.span_induction
    (p := fun a _ => inclusionDegree X S n a ∈ actualSmall X 𝒰 n)
    ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨σ,rfl⟩
    rw [show inclusionDegree X S n (actualIota ↥S n σ) =
      actualIota X n ((⟨Subtype.val,continuous_subtype_val⟩ : C(↥S,X)).comp σ)
      from actualIota_map ↥S X _ n σ]
    apply Submodule.subset_span
    refine ⟨_,⟨S,hS,?_⟩,rfl⟩
    rintro _ ⟨x,rfl⟩
    exact (σ x).property
  · simpa only [map_zero] using (actualSmall X 𝒰 n).zero_mem
  · intro a b ha hb iha ihb
    simpa only [map_add] using (actualSmall X 𝒰 n).add_mem iha ihb
  · intro c a ha ih
    simpa only [map_smul] using (actualSmall X 𝒰 n).smul_mem c ih

private theorem actualSmall_two_range (X : Type u) [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    actualSmall X {U,V} n =
      LinearMap.range (inclusionDegree X U n) ⊔
        LinearMap.range (inclusionDegree X V n) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro z ⟨σ,⟨S,hS,hσ⟩,rfl⟩
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hS
    rcases hS with hS | hS
    · subst S
      exact Submodule.mem_sup.mpr ⟨actualIota X n σ,
        actualIota_range_inclusion X U n σ hσ,0,
        (LinearMap.range (inclusionDegree X V n)).zero_mem,by simp⟩
    · subst S
      exact Submodule.mem_sup.mpr ⟨0,
        (LinearMap.range (inclusionDegree X U n)).zero_mem,actualIota X n σ,
        actualIota_range_inclusion X V n σ hσ,by simp⟩
  · exact sup_le
      (inclusion_range_le_small X {U,V} U (by simp) n)
      (inclusion_range_le_small X {U,V} V (by simp) n)

private theorem sumMap_degree_range
    {A B D : ChainComplex (ModuleCat.{u} ℚ) ℕ}
    (f : A ⟶ D) (g : B ⟶ D) (n : ℕ) :
    LinearMap.range (((biprod.desc f g).f n).hom) =
      LinearMap.range (f.f n).hom ⊔ LinearMap.range (g.f n).hom := by
  let L := ((biprod.inl : A ⟶ A ⊞ B).f n).hom
  let R := ((biprod.inr : B ⟶ A ⊞ B).f n).hom
  let p := ((biprod.fst : A ⊞ B ⟶ A).f n).hom
  let q := ((biprod.snd : A ⊞ B ⟶ B).f n).hom
  let F := ((biprod.desc f g).f n).hom
  have hL : F.comp L = (f.f n).hom := by
    simpa only [HomologicalComplex.comp_f,ModuleCat.hom_comp] using
      congrArg (fun h : A ⟶ D => (h.f n).hom) (biprod.inl_desc f g)
  have hR : F.comp R = (g.f n).hom := by
    simpa only [HomologicalComplex.comp_f,ModuleCat.hom_comp] using
      congrArg (fun h : B ⟶ D => (h.f n).hom) (biprod.inr_desc f g)
  have hTotal : L.comp p + R.comp q =
      LinearMap.id (R := ℚ) (M := (A ⊞ B).X n) := by
    simpa only [ModuleCat.hom_add,ModuleCat.hom_comp,ModuleCat.hom_id] using
      congrArg (fun h : (A ⊞ B).X n ⟶ (A ⊞ B).X n => h.hom)
        (HomologicalComplex.biprod_total_f A B n)
  have hEval (z : (A ⊞ B).X n) : F z = (f.f n).hom (p z) + (g.f n).hom (q z) := by
    have hz := LinearMap.congr_fun hTotal z
    change L (p z) + R (q z) = z at hz
    calc
      F z = F (L (p z) + R (q z)) := congrArg F hz.symm
      _ = F (L (p z)) + F (R (q z)) := F.map_add _ _
      _ = (f.f n).hom (p z) + (g.f n).hom (q z) :=
        congrArg₂ (· + ·) (LinearMap.congr_fun hL (p z))
          (LinearMap.congr_fun hR (q z))
  ext z
  constructor
  · rintro ⟨a,rfl⟩
    rw [show ((biprod.desc f g).f n).hom a = _ from hEval a]
    exact Submodule.mem_sup.mpr ⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩,rfl⟩
  · intro hz
    obtain ⟨a,⟨a',rfl⟩,b,⟨b',rfl⟩,hab⟩ := Submodule.mem_sup.mp hz
    refine ⟨L a' + R b', ?_⟩
    change F (L a' + R b') = z
    have ha' := LinearMap.congr_fun hL a'
    have hb' := LinearMap.congr_fun hR b'
    change F (L a') = (f.f n).hom a' at ha'
    change F (R b') = (g.f n).hom b' at hb'
    rw [map_add,ha',hb']
    exact hab

private theorem imageDegree_range
    {A D : ChainComplex (ModuleCat.{u} ℚ) ℕ} (f : A ⟶ D) (n : ℕ) :
    LinearMap.range (((image.ι f).f n).hom) = LinearMap.range ((f.f n).hom) := by
  haveI : Epi (factorThruImage f) := inferInstance
  haveI : Epi ((factorThruImage f).f n) := inferInstance
  have hsurj := (ModuleCat.epi_iff_surjective ((factorThruImage f).f n)).mp inferInstance
  have hfac : (((image.ι f).f n).hom).comp (((factorThruImage f).f n).hom) =
      (f.f n).hom := by
    simpa only [HomologicalComplex.comp_f,ModuleCat.hom_comp] using
      congrArg (fun k : A ⟶ D => (k.f n).hom) (image.fac f)
  ext z
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨b,rfl⟩ := hsurj a
    exact ⟨b,(LinearMap.congr_fun hfac b).symm⟩
  · rintro ⟨a,rfl⟩
    exact ⟨((factorThruImage f).f n).hom a, LinearMap.congr_fun hfac a⟩

private def actualSum (X : Type u) [TopologicalSpace X] (U V : Set X) :
    (actualChains ↥U) ⊞ (actualChains ↥V) ⟶ actualChains X :=
  biprod.desc (actualC.map (actualInclusion X U)) (actualC.map (actualInclusion X V))

private theorem small_is_actual_image_range (X : Type u) [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    actualSmall X {U,V} n =
      LinearMap.range (((image.ι (actualSum X U V)).f n).hom) := by
  rw [imageDegree_range]
  dsimp only [actualSum]
  rw [sumMap_degree_range,actualSmall_two_range]

private theorem map_mem_sup
    {M N : Type u} [AddCommGroup M] [Module ℚ M]
    [AddCommGroup N] [Module ℚ N] (f : M →ₗ[ℚ] N)
    (S T : Submodule ℚ M) (S' T' : Submodule ℚ N)
    (hS : ∀ z ∈ S, f z ∈ S') (hT : ∀ z ∈ T, f z ∈ T') :
    ∀ z ∈ S ⊔ T, f z ∈ S' ⊔ T' := by
  intro z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hz
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨f a,hS a ha,f b,hT b hb,rfl⟩


/- M644 SOURCE ONLY / UNCOMPILED.
   Pure rational-module algebra. No actual chain/image provider is added.
   Inherit actual imports; exact needed API headers are pinned alongside this file. -/

section TelescopeAlgebra

variable {M1 M2 M3 : Type*}
variable [AddCommGroup M1] [Module ℚ M1]
variable [AddCommGroup M2] [Module ℚ M2]
variable [AddCommGroup M3] [Module ℚ M3]

private theorem end_pow_intertwining
    (f : M1 →ₗ[ℚ] M2) (A : Module.End ℚ M1) (B : Module.End ℚ M2)
    (h : f.comp A = B.comp f) (N : ℕ) (x : M1) :
    f ((A ^ N) x) = (B ^ N) (f x) := by
  induction N with
  | zero => simp only [pow_zero, Module.End.one_apply]
  | succ n ih =>
      simp only [pow_succ', Module.End.mul_apply]
      have hpoint := DFunLike.congr_fun h ((A ^ n) x)
      change f (A ((A ^ n) x)) = B (f ((A ^ n) x)) at hpoint
      rw [hpoint, ih]

private theorem cycle_end_pow
    (d2 : M2 →ₗ[ℚ] M1)
    (B1 : Module.End ℚ M1) (B2 : Module.End ℚ M2)
    (hcomm2 : d2.comp B2 = B1.comp d2)
    {z : M2} (hz : d2 z = 0) (N : ℕ) :
    d2 ((B2 ^ N) z) = 0 := by
  rw [end_pow_intertwining d2 B2 B1 hcomm2 N z, hz, map_zero]

private theorem boundary_end_pow
    (d3 : M3 →ₗ[ℚ] M2)
    (B2 : Module.End ℚ M2) (B3 : Module.End ℚ M3)
    (hcomm3 : d3.comp B3 = B2.comp d3) (N : ℕ) (y : M3) :
    d3 ((B3 ^ N) y) = (B2 ^ N) (d3 y) :=
  end_pow_intertwining d3 B3 B2 hcomm3 N y

private theorem homotopy_on_cycle
    (d2 : M2 →ₗ[ℚ] M1) (d3 : M3 →ₗ[ℚ] M2)
    (B2 : Module.End ℚ M2)
    (P1 : M1 →ₗ[ℚ] M2) (P2 : M2 →ₗ[ℚ] M3)
    (hP : d3.comp P2 + P1.comp d2 = LinearMap.id - B2)
    {z : M2} (hz : d2 z = 0) :
    d3 (P2 z) = z - B2 z := by
  have h := DFunLike.congr_fun hP z
  change d3 (P2 z) + P1 (d2 z) = z - B2 z at h
  simpa only [hz, map_zero, add_zero] using h

/-- Exact finite telescope; N=0 is included. -/
private theorem telescope_boundary
    (d2 : M2 →ₗ[ℚ] M1) (d3 : M3 →ₗ[ℚ] M2)
    (B1 : Module.End ℚ M1) (B2 : Module.End ℚ M2)
    (P1 : M1 →ₗ[ℚ] M2) (P2 : M2 →ₗ[ℚ] M3)
    (hcomm2 : d2.comp B2 = B1.comp d2)
    (hP : d3.comp P2 + P1.comp d2 = LinearMap.id - B2)
    {z : M2} (hz : d2 z = 0) (N : ℕ) :
    d3 (∑ i ∈ Finset.range N, P2 ((B2 ^ i) z)) = z - (B2 ^ N) z := by
  induction N with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, map_add, ih]
      rw [homotopy_on_cycle d2 d3 B2 P1 P2 hP
        (cycle_end_pow d2 B1 B2 hcomm2 hz n)]
      rw [pow_succ', Module.End.mul_apply]
      abel

private theorem end_pow_mem
    (S2 : Submodule ℚ M2) (B2 : Module.End ℚ M2)
    (hB2 : ∀ x ∈ S2, B2 x ∈ S2)
    {z : M2} (hz : z ∈ S2) (N : ℕ) :
    (B2 ^ N) z ∈ S2 := by
  induction N with
  | zero => simpa only [pow_zero, Module.End.one_apply] using hz
  | succ n ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact hB2 _ ih

/-- The actual finite telescope remains in the selected small degree-three submodule. -/
private theorem telescope_mem_small
    (S2 : Submodule ℚ M2) (S3 : Submodule ℚ M3)
    (B2 : Module.End ℚ M2) (P2 : M2 →ₗ[ℚ] M3)
    (hB2 : ∀ x ∈ S2, B2 x ∈ S2)
    (hP2 : ∀ x ∈ S2, P2 x ∈ S3)
    {z : M2} (hz : z ∈ S2) (N : ℕ) :
    (∑ i ∈ Finset.range N, P2 ((B2 ^ i) z)) ∈ S3 := by
  apply S3.sum_mem
  intro i _hi
  exact hP2 _ (end_pow_mem S2 B2 hB2 hz i)

/-- Surjectivity-shaped representative statement, prior to any quotient/image assembly. -/
private theorem cycle_has_small_representative
    (d2 : M2 →ₗ[ℚ] M1) (d3 : M3 →ₗ[ℚ] M2)
    (B1 : Module.End ℚ M1) (B2 : Module.End ℚ M2)
    (P1 : M1 →ₗ[ℚ] M2) (P2 : M2 →ₗ[ℚ] M3)
    (hcomm2 : d2.comp B2 = B1.comp d2)
    (hP : d3.comp P2 + P1.comp d2 = LinearMap.id - B2)
    (S2 : Submodule ℚ M2) {z : M2} (hz : d2 z = 0)
    (heventual2 : ∃ N : ℕ, (B2 ^ N) z ∈ S2) :
    ∃ z' : M2, z' ∈ S2 ∧ d2 z' = 0 ∧
      ∃ y : M3, z' + d3 y = z := by
  obtain ⟨N,hN⟩ := heventual2
  refine ⟨(B2 ^ N) z,hN,cycle_end_pow d2 B1 B2 hcomm2 hz N,
    (∑ i ∈ Finset.range N, P2 ((B2 ^ i) z)),?_⟩
  rw [telescope_boundary d2 d3 B1 B2 P1 P2 hcomm2 hP hz N]
  abel

/-- Injection-shaped statement: a full boundary of a small cycle is a small boundary.
No categorical image equality or chosen preimage is assumed in this algebra lemma. -/
private theorem small_cycle_boundary_has_small_chain
    (d2 : M2 →ₗ[ℚ] M1) (d3 : M3 →ₗ[ℚ] M2)
    (B1 : Module.End ℚ M1) (B2 : Module.End ℚ M2) (B3 : Module.End ℚ M3)
    (P1 : M1 →ₗ[ℚ] M2) (P2 : M2 →ₗ[ℚ] M3)
    (hcomm2 : d2.comp B2 = B1.comp d2)
    (hcomm3 : d3.comp B3 = B2.comp d3)
    (hP : d3.comp P2 + P1.comp d2 = LinearMap.id - B2)
    (S2 : Submodule ℚ M2) (S3 : Submodule ℚ M3)
    (hB2 : ∀ x ∈ S2, B2 x ∈ S2)
    (hP2 : ∀ x ∈ S2, P2 x ∈ S3)
    {z : M2} (hzS : z ∈ S2) (hz : d2 z = 0)
    {y : M3} (hy : d3 y = z)
    (heventual3 : ∃ N : ℕ, (B3 ^ N) y ∈ S3) :
    ∃ b : M3, b ∈ S3 ∧ d3 b = z := by
  obtain ⟨N,hN⟩ := heventual3
  refine ⟨(∑ i ∈ Finset.range N, P2 ((B2 ^ i) z)) + (B3 ^ N) y,
    S3.add_mem (telescope_mem_small S2 S3 B2 P2 hB2 hP2 hzS N) hN,?_⟩
  rw [map_add, telescope_boundary d2 d3 B1 B2 P1 P2 hcomm2 hP hz N,
    boundary_end_pow d3 B2 B3 hcomm3 N y, hy]
  abel

end TelescopeAlgebra

/- SOURCE-ONLY CANDIDATE. No Lean execution performed.
   Required existing APIs: ShortComplex.ModuleCat, ShortComplex.HomologicalComplex,
   ModuleCat.EpiMono, ModuleCat.Basic; LinearEquiv + Equiv.ofBijective.
   Namespace-body fragment; add no public assumptions or alternative homology model. -/



private noncomputable def m644_cycleOf2
    (K : ChainComplex (ModuleCat.{u} ℚ) ℕ)
    (x : K.X 2) (hx : K.d 2 1 x = 0) : K.cycles 2 :=
  (K.cyclesIsoSc' 3 2 1 (by simp) (by simp)).inv
    ((K.sc' 3 2 1).moduleCatCyclesIso.inv
      (⟨x, hx⟩ : LinearMap.ker (K.d 2 1).hom))

private lemma m644_i_cycleOf2
    (K : ChainComplex (ModuleCat.{u} ℚ) ℕ)
    (x : K.X 2) (hx : K.d 2 1 x = 0) :
    K.iCycles 2 (m644_cycleOf2 K x hx) = x := by
  change (((K.sc' 3 2 1).moduleCatCyclesIso.inv ≫
    (K.cyclesIsoSc' 3 2 1 (by simp) (by simp)).inv ≫ K.iCycles 2)
    (⟨x, hx⟩ : LinearMap.ker (K.d 2 1).hom)) = x
  rw [HomologicalComplex.cyclesIsoSc'_inv_iCycles,
    ShortComplex.moduleCatCyclesIso_inv_iCycles]
  rfl

private lemma m644_cycle_closed2
    (K : ChainComplex (ModuleCat.{u} ℚ) ℕ) (z : K.cycles 2) :
    K.d 2 1 (K.iCycles 2 z) = 0 := by
  change ((K.iCycles 2 ≫ K.d 2 1) z) = 0
  rw [HomologicalComplex.iCycles_d]
  rfl

private lemma m644_homologyPi_eq_zero_iff_boundary2
    (K : ChainComplex (ModuleCat.{u} ℚ) ℕ) (z : K.cycles 2) :
    K.homologyπ 2 z = 0 ↔
      ∃ b : K.X 3, K.iCycles 2 z = K.d 3 2 b := by
  have hι : Function.Injective (K.homologyι 2) :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have hcomp : K.homologyι 2 (K.homologyπ 2 z) =
      K.pOpcycles 2 (K.iCycles 2 z) := by
    change ((K.homologyπ 2 ≫ K.homologyι 2) z) =
      ((K.iCycles 2 ≫ K.pOpcycles 2) z)
    rw [HomologicalComplex.homology_π_ι]
  have hboundary : K.pOpcycles 2 (K.iCycles 2 z) = 0 ↔
      ∃ b : K.X 3, K.iCycles 2 z = K.d 3 2 b := by
    let e : K.opcycles 2 ≅ (K.sc' 3 2 1).opcycles :=
      K.opcyclesIsoSc' 3 2 1 (by simp) (by simp)
    have he : Function.Injective e.hom :=
      (ModuleCat.mono_iff_injective e.hom).1 inferInstance
    have htransport : e.hom (K.pOpcycles 2 (K.iCycles 2 z)) =
        (K.sc' 3 2 1).pOpcycles (K.iCycles 2 z) := by
      change ((K.pOpcycles 2 ≫
        (K.opcyclesIsoSc' 3 2 1 (by simp) (by simp)).hom)
        (K.iCycles 2 z)) = (K.sc' 3 2 1).pOpcycles (K.iCycles 2 z)
      rw [HomologicalComplex.pOpcycles_opcyclesIsoSc'_hom]
      rfl
    have hzeroiff : K.pOpcycles 2 (K.iCycles 2 z) = 0 ↔
        (K.sc' 3 2 1).pOpcycles (K.iCycles 2 z) = 0 := by
      constructor
      · intro h
        rw [← htransport, h, map_zero]
      · intro h
        apply he
        rw [map_zero, htransport]
        exact h
    rw [hzeroiff, ShortComplex.moduleCat_pOpcycles_eq_zero_iff]
    change (∃ b : K.X 3, K.d 3 2 b = K.iCycles 2 z) ↔ _
    constructor
    · rintro ⟨b, hb⟩
      exact ⟨b, hb.symm⟩
    · rintro ⟨b, hb⟩
      exact ⟨b, hb.symm⟩
  constructor
  · intro hz
    apply hboundary.1
    rw [← hcomp, hz, map_zero]
  · intro hz
    apply hι
    rw [map_zero, hcomp]
    exact hboundary.2 hz

private lemma m644_isIso_homologyMap2_of_cycle_surj_boundary_reflection
    {K L : ChainComplex (ModuleCat.{u} ℚ) ℕ} (f : K ⟶ L)
    (hsurj : ∀ z : L.X 2, L.d 2 1 z = 0 →
      ∃ a : K.X 2, K.d 2 1 a = 0 ∧
        ∃ y : L.X 3, f.f 2 a - z = L.d 3 2 y)
    (hinj : ∀ a : K.X 2, K.d 2 1 a = 0 →
      (∃ y : L.X 3, f.f 2 a = L.d 3 2 y) →
        ∃ b : K.X 3, a = K.d 3 2 b) :
    IsIso (HomologicalComplex.homologyMap f 2) := by
  have hπ : ∀ z : K.cycles 2,
      HomologicalComplex.homologyMap f 2 (K.homologyπ 2 z) =
        L.homologyπ 2 (HomologicalComplex.cyclesMap f 2 z) := by
    intro z
    change ((K.homologyπ 2 ≫ HomologicalComplex.homologyMap f 2) z) =
      ((HomologicalComplex.cyclesMap f 2 ≫ L.homologyπ 2) z)
    rw [HomologicalComplex.homologyπ_naturality]
  have hi : ∀ z : K.cycles 2,
      L.iCycles 2 (HomologicalComplex.cyclesMap f 2 z) = f.f 2 (K.iCycles 2 z) := by
    intro z
    change ((HomologicalComplex.cyclesMap f 2 ≫ L.iCycles 2) z) =
      ((K.iCycles 2 ≫ f.f 2) z)
    rw [HomologicalComplex.cyclesMap_i]
  have hKπ : Function.Surjective (K.homologyπ 2) :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  have hLπ : Function.Surjective (L.homologyπ 2) :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  have hmap_surj : Function.Surjective (HomologicalComplex.homologyMap f 2) := by
    intro η
    obtain ⟨z, rfl⟩ := hLπ η
    obtain ⟨a, ha, y, hy⟩ := hsurj (L.iCycles 2 z) (m644_cycle_closed2 L z)
    let az : K.cycles 2 := m644_cycleOf2 K a ha
    have haz : K.iCycles 2 az = a := m644_i_cycleOf2 K a ha
    have hz0 : L.homologyπ 2 (HomologicalComplex.cyclesMap f 2 az - z) = 0 := by
      apply (m644_homologyPi_eq_zero_iff_boundary2 L _).2
      refine ⟨y, ?_⟩
      rw [map_sub, hi, haz]
      exact hy
    refine ⟨K.homologyπ 2 az, ?_⟩
    rw [hπ]
    apply sub_eq_zero.mp
    simpa only [map_sub] using hz0
  have hmap_inj : Function.Injective (HomologicalComplex.homologyMap f 2) := by
    intro η θ hηθ
    obtain ⟨z, rfl⟩ := hKπ η
    obtain ⟨w, rfl⟩ := hKπ θ
    have htarget : L.homologyπ 2 (HomologicalComplex.cyclesMap f 2 (z - w)) = 0 := by
      rw [← hπ]
      simpa only [map_sub] using (sub_eq_zero.mpr hηθ)
    obtain ⟨y, hy⟩ := (m644_homologyPi_eq_zero_iff_boundary2 L _).1 htarget
    have hraw : f.f 2 (K.iCycles 2 (z - w)) = L.d 3 2 y := by
      rw [← hi]
      exact hy
    obtain ⟨b, hb⟩ := hinj (K.iCycles 2 (z - w))
      (m644_cycle_closed2 K (z - w)) ⟨y, hraw⟩
    have hz0 : K.homologyπ 2 (z - w) = 0 :=
      (m644_homologyPi_eq_zero_iff_boundary2 K _).2 ⟨b, hb⟩
    apply sub_eq_zero.mp
    simpa only [map_sub] using hz0
  let e : K.homology 2 ≃ₗ[ℚ] L.homology 2 :=
    { (HomologicalComplex.homologyMap f 2).hom,
      Equiv.ofBijective (HomologicalComplex.homologyMap f 2) ⟨hmap_inj, hmap_surj⟩ with }
  change IsIso e.toModuleIso.hom
  infer_instance

/-- Internal actual-chain-map criterion. Every algebraic input is supplied below
from ONE M628 family; the small chain complex remains the literal image object. -/
private theorem low_subdivision_h2_iso
    {K L : ChainComplex (ModuleCat.{u} ℚ) ℕ} (i : K ⟶ L)
    (hi : ∀ n : ℕ, Function.Injective ((i.f n).hom))
    (B1 : Module.End ℚ (L.X 1)) (B2 : Module.End ℚ (L.X 2))
    (B3 : Module.End ℚ (L.X 3))
    (P1 : L.X 1 →ₗ[ℚ] L.X 2) (P2 : L.X 2 →ₗ[ℚ] L.X 3)
    (hcomm2 : ((L.d 2 1).hom).comp B2 = B1.comp ((L.d 2 1).hom))
    (hcomm3 : ((L.d 3 2).hom).comp B3 = B2.comp ((L.d 3 2).hom))
    (hP : ((L.d 3 2).hom).comp P2 + P1.comp ((L.d 2 1).hom) =
      LinearMap.id (R := ℚ) (M := L.X 2) - B2)
    (hBsmall : ∀ z ∈ LinearMap.range ((i.f 2).hom),
      B2 z ∈ LinearMap.range ((i.f 2).hom))
    (hPsmall : ∀ z ∈ LinearMap.range ((i.f 2).hom),
      P2 z ∈ LinearMap.range ((i.f 3).hom))
    (hevent2 : ∀ z : L.X 2, ∃ N : ℕ,
      (B2 ^ N) z ∈ LinearMap.range ((i.f 2).hom))
    (hevent3 : ∀ y : L.X 3, ∃ N : ℕ,
      (B3 ^ N) y ∈ LinearMap.range ((i.f 3).hom)) :
    IsIso (HomologicalComplex.homologyMap i 2) := by
  have hmap_d (n m : ℕ) (a : K.X n) :
      (i.f m).hom ((K.d n m).hom a) = (L.d n m).hom ((i.f n).hom a) := by
    exact congrArg (fun f : K.X n ⟶ L.X m => f.hom a) (i.comm n m).symm
  apply m644_isIso_homologyMap2_of_cycle_surj_boundary_reflection i
  · intro z hz
    obtain ⟨z', hzS, hzcycle, y, hy⟩ :=
      cycle_has_small_representative (L.d 2 1).hom (L.d 3 2).hom
        B1 B2 P1 P2 hcomm2 hP (LinearMap.range ((i.f 2).hom)) hz (hevent2 z)
    obtain ⟨a, ha⟩ := hzS
    have hac : (K.d 2 1).hom a = 0 := by
      apply hi 1
      rw [map_zero,hmap_d,ha]
      exact hzcycle
    refine ⟨a,hac,-y,?_⟩
    change (i.f 2).hom a - z = (L.d 3 2).hom (-y)
    rw [ha,map_neg]
    have hh : z' - z = -((L.d 3 2).hom y) := by
      rw [← hy]
      abel
    exact hh
  · intro a ha hboundary
    obtain ⟨y, hy⟩ := hboundary
    have hzcycle : (L.d 2 1).hom ((i.f 2).hom a) = 0 := by
      rw [← hmap_d,ha,map_zero]
    obtain ⟨b,hb,hbd⟩ := small_cycle_boundary_has_small_chain
      (L.d 2 1).hom (L.d 3 2).hom B1 B2 B3 P1 P2
      hcomm2 hcomm3 hP (LinearMap.range ((i.f 2).hom))
      (LinearMap.range ((i.f 3).hom)) hBsmall hPsmall
      (show (i.f 2).hom a ∈ LinearMap.range ((i.f 2).hom) from ⟨a,rfl⟩)
      hzcycle hy.symm (hevent3 y)
    obtain ⟨b', hb'⟩ := hb
    refine ⟨b', ?_⟩
    apply hi 2
    rw [hmap_d,hb']
    exact hbd.symm

/-- The canonical actual two-open small-image inclusion induces an isomorphism
on H₂ of the original singular chain complex with ULift rational coefficients. -/
theorem actual_small_full_h2_comparison :
let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
∀ (X : Type u) [TopologicalSpace X] (U V : Set X),
  IsOpen U → IsOpen V → U ∪ V = Set.univ →
  let iU : TopCat.of ↥U ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let iV : TopCat.of ↥V ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let s : (C.obj (TopCat.of ↥U)) ⊞ (C.obj (TopCat.of ↥V)) ⟶
      C.obj (TopCat.of X) := biprod.desc (C.map iU) (C.map iV)
  IsIso ((HomologicalComplex.homologyFunctor (ModuleCat.{u} ℚ)
    (ComplexShape.down ℕ) 2).map (CategoryTheory.Limits.image.ι s)) := by
  classical
  dsimp only
  obtain ⟨β, hβ, B, hBformula, hBzero, hBchain, hBnatural, hBsupport, hBrange,
      P, hPzero, hPbase, hPhigher, hPnatural, hPsupport, hEventually⟩ :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualIteratedSubdivisionChainSmallness.actual_iterated_subdivision_chain_smallness.{u}
  intro X instX U V hU hV hCover
  change IsIso (HomologicalComplex.homologyMap (image.ι (actualSum X U V)) 2)
  let i := image.ι (actualSum X U V)
  let S : (n : ℕ) → Submodule ℚ ((actualChains X).X n) :=
    fun n => LinearMap.range ((i.f n).hom)
  have hS (n : ℕ) : S n =
      LinearMap.range (inclusionDegree X U n) ⊔
        LinearMap.range (inclusionDegree X V n) :=
    (small_is_actual_image_range X U V n).symm.trans (actualSmall_two_range X U V n)
  have hBsmall (n : ℕ) (hn : n ≤ 3) : ∀ z ∈ S n, B X n z ∈ S n := by
    simpa only [hS n,inclusionDegree,actualInclusion,actualChains,actualC,actualR] using
      (map_mem_sup (B X n) _ _ _ _
        (hBsupport X U n hn) (hBsupport X V n hn))
  have hPsmall (n : ℕ) (hn : n ≤ 2) : ∀ z ∈ S n, P X n z ∈ S (n + 1) := by
    simpa only [hS n,hS (n + 1),inclusionDegree,actualInclusion,actualChains,actualC,actualR] using
      (map_mem_sup (P X n) _ _ _ _
        (hPsupport X U n hn) (hPsupport X V n hn))
  have hOpen : ∀ A ∈ ({U,V} : Set (Set X)), IsOpen A := by
    intro A hA
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hA
    rcases hA with rfl | rfl
    · exact hU
    · exact hV
  have hCov : ∀ x : X, ∃ A ∈ ({U,V} : Set (Set X)), x ∈ A := by
    intro x
    have hx : x ∈ U ∪ V := by rw [hCover]; trivial
    rcases hx with hx | hx
    · exact ⟨U,by simp,hx⟩
    · exact ⟨V,by simp,hx⟩
  have hEvent (n : ℕ) (hn : n ≤ 3) (z : (actualChains X).X n) :
      ∃ N : ℕ, ((B X n) ^ N) z ∈ S n := by
    obtain ⟨N,hN⟩ := hEventually X {U,V} hOpen hCov n hn z
    refine ⟨N,?_⟩
    have hz := hN N (Nat.le_refl N)
    change ((B X n) ^ N) z ∈ actualSmall X {U,V} n at hz
    rw [small_is_actual_image_range X U V n] at hz
    exact hz
  have hi : ∀ n : ℕ, Function.Injective ((i.f n).hom) := by
    intro n
    haveI : Mono (i.f n) := inferInstance
    exact (ModuleCat.mono_iff_injective _).mp inferInstance
  exact low_subdivision_h2_iso i hi (B X 1) (B X 2) (B X 3) (P X 1) (P X 2)
    (hBchain X 1 (by decide)) (hBchain X 2 (by decide))
    (hPhigher X 1 (by decide)) (hBsmall 2 (by decide)) (hPsmall 2 (by decide))
    (hEvent 2 (by decide)) (hEvent 3 (by decide))

end KnotHolonomy.ProofExecution20261021.Task0304ActualSmallFullH2Comparison
