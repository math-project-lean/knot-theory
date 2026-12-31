import KnotHolonomy.ProofExecution20261021.Task0304ActualSphereSmallChainExactness
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Module.Submodule.Equiv

/-! Actual small singular-chain short exact sequence, SOURCE ONLY.
The small complex is the canonical image of the actual sum of inclusions.
No subdivision, full-chain equivalence, connecting map, or H2 computation is claimed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Simplicial

namespace M575Internal

private def chainBiprodCoordinates
    (P Q : ChainComplex (ModuleCat.{u} ℚ) ℕ) (n : ℕ) :
    ((P ⊞ Q).X n) ≃ₗ[ℚ] (P.X n × Q.X n) := by
  let fL : ((P ⊞ Q).X n) →ₗ[ℚ] P.X n :=
    ((biprod.fst : P ⊞ Q ⟶ P).f n).hom
  let fR : ((P ⊞ Q).X n) →ₗ[ℚ] Q.X n :=
    ((biprod.snd : P ⊞ Q ⟶ Q).f n).hom
  let iL : P.X n →ₗ[ℚ] ((P ⊞ Q).X n) :=
    ((biprod.inl : P ⟶ P ⊞ Q).f n).hom
  let iR : Q.X n →ₗ[ℚ] ((P ⊞ Q).X n) :=
    ((biprod.inr : Q ⟶ P ⊞ Q).f n).hom
  have hLL : fL.comp iL = LinearMap.id := by
    simpa only [ModuleCat.hom_comp,ModuleCat.hom_id] using
      congrArg (fun φ : P.X n ⟶ P.X n => φ.hom)
        (HomologicalComplex.biprod_inl_fst_f P Q n)
  have hLR : fL.comp iR = 0 := by
    simpa only [ModuleCat.hom_comp,ModuleCat.hom_zero] using
      congrArg (fun φ : Q.X n ⟶ P.X n => φ.hom)
        (HomologicalComplex.biprod_inr_fst_f P Q n)
  have hRL : fR.comp iL = 0 := by
    simpa only [ModuleCat.hom_comp,ModuleCat.hom_zero] using
      congrArg (fun φ : P.X n ⟶ Q.X n => φ.hom)
        (HomologicalComplex.biprod_inl_snd_f P Q n)
  have hRR : fR.comp iR = LinearMap.id := by
    simpa only [ModuleCat.hom_comp,ModuleCat.hom_id] using
      congrArg (fun φ : Q.X n ⟶ Q.X n => φ.hom)
        (HomologicalComplex.biprod_inr_snd_f P Q n)
  have hTotal : iL.comp fL + iR.comp fR = LinearMap.id := by
    simpa only [ModuleCat.hom_add,ModuleCat.hom_comp,ModuleCat.hom_id] using
      congrArg (fun φ : (P ⊞ Q).X n ⟶ (P ⊞ Q).X n => φ.hom)
        (HomologicalComplex.biprod_total_f P Q n)
  exact
    { toFun := fL.prod fR
      map_add' := by
        intro x y
        exact map_add (fL.prod fR) x y
      map_smul' := by
        intro r x
        exact map_smul (fL.prod fR) r x
      invFun := fun ab => iL ab.1 + iR ab.2
      left_inv := by
        intro x
        change iL (fL x) + iR (fR x) = x
        exact congrArg (fun L : ((P ⊞ Q).X n) →ₗ[ℚ] ((P ⊞ Q).X n) => L x) hTotal
      right_inv := by
        rintro ⟨a,b⟩
        apply Prod.ext
        · change fL (iL a + iR b) = a
          rw [map_add]
          have ha : fL (iL a) = a :=
            congrArg (fun L : P.X n →ₗ[ℚ] P.X n => L a) hLL
          have hb : fL (iR b) = 0 :=
            congrArg (fun L : Q.X n →ₗ[ℚ] P.X n => L b) hLR
          rw [ha,hb,add_zero]
        · change fR (iL a + iR b) = b
          rw [map_add]
          have ha : fR (iL a) = 0 :=
            congrArg (fun L : P.X n →ₗ[ℚ] Q.X n => L a) hRL
          have hb : fR (iR b) = b :=
            congrArg (fun L : Q.X n →ₗ[ℚ] Q.X n => L b) hRR
          rw [ha,hb,zero_add] }

private theorem chainBiprodCoordinates_toLinearMap
    (P Q : ChainComplex (ModuleCat.{u} ℚ) ℕ) (n : ℕ) :
    (chainBiprodCoordinates P Q n).toLinearMap =
      (((biprod.fst : P ⊞ Q ⟶ P).f n).hom).prod
        (((biprod.snd : P ⊞ Q ⟶ Q).f n).hom) := rfl

private theorem chainBiprodCoordinates_apply
    (P Q : ChainComplex (ModuleCat.{u} ℚ) ℕ) (n : ℕ) (x : (P ⊞ Q).X n) :
    chainBiprodCoordinates P Q n x =
      (((biprod.fst : P ⊞ Q ⟶ P).f n).hom x,
        ((biprod.snd : P ⊞ Q ⟶ Q).f n).hom x) := rfl

private theorem chainBiprodCoordinates_symm_apply
    (P Q : ChainComplex (ModuleCat.{u} ℚ) ℕ) (n : ℕ) (ab : P.X n × Q.X n) :
    (chainBiprodCoordinates P Q n).symm ab =
      ((biprod.inl : P ⟶ P ⊞ Q).f n).hom ab.1 +
        ((biprod.inr : Q ⟶ P ⊞ Q).f n).hom ab.2 := rfl


private theorem imageDegreeInclusion_injective
    {Z CX : ChainComplex (ModuleCat.{u} ℚ) ℕ}
    (f : Z ⟶ CX) (n : ℕ) :
    Function.Injective (((image.ι f).f n).hom) := by
  haveI : Mono ((image.ι f).f n) := inferInstance
  exact (ModuleCat.mono_iff_injective _).mp inferInstance

private theorem imageDegreeFactor_surjective
    {Z CX : ChainComplex (ModuleCat.{u} ℚ) ℕ}
    (f : Z ⟶ CX) (n : ℕ) :
    Function.Surjective (((factorThruImage f).f n).hom) := by
  haveI : Epi (factorThruImage f) := inferInstance
  haveI : Epi ((factorThruImage f).f n) := inferInstance
  exact (ModuleCat.epi_iff_surjective _).mp inferInstance

private theorem imageDegree_fac
    {Z CX : ChainComplex (ModuleCat.{u} ℚ) ℕ}
    (f : Z ⟶ CX) (n : ℕ) :
    (((image.ι f).f n).hom).comp (((factorThruImage f).f n).hom) =
      (f.f n).hom := by
  simpa only [HomologicalComplex.comp_f, ModuleCat.hom_comp] using
    congrArg (fun k : Z ⟶ CX => (k.f n).hom) (image.fac f)

private theorem imageDegree_range
    {Z CX : ChainComplex (ModuleCat.{u} ℚ) ℕ}
    (f : Z ⟶ CX) (n : ℕ) :
    LinearMap.range (((image.ι f).f n).hom) =
      LinearMap.range ((f.f n).hom) := by
  classical
  let iota : (image f).X n →ₗ[ℚ] CX.X n := ((image.ι f).f n).hom
  let sigma : Z.X n →ₗ[ℚ] (image f).X n := ((factorThruImage f).f n).hom
  have hsurj : Function.Surjective sigma := imageDegreeFactor_surjective f n
  have hfac (z : Z.X n) : iota (sigma z) = (f.f n).hom z :=
    congrArg (fun k : Z.X n →ₗ[ℚ] CX.X n => k z) (imageDegree_fac f n)
  change LinearMap.range iota = LinearMap.range ((f.f n).hom)
  ext y
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨z, hz⟩ := hsurj s
    refine ⟨z, ?_⟩
    calc
      (f.f n).hom z = iota (sigma z) := (hfac z).symm
      _ = iota s := congrArg iota hz
  · rintro ⟨z, rfl⟩
    exact ⟨sigma z, hfac z⟩

/- The extra M/hRange inputs below are internal coordinates only. The actual
   caller supplies its biproduct-desc range = range(inclU) ⊔ range(inclV) proof.
   The image object, sigma, and iota remain the literal canonical data. -/
private noncomputable def imageDegreeCoordinates
    {Z CX : ChainComplex (ModuleCat.{u} ℚ) ℕ}
    (f : Z ⟶ CX) (n : ℕ)
    (M : Submodule ℚ (CX.X n))
    (hRange : LinearMap.range ((f.f n).hom) = M) :
    (image f).X n ≃ₗ[ℚ] M := by
  classical
  let iota : (image f).X n →ₗ[ℚ] CX.X n := ((image.ι f).f n).hom
  let F : (image f).X n →ₗ[ℚ] M :=
    { toFun := fun z => ⟨iota z, by
        rw [← hRange, ← imageDegree_range f n]
        exact ⟨z, rfl⟩⟩
      map_add' := fun z w => Subtype.ext (iota.map_add z w)
      map_smul' := fun c z => Subtype.ext (iota.map_smul c z) }
  have hInjective : Function.Injective F := by
    intro z w h
    exact imageDegreeInclusion_injective f n (congrArg Subtype.val h)
  have hSurjective : Function.Surjective F := by
    intro y
    have hy : (y : CX.X n) ∈ LinearMap.range (((image.ι f).f n).hom) := by
      rw [imageDegree_range f n, hRange]
      exact y.property
    obtain ⟨z, hz⟩ := hy
    exact ⟨z, Subtype.ext hz⟩
  exact LinearEquiv.ofBijective F ⟨hInjective, hSurjective⟩

private theorem imageDegreeCoordinates_value
    {Z CX : ChainComplex (ModuleCat.{u} ℚ) ℕ}
    (f : Z ⟶ CX) (n : ℕ)
    (M : Submodule ℚ (CX.X n))
    (hRange : LinearMap.range ((f.f n).hom) = M)
    (z : (image f).X n) :
    ((image.ι f).f n).hom z =
      ((imageDegreeCoordinates f n M hRange) z : CX.X n) := by
  rfl


private theorem sumMap_degree
    {P Q Z : ChainComplex (ModuleCat.{u} ℚ) ℕ}
    (gU : P ⟶ Z) (gV : Q ⟶ Z) (n : ℕ) (z : (P ⊞ Q).X n) :
    ((biprod.desc gU gV).f n).hom z =
      (gU.f n).hom (((biprod.fst : P ⊞ Q ⟶ P).f n).hom z) +
        (gV.f n).hom (((biprod.snd : P ⊞ Q ⟶ Q).f n).hom z) := by
  let F := ((biprod.desc gU gV).f n).hom
  have hL : F.comp ((biprod.inl : P ⟶ P ⊞ Q).f n).hom = (gU.f n).hom := by
    simpa only [HomologicalComplex.comp_f,ModuleCat.hom_comp] using
      congrArg (fun h : P ⟶ Z => (h.f n).hom) (biprod.inl_desc gU gV)
  have hR : F.comp ((biprod.inr : Q ⟶ P ⊞ Q).f n).hom = (gV.f n).hom := by
    simpa only [HomologicalComplex.comp_f,ModuleCat.hom_comp] using
      congrArg (fun h : Q ⟶ Z => (h.f n).hom) (biprod.inr_desc gU gV)
  have hz := (chainBiprodCoordinates P Q n).symm_apply_apply z
  rw [chainBiprodCoordinates_symm_apply,chainBiprodCoordinates_apply] at hz
  change F z = _
  conv_lhs => rw [← hz,map_add]
  exact congrArg₂ (· + ·)
    (congrArg (fun L : P.X n →ₗ[ℚ] Z.X n => L
      (((biprod.fst : P ⊞ Q ⟶ P).f n).hom z)) hL)
    (congrArg (fun L : Q.X n →ₗ[ℚ] Z.X n => L
      (((biprod.snd : P ⊞ Q ⟶ Q).f n).hom z)) hR)

private theorem sumMap_degree_range
    {P Q Z : ChainComplex (ModuleCat.{u} ℚ) ℕ}
    (gU : P ⟶ Z) (gV : Q ⟶ Z) (n : ℕ) :
    LinearMap.range (((biprod.desc gU gV).f n).hom) =
      LinearMap.range (gU.f n).hom ⊔ LinearMap.range (gV.f n).hom := by
  ext y
  constructor
  · rintro ⟨z,rfl⟩
    rw [sumMap_degree]
    exact Submodule.mem_sup.mpr
      ⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩,rfl⟩
  · intro hy
    obtain ⟨a,⟨a',rfl⟩,b,⟨b',rfl⟩,hab⟩ := Submodule.mem_sup.mp hy
    let z := (chainBiprodCoordinates P Q n).symm (a',b')
    refine ⟨z,?_⟩
    have hz := (chainBiprodCoordinates P Q n).apply_symm_apply (a',b')
    have hza : ((biprod.fst : P ⊞ Q ⟶ P).f n).hom z = a' :=
      congrArg Prod.fst hz
    have hzb : ((biprod.snd : P ⊞ Q ⟶ Q).f n).hom z = b' :=
      congrArg Prod.snd hz
    rw [sumMap_degree,hza,hzb]
    exact hab

private theorem overlapMap_degree
    {A P Q : ChainComplex (ModuleCat.{u} ℚ) ℕ}
    (aU : A ⟶ P) (aV : A ⟶ Q) (n : ℕ) (a : A.X n) :
    ((biprod.fst : P ⊞ Q ⟶ P).f n).hom
        (((biprod.lift aU (-aV)).f n).hom a) = (aU.f n).hom a ∧
      ((biprod.snd : P ⊞ Q ⟶ Q).f n).hom
        (((biprod.lift aU (-aV)).f n).hom a) = -(aV.f n).hom a := by
  constructor
  · simpa only [HomologicalComplex.comp_f,ModuleCat.hom_comp,LinearMap.comp_apply] using
      congrArg (fun h : A ⟶ P => (h.f n).hom a) (biprod.lift_fst aU (-aV))
  · simpa only [HomologicalComplex.comp_f,HomologicalComplex.neg_f_apply,
      ModuleCat.hom_comp,ModuleCat.hom_neg,LinearMap.neg_apply,LinearMap.comp_apply] using
      congrArg (fun h : A ⟶ Q => (h.f n).hom a) (biprod.lift_snd aU (-aV))

private theorem imageSum_shortExact
    {A P Q Z : ChainComplex (ModuleCat.{u} ℚ) ℕ}
    (aU : A ⟶ P) (aV : A ⟶ Q) (gU : P ⟶ Z) (gV : Q ⟶ Z)
    (hcomm : aU ≫ gU = aV ≫ gV) (hmono : Mono aU)
    (hkernel : ∀ (n : ℕ) (a : P.X n) (b : Q.X n),
      (gU.f n).hom a + (gV.f n).hom b = 0 →
      ∃ c : A.X n, (aU.f n).hom c = a ∧ -(aV.f n).hom c = b) :
    ∃ hzero : biprod.lift aU (-aV) ≫ factorThruImage (biprod.desc gU gV) = 0,
      (ShortComplex.mk (biprod.lift aU (-aV))
        (factorThruImage (biprod.desc gU gV)) hzero).ShortExact := by
  let f : P ⊞ Q ⟶ Z := biprod.desc gU gV
  let tau : A ⟶ P ⊞ Q := biprod.lift aU (-aV)
  let sigma : P ⊞ Q ⟶ image f := factorThruImage f
  let iota : image f ⟶ Z := image.ι f
  have htf : tau ≫ f = 0 := by
    dsimp [tau,f]
    rw [biprod.lift_desc,Preadditive.neg_comp,hcomm,add_neg_cancel]
  have hzero : tau ≫ sigma = 0 := by
    apply (cancel_mono iota).mp
    rw [Category.assoc,image.fac,htf,zero_comp]
  letI : Mono aU := hmono
  haveI : Mono (tau ≫ (biprod.fst : P ⊞ Q ⟶ P)) := by
    simpa only [tau,biprod.lift_fst] using hmono
  haveI : Mono tau := mono_of_mono tau (biprod.fst : P ⊞ Q ⟶ P)
  refine ⟨hzero,ShortComplex.ShortExact.mk' ?_ inferInstance inferInstance⟩
  apply HomologicalComplex.exact_of_degreewise_exact
  intro n
  rw [ShortComplex.moduleCat_exact_iff]
  intro z hz
  change (sigma.f n).hom z = 0 at hz
  have hfac := imageDegree_fac f n
  have hsum : (gU.f n).hom (((biprod.fst : P ⊞ Q ⟶ P).f n).hom z) +
      (gV.f n).hom (((biprod.snd : P ⊞ Q ⟶ Q).f n).hom z) = 0 := by
    rw [← sumMap_degree]
    calc
      (f.f n).hom z = (iota.f n).hom ((sigma.f n).hom z) :=
        (congrArg (fun L : (P ⊞ Q).X n →ₗ[ℚ] Z.X n => L z) hfac).symm
      _ = 0 := by rw [hz,map_zero]
  obtain ⟨c,hcU,hcV⟩ := hkernel n _ _ hsum
  refine ⟨c,?_⟩
  apply (chainBiprodCoordinates P Q n).injective
  apply Prod.ext
  · exact (overlapMap_degree aU aV n c).1.trans hcU
  · exact (overlapMap_degree aU aV n c).2.trans hcV


private theorem fullImagePacket
    {A P Q Z : ChainComplex (ModuleCat.{u} ℚ) ℕ}
    (aU : A ⟶ P) (aV : A ⟶ Q) (gU : P ⟶ Z) (gV : Q ⟶ Z)
    (hcomm : aU ≫ gU = aV ≫ gV) (hmono : Mono aU)
    (hkernel : ∀ (n : ℕ) (a : P.X n) (b : Q.X n),
      (gU.f n).hom a + (gV.f n).hom b = 0 →
      ∃ c : A.X n, (aU.f n).hom c = a ∧ -(aV.f n).hom c = b) :
    let B := P ⊞ Q
    let pU : B ⟶ P := biprod.fst
    let pV : B ⟶ Q := biprod.snd
    let f : B ⟶ Z := biprod.desc gU gV
    let tau : A ⟶ B := biprod.lift aU (-aV)
    let S := image f
    let sigma : B ⟶ S := factorThruImage f
    let iota : S ⟶ Z := image.ι f
    let M : (n : ℕ) → Submodule ℚ (Z.X n) := fun n =>
      LinearMap.range (gU.f n).hom ⊔ LinearMap.range (gV.f n).hom
    ∃ hzero : tau ≫ sigma = 0,
      (ShortComplex.mk tau sigma hzero).ShortExact ∧ sigma ≫ iota = f ∧
      ∃ e : (n : ℕ) → S.X n ≃ₗ[ℚ] M n,
        (∀ (n : ℕ) (z : S.X n), (iota.f n).hom z = (e n z).val) ∧
        (∀ (n : ℕ) (z : B.X n), (e n ((sigma.f n).hom z)).val =
          (gU.f n).hom ((pU.f n).hom z) + (gV.f n).hom ((pV.f n).hom z)) ∧
        (∀ (n : ℕ) (a : A.X n),
          (pU.f n).hom ((tau.f n).hom a) = (aU.f n).hom a ∧
          (pV.f n).hom ((tau.f n).hom a) = -(aV.f n).hom a) ∧
        (∀ (n m : ℕ) (z : S.X n), (e m ((S.d n m).hom z)).val =
          (Z.d n m).hom ((e n z).val)) := by
  dsimp only
  obtain ⟨hzero,hShort⟩ := imageSum_shortExact aU aV gU gV hcomm hmono hkernel
  refine ⟨hzero,hShort,image.fac _,fun n =>
    imageDegreeCoordinates _ n _ (sumMap_degree_range gU gV n),?_,?_,?_,?_⟩
  · intro n z
    exact imageDegreeCoordinates_value _ n _ _ z
  · intro n z
    change ((image.ι (biprod.desc gU gV)).f n).hom
      (((factorThruImage (biprod.desc gU gV)).f n).hom z) = _
    exact (congrArg (fun L : (P ⊞ Q).X n →ₗ[ℚ] Z.X n => L z)
      (imageDegree_fac _ n)).trans (sumMap_degree gU gV n z)
  · exact overlapMap_degree aU aV
  · intro n m z
    change ((image.ι (biprod.desc gU gV)).f m).hom
      (((image (biprod.desc gU gV)).d n m).hom z) =
      (Z.d n m).hom (((image.ι (biprod.desc gU gV)).f n).hom z)
    exact congrArg (fun L : (image (biprod.desc gU gV)).X n →ₗ[ℚ] Z.X m => L z)
      (congrArg (fun h : (image (biprod.desc gU gV)).X n ⟶ Z.X m => h.hom)
        ((image.ι (biprod.desc gU gV)).comm n m).symm)

private abbrev sphereX : Type u :=
  ULift.{u} ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
private def sphereU : Set sphereX.{u} := {x | -(1 : ℝ) < x.down.val 0}
private def sphereV : Set sphereX.{u} := {x | x.down.val 0 < (1 : ℝ)}
private abbrev sphereA : Set sphereX.{u} := sphereU ∩ sphereV
private abbrev sphereC : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj
    (ModuleCat.of ℚ (ULift.{u} ℚ))
private def sphereIU : TopCat.of ↥sphereU.{u} ⟶ TopCat.of sphereX.{u} :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
private def sphereIV : TopCat.of ↥sphereV.{u} ⟶ TopCat.of sphereX.{u} :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
private def sphereKU : TopCat.of ↥sphereA.{u} ⟶ TopCat.of ↥sphereU.{u} :=
  TopCat.ofHom ⟨fun x => ⟨x.val,x.property.1⟩,
    continuous_subtype_val.subtype_mk (fun x => x.property.1)⟩
private def sphereKV : TopCat.of ↥sphereA.{u} ⟶ TopCat.of ↥sphereV.{u} :=
  TopCat.ofHom ⟨fun x => ⟨x.val,x.property.2⟩,
    continuous_subtype_val.subtype_mk (fun x => x.property.2)⟩

private theorem sphereCommutativity :
    sphereC.{u}.map sphereKU ≫ sphereC.map sphereIU =
      sphereC.map sphereKV ≫ sphereC.map sphereIV := by
  rw [← Functor.map_comp,← Functor.map_comp]
  congr 1

private theorem sphereLeftMono : Mono (sphereC.{u}.map sphereKU) := by
  haveI : Mono sphereKU.{u} := (TopCat.mono_iff_injective _).mpr (by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun z : ↥sphereU.{u} => z.val) h)
  infer_instance

private theorem sphereKernel
    (n : ℕ)
    (a : (sphereC.obj (TopCat.of ↥sphereU.{u})).X n)
    (b : (sphereC.obj (TopCat.of ↥sphereV.{u})).X n)
    (hab : ((sphereC.map sphereIU).f n).hom a +
      ((sphereC.map sphereIV).f n).hom b = 0) :
    ∃ c : (sphereC.obj (TopCat.of ↥sphereA.{u})).X n,
      ((sphereC.map sphereKU).f n).hom c = a ∧
        -((sphereC.map sphereKV).f n).hom c = b := by
  let fU := ((sphereC.map sphereIU).f n).hom
  let fV := ((sphereC.map sphereIV).f n).hom
  let M : Submodule ℚ ((sphereC.obj (TopCat.of sphereX.{u})).X n) :=
    LinearMap.range fU ⊔ LinearMap.range fV
  let sigma : (sphereC.obj (TopCat.of ↥sphereU.{u})).X n ×
      (sphereC.obj (TopCat.of ↥sphereV.{u})).X n →ₗ[ℚ] M :=
    LinearMap.codRestrict M (fU.coprod fV)
      (fun z => Submodule.mem_sup.mpr
        ⟨fU z.1,⟨z.1,rfl⟩,fV z.2,⟨z.2,rfl⟩,rfl⟩)
  let tau := (((sphereC.map sphereKU).f n).hom).prod
    (-((sphereC.map sphereKV).f n).hom)
  have hkernel : LinearMap.ker sigma = LinearMap.range tau :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualSphereSmallChainExactness.actual_sphere_small_chain_exactness.{u} n
  have hz : (a,b) ∈ LinearMap.ker sigma := by
    change sigma (a,b) = 0
    apply Subtype.ext
    exact hab
  rw [hkernel] at hz
  obtain ⟨c,hc⟩ := hz
  exact ⟨c,congrArg Prod.fst hc,congrArg Prod.snd hc⟩

end M575Internal

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualSphereSmallChainShortExact
open M575Internal

theorem actual_sphere_small_chain_short_exact :
let X : Type u := ULift.{u} ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  let U : Set X := {x | -(1 : ℝ) < x.down.val 0}
  let V : Set X := {x | x.down.val 0 < (1 : ℝ)}
  let A : Set X := U ∩ V
  let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
  let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
    (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
  let iU : TopCat.of ↥U ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
  let iV : TopCat.of ↥V ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
  let kU : TopCat.of ↥A ⟶ TopCat.of ↥U :=
    TopCat.ofHom ⟨fun x => ⟨x.val,x.property.1⟩,
      continuous_subtype_val.subtype_mk (fun x => x.property.1)⟩
  let kV : TopCat.of ↥A ⟶ TopCat.of ↥V :=
    TopCat.ofHom ⟨fun x => ⟨x.val,x.property.2⟩,
      continuous_subtype_val.subtype_mk (fun x => x.property.2)⟩
  let CU := C.obj (TopCat.of ↥U)
  let CV := C.obj (TopCat.of ↥V)
  let CA := C.obj (TopCat.of ↥A)
  let CX := C.obj (TopCat.of X)
  let B : ChainComplex (ModuleCat.{u} ℚ) ℕ := CU ⊞ CV
  let pU : B ⟶ CU := biprod.fst
  let pV : B ⟶ CV := biprod.snd
  let f : B ⟶ CX := biprod.desc (C.map iU) (C.map iV)
  let tau : CA ⟶ B := biprod.lift (C.map kU) (-(C.map kV))
  let S : ChainComplex (ModuleCat.{u} ℚ) ℕ := CategoryTheory.Limits.image f
  let sigma : B ⟶ S := CategoryTheory.Limits.factorThruImage f
  let iota : S ⟶ CX := CategoryTheory.Limits.image.ι f
  let M : (n : ℕ) → Submodule ℚ (CX.X n) := fun n =>
    LinearMap.range ((C.map iU).f n).hom ⊔ LinearMap.range ((C.map iV).f n).hom
  ∃ hzero : tau ≫ sigma = 0,
    (ShortComplex.mk tau sigma hzero).ShortExact ∧
      sigma ≫ iota = f ∧
      ∃ e : (n : ℕ) → S.X n ≃ₗ[ℚ] M n,
        (∀ (n : ℕ) (z : S.X n), (iota.f n).hom z = (e n z).val) ∧
        (∀ (n : ℕ) (z : B.X n),
          (e n ((sigma.f n).hom z)).val =
            ((C.map iU).f n).hom ((pU.f n).hom z) +
              ((C.map iV).f n).hom ((pV.f n).hom z)) ∧
        (∀ (n : ℕ) (a : CA.X n),
          (pU.f n).hom ((tau.f n).hom a) = ((C.map kU).f n).hom a ∧
            (pV.f n).hom ((tau.f n).hom a) = -((C.map kV).f n).hom a) ∧
        (∀ (n m : ℕ) (z : S.X n),
          (e m ((S.d n m).hom z)).val =
            (CX.d n m).hom ((e n z).val)) := by
  exact fullImagePacket (sphereC.map sphereKU) (sphereC.map sphereKV)
    (sphereC.map sphereIU) (sphereC.map sphereIV)
    sphereCommutativity sphereLeftMono sphereKernel

end KnotHolonomy.ProofExecution20261021.Task0304ActualSphereSmallChainShortExact
