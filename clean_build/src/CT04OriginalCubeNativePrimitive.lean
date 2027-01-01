import CT04OriginalFourSmallCycle
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory CategoryTheory.Limits TopCat TauCeti DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04OriginalCubeNativePrimitive
open CT04OriginalFourCubeBlockCalibration CT04OriginalFourSmallCocycle CT04OriginalFourSmallCycle

abbrev K := blockZero false
abbrev L := blockZero true
abbrev X := TopCat.of (V 4)
abbrev U := TopCat.of ↥((K ∩ L)ᶜ)
def opens : Fin 2 → Set U := ![Subtype.val ⁻¹' Kᶜ,Subtype.val ⁻¹' Lᶜ]
theorem opens_isOpen (i : Fin 2) : IsOpen (opens i) := by
  fin_cases i
  · exact (blockZero_closed false).isOpen_compl.preimage continuous_subtype_val
  · exact (blockZero_closed true).isOpen_compl.preimage continuous_subtype_val
theorem opens_cover : ⋃ i, opens i = univ := by
  ext p
  simp only [mem_iUnion,Fin.exists_fin_two,opens,Matrix.cons_val_zero,
    Matrix.cons_val_one,mem_preimage,mem_compl_iff,mem_univ,iff_true]
  by_cases hK : (p : V 4) ∈ K
  · exact Or.inr (fun hL => p.property ⟨hK,hL⟩)
  · exact Or.inl hK

abbrev D := U.smallSingularSubcomplex opens
abbrev fullPair : SSetPair.{0} := TopPair.toSSetPair.obj (TopPair.ofSubset (X := X) ((K ∩ L)ᶜ))
abbrev f := fullPair.hom
def restrictedSmall : SSetPair.{0} :=
  MorphismProperty.Arrow.mk (D.ι ≫ f) (show Mono (D.ι ≫ f) by infer_instance)

theorem ambient_range : SSet.Subcomplex.range restrictedSmall.hom = ambient4D := by
  ext n σ
  change (∃ s : D.obj n, f.app n s.val = σ) ↔ σ ∈ ambient4D.obj n
  constructor
  · rintro ⟨s,rfl⟩
    obtain ⟨i,hi⟩ := (mem_smallSingularSubcomplex_iff U _ s.val).mp s.property
    apply (mem_smallSingularSubcomplex_iff X _ _).mpr
    refine ⟨i,?_⟩
    intro u hu
    obtain ⟨t,rfl⟩ := hu
    fin_cases i
    · exact hi (mem_range_self t)
    · exact hi (mem_range_self t)
  · intro hs
    obtain ⟨i,hi⟩ := (mem_smallSingularSubcomplex_iff X _ σ).mp hs
    have hfull : range ⇑(X.toSSetObjEquiv n σ) ⊆ (K ∩ L)ᶜ := by
      intro u hu hu'
      fin_cases i
      · exact hi hu hu'.1
      · exact hi hu hu'.2
    have hm := (mem_range_toSSet_subtypeVal_iff (X:=X) ((K∩L)ᶜ) n σ).mpr hfull
    obtain ⟨s,hs⟩ := hm
    refine ⟨⟨s,?_⟩,hs⟩
    apply (mem_smallSingularSubcomplex_iff U _ s).mpr
    refine ⟨i,?_⟩
    intro u hu
    obtain ⟨t,rfl⟩ := hu
    have e : (X.toSSetObjEquiv n σ) t = (U.toSSetObjEquiv n s t).val := by
      rw [←hs]
      rfl
    have h := hi (mem_range_self t)
    rw [e] at h
    fin_cases i
    · exact h
    · exact h

private theorem denomIso_exists :
    ∃ e : restrictedSmall.left ≅ ambient4D.toSSet, e.hom ≫ ambient4D.ι = restrictedSmall.hom := by
  rw [← ambient_range]
  exact ⟨asIso (SSet.Subcomplex.toRange restrictedSmall.hom),SSet.Subcomplex.toRange_ι restrictedSmall.hom⟩
def denomIso := denomIso_exists.choose
theorem denomIso_ι : denomIso.hom ≫ ambient4D.ι = restrictedSmall.hom := denomIso_exists.choose_spec

def smallIso : restrictedSmall ≅ small4 where
  hom := SSetPair.homMk denomIso.hom (𝟙 _) (by
    exact denomIso_ι.trans (Category.comp_id restrictedSmall.hom).symm)
  inv := SSetPair.homMk denomIso.inv (𝟙 _) (by
    change denomIso.inv ≫ restrictedSmall.hom = ambient4D.ι ≫ 𝟙 _
    rw [← denomIso_ι, Iso.inv_hom_id_assoc, Category.comp_id])
  hom_inv_id := by ext <;> simp [SSetPair.homMk]
  inv_hom_id := by ext <;> simp [SSetPair.homMk]

def intoFull : restrictedSmall ⟶ fullPair :=
  SSetPair.homMk D.ι (𝟙 _) (by
    change D.ι ≫ f = (D.ι ≫ f) ≫ 𝟙 _
    rw [Category.comp_id])

abbrev ZF := (SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj CZ
abbrev pairSES (P : SSetPair.{0}) :=
  ShortComplex.mk (ZF.map P.hom) (P.chainComplexπ CZ) (P.cokernelCoforkChainComplex CZ).condition
def pairMorphism {P T : SSetPair.{0}} (h : P ⟶ T) : pairSES P ⟶ pairSES T :=
  ShortComplex.homMk (ZF.map h.left) (ZF.map h.right) (SSetPair.chainComplexMap h CZ)
    (by rw [←Functor.map_comp,←Functor.map_comp];exact congrArg ZF.map h.w)
    (SSetPair.chainComplexπ_naturality CZ h)

theorem intoFull_quasiIso : QuasiIso (SSetPair.chainComplexMap intoFull CZ) := by
  have left : QuasiIso (ZF.map intoFull.left) := by
    constructor; intro n
    apply (quasiIsoAt_iff_isIso_homologyMap _ n).mpr
    change IsIso (HomologicalComplex.homologyMap (SSet.chainComplexMap D.ι CZ) n)
    rw [← smallSingularHomologyIso_hom CZ _ opens_isOpen opens_cover n]
    infer_instance
  have right : QuasiIso (ZF.map intoFull.right) := by
    change QuasiIso (ZF.map (𝟙 _))
    rw [ZF.map_id]
    infer_instance
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ (pairMorphism intoFull)
    (restrictedSmall.shortExact_chainComplexShortComplex CZ)
    (fullPair.shortExact_chainComplexShortComplex CZ) left right

abbrev toLiteralQ : fullPair.chainComplex CZ ≅ integralRelativeChains ((K ∩ L)ᶜ) :=
  (fullPair.isColimitCokernelCoforkChainComplex CZ).coconePointUniqueUpToIso (colimit.isColimit _)
theorem toLiteralQ_π : fullPair.chainComplexπ CZ ≫ toLiteralQ.hom =
    (integralRelativeChainSequence ((K ∩ L)ᶜ)).g :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (fullPair.isColimitCokernelCoforkChainComplex CZ)
    (colimit.isColimit _) WalkingParallelPair.one

def toPoint : small4.chainComplex CZ ⟶ integralRelativeChains ({(0:V 4)}ᶜ) :=
  SSetPair.chainComplexMap smallIso.inv CZ ≫ SSetPair.chainComplexMap intoFull CZ ≫
    toLiteralQ.hom ≫ eqToHom (congrArg (fun B : Set (V 4) => integralRelativeChains Bᶜ) blockZero_inter)

private theorem smallIso_inv_π :
    small4.chainComplexπ CZ ≫ SSetPair.chainComplexMap smallIso.inv CZ =
      restrictedSmall.chainComplexπ CZ := by
  have e := SSetPair.chainComplexπ_naturality CZ smallIso.inv
  change ZF.map (𝟙 (toSSet.obj X)) ≫ restrictedSmall.chainComplexπ CZ = _ at e
  exact e.symm.trans ((congrArg (fun t => t ≫ restrictedSmall.chainComplexπ CZ)
    (ZF.map_id (toSSet.obj X))).trans (Category.id_comp _))

private theorem intoFull_π :
    restrictedSmall.chainComplexπ CZ ≫ SSetPair.chainComplexMap intoFull CZ =
      fullPair.chainComplexπ CZ := by
  have e := SSetPair.chainComplexπ_naturality CZ intoFull
  change ZF.map (𝟙 (toSSet.obj X)) ≫ fullPair.chainComplexπ CZ = _ at e
  exact e.symm.trans ((congrArg (fun t => t ≫ fullPair.chainComplexπ CZ)
    (ZF.map_id (toSSet.obj X))).trans (Category.id_comp _))

theorem toPoint_π : small4.chainComplexπ CZ ≫ toPoint = (integralRelativeChainSequence ({(0:V 4)}ᶜ)).g := by
  unfold toPoint
  rw [← Category.assoc, smallIso_inv_π, ← Category.assoc, intoFull_π, ← Category.assoc,toLiteralQ_π]
  have aux {B E : Set (V 4)} (e : B = E) : (integralRelativeChainSequence Bᶜ).g ≫
      eqToHom (congrArg (fun Q : Set (V 4) => integralRelativeChains Qᶜ) e) =
      (integralRelativeChainSequence Eᶜ).g := by
    subst E
    simp
  exact aux blockZero_inter

theorem toPoint_isIso_H4 : IsIso (HomologicalComplex.homologyMap toPoint 4) := by
  have : QuasiIso (SSetPair.chainComplexMap intoFull CZ) := intoFull_quasiIso
  let : IsIso (SSetPair.chainComplexMap smallIso.inv CZ) :=
    (show IsIso (((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).obj CZ).map smallIso.inv) by infer_instance)
  unfold toPoint
  simp only [HomologicalComplex.homologyMap_comp]
  infer_instance


theorem smallClass_value_one :
    ∃ F : ((small4.chainComplex CZ).homology 4) →ₗ[ℤ] ℤ, F small4CubeClass = 1 := by
  obtain ⟨D₀,hD₀,hD₁⟩ := original_four_small_cocycle_plus_one
  let C := small4.chainComplex CZ
  let : Module ℤ (C.sc 4).g.hom.ker := (C.sc 4).g.hom.ker.module
  let q := moduleHomologyClass (C.sc 4)
  let : Module ℤ (_ ⧸ q.ker) := Submodule.Quotient.module q.ker
  let e := LinearMap.quotKerEquivOfSurjective q (moduleHomologyClass_surjective (C.sc 4))
  let P := D₀.comp (C.sc 4).g.hom.ker.subtype
  have kill : q.ker ≤ P.ker := by
    intro z hz
    obtain ⟨w,hw⟩ := (moduleHomologyClass_eq_zero_iff (C.sc 4) z).1 hz
    change D₀ z.val = 0
    change (C.dTo 4).hom w = z.val at hw
    rw [← hw, C.dTo_eq (show (ComplexShape.down ℕ).Rel 5 4 from rfl)]
    exact hD₀ _
  let F := (q.ker.liftQ P kill).comp e.symm.toLinearMap
  refine ⟨F,?_⟩
  change (q.ker.liftQ P kill) (e.symm (q small4CubeCycle)) = 1
  rw [show q small4CubeCycle = e (Submodule.Quotient.mk small4CubeCycle) from rfl,
    LinearEquiv.symm_apply_apply]
  exact hD₁

def pointRank : integralLocalHomology 4 (0:V 4) ≃ₗ[ℤ] ℤ :=
  (integralRelativeConnectingEquivOfContractible 3 (by decide) ({(0:V 4)}ᶜ)).trans
    ((integralPuncturedSpaceSphereHomologyEquiv (V 4) 3).trans
      (integralSphereTopHomologyEquiv 2 (V 4) (by simp [V])))

def pointEquiv : ((small4.chainComplex CZ).homology 4) ≃ₗ[ℤ] integralLocalHomology 4 (0:V 4) := by
  have : IsIso (HomologicalComplex.homologyMap toPoint 4) := toPoint_isIso_H4
  exact (asIso (HomologicalComplex.homologyMap toPoint 4)).toLinearEquiv


open KnotHolonomy.ContractRevision20261027 NativeActualAmbientRelativeFourClass NativeActualAmbientCubeBoundary

theorem original_cube_same_family : fourOriginal = originalAmbientCubeSimplex := by
  funext π
  apply ContinuousMap.ext
  intro t
  rfl

theorem pointEquiv_literal_cube : pointEquiv small4CubeClass = actualOriginalCubeFourLocalClass := by
  let F := (HomologicalComplex.shortComplexFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 4).map toPoint
  have hm := moduleHomologyClass_map F small4CubeCycle
  change pointEquiv small4CubeClass = moduleHomologyClass _ (moduleCycleMap F small4CubeCycle) at hm
  rw [hm]
  unfold actualOriginalCubeFourLocalClass
  congr 1
  apply Subtype.ext
  have pe := ConcreteCategory.congr_hom (congrArg (fun f => f.f 4) toPoint_π) (cubeChain 4 fourOriginal)
  change (toPoint.f 4).hom (((small4.chainComplexπ CZ).f 4).hom (cubeChain 4 fourOriginal)) =
    (((integralRelativeChainSequence ({(0:V 4)}ᶜ)).g).f 4).hom (cubeChain 4 originalAmbientCubeSimplex)
  rw [← original_cube_same_family]
  exact pe

theorem actual_original_cube_four_integral_positive :
    ∃ e : integralLocalHomology 4 (0:V 4) ≃ₗ[ℤ] ℤ,
      e actualOriginalCubeFourLocalClass = 1 ∧
      ∀ v, v = e v • actualOriginalCubeFourLocalClass := by
  obtain ⟨f,hf⟩ := smallClass_value_one
  let c := actualOriginalCubeFourLocalClass
  let F := f.comp pointEquiv.symm.toLinearMap
  have hc : F c = 1 := by
    change f (pointEquiv.symm c) = 1
    rw [show c = pointEquiv small4CubeClass from pointEquiv_literal_cube.symm,
      LinearEquiv.symm_apply_apply]
    exact hf
  let b := pointRank.symm 1
  have rb (x : integralLocalHomology 4 (0:V 4)) : x = pointRank x • b := by
    apply pointRank.injective
    simp [b]
  have coeff (x : integralLocalHomology 4 (0:V 4)) : F x = pointRank x * F b :=
    (congrArg F (rb x)).trans ((map_zsmul F _ _).trans (zsmul_eq_mul _ _))
  have hmul : pointRank c * F b = 1 := (coeff c).symm.trans hc
  let e : integralLocalHomology 4 (0:V 4) ≃ₗ[ℤ] ℤ :=
    { F with
      invFun := fun r => r • c
      left_inv := fun x => by
        apply pointRank.injective
        change pointRank (F x • c) = pointRank x
        calc
          _ = F x * pointRank c := (map_zsmul pointRank.toLinearMap _ _).trans (zsmul_eq_mul _ _)
          _ = _ := by rw [coeff, mul_assoc, mul_comm (F b), hmul,mul_one]
      right_inv := fun r => by simp [hc] }
  exact ⟨e,hc,fun v => (e.left_inv v).symm⟩

#print axioms ambient_range
#print axioms intoFull_quasiIso
#print axioms toPoint_π
#print axioms toPoint_isIso_H4
#print axioms pointEquiv_literal_cube
#print axioms actual_original_cube_four_integral_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04OriginalCubeNativePrimitive
