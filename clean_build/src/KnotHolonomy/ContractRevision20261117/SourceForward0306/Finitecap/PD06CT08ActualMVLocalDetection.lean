import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ActualSigmaRationalMV
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ActualOriginalCoreSeed
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ActualRetainedH2Vanishing
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ActualSigmaPositiveH2Nonzero
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology TauCeti
open scoped Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open DG01 DG01.RationalCap PD05

/-- The point restriction in the verified normalized original class is
the native point-complement quotient map, not a separate comparison. -/
theorem ct08_absoluteRestriction_eq_point_projection {X : Type} [TopologicalSpace X]
    (k : ℕ) (p : X) :
    absoluteRestriction X k {p} = HomologicalComplex.homologyMap (qSubsetπ ({p} : Set X)ᶜ) k := by
  let F := HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) k
  have hp : MapsTo (ContinuousMap.id X) ((univ : Set X)ᶜ) ({p} : Set X)ᶜ :=
    compl_subset_compl.mpr (subset_univ _)
  unfold absoluteRestriction
  rw [absoluteToUnivSupport_is_projection]
  change F.map (qSubsetπ ((univ : Set X)ᶜ)) ≫ F.map (qSubsetMap (ContinuousMap.id X) hp) =
    F.map (qSubsetπ ({p} : Set X)ᶜ)
  rw [← F.map_comp,original_rational_π_nat]
  have hi : qPush (TopCat.ofHom (ContinuousMap.id X)) = 𝟙 _ := by
    change QF.map (TopCat.toSSet.map (𝟙 (TopCat.of X))) = 𝟙 _
    exact (TopCat.toSSet ⋙ QF).map_id _
  rw [hi,Category.id_comp]

/-- Actual absolute push from a carrier avoiding p vanishes in that same
native point-complement group. This is already zero at chain level. -/
theorem ct08_absolute_push_point_zero {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
    (k : ℕ) (p : X) (f : C(V,X)) (avoid : ∀ v, f v ≠ p) :
    HomologicalComplex.homologyMap (qPush (TopCat.ofHom f)) k ≫ absoluteRestriction X k {p} = 0 := by
  let P := ({p} : Set X)ᶜ
  let i := singularSubspaceInclusion P
  let g : C(V,P) := ⟨fun v => ⟨f v,avoid v⟩,f.continuous.subtype_mk _⟩
  have h : qPush (TopCat.ofHom f) = (qPush (TopCat.ofHom g)) ≫ qPush (TopCat.ofHom i) := by
    change QF.map (TopCat.toSSet.map _) =
      QF.map (TopCat.toSSet.map _) ≫ QF.map (TopCat.toSSet.map _)
    rw [← Functor.map_comp,← Functor.map_comp]
    rfl
  have z : qPush (TopCat.ofHom i) ≫ qSubsetπ P = 0 := ((qSubsetPair P).cokernelCoforkChainComplex coeff).condition
  let F := HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) k
  rw [ct08_absoluteRestriction_eq_point_projection]
  change F.map _ ≫ F.map _ = _
  rw [← F.map_comp,h,Category.assoc,z,comp_zero,Functor.map_zero]

#print axioms ct08_absoluteRestriction_eq_point_projection
#print axioms ct08_absolute_push_point_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualTwoCapGluing001
open Geometry.GP02 PD06 PD05 DG01 DG01.RationalCap DG08.CurrentMVShortExact
attribute [local instance] quotientTopology
attribute [local instance] preservesBinaryBiproduct_of_preservesBiproduct
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "Y" => OriginalSigma x d G
local notation "A" => ct01ActualRetained x d G
local notation "B" => (ct01ActualIncoming x d G ∪ ct01ActualOutgoing x d G)
local notation "S" => ct08ActualSigmaRationalMV x d G
local notation "N" => ![A,B]

private abbrev nativeCt08SmallInc :=
  SSet.chainComplexMap ((TopCat.of Y).smallSingularSubcomplex N).ι coeff

private theorem ct08_native_cover_sum_to_actual_ambient :
    (S).g ≫ nativeCt08SmallInc x d G =
      biprod.desc (qPush (TopCat.ofHom (ContinuousMap.subtypeVal A)))
        (qPush (TopCat.ofHom (ContinuousMap.subtypeVal B))) := by
  apply biprod.hom_ext'
  · rw [biprod.inl_desc,←Category.assoc]
    change biprod.inl ≫ biprod.desc _ _ ≫ nativeCt08SmallInc x d G = _
    rw [←Category.assoc,biprod.inl_desc]
    change QF.map _ ≫ QF.map _ = QF.map _
    rw [←Functor.map_comp,TopCat.toSmallSingularSubcomplex_ι]
  · rw [biprod.inr_desc,←Category.assoc]
    change biprod.inr ≫ biprod.desc _ _ ≫ nativeCt08SmallInc x d G = _
    rw [←Category.assoc,biprod.inr_desc]
    change QF.map _ ≫ QF.map _ = QF.map _
    rw [←Functor.map_comp,TopCat.toSmallSingularSubcomplex_ι]

/-- Native MV sum of pieces is locally zero at a retained point outside
both real caps: left contribution is higher zero, right factors through
the literal point complement. No H₂ vanishing of the cap union is used. -/
theorem ct08_native_cover_sum_locally_zero (p : Y) (avoid : p ∉ B) :
    HomologicalComplex.homologyMap (S).g 2 ≫
      (ct08SigmaRationalSmallComparison x d G 2).hom ≫ absoluteRestriction Y 2 {p} = 0 := by
  let H := HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) 2
  have e : (ct08SigmaRationalSmallComparison x d G 2).hom = H.map (nativeCt08SmallInc x d G) := by
    apply smallSingularHomologyIso_hom
  let l := qPush (TopCat.ofHom (ContinuousMap.subtypeVal A))
  let r := qPush (TopCat.ofHom (ContinuousMap.subtypeVal B))
  let ar : originalSurfacePortion x d G ≃ₜ A := (retainedInDivisor_open x d G).isEmbedding.toHomeomorph
  let er := ar.toHomotopyEquiv.symm
  let f := SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom er.toFun)) coeff 2
  letI : IsIso f := absoluteSupportEquiv er 2
  have hz : IsZero (H.obj (ct08QChain A)) := (actual_CT08_retained_higher_HQ_isZero x d G 2 (by decide)).of_iso (asIso f)
  have zl : H.map l = 0 := hz.eq_of_src _ _
  have zr : H.map r ≫ absoluteRestriction Y 2 {p} = 0 :=
    ct08_absolute_push_point_zero 2 p (ContinuousMap.subtypeVal B)
      (fun b e => avoid (e ▸ b.property))
  rw [e,←Category.assoc]
  change (H.map ((S).g) ≫ H.map (nativeCt08SmallInc x d G)) ≫ _ = _
  rw [←H.map_comp,ct08_native_cover_sum_to_actual_ambient]
  change H.map (biprod.desc l r) ≫ _ = _
  have zsum : biprod.desc (H.map l) (H.map r) ≫ absoluteRestriction Y 2 {p} = 0 := by
    apply biprod.hom_ext'
    · rw [biprod.inl_desc_assoc,zl,zero_comp,comp_zero]
    · rw [biprod.inr_desc_assoc,zr,comp_zero]
  rw [←biprod.mapBiprod_hom_desc H,Category.assoc,zsum,comp_zero]

/-- The very same fixed original positive class has nonzero native MV
connecting value if its true local restriction at this retained seed is nonzero. -/
theorem ct08_native_connecting_detects_original_local_class
    (p : Y) (avoid : p ∉ B) (w : PD06.AbsoluteH Y 2)
    (localNonzero : (absoluteRestriction Y 2 {p}).hom w ≠ 0) :
    (ct08SigmaActualRationalConnecting x d G).hom w ≠ 0 := by
  intro deltaZero
  let E := ct08ActualSigmaRationalShortExact x d G
  let e := ct08SigmaRationalSmallComparison x d G 2
  let z := e.inv.hom w
  have hz : (E.δ 2 1 rfl).hom z = 0 := deltaZero
  obtain ⟨v,dv⟩ := (ShortComplex.moduleCat_exact_iff _).mp (E.homology_exact₃ 2 1 rfl) z hz
  have h := ConcreteCategory.congr_hom (ct08_native_cover_sum_locally_zero x d G p avoid) v
  change (absoluteRestriction Y 2 {p}).hom
    (e.hom.hom ((HomologicalComplex.homologyMap (S).g 2).hom v)) = 0 at h
  rw [dv,show e.hom.hom z = w from ConcreteCategory.congr_hom e.inv_hom_id w] at h
  exact localNonzero h

theorem ct08_exists_actual_nonzero_normalized_connecting (n : ℕ) (setup : ASDSetup.Raw.{u} d.disk n x.omega) :
    ∃ w : PD06.AbsoluteH (OriginalSigma x d setup.completion) 2,
      (ct08SigmaActualRationalConnecting x d setup.completion).hom w ≠ 0 := by
  let g := setup.completion
  obtain ⟨p,_,hi,ho⟩ := ct08_exists_original_interior_seed x d g
  let q := actual_CT08_whole_original_source_to_Sigma x d g p
  obtain ⟨w,det⟩ := ct08_actual_Sigma_positive_absolute_H2_detected_at x d n setup q
  exact ⟨w,ct08_native_connecting_detects_original_local_class x d g q (fun h => h.elim hi ho) w det⟩

#print axioms ct08_native_cover_sum_locally_zero
#print axioms ct08_native_connecting_detects_original_local_class
#print axioms ct08_exists_actual_nonzero_normalized_connecting
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
