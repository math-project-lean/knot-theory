import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import TauCeti.AlgebraicTopology.Singular.Reduced
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import KnotHolonomy.Geometry.SurfaceHomology
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits AlgebraicTopology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03.OriginalEulerRanks
open KnotHolonomy.Geometry.SurfaceHomology
local notation "Q" => rationalCoefficient

abbrev HFun (n : ℕ) := (singularHomologyFunctor (ModuleCat ℚ) n).obj Q
abbrev HC (X : Type) [TopologicalSpace X] (n : ℕ) := (HFun n).obj (TopCat.of X)
abbrev hmap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ) (f : C(X,Y)) :=
  (HFun n).map (TopCat.ofHom f)

private def h0AugmentationIso (X : TopCat) [PathConnectedSpace X] :
    (HFun 0).obj X ≅ Q := by
  let i : ZerothHomotopy X := ZerothHomotopy.mk (Classical.choice inferInstance)
  let k : (∐ fun _ : ZerothHomotopy X => Q) ≅ Q :=
    { hom := Sigma.desc fun _ => 𝟙 _
      inv := Sigma.ι (fun _ : ZerothHomotopy X => Q) i
      hom_inv_id := by
        apply Sigma.hom_ext
        intro j
        have e : j = i := Subsingleton.elim _ _
        subst j
        rw [←Category.assoc,Sigma.ι_comp_desc,Category.id_comp,Category.comp_id]
      inv_hom_id := Sigma.ι_comp_desc _ _ }
  exact (X.singularHomology₀Iso Q).trans k

private theorem h0_augmentation_section (X : TopCat) [PathConnectedSpace X] (x : X) :
    TauCeti.singularHomology₀Section Q x ≫ (h0AugmentationIso X).hom = 𝟙 _ := by
  change (TauCeti.singularHomology₀Section Q x ≫
    (X.singularHomology₀Iso Q).hom) ≫ (Sigma.desc (fun _ : ZerothHomotopy X => 𝟙 Q)) = 𝟙 Q
  rw [TauCeti.singularHomology₀Section_singularHomology₀Iso_hom, Sigma.ι_comp_desc]

theorem h0_map_connected_isIso {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] [PathConnectedSpace Y] (f : C(X,Y)) : IsIso (hmap 0 f) := by
  let i := h0AugmentationIso (TopCat.of X)
  let j := h0AugmentationIso (TopCat.of Y)
  let x : X := Classical.choice inferInstance
  let s := TauCeti.singularHomology₀Section (X:=TopCat.of X) Q x
  have a : s ≫ i.hom = 𝟙 _ := h0_augmentation_section (TopCat.of X) x
  have b : s ≫ hmap 0 f ≫ j.hom = 𝟙 _ := by
    rw [← Category.assoc,TauCeti.singularHomology₀Section_naturality]
    exact h0_augmentation_section (TopCat.of Y) (f x)
  have sa : s = i.inv := (cancel_mono i.hom).mp (a.trans i.inv_hom_id.symm)
  letI : Epi s := by rw [sa]; infer_instance
  have e : hmap 0 f ≫ j.hom = i.hom := (cancel_epi s).mp (b.trans a.symm)
  letI : IsIso (hmap 0 f ≫ j.hom) := by rw [e]; infer_instance
  exact IsIso.of_isIso_comp_right (hmap 0 f) j.hom

theorem h0_finrank_connected (X : Type) [TopologicalSpace X] [PathConnectedSpace X] :
    Module.finrank ℚ (HC X 0) = 1 :=
  (h0AugmentationIso (TopCat.of X)).toLinearEquiv.finrank_eq.trans rationalCoefficient_finrank

section
variable {X : TopCat} (U V : Set X)
abbrev mvF (n : ℕ) :=
  SSet.mayerVietorisToBiprod Q
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (t:=V) (s:=U)))))
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s:=U) (t:=V))))) n
abbrev mvG (n : ℕ) :=
  SSet.mayerVietorisFromBiprod Q
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V))) n

theorem mvF_fst (n : ℕ) :
    mvF U V n ≫ biprod.fst =
      hmap n (ContinuousMap.inclusion (Set.inter_subset_left (t:=V) (s:=U))) :=
  SSet.mayerVietorisToBiprod_fst Q _ _ n

theorem mvF_snd (n : ℕ) :
    mvF U V n ≫ biprod.snd =
      - hmap n (ContinuousMap.inclusion (Set.inter_subset_right (s:=U) (t:=V))) :=
  SSet.mayerVietorisToBiprod_snd Q _ _ n

private theorem mono_mvF_of_fst (n : ℕ)
    (h : Mono (hmap n (ContinuousMap.inclusion (Set.inter_subset_left (t:=V) (s:=U))))) :
    Mono (mvF U V n) := by
  letI := h
  exact mono_of_mono_fac (mvF_fst U V n)

theorem mono_mvF_of_snd (n : ℕ)
    (h : Mono (hmap n (ContinuousMap.inclusion (Set.inter_subset_right (s:=U) (t:=V))))) :
    Mono (mvF U V n) := by
  apply (ModuleCat.mono_iff_injective _).mpr
  intro a b e
  apply (ModuleCat.mono_iff_injective _).mp h
  have ha := ConcreteCategory.congr_hom (mvF_snd U V n) a
  have hb := ConcreteCategory.congr_hom (mvF_snd U V n) b
  let k : (HC U n ⊞ HC V n) ⟶ HC V n := biprod.snd
  change k.hom ((mvF U V n).hom a) =
    - (hmap n (ContinuousMap.inclusion (Set.inter_subset_right (s:=U) (t:=V)))).hom a at ha
  change k.hom ((mvF U V n).hom b) =
    - (hmap n (ContinuousMap.inclusion (Set.inter_subset_right (s:=U) (t:=V)))).hom b at hb
  exact neg_injective (ha.symm.trans ((congrArg k.hom e).trans hb))

variable {U V} (ho : IsOpen U) (hp : IsOpen V) (hu : U ∪ V = univ)
abbrev mvD (n m : ℕ) (e : m+1=n) := TopCat.mayerVietorisδ Q ho hp hu n m e

theorem mv_δ_zero_of_next_mono (n m : ℕ) (e : m+1=n) (h : Mono (mvF U V m)) :
    mvD ho hp hu n m e = 0 := by
  letI := h
  apply (cancel_mono (mvF U V m)).mp
  simpa only [zero_comp] using TopCat.mayerVietorisδ_toBiprod Q ho hp hu n m e

theorem mv_δ_mono_of_pieces_zero (n m : ℕ) (e : m+1=n)
    (zU : IsZero (HC U n)) (zV : IsZero (HC V n)) :
    Mono (mvD ho hp hu n m e) := by
  apply (TopCat.mayerVietoris_exact₃ Q ho hp hu n m e).mono_g
  apply biprod.hom_ext'
  · exact zU.eq_of_src _ _
  · exact zV.eq_of_src _ _

include ho hp hu

theorem mv_above_of_pieces_zero (n m : ℕ) (e : m+1=n)
    (zU : IsZero (HC U n)) (zV : IsZero (HC V n))
    (zW : IsZero (HC ↥(U ∩ V) m)) : IsZero ((HFun n).obj X) := by
  apply (TopCat.mayerVietoris_exact₃ Q ho hp hu n m e).isZero_X₂
  · apply biprod.hom_ext'
    · exact zU.eq_of_src _ _
    · exact zV.eq_of_src _ _
  · exact zW.eq_of_tgt _ _

theorem mv_g_epi_of_next_mono (n m : ℕ) (e : m+1=n) (h : Mono (mvF U V m)) :
    Epi (mvG U V n) :=
  (TopCat.mayerVietoris_exact₃ Q ho hp hu n m e).epi_f (mv_δ_zero_of_next_mono ho hp hu n m e h)

theorem mv_fill_disk_degree_two
    (zU : IsZero (HC U 2)) (zV : IsZero (HC V 2))
    (h : Mono (hmap 1 (ContinuousMap.inclusion (Set.inter_subset_left (t:=V) (s:=U))))) :
    IsZero ((HFun 2).obj X) := by
  apply (TopCat.mayerVietoris_exact₃ Q ho hp hu 2 1 rfl).isZero_X₂
  · apply biprod.hom_ext'
    · exact zU.eq_of_src _ _
    · exact zV.eq_of_src _ _
  · exact mv_δ_zero_of_next_mono ho hp hu 2 1 rfl (mono_mvF_of_fst U V 1 h)

theorem mv_fill_disk_degree_one
    (zV : IsZero (HC V 1))
    (h : Epi (hmap 1 (ContinuousMap.inclusion (Set.inter_subset_left (t:=V) (s:=U)))))
    (h0 : Mono (mvF U V 0)) : IsZero ((HFun 1).obj X) := by
  letI : Epi (mvF U V 1) := by
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro y
    let p : (HC U 1 ⊞ HC V 1) ⟶ HC U 1 := biprod.fst
    obtain ⟨a,ha⟩ := (ModuleCat.epi_iff_surjective _).mp h (p.hom y)
    refine ⟨a,?_⟩
    have f : biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr =
        𝟙 (HC U 1 ⊞ HC V 1) := biprod.total
    have s : (biprod.snd : (HC U 1 ⊞ HC V 1) ⟶ HC V 1) = 0 := zV.eq_of_tgt _ _
    simp only [s,zero_comp,add_zero] at f
    apply (ModuleCat.mono_iff_injective p).mp (mono_of_mono_fac f)
    exact (ConcreteCategory.congr_hom (mvF_fst U V 1) a).trans ha
  letI : Epi (mvG U V 1) := mv_g_epi_of_next_mono ho hp hu 1 0 rfl h0
  have g0 : mvG U V 1 = 0 :=
    (cancel_epi (mvF U V 1)).mp (by
      rw [comp_zero]
      exact SSet.mayerVietorisToBiprod_fromBiprod Q
        ((TopCat.commSq_ofHom_inter U V).map TopCat.toSSet) 1)
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (cancel_epi (mvG U V 1)).mp
  simp [g0]

end

#print axioms h0_map_connected_isIso
#print axioms h0_finrank_connected
#print axioms mono_mvF_of_snd
#print axioms mv_above_of_pieces_zero
#print axioms mv_δ_mono_of_pieces_zero
#print axioms mv_fill_disk_degree_two
#print axioms mv_fill_disk_degree_one
private theorem exact_range_ker {U V W : ModuleCat ℚ} {f : U ⟶ V}
    {g : V ⟶ W} (z : f ≫ g = 0) (h : (ShortComplex.mk f g z).Exact) :
    LinearMap.range f.hom = LinearMap.ker g.hom := by
  ext v
  constructor
  · rintro ⟨u,rfl⟩
    exact ConcreteCategory.congr_hom z u
  · exact (ShortComplex.moduleCat_exact_iff _).mp h v

theorem finite_rank_upper_of_mono {A B : ModuleCat ℚ} (f : A ⟶ B) (h : Mono f)
    (hb : Module.finrank ℚ B = 1) : Module.finrank ℚ A ≤ 1 := by
  letI : Module.Finite ℚ B := Module.finite_of_finrank_pos (by rw [hb]; decide)
  rw [← hb]
  exact LinearMap.finrank_le_finrank_of_injective ((ModuleCat.mono_iff_injective f).mp h)

theorem actual_euler_of_rank_nullity {M V W N : ModuleCat ℚ} (a : M ⟶ V) (f : V ⟶ W)
    (b : W ⟶ N) (za : a ≫ f = 0) (zb : f ≫ b = 0)
    (hV : (ShortComplex.mk a f za).Exact) (hW : (ShortComplex.mk f b zb).Exact)
    (ia : Mono a) (eb : Epi b)
    (v : Module.finrank ℚ V = 1) (w : Module.finrank ℚ W = 2) :
    (1:ℤ) - (Module.finrank ℚ N : ℤ) + (Module.finrank ℚ M : ℤ) = 0 := by
  letI : Module.Finite ℚ V := Module.finite_of_finrank_pos (by rw [v]; decide)
  letI : Module.Finite ℚ W := Module.finite_of_finrank_pos (by rw [w]; decide)
  have ha := (LinearEquiv.ofInjective a.hom ((ModuleCat.mono_iff_injective a).mp ia)).finrank_eq
  have ep : LinearMap.range b.hom = ⊤ := LinearMap.range_eq_top.mpr
    ((ModuleCat.epi_iff_surjective b).mp eb)
  have hf := LinearMap.finrank_range_add_finrank_ker f.hom
  have hb := LinearMap.finrank_range_add_finrank_ker b.hom
  rw [← exact_range_ker za hV,← ha,v] at hf
  rw [← exact_range_ker zb hW,ep,finrank_top,w] at hb
  omega

#print axioms finite_rank_upper_of_mono
#print axioms actual_euler_of_rank_nullity
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03.OriginalEulerRanks
