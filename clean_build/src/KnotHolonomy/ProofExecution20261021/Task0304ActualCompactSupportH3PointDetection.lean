import KnotHolonomy.ProofExecution20261021.Task0304ActualCompactLocalZeroBallCover
import KnotHolonomy.ProofExecution20261021.Task0304ActualClosedSupportMVH4H3
import KnotHolonomy.ProofExecution20261021.Task0304ActualClosedSupportH4Zero
import Mathlib.Data.Finset.Insert
import Mathlib.Topology.Basic

/-! Actual compact support H3 point detection in the original ULiftu E3 model.
ONE canonical M706 point-restriction family is selected before all z. Closed
intersection H4zero and M695 actual joint-kernel exactness supply finite gluing
uniqueness. Source only until Root gate/registration and actual parent artifact.
No Wclass existence, orientation or fixed Gauss statement is asserted. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicTopology

namespace M754RestrictionInternal

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev LiftedSpace : Type u := ULift.{u} E3
private abbrev coefficient : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
private abbrev subsetInclusion (U : Set LiftedSpace.{u}) : TopCat.of ↥U ⟶ TopCat.of LiftedSpace.{u} :=
  KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSubsetInclusion
    LiftedSpace.{u} U
private abbrev supportPair (S : Set LiftedSpace.{u}) : SSetPair.{u} :=
  KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair
    LiftedSpace.{u} Sᶜ
private abbrev supportChain (S : Set LiftedSpace.{u}) := (supportPair S).chainComplex coefficient.{u}
private abbrev supportPi (S : Set LiftedSpace.{u}) :
    (TopCat.toSSet.obj (TopCat.of LiftedSpace.{u})).chainComplex coefficient.{u} ⟶ supportChain S :=
  (supportPair S).chainComplexπ coefficient.{u}

/-- Literal continuous inclusion Bᶜ → Aᶜ induced by A ⊆ B. -/
private def complementInclusion (A B : Set LiftedSpace.{u}) (hAB : A ⊆ B) :
    TopCat.of ↥(Bᶜ : Set LiftedSpace.{u}) ⟶ TopCat.of ↥(Aᶜ : Set LiftedSpace.{u}) :=
  TopCat.ofHom
    ⟨fun x => ⟨x.val, fun hxA => x.property (hAB hxA)⟩,
      continuous_subtype_val.subtype_mk
        (fun x : ↥(Bᶜ : Set LiftedSpace.{u}) =>
          show (x : LiftedSpace.{u}) ∈ Aᶜ from fun hxA => x.property (hAB hxA))⟩

private theorem complementInclusion_square (A B : Set LiftedSpace.{u}) (hAB : A ⊆ B) :
    complementInclusion A B hAB ≫ subsetInclusion Aᶜ = subsetInclusion Bᶜ := by
  ext x
  rfl

/-- Actual pair morphism: left is Bᶜ → Aᶜ, right is the identity of singular X. -/
private def pairRestriction (A B : Set LiftedSpace.{u}) (hAB : A ⊆ B) :
    supportPair B ⟶ supportPair A :=
  SSetPair.homMk (TopCat.toSSet.map (complementInclusion A B hAB)) (𝟙 _) (by
    change TopCat.toSSet.map (complementInclusion A B hAB) ≫
        TopCat.toSSet.map (subsetInclusion Aᶜ) = TopCat.toSSet.map (subsetInclusion Bᶜ) ≫ 𝟙 _
    simpa only [Functor.map_comp, Category.comp_id] using
      congrArg (fun f => TopCat.toSSet.map f) (complementInclusion_square A B hAB))

/-- Canonical relative chain map, with no cokernel-lift/provider input. -/
private abbrev supportRestriction {A B : Set LiftedSpace.{u}} (hAB : A ⊆ B) :
    supportChain B ⟶ supportChain A :=
  SSetPair.chainComplexMap (pairRestriction A B hAB) coefficient.{u}

/-- Canonical cokernel projection is epi, without extra geometric hypotheses. -/
private theorem supportPi_epi (S : Set LiftedSpace.{u}) : Epi (supportPi S) := by
  exact inferInstanceAs (Epi ((supportPair S).chainComplexπ coefficient.{u}))

/-- Literal projection normalization of the actual restriction. -/
private theorem supportRestriction_π {A B : Set LiftedSpace.{u}} (hAB : A ⊆ B) :
    supportPi B ≫ supportRestriction hAB = supportPi A := by
  have h := (((SSetPair.chainComplexFunctorπ (ModuleCat.{u} ℚ)).app coefficient.{u}).naturality
    (pairRestriction A B hAB))
  change SSet.chainComplexMap (𝟙 (TopCat.toSSet.obj (TopCat.of LiftedSpace.{u}))) coefficient.{u} ≫
      supportPi A = supportPi B ≫ supportRestriction hAB at h
  have hid : SSet.chainComplexMap (𝟙 (TopCat.toSSet.obj (TopCat.of LiftedSpace.{u}))) coefficient.{u} =
      𝟙 ((TopCat.toSSet.obj (TopCat.of LiftedSpace.{u})).chainComplex coefficient.{u}) :=
    (((SSet.chainComplexFunctor (ModuleCat.{u} ℚ)).obj coefficient.{u}).map_id
      (TopCat.toSSet.obj (TopCat.of LiftedSpace.{u})))
  rw [hid, Category.id_comp] at h
  exact h.symm

/-- Epi cancellation gives the unique relative map with the literal normalization. -/
private theorem supportRestriction_unique {A B : Set LiftedSpace.{u}} (hAB : A ⊆ B)
    (r : supportChain B ⟶ supportChain A) (hr : supportPi B ≫ r = supportPi A) :
    r = supportRestriction hAB := by
  haveI : Epi (supportPi B) := supportPi_epi B
  apply (cancel_epi (supportPi B)).mp
  exact hr.trans (supportRestriction_π hAB).symm

private theorem supportRestriction_id (A : Set LiftedSpace.{u}) :
    supportRestriction ((fun _ hx => hx) : A ⊆ A) = 𝟙 (supportChain A) := by
  exact (supportRestriction_unique ((fun _ hx => hx) : A ⊆ A) (𝟙 (supportChain A))
    (Category.comp_id (supportPi A))).symm

private theorem supportRestriction_comp {A B C : Set LiftedSpace.{u}} (hAB : A ⊆ B) (hBC : B ⊆ C) :
    supportRestriction hBC ≫ supportRestriction hAB =
      supportRestriction (hAB.trans hBC) := by
  apply supportRestriction_unique (hAB.trans hBC)
  rw [← Category.assoc, supportRestriction_π, supportRestriction_π]

end M754RestrictionInternal

namespace M754EmptySupport
open KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair

private theorem actual_empty_support_h3_isZero
    (X : Type u) [TopologicalSpace X] :
    IsZero (((actualSingularPair X ((∅ : Set X)ᶜ)).chainComplex
      (ModuleCat.of ℚ (ULift.{u} ℚ))).homology 3) := by
  have hempty : ((∅ : Set X)ᶜ) = Set.univ := by
    ext x
    simp
  rw [hempty]
  let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
  let P : SSetPair.{u} := actualSingularPair X Set.univ
  let e : TopCat.of ↥(Set.univ : Set X) ≅ TopCat.of X :=
    { hom := actualSubsetInclusion X Set.univ
      inv := TopCat.ofHom
        ⟨fun x => ⟨x, Set.mem_univ x⟩,
          continuous_id.subtype_mk (fun x => Set.mem_univ x)⟩
      hom_inv_id := by
        ext x
        rfl
      inv_hom_id := by
        ext x
        rfl }
  haveI : IsIso (actualSubsetInclusion X Set.univ) := by
    change IsIso e.hom
    exact e.isIso_hom
  haveI : IsIso P.hom := by
    change IsIso (TopCat.toSSet.map (actualSubsetInclusion X Set.univ))
    infer_instance
  have hK : IsZero (P.chainComplex R) :=
    SSetPair.isZero_chainComplex P R
  change IsZero ((P.chainComplex R).homology 3)
  apply (IsZero.iff_id_eq_zero _).mpr
  have hid : (𝟙 (P.chainComplex R)) = 0 :=
    (IsZero.iff_id_eq_zero _).mp hK
  have hh := congrArg
    (fun f : P.chainComplex R ⟶ P.chainComplex R =>
      HomologicalComplex.homologyMap f 3) hid
  simpa only [HomologicalComplex.homologyMap_id,
    HomologicalComplex.homologyMap_zero] using hh

end M754EmptySupport

namespace M754FiniteUnionInternal
universe v w

variable {X : Type u} {ι : Type w}

private theorem member_subset_finiteUnion
    (A : ι → Set X) (I : Finset ι) (i : ι) (hi : i ∈ I) :
    A i ⊆ ⋃ j ∈ I, A j := by
  intro x hx
  exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, hx⟩⟩

private theorem finiteUnion_empty (A : ι → Set X) :
    (⋃ i ∈ (∅ : Finset ι), A i) = ∅ := by
  apply Set.ext
  intro x
  constructor
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨i, hix⟩
    rcases Set.mem_iUnion.mp hix with ⟨hi, _hx⟩
    exact False.elim (Finset.notMem_empty i hi)
  · intro hx
    exact False.elim hx

private theorem finiteUnion_insert
    (A : ι → Set X) [DecidableEq ι] (i : ι) (I : Finset ι) :
    (⋃ j ∈ insert i I, A j) = A i ∪ ⋃ j ∈ I, A j := by
  apply Set.ext
  intro x
  constructor
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨j, hjx⟩
    rcases Set.mem_iUnion.mp hjx with ⟨hj, hxj⟩
    rcases Finset.mem_insert.mp hj with hji | hjI
    · subst j
      exact Or.inl hxj
    · exact Or.inr (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hjI, hxj⟩⟩)
  · intro hx
    rcases hx with hxi | hxI
    · exact Set.mem_iUnion.mpr
        ⟨i, Set.mem_iUnion.mpr ⟨Finset.mem_insert_self i I, hxi⟩⟩
    · rcases Set.mem_iUnion.mp hxI with ⟨j, hjx⟩
      rcases Set.mem_iUnion.mp hjx with ⟨hjI, hxj⟩
      exact Set.mem_iUnion.mpr
        ⟨j, Set.mem_iUnion.mpr ⟨Finset.mem_insert_of_mem hjI, hxj⟩⟩

private theorem finite_closed_union_detects_zero
    [TopologicalSpace X]
    (H : Set X → Type v)
    [∀ A : Set X, AddCommGroup (H A)]
    [∀ A : Set X, Module ℚ (H A)]
    (res : ∀ {A B : Set X}, A ⊆ B → H B →ₗ[ℚ] H A)
    (hcomp : ∀ {A B C : Set X} (hAB : A ⊆ B) (hBC : B ⊆ C),
      (res hAB).comp (res hBC) = res (hAB.trans hBC))
    (hempty : ∀ z : H ∅, z = 0)
    (hjoint : ∀ A B : Set X, IsClosed A → IsClosed B →
      Function.Injective (fun z : H (A ∪ B) =>
        (res (show A ⊆ A ∪ B from fun _ hx => Or.inl hx) z,
         res (show B ⊆ A ∪ B from fun _ hx => Or.inr hx) z)))
    (A : ι → Set X) (I : Finset ι) :
    ∀ (_hclosed : ∀ i ∈ I, IsClosed (A i))
      (y : H (⋃ i ∈ I, A i)),
      (∀ (i : ι) (hi : i ∈ I),
        res (member_subset_finiteUnion A I i hi) y = 0) → y = 0 := by
  classical
  induction I using Finset.induction_on with
  | empty =>
      intro _hclosed y _hy
      have hzero : ∀ z : H (⋃ i ∈ (∅ : Finset ι), A i), z = 0 := by
        rw [finiteUnion_empty A]
        exact hempty
      exact hzero y
  | @insert i I hi ih =>
      intro hclosed y hy
      have hclosedI : ∀ j ∈ I, IsClosed (A j) := by
        intro j hj
        exact hclosed j (Finset.mem_insert_of_mem hj)
      have hclosedU : IsClosed (⋃ j ∈ I, A j) :=
        isClosed_biUnion_finset hclosedI
      have hL : A i ⊆ ⋃ j ∈ insert i I, A j :=
        member_subset_finiteUnion A (insert i I) i (Finset.mem_insert_self i I)
      have hR : (⋃ j ∈ I, A j) ⊆ ⋃ j ∈ insert i I, A j := by
        intro x hx
        rcases Set.mem_iUnion.mp hx with ⟨j, hjx⟩
        rcases Set.mem_iUnion.mp hjx with ⟨hj, hxj⟩
        exact member_subset_finiteUnion A (insert i I) j
          (Finset.mem_insert_of_mem hj) hxj
      have hyL : res hL y = 0 := by
        exact hy i (Finset.mem_insert_self i I)
      have hyR : res hR y = 0 := by
        apply ih hclosedI (res hR y)
        intro j hj
        calc
          res (member_subset_finiteUnion A I j hj) (res hR y) =
              res ((member_subset_finiteUnion A I j hj).trans hR) y := by
            have hc := hcomp (member_subset_finiteUnion A I j hj) hR
            have hcy := congrArg
              (fun T : H (⋃ j ∈ insert i I, A j) →ₗ[ℚ] H (A j) => T y) hc
            simpa only [LinearMap.comp_apply] using hcy
          _ = 0 := hy j (Finset.mem_insert_of_mem hj)
      have hdetect :
          ∀ (l : A i ⊆ ⋃ j ∈ insert i I, A j)
            (r : (⋃ j ∈ I, A j) ⊆ ⋃ j ∈ insert i I, A j)
            (z : H (⋃ j ∈ insert i I, A j)),
            res l z = 0 → res r z = 0 → z = 0 := by
        rw [finiteUnion_insert A i I]
        intro l r z hzL hzR
        apply hjoint (A i) (⋃ j ∈ I, A j)
          (hclosed i (Finset.mem_insert_self i I)) hclosedU
        change (res l z, res r z) =
          (res l (0 : H (A i ∪ ⋃ j ∈ I, A j)),
           res r (0 : H (A i ∪ ⋃ j ∈ I, A j)))
        simp only [hzL, hzR, map_zero]
      exact hdetect hL hR y hyL hyR

private theorem joint_injective_of_joint_zero
    [TopologicalSpace X]
    (H : Set X → Type v)
    [∀ A : Set X, AddCommGroup (H A)]
    [∀ A : Set X, Module ℚ (H A)]
    (res : ∀ {A B : Set X}, A ⊆ B → H B →ₗ[ℚ] H A)
    (hpair : ∀ A B : Set X, IsClosed A → IsClosed B →
      ∀ z : H (A ∪ B),
        res (show A ⊆ A ∪ B from fun _ hx => Or.inl hx) z = 0 →
        res (show B ⊆ A ∪ B from fun _ hx => Or.inr hx) z = 0 → z = 0) :
    ∀ A B : Set X, IsClosed A → IsClosed B →
      Function.Injective (fun z : H (A ∪ B) =>
        (res (show A ⊆ A ∪ B from fun _ hx => Or.inl hx) z,
         res (show B ⊆ A ∪ B from fun _ hx => Or.inr hx) z)) := by
  intro A B hA hB x y hxy
  apply sub_eq_zero.mp
  apply hpair A B hA hB (x - y)
  · simpa only [map_sub] using (sub_eq_zero.mpr (congrArg Prod.fst hxy))
  · simpa only [map_sub] using (sub_eq_zero.mpr (congrArg Prod.snd hxy))

private theorem finite_closed_cover_detection
    [TopologicalSpace X]
    (H : Set X → Type v)
    [∀ A : Set X, AddCommGroup (H A)]
    [∀ A : Set X, Module ℚ (H A)]
    (res : ∀ {A B : Set X}, A ⊆ B → H B →ₗ[ℚ] H A)
    (hcomp : ∀ {A B C : Set X} (hAB : A ⊆ B) (hBC : B ⊆ C),
      (res hAB).comp (res hBC) = res (hAB.trans hBC))
    (hempty : ∀ z : H ∅, z = 0)
    (hpair : ∀ A B : Set X, IsClosed A → IsClosed B →
      ∀ z : H (A ∪ B),
        res (show A ⊆ A ∪ B from fun _ hx => Or.inl hx) z = 0 →
        res (show B ⊆ A ∪ B from fun _ hx => Or.inr hx) z = 0 → z = 0)
    (A : ι → Set X) (I : Finset ι) (K : Set X)
    (hclosed : ∀ i ∈ I, IsClosed (A i))
    (hAK : ∀ i ∈ I, A i ⊆ K)
    (hcover : (⋃ i ∈ I, A i) = K)
    (z : H K) (hz : ∀ (i : ι) (hi : i ∈ I), res (hAK i hi) z = 0) : z = 0 := by
  subst K
  exact finite_closed_union_detects_zero H res hcomp hempty
    (joint_injective_of_joint_zero H res hpair) A I hclosed z (fun i hi => hz i hi)

private theorem actual_finite_cover_detection
    [TopologicalSpace X] [Fintype ι]
    (H : Set X → Type v)
    [∀ A : Set X, AddCommGroup (H A)]
    [∀ A : Set X, Module ℚ (H A)]
    (res : ∀ {A B : Set X}, A ⊆ B → H B →ₗ[ℚ] H A)
    (hcomp : ∀ {A B C : Set X} (hAB : A ⊆ B) (hBC : B ⊆ C),
      (res hAB).comp (res hBC) = res (hAB.trans hBC))
    (hempty : ∀ z : H ∅, z = 0)
    (hpair : ∀ A B : Set X, IsClosed A → IsClosed B →
      ∀ z : H (A ∪ B),
        res (show A ⊆ A ∪ B from fun _ hx => Or.inl hx) z = 0 →
        res (show B ⊆ A ∪ B from fun _ hx => Or.inr hx) z = 0 → z = 0)
    (A : ι → Set X) (K : Set X)
    (hclosed : ∀ i : ι, IsClosed (A i))
    (hAK : ∀ i : ι, A i ⊆ K)
    (hcover : (⋃ i : ι, A i) = K)
    (z : H K) (hz : ∀ i : ι, res (hAK i) z = 0) : z = 0 := by
  classical
  exact finite_closed_cover_detection H res hcomp hempty hpair A Finset.univ K
    (fun i _hi => hclosed i) (fun i _hi => hAK i)
    (by simpa only [Finset.mem_univ, Set.iUnion_true] using hcover)
    z (fun i _hi => hz i)

end M754FiniteUnionInternal

namespace M754DetectionInternal
open M754RestrictionInternal

private theorem isZero_element {M : ModuleCat.{u} ℚ}
    (h : IsZero M) (z : M) : z = 0 := by
  letI : Subsingleton M := ModuleCat.subsingleton_of_isZero h
  exact Subsingleton.elim z 0

private abbrev supportH3 (A : Set LiftedSpace.{u}) : ModuleCat.{u} ℚ :=
  (supportChain A).homology 3

private def restrictionH3 {A B : Set LiftedSpace.{u}} (h : A ⊆ B) :
    supportH3 B →ₗ[ℚ] supportH3 A :=
  (HomologicalComplex.homologyMap (supportRestriction h) 3).hom

private theorem restrictionH3_comp {A B D : Set LiftedSpace.{u}}
    (hAB : A ⊆ B) (hBD : B ⊆ D) :
    (restrictionH3 hAB).comp (restrictionH3 hBD) =
      restrictionH3 (hAB.trans hBD) := by
  have h := congrArg
    (fun f : supportChain D ⟶ supportChain A =>
      (HomologicalComplex.homologyMap f 3).hom)
    (supportRestriction_comp hAB hBD)
  simpa only [restrictionH3, HomologicalComplex.homologyMap_comp,
    ModuleCat.hom_comp] using h

private theorem restrictionH3_id (A : Set LiftedSpace.{u}) :
    restrictionH3 ((fun _ hx => hx) : A ⊆ A) = LinearMap.id := by
  simp only [restrictionH3, supportRestriction_id,
    HomologicalComplex.homologyMap_id, ModuleCat.hom_id]

/-- The actual M695 joint kernel is zero because SAME closed intersection has
actual relative H4 zero, internally supplied by M752. -/
private theorem actual_union_joint_detection
    (A B : Set LiftedSpace.{u}) (hA : IsClosed A) (hB : IsClosed B)
    (z : supportH3 (A ∪ B))
    (hzA : restrictionH3 Set.subset_union_left z = 0)
    (hzB : restrictionH3 Set.subset_union_right z = 0) : z = 0 := by
  have hMV :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualClosedSupportMVH4H3.actual_closed_support_mv_h4_h3_exact.{u}
  dsimp only at hMV
  obtain ⟨rA, rB, sA, sB, hrA, hrB, _hsA, _hsB, _hcomm, _hglue,
    delta, hkernel, _htail⟩ := hMV LiftedSpace A B hA hB
  have hRA : rA = supportRestriction (Set.subset_union_left : A ⊆ A ∪ B) :=
    supportRestriction_unique (Set.subset_union_left : A ⊆ A ∪ B) rA hrA
  have hRB : rB = supportRestriction (Set.subset_union_right : B ⊆ A ∪ B) :=
    supportRestriction_unique (Set.subset_union_right : B ⊆ A ∪ B) rB hrB
  have hza : (HomologicalComplex.homologyMap rA 3).hom z = 0 := by
    simpa only [hRA, restrictionH3] using hzA
  have hzb : (HomologicalComplex.homologyMap rB 3).hom z = 0 := by
    simpa only [hRB, restrictionH3] using hzB
  obtain ⟨v, hv⟩ := (hkernel z).mp ⟨hza, hzb⟩
  have hZero :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualClosedSupportH4Zero.actual_closed_support_h4_zero.{u}
  dsimp only at hZero
  have hv0 : v = 0 := isZero_element (hZero (A ∩ B) (hA.inter hB)) v
  rw [hv0, map_zero] at hv
  exact hv.symm

end M754DetectionInternal

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualCompactSupportH3PointDetection
open M754RestrictionInternal M754DetectionInternal

theorem actual_compact_support_h3_point_detection :
let E := EuclideanSpace ℝ (Fin 3)
let X : Type u := ULift.{u} E
let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
∀ (K : Set X), IsCompact K →
  let PK :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair
      X Kᶜ
  ∃ rPoint : (x : ↥K) →
      PK.chainComplex (C := ModuleCat.{u} ℚ) R ⟶
        (KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair
          X (Set.ofPred (fun p : X => p ≠ x.val))).chainComplex (C := ModuleCat.{u} ℚ) R,
    (∀ x : ↥K, PK.chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ rPoint x =
      (KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair
        X (Set.ofPred (fun p : X => p ≠ x.val))).chainComplexπ (C := ModuleCat.{u} ℚ) R) ∧
    ∀ z : (PK.chainComplex (C := ModuleCat.{u} ℚ) R).homology
        (C := ModuleCat.{u} ℚ) 3,
      (∀ x : ↥K, (HomologicalComplex.homologyMap (rPoint x) 3).hom z = 0) →
      z = 0 := by
  dsimp only
  intro K hK
  have hCover :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualCompactLocalZeroBallCover.actual_compact_local_zero_ball_cover.{u}
  dsimp only at hCover
  obtain ⟨rPoint, hrPoint, hLocalCover⟩ := hCover K hK
  refine ⟨rPoint, hrPoint, ?_⟩
  intro z hz
  obtain ⟨s, eps, _heps, hOpenCover, hBallClosed, rB, hrB, hzB⟩ :=
    hLocalCover z hz
  let A : ↥s → Set LiftedSpace := fun i =>
    K ∩ Set.ofPred (fun p : LiftedSpace =>
      dist p.down i.val.val.down ≤ eps i)
  have hA : ∀ i : ↥s, IsClosed (A i) := fun i =>
    hK.isClosed.inter (hBallClosed i)
  have hAK (i : ↥s) : A i ⊆ K := fun _ hx => hx.1
  have hAUnion : (⋃ i : ↥s, A i) = K := by
    apply Set.Subset.antisymm
    · intro p hp
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
      exact hi.1
    · intro p hp
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hOpenCover hp)
      change dist p.down i.val.val.down < eps i at hi
      refine Set.mem_iUnion.mpr ⟨i, hp, ?_⟩
      change dist p.down i.val.val.down ≤ eps i
      exact le_of_lt hi
  have hBi (i : ↥s) : rB i = supportRestriction (hAK i) :=
    supportRestriction_unique (hAK i) (rB i) (hrB i)
  have hzA (i : ↥s) : restrictionH3 (hAK i) z = 0 := by
    change (HomologicalComplex.homologyMap (supportRestriction (hAK i)) 3).hom z = 0
    rw [← hBi i]
    exact hzB i
  exact M754FiniteUnionInternal.actual_finite_cover_detection
    (fun T : Set LiftedSpace => ↥(supportH3 T))
    (fun {T U} h => restrictionH3 h)
    (fun {T U V} hTU hUV => restrictionH3_comp hTU hUV)
    (fun y => isZero_element
      (M754EmptySupport.actual_empty_support_h3_isZero LiftedSpace) y)
    (fun T U hT hU y hyT hyU => actual_union_joint_detection T U hT hU y hyT hyU)
    A K hA hAK hAUnion z hzA

end KnotHolonomy.ProofExecution20261021.Task0304ActualCompactSupportH3PointDetection
