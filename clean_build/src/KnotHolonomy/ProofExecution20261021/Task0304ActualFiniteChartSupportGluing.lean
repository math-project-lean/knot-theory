import KnotHolonomy.ProofExecution20261021.Task0304ActualChartCompactPointDetection
import KnotHolonomy.ProofExecution20261021.Task0304ActualClosedSupportMVH4H3

/-! Source-only actual finite chart-ball support gluing.
ONE normalized restriction family is selected before all local classes.
No original W0 cover, germ family or relative fundamental class is supplied here. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

universe u
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair

namespace M790Internal

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev Y3 : Type u := ULift.{u} E3
private abbrev RQ : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
private abbrev SupportPair (X : Type u) [TopologicalSpace X] (S : Set X) : SSetPair.{u} :=
  actualSingularPair X Sᶜ
private abbrev SC (X : Type u) [TopologicalSpace X] (S : Set X) :
    ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  (SupportPair X S).chainComplex (C := ModuleCat.{u} ℚ) RQ.{u}
private abbrev H3 (X : Type u) [TopologicalSpace X] (S : Set X) : ModuleCat.{u} ℚ :=
  (SC X S).homology (C := ModuleCat.{u} ℚ) 3
private abbrev RestrictionFamily (X : Type u) [TopologicalSpace X] :=
  ∀ A B : Set X, A ⊆ B → (SC X B ⟶ SC X A)
private abbrev Normalized {X : Type u} [TopologicalSpace X] (r : RestrictionFamily X) :=
  ∀ (A B : Set X) (h : A ⊆ B),
    (SupportPair X B).chainComplexπ (C := ModuleCat.{u} ℚ) RQ.{u} ≫ r A B h =
      (SupportPair X A).chainComplexπ (C := ModuleCat.{u} ℚ) RQ.{u}
private def res3 {X : Type u} [TopologicalSpace X] (r : RestrictionFamily X)
    {A B : Set X} (h : A ⊆ B) : H3 X B →ₗ[ℚ] H3 X A :=
  (HomologicalComplex.homologyMap (r A B h) 3).hom

/- The next two private bodies are the bounded AUTHOR contribution of
 m489_subtype_api_shapes; no independent review credit is asserted. -/
private theorem supportRestriction_eq_of_pi
    (X : Type u) [TopologicalSpace X] (A B : Set X)
    (f g : SC X B ⟶ SC X A)
    (hf : (SupportPair X B).chainComplexπ (C := ModuleCat.{u} ℚ) RQ.{u} ≫ f =
      (SupportPair X A).chainComplexπ (C := ModuleCat.{u} ℚ) RQ.{u})
    (hg : (SupportPair X B).chainComplexπ (C := ModuleCat.{u} ℚ) RQ.{u} ≫ g =
      (SupportPair X A).chainComplexπ (C := ModuleCat.{u} ℚ) RQ.{u}) : f = g := by
  apply (cancel_epi ((SupportPair X B).chainComplexπ
    (C := ModuleCat.{u} ℚ) RQ.{u})).1
  exact hf.trans hg.symm

private theorem binary_glue_same_restrictions
    (X : Type u) [TopologicalSpace X] [T2Space X]
    (r : RestrictionFamily X) (hr : Normalized r)
    (A B : Set X) (hA : IsCompact A) (hB : IsCompact B)
    (aA : H3 X A) (aB : H3 X B)
    (hcompat :
      res3 r (A := A ∩ B) (B := A) Set.inter_subset_left aA =
        res3 r (A := A ∩ B) (B := B) Set.inter_subset_right aB) :
    ∃ a : H3 X (A ∪ B),
      res3 r (A := A) (B := A ∪ B) Set.subset_union_left a = aA ∧
        res3 r (A := B) (B := A ∪ B) Set.subset_union_right a = aB := by
  have hMV :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualClosedSupportMVH4H3.actual_closed_support_mv_h4_h3_exact.{u}
      X A B hA.isClosed hB.isClosed
  rcases hMV with
    ⟨rA', rB', sA', sB', hrA', hrB', hsA', hsB', _hSquare, hGlue, _tail⟩
  have eRA : rA' = r A (A ∪ B) Set.subset_union_left :=
    supportRestriction_eq_of_pi X A (A ∪ B) rA'
      (r A (A ∪ B) Set.subset_union_left) hrA'
      (hr A (A ∪ B) Set.subset_union_left)
  have eRB : rB' = r B (A ∪ B) Set.subset_union_right :=
    supportRestriction_eq_of_pi X B (A ∪ B) rB'
      (r B (A ∪ B) Set.subset_union_right) hrB'
      (hr B (A ∪ B) Set.subset_union_right)
  have eSA : sA' = r (A ∩ B) A Set.inter_subset_left :=
    supportRestriction_eq_of_pi X (A ∩ B) A sA'
      (r (A ∩ B) A Set.inter_subset_left) hsA'
      (hr (A ∩ B) A Set.inter_subset_left)
  have eSB : sB' = r (A ∩ B) B Set.inter_subset_right :=
    supportRestriction_eq_of_pi X (A ∩ B) B sB'
      (r (A ∩ B) B Set.inter_subset_right) hsB'
      (hr (A ∩ B) B Set.inter_subset_right)
  have hcompat' : (HomologicalComplex.homologyMap sA' 3).hom aA =
      (HomologicalComplex.homologyMap sB' 3).hom aB := by
    rw [eSA, eSB]
    exact hcompat
  obtain ⟨a, haA, haB⟩ := hGlue aA aB hcompat'
  refine ⟨a, ?_, ?_⟩
  · change (HomologicalComplex.homologyMap
      (r A (A ∪ B) Set.subset_union_left) 3).hom a = aA
    rw [← eRA]
    exact haA
  · change (HomologicalComplex.homologyMap
      (r B (A ∪ B) Set.subset_union_right) 3).hom a = aB
    rw [← eRB]
    exact haB


private theorem restriction_comp
    (X : Type u) [TopologicalSpace X] (r : RestrictionFamily X) (hr : Normalized r)
    {A B D : Set X} (hAB : A ⊆ B) (hBD : B ⊆ D) :
    r B D hBD ≫ r A B hAB = r A D (hAB.trans hBD) := by
  apply supportRestriction_eq_of_pi X A D
  · rw [← Category.assoc, hr B D hBD, hr A B hAB]
  · exact hr A D (hAB.trans hBD)

private theorem res3_comp
    (X : Type u) [TopologicalSpace X] (r : RestrictionFamily X) (hr : Normalized r)
    {A B D : Set X} (hAB : A ⊆ B) (hBD : B ⊆ D) (z : H3 X D) :
    res3 r hAB (res3 r hBD z) = res3 r (hAB.trans hBD) z := by
  have h := congrArg
    (fun f : SC X D ⟶ SC X A => (HomologicalComplex.homologyMap f 3).hom z)
    (restriction_comp X r hr hAB hBD)
  simpa only [res3, HomologicalComplex.homologyMap_comp,
    ModuleCat.hom_comp, LinearMap.comp_apply] using h

private theorem point_detection_eq
    (X : Type u) [TopologicalSpace X] (r : RestrictionFamily X) (T : Set X)
    (hDetect : ∀ z : H3 X T,
      (∀ x : ↥T, res3 r (Set.singleton_subset_iff.mpr x.prop) z = 0) → z = 0)
    (z w : H3 X T)
    (hPoint : ∀ (x : X) (hx : x ∈ T),
      res3 r (Set.singleton_subset_iff.mpr hx) z =
        res3 r (Set.singleton_subset_iff.mpr hx) w) : z = w := by
  apply sub_eq_zero.mp
  apply hDetect
  intro x
  rw [map_sub, hPoint x.val x.prop, sub_self]

/- Pure finite-set proof shapes reused from the existing M759 source,
 now on arbitrary X; no E3 homology conclusion is relabelled. -/
private theorem member_subset_finiteUnion {X : Type u} {ι : Type*}
    (A : ι → Set X) (I : Finset ι) (i : ι) (hi : i ∈ I) :
    A i ⊆ ⋃ j ∈ I, A j := by
  intro x hx
  exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, hx⟩⟩

private theorem finiteUnion_empty {X : Type u} {ι : Type*}
    (A : ι → Set X) :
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

private theorem finiteUnion_insert {X : Type u} {ι : Type*}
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

private theorem finiteUnion_univ {X : Type u} {ι : Type*} [Fintype ι]
    (A : ι → Set X) :
    (⋃ i ∈ (Finset.univ : Finset ι), A i) = ⋃ i, A i := by
  apply Set.ext
  intro x
  constructor
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨i, hix⟩
    rcases Set.mem_iUnion.mp hix with ⟨_hi, hxi⟩
    exact Set.mem_iUnion.mpr ⟨i, hxi⟩
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨Finset.mem_univ i, hxi⟩⟩

/-- The detection premise is internal and supplied below by the actual M773
n=1 theorem on each compact T inside the newly added chart piece. -/
private theorem finite_pointwise_gluing
    (X : Type u) [TopologicalSpace X] [T2Space X]
    (r : RestrictionFamily X) (hr : Normalized r) {ι : Type*}
    (A : ι → Set X) (hA : ∀ i, IsCompact (A i))
    (hSubsetDetect : ∀ (i : ι) (T : Set X), IsCompact T → T ⊆ A i →
      ∀ z : H3 X T,
        (∀ x : ↥T, res3 r (Set.singleton_subset_iff.mpr x.prop) z = 0) → z = 0)
    (localClass : (i : ι) → H3 X (A i))
    (hCompat : ∀ (i j : ι) (x : X) (hxi : x ∈ A i) (hxj : x ∈ A j),
      res3 r (Set.singleton_subset_iff.mpr hxi) (localClass i) =
        res3 r (Set.singleton_subset_iff.mpr hxj) (localClass j))
    (I : Finset ι) :
    ∃ globalClass : H3 X (⋃ i ∈ I, A i),
      ∀ (i : ι) (hi : i ∈ I) (hSub : A i ⊆ ⋃ j ∈ I, A j),
        res3 r hSub globalClass = localClass i := by
  classical
  induction I using Finset.induction_on with
  | empty =>
      rw [finiteUnion_empty]
      refine ⟨0, ?_⟩
      intro i hi _hSub
      exact False.elim (Finset.notMem_empty i hi)
  | @insert a I _ha hInd =>
      rw [finiteUnion_insert]
      obtain ⟨oldClass, hOld⟩ := hInd
      let U : Set X := ⋃ i ∈ I, A i
      have hU : IsCompact U :=
        Finset.isCompact_biUnion I (fun i _hi => hA i)
      have hInter : IsCompact (A a ∩ U) := (hA a).inter_right hU.isClosed
      have hAgreement :
          res3 r (Set.inter_subset_left : A a ∩ U ⊆ A a) (localClass a) =
            res3 r (Set.inter_subset_right : A a ∩ U ⊆ U) oldClass := by
        apply point_detection_eq X r (A a ∩ U)
          (hSubsetDetect a (A a ∩ U) hInter Set.inter_subset_left)
        intro x hx
        rcases Set.mem_iUnion.mp hx.2 with ⟨j, hjx⟩
        rcases Set.mem_iUnion.mp hjx with ⟨hjI, hxj⟩
        let hT : ({x} : Set X) ⊆ A a ∩ U :=
          Set.singleton_subset_iff.mpr hx
        let hAa : ({x} : Set X) ⊆ A a :=
          Set.singleton_subset_iff.mpr hx.1
        let hAj : ({x} : Set X) ⊆ A j :=
          Set.singleton_subset_iff.mpr hxj
        let hAjU : A j ⊆ U := member_subset_finiteUnion A I j hjI
        let hxU : ({x} : Set X) ⊆ U :=
          Set.singleton_subset_iff.mpr hx.2
        have hOldj : res3 r hAjU oldClass = localClass j := hOld j hjI hAjU
        calc
          res3 r hT
              (res3 r (Set.inter_subset_left : A a ∩ U ⊆ A a) (localClass a)) =
              res3 r hAa (localClass a) :=
            res3_comp X r hr hT Set.inter_subset_left (localClass a)
          _ = res3 r hAj (localClass j) := hCompat a j x hx.1 hxj
          _ = res3 r hAj (res3 r hAjU oldClass) :=
            congrArg (fun z => res3 r hAj z) hOldj.symm
          _ = res3 r hxU oldClass :=
            res3_comp X r hr hAj hAjU oldClass
          _ = res3 r hT
              (res3 r (Set.inter_subset_right : A a ∩ U ⊆ U) oldClass) :=
            (res3_comp X r hr hT Set.inter_subset_right oldClass).symm
      obtain ⟨newClass, hNewA, hNewU⟩ :=
        binary_glue_same_restrictions X r hr (A a) U (hA a) hU (localClass a) oldClass hAgreement
      refine ⟨newClass, ?_⟩
      intro i hi hSub
      rcases Finset.mem_insert.mp hi with hia | hiI
      · subst i
        exact hNewA
      · let hAiU : A i ⊆ U := member_subset_finiteUnion A I i hiI
        calc
          res3 r hSub newClass =
              res3 r hAiU
                (res3 r (Set.subset_union_right : U ⊆ A a ∪ U) newClass) :=
            (res3_comp X r hr hAiU Set.subset_union_right newClass).symm
          _ = res3 r hAiU oldClass :=
            congrArg (fun z => res3 r hAiU z) hNewU
          _ = localClass i := hOld i hiI hAiU

end M790Internal

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualFiniteChartSupportGluing
open M790Internal

/-- Actual finite compact chart-ball gluing from pointwise-compatible local H3 classes. -/
theorem actual_finite_chart_support_gluing :
  let E := EuclideanSpace ℝ (Fin 3)
  let Y : Type u := ULift.{u} E
  let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
  ∀ (X : Type u) [TopologicalSpace X] [T2Space X],
  let P : Set X → SSetPair.{u} := fun S =>
    KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair X (Sᶜ)
  let H : Set X → ModuleCat.{u} ℚ := fun S =>
    ((P S).chainComplex (C := ModuleCat.{u} ℚ) R).homology (C := ModuleCat.{u} ℚ) 3
  ∃ r : ∀ (A B : Set X), A ⊆ B →
      ((P B).chainComplex (C := ModuleCat.{u} ℚ) R ⟶
        (P A).chainComplex (C := ModuleCat.{u} ℚ) R),
    (∀ (A B : Set X) (hAB : A ⊆ B),
      (P B).chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ r A B hAB =
        (P A).chainComplexπ (C := ModuleCat.{u} ℚ) R) ∧
    let res : {A B : Set X} → A ⊆ B → H B →ₗ[ℚ] H A :=
      fun {A B} hAB => (HomologicalComplex.homologyMap (r A B hAB) 3).hom
    ∀ (n : ℕ) (K : Fin n → Set X)
      (e : Fin n → OpenPartialHomeomorph X Y) (c : Fin n → E) (rad : Fin n → ℝ),
      (∀ i, IsCompact (K i)) →
      (∀ i, K i ⊆ (e i).source) →
      (∀ i, 0 < rad i) →
      (∀ i, (e i) '' K i ⊆ (ULift.down : Y → E) ⁻¹' Metric.ball (c i) (rad i)) →
      (∀ i, (ULift.down : Y → E) ⁻¹' Metric.ball (c i) (rad i) ⊆ (e i).target) →
      ∀ localClass : (i : Fin n) → H (K i),
        (∀ (i j : Fin n) (x : X) (hxi : x ∈ K i) (hxj : x ∈ K j),
          res (Set.singleton_subset_iff.mpr hxi) (localClass i) =
            res (Set.singleton_subset_iff.mpr hxj) (localClass j)) →
        ∃ globalClass : H (⋃ i, K i),
          ∀ i : Fin n, res (Set.subset_iUnion K i) globalClass = localClass i := by
  classical
  dsimp only
  intro X instTop instT2
  obtain ⟨r, hr, hDetect⟩ :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualChartCompactPointDetection.actual_chart_compact_point_detection.{u}
      X
  refine ⟨r, hr, ?_⟩
  intro n K e c rad hK hKS hrad hImage hBall
  have hSubsetDetect : ∀ (i : Fin n) (T : Set X), IsCompact T → T ⊆ K i →
      ∀ z : H3 X T,
        (∀ x : ↥T, res3 r (Set.singleton_subset_iff.mpr x.prop) z = 0) → z = 0 := by
    intro i T hT hTK
    have hOne := hDetect 1
      (fun _ : Fin 1 => T) (fun _ : Fin 1 => e i)
      (fun _ : Fin 1 => c i) (fun _ : Fin 1 => rad i)
      (fun _ => hT) (fun _ => hTK.trans (hKS i))
      (fun _ => hrad i)
      (fun _ => (Set.image_mono hTK).trans (hImage i))
      (fun _ => hBall i)
    change ∀ z : H3 X (⋃ _ : Fin 1, T),
      (∀ x : ↥(⋃ _ : Fin 1, T),
        res3 r (Set.singleton_subset_iff.mpr x.prop) z = 0) → z = 0 at hOne
    have hSingleUnion : (⋃ _ : Fin 1, T) = T := by
      ext x
      constructor
      · intro hx
        obtain ⟨i, hix⟩ := Set.mem_iUnion.mp hx
        exact hix
      · intro hx
        exact Set.mem_iUnion.mpr ⟨(0 : Fin 1), hx⟩
    rw [hSingleUnion] at hOne
    exact hOne
  intro localClass hCompat
  change ∀ (i j : Fin n) (x : X) (hxi : x ∈ K i) (hxj : x ∈ K j),
    res3 r (Set.singleton_subset_iff.mpr hxi) (localClass i) =
      res3 r (Set.singleton_subset_iff.mpr hxj) (localClass j) at hCompat
  change ∃ globalClass : H3 X (⋃ i, K i),
    ∀ i : Fin n, res3 r (Set.subset_iUnion K i) globalClass = localClass i
  have hG := finite_pointwise_gluing X r hr K hK hSubsetDetect localClass hCompat
    (Finset.univ : Finset (Fin n))
  have hAll : ∃ globalClass : H3 X (⋃ i, K i),
      ∀ (i : Fin n) (_hi : i ∈ (Finset.univ : Finset (Fin n)))
        (hSub : K i ⊆ ⋃ j, K j), res3 r hSub globalClass = localClass i := by
    rw [finiteUnion_univ K] at hG
    exact hG
  obtain ⟨globalClass, hGlobal⟩ := hAll
  exact ⟨globalClass, fun i =>
    hGlobal i (Finset.mem_univ i) (Set.subset_iUnion K i)⟩

end KnotHolonomy.ProofExecution20261021.Task0304ActualFiniteChartSupportGluing
