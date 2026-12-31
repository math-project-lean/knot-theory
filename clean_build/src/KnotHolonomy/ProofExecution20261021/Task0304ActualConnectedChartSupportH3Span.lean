import KnotHolonomy.ProofExecution20261021.Task0304ActualChartCompactPointDetection
import KnotHolonomy.ProofExecution20261021.Task0304ActualPointSupportNeighborhoodH3
import Mathlib.Topology.LocallyConstant.Basic
import Batteries.Tactic.OpenPrivate

/-! Actual conditional H3 support span on a connected finite chart carrier.
Complete SOURCE ONLY draft; no native elaboration/kernel credit.
No η-existence, core-connectedness, or entire-boundary δ-epi conclusion. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair
open private M697LocalSupportContinuity.point_zero_shrinks_generic
  from KnotHolonomy.ProofExecution20261021.Task0304ActualPointSupportNeighborhoodH3

namespace M799LocalCoefficient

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
private def Normalized {X : Type u} [TopologicalSpace X] (r : RestrictionFamily X) : Prop :=
  ∀ (A B : Set X) (h : A ⊆ B),
    (SupportPair X B).chainComplexπ (C := ModuleCat.{u} ℚ) RQ.{u} ≫ r A B h =
      (SupportPair X A).chainComplexπ (C := ModuleCat.{u} ℚ) RQ.{u}
private def res3 {X : Type u} [TopologicalSpace X] (r : RestrictionFamily X)
    {A B : Set X} (h : A ⊆ B) : H3 X B →ₗ[ℚ] H3 X A :=
  (HomologicalComplex.homologyMap (r A B h) 3).hom

/-- The same canonical quotient-π uniqueness pattern as M773. -/
private theorem supportRestriction_eq_of_pi
    (X : Type u) [TopologicalSpace X] (S T : Set X)
    (f g : SC X T ⟶ SC X S)
    (hf : (SupportPair X T).chainComplexπ (C := ModuleCat.{u} ℚ) RQ.{u} ≫ f =
      (SupportPair X S).chainComplexπ (C := ModuleCat.{u} ℚ) RQ.{u})
    (hg : (SupportPair X T).chainComplexπ (C := ModuleCat.{u} ℚ) RQ.{u} ≫ g =
      (SupportPair X S).chainComplexπ (C := ModuleCat.{u} ℚ) RQ.{u}) : f = g := by
  apply (cancel_epi ((SupportPair X T).chainComplexπ
    (C := ModuleCat.{u} ℚ) RQ.{u})).1
  exact hf.trans hg.symm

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

/-- Consume the existing arbitrary-Hausdorff localzero using the selected r.
The intermediate K∩U need not be compact. -/
private theorem selected_point_zero_shrinks
    {X : Type u} [TopologicalSpace X] [T2Space X]
    (r : RestrictionFamily X) (hr : Normalized r) (K : Set X) (x : ↥K)
    (w : H3 X K)
    (hw : res3 r (Set.singleton_subset_iff.mpr x.property) w = 0) :
    ∃ U : Set X, IsOpen U ∧ x.val ∈ U ∧
      ∀ y : ↥K, y.val ∈ U →
        res3 r (Set.singleton_subset_iff.mpr y.property) w = 0 := by
  have hPuncture : ({x.val} : Set X)ᶜ = Set.ofPred (fun p : X => p ≠ x.val) := by
    ext p
    simp
  have hLocal := M697LocalSupportContinuity.point_zero_shrinks_generic X K x.val x.property
  rw [← hPuncture] at hLocal
  obtain ⟨rPoint, hrPoint, hShrink⟩ := hLocal
  have hPointEq : rPoint = r ({x.val} : Set X) K
      (Set.singleton_subset_iff.mpr x.property) := by
    apply supportRestriction_eq_of_pi X ({x.val} : Set X) K
    · exact hrPoint
    · exact hr ({x.val} : Set X) K (Set.singleton_subset_iff.mpr x.property)
  have hwPoint : (HomologicalComplex.homologyMap rPoint 3).hom w = 0 := by
    rw [hPointEq]
    exact hw
  obtain ⟨U, hU, hxU, rU, hrU, hwU⟩ := hShrink w hwPoint
  have hUEq : rU = r (K ∩ U) K Set.inter_subset_left := by
    apply supportRestriction_eq_of_pi X (K ∩ U) K
    · exact hrU
    · exact hr (K ∩ U) K Set.inter_subset_left
  have hSelectedU : res3 r (Set.inter_subset_left : K ∩ U ⊆ K) w = 0 := by
    change (HomologicalComplex.homologyMap (r (K ∩ U) K Set.inter_subset_left) 3).hom w = 0
    rw [← hUEq]
    exact hwU
  refine ⟨U, hU, hxU, ?_⟩
  intro y hyU
  let hyKU : ({y.val} : Set X) ⊆ K ∩ U :=
    Set.singleton_subset_iff.mpr ⟨y.property, hyU⟩
  have hc := res3_comp X r hr hyKU (Set.inter_subset_left : K ∩ U ⊆ K) w
  rw [hSelectedU, map_zero] at hc
  exact hc.symm

/-- The point coefficient is constructed and is locally constant; no such
function or desired localzero/detector is an input. -/
private theorem point_coefficient_locally_constant
    {X : Type u} [TopologicalSpace X] [T2Space X]
    (r : RestrictionFamily X) (hr : Normalized r) (K : Set X)
    (η : H3 X K)
    (hNZ : ∀ x : ↥K, res3 r (Set.singleton_subset_iff.mpr x.property) η ≠ 0)
    (hSpan : ∀ x : ↥K, ∀ v : H3 X ({x.val} : Set X),
      ∃ a : ℚ, v = a • res3 r (Set.singleton_subset_iff.mpr x.property) η)
    (z : H3 X K) :
    ∃ q : ↥K → ℚ, IsLocallyConstant q ∧
      ∀ x : ↥K, res3 r (Set.singleton_subset_iff.mpr x.property) z =
        q x • res3 r (Set.singleton_subset_iff.mpr x.property) η := by
  classical
  let q : ↥K → ℚ := fun x =>
    Classical.choose (hSpan x (res3 r (Set.singleton_subset_iff.mpr x.property) z))
  have hq (x : ↥K) : res3 r (Set.singleton_subset_iff.mpr x.property) z =
      q x • res3 r (Set.singleton_subset_iff.mpr x.property) η :=
    Classical.choose_spec (hSpan x (res3 r (Set.singleton_subset_iff.mpr x.property) z))
  refine ⟨q, ?_, hq⟩
  apply (IsLocallyConstant.iff_exists_open q).2
  intro x
  have hw : res3 r (Set.singleton_subset_iff.mpr x.property) (z - q x • η) = 0 := by
    rw [map_sub, map_smul, hq x, sub_self]
  obtain ⟨U, hU, hxU, hNear⟩ := selected_point_zero_shrinks r hr K x (z - q x • η) hw
  refine ⟨Subtype.val ⁻¹' U, hU.preimage continuous_subtype_val, hxU, ?_⟩
  intro y hyU
  have hzNear := hNear y hyU
  have heq : res3 r (Set.singleton_subset_iff.mpr y.property) z =
      q x • res3 r (Set.singleton_subset_iff.mpr y.property) η := by
    apply sub_eq_zero.mp
    simpa only [map_sub, map_smul] using hzNear
  have hscalar : q y • res3 r (Set.singleton_subset_iff.mpr y.property) η =
      q x • res3 r (Set.singleton_subset_iff.mpr y.property) η :=
    (hq y).symm.trans heq
  by_contra hne
  have hd : q y - q x ≠ 0 := sub_ne_zero.mpr hne
  have hzero : (q y - q x) • res3 r (Set.singleton_subset_iff.mpr y.property) η = 0 := by
    rw [sub_smul, hscalar, sub_self]
  have hinv := congrArg (fun v => (q y - q x)⁻¹ • v) hzero
  simp only [smul_smul, inv_mul_cancel₀ hd, one_smul, smul_zero] at hinv
  exact hNZ y hinv

/-- Connectedness turns the internally constructed coefficient into one scalar. -/
private theorem actual_pointwise_scalar_on_connected
    {X : Type u} [TopologicalSpace X] [T2Space X]
    (r : RestrictionFamily X) (hr : Normalized r) (K : Set X) (hK : IsConnected K)
    (η : H3 X K)
    (hNZ : ∀ x : ↥K, res3 r (Set.singleton_subset_iff.mpr x.property) η ≠ 0)
    (hSpan : ∀ x : ↥K, ∀ v : H3 X ({x.val} : Set X),
      ∃ a : ℚ, v = a • res3 r (Set.singleton_subset_iff.mpr x.property) η)
    (z : H3 X K) :
    ∃ q : ℚ, ∀ x : ↥K,
      res3 r (Set.singleton_subset_iff.mpr x.property) (z - q • η) = 0 := by
  classical
  obtain ⟨c, hc, hFormula⟩ := point_coefficient_locally_constant r hr K η hNZ hSpan z
  letI : ConnectedSpace ↥K := isConnected_iff_connectedSpace.mp hK
  let x0 : ↥K := Classical.choice (show Nonempty ↥K from inferInstance)
  refine ⟨c x0, ?_⟩
  intro x
  have hcx : c x = c x0 := hc.apply_eq_of_preconnectedSpace x x0
  rw [map_sub, map_smul, hFormula x, hcx, sub_self]

end M799LocalCoefficient

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualConnectedChartSupportH3Span

theorem actual_connected_chart_support_h3_span :
let E := EuclideanSpace ℝ (Fin 3)
let Y : Type u := ULift.{u} E
let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
∀ (X : Type u) [TopologicalSpace X] [T2Space X],
let P : Set X → SSetPair.{u} := fun S =>
  KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair X Sᶜ
let H : Set X → ModuleCat.{u} ℚ := fun S =>
  ((P S).chainComplex (C := ModuleCat.{u} ℚ) R).homology (C := ModuleCat.{u} ℚ) 3
∃ r : (∀ (A B : Set X), A ⊆ B →
    ((P B).chainComplex (C := ModuleCat.{u} ℚ) R ⟶
      (P A).chainComplex (C := ModuleCat.{u} ℚ) R)),
  (∀ (A B : Set X) (hAB : A ⊆ B),
    (P B).chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ r A B hAB =
      (P A).chainComplexπ (C := ModuleCat.{u} ℚ) R) ∧
  let res : {A B : Set X} → A ⊆ B → H B →ₗ[ℚ] H A :=
    fun {A B} hAB => (HomologicalComplex.homologyMap (r A B hAB) 3).hom
  ∀ (n : ℕ) (K : Fin n → Set X)
    (e : Fin n → OpenPartialHomeomorph X Y) (c : Fin n → E) (ρ : Fin n → ℝ),
    (∀ i, IsCompact (K i)) →
    (∀ i, K i ⊆ (e i).source) →
    (∀ i, 0 < ρ i) →
    (∀ i, (e i) '' K i ⊆ (ULift.down : Y → E) ⁻¹' Metric.ball (c i) (ρ i)) →
    (∀ i, (ULift.down : Y → E) ⁻¹' Metric.ball (c i) (ρ i) ⊆ (e i).target) →
    IsConnected (⋃ i, K i) →
    ∀ η : H (⋃ i, K i),
      (∀ x : ↥(⋃ i, K i),
        res (Set.singleton_subset_iff.mpr x.prop) η ≠ 0) →
      (∀ x : ↥(⋃ i, K i), ∀ v : H ({x.val} : Set X),
        ∃ a : ℚ, v = a • res (Set.singleton_subset_iff.mpr x.prop) η) →
      ∀ z : H (⋃ i, K i), ∃ q : ℚ, z = q • η := by
  dsimp only
  intro X instTop instT2
  obtain ⟨r, hr, hDetect⟩ :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualChartCompactPointDetection.actual_chart_compact_point_detection.{u} X
  refine ⟨r, hr, ?_⟩
  intro n K e c ρ hK hKe hρ hImage hTarget hConnected η hNZ hSpan z
  obtain ⟨q, hPointZero⟩ :=
    M799LocalCoefficient.actual_pointwise_scalar_on_connected
      r hr (⋃ i, K i) hConnected η hNZ hSpan z
  refine ⟨q, ?_⟩
  apply sub_eq_zero.mp
  exact hDetect n K e c ρ hK hKe hρ hImage hTarget (z - q • η) hPointZero

end KnotHolonomy.ProofExecution20261021.Task0304ActualConnectedChartSupportH3Span
