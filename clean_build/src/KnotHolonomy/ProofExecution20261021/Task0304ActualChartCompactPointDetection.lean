import KnotHolonomy.ProofExecution20261021.Task0304ActualChartSupportH3Naturality
import KnotHolonomy.ProofExecution20261021.Task0304ActualCompactSupportH3PointDetection
import KnotHolonomy.ProofExecution20261021.Task0304ActualClosedSupportMVH4H3
import Batteries.Tactic.OpenPrivate

/-! Source-only draft: finite compact chart-ball support point detection.
The selected restriction family precedes all finite families and classes.
No kernel or canonical-adoption assertion is made by this draft. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair

open private M754EmptySupport.actual_empty_support_h3_isZero
  from KnotHolonomy.ProofExecution20261021.Task0304ActualCompactSupportH3PointDetection

namespace M773Internal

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
 m489_subtype_api_shapes; they consume the actual M695 public theorem. -/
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

private theorem mv_joint_kernel_zero
    (X : Type u) [TopologicalSpace X] [T2Space X]
    (r : ∀ S T : Set X, S ⊆ T → (SC X T ⟶ SC X S))
    (hr : ∀ (S T : Set X) (h : S ⊆ T),
      (SupportPair X T).chainComplexπ (C := ModuleCat.{u} ℚ) RQ.{u} ≫ r S T h =
        (SupportPair X S).chainComplexπ (C := ModuleCat.{u} ℚ) RQ.{u})
    (A B : Set X) (hA : IsCompact A) (hB : IsCompact B)
    (hzero4 : IsZero ((SC X (A ∩ B)).homology (C := ModuleCat.{u} ℚ) 4)) :
    ∀ z : (SC X (A ∪ B)).homology (C := ModuleCat.{u} ℚ) 3,
      (HomologicalComplex.homologyMap
        (r A (A ∪ B) Set.subset_union_left) 3).hom z = 0 →
      (HomologicalComplex.homologyMap
        (r B (A ∪ B) Set.subset_union_right) 3).hom z = 0 → z = 0 := by
  have hMV :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualClosedSupportMVH4H3.actual_closed_support_mv_h4_h3_exact.{u}
      X A B hA.isClosed hB.isClosed
  rcases hMV with
    ⟨rA', rB', _sA, _sB, hrA', hrB', _hsA, _hsB, _hSquare, _hGlue,
      δ, hker, _tail⟩
  have eA : rA' = r A (A ∪ B) Set.subset_union_left :=
    supportRestriction_eq_of_pi X A (A ∪ B) rA'
      (r A (A ∪ B) Set.subset_union_left) hrA'
      (hr A (A ∪ B) Set.subset_union_left)
  have eB : rB' = r B (A ∪ B) Set.subset_union_right :=
    supportRestriction_eq_of_pi X B (A ∪ B) rB'
      (r B (A ∪ B) Set.subset_union_right) hrB'
      (hr B (A ∪ B) Set.subset_union_right)
  intro z hzA hzB
  have hzA' : (HomologicalComplex.homologyMap rA' 3).hom z = 0 := by
    rw [eA]
    exact hzA
  have hzB' : (HomologicalComplex.homologyMap rB' 3).hom z = 0 := by
    rw [eB]
    exact hzB
  obtain ⟨v, hv⟩ := (hker z).mp ⟨hzA', hzB'⟩
  have hδ : δ = 0 := hzero4.eq_zero_of_src δ
  calc
    z = δ.hom v := hv.symm
    _ = (0 : (SC X (A ∩ B)).homology (C := ModuleCat.{u} ℚ) 4 ⟶
        (SC X (A ∪ B)).homology (C := ModuleCat.{u} ℚ) 3).hom v :=
      congrArg (fun f : (SC X (A ∩ B)).homology (C := ModuleCat.{u} ℚ) 4 ⟶
        (SC X (A ∪ B)).homology (C := ModuleCat.{u} ℚ) 3 => f.hom v) hδ
    _ = 0 := rfl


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

private theorem res3_zero_congr_left
    (X : Type u) [TopologicalSpace X] (r : RestrictionFamily X)
    {A A' B : Set X} (hAA' : A = A') (hAB : A ⊆ B) (hA'B : A' ⊆ B)
    (z : H3 X B) (hz : res3 r hAB z = 0) : res3 r hA'B z = 0 := by
  subst A'
  exact hz

private theorem isZero_element {M : ModuleCat.{u} ℚ} (h : IsZero M) (z : M) : z = 0 := by
  letI : Subsingleton M := ModuleCat.subsingleton_of_isZero h
  exact Subsingleton.elim z 0

private def ChartImage {X : Type u} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X Y3.{u}) (S : Set X) : Set Y3.{u} :=
  (fun x : ↥e.source => (e.toHomeomorphSourceTarget x).val) ''
    Set.ofPred (fun x : ↥e.source => x.val ∈ S)

private theorem chartImage_singleton {X : Type u} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X Y3.{u}) (x : ↥e.source) :
    ChartImage e ({x.val} : Set X) = {(e.toHomeomorphSourceTarget x).val} := by
  ext y
  constructor
  · rintro ⟨a, ha, rfl⟩
    have ha' : a.val = x.val := Set.mem_singleton_iff.mp ha
    have hax : a = x := Subtype.ext ha'
    subst a
    exact Set.mem_singleton _
  · intro hy
    have hy' : y = (e.toHomeomorphSourceTarget x).val := Set.mem_singleton_iff.mp hy
    subst y
    exact ⟨x, Set.mem_singleton _, rfl⟩

/-- The ball is supplied, not selected for an arbitrary compact image. -/
private theorem chart_ball_h4_zero
    (X : Type u) [TopologicalSpace X] [T2Space X]
    (e : OpenPartialHomeomorph X Y3.{u}) (S : Set X)
    (hS : IsCompact S) (hSU : S ⊆ e.source)
    (c : E3) (ρ : ℝ) (hρ : 0 < ρ)
    (hImage : e '' S ⊆ (ULift.down : Y3.{u} → E3) ⁻¹' Metric.ball c ρ)
    (hBall : (ULift.down : Y3.{u} → E3) ⁻¹' Metric.ball c ρ ⊆ e.target) :
    IsZero ((SC X S).homology (C := ModuleCat.{u} ℚ) 4) := by
  have h :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualChartCompactSupportTransport.actual_chart_compact_support_transport.{u}
      X e S hS hSU
  dsimp only at h
  obtain ⟨hJ, _hCompact, _hTarget, _FX, _FY, _Phi,
    _hFX, _hFY, _hPhi, _hFXiso, _hFYiso, _chi, _hchi, hBallBranch⟩ := h
  have hJBall : ChartImage e S ⊆
      Set.ofPred (fun y : Y3.{u} => dist y.down c < ρ) := by
    rw [show ChartImage e S = e '' S from hJ]
    exact hImage
  obtain ⟨_hPBzero, _FB, _hFB, _hFBepi, hZero⟩ :=
    hBallBranch c ρ hρ hBall hJBall
  exact hZero

/-- Finite induction needs H4 only for compact subsets of the newly added
chart piece. The caller proves this internal property from its given ball. -/
private theorem finite_chart_union_detection
    (X : Type u) [TopologicalSpace X] [T2Space X]
    (r : RestrictionFamily X) (hr : Normalized r)
    {ι : Type*} (K : ι → Set X)
    (hK : ∀ i, IsCompact (K i))
    (hPoint : ∀ i, ∀ z : H3 X (K i),
      (∀ x : ↥(K i), res3 r (Set.singleton_subset_iff.mpr x.prop) z = 0) → z = 0)
    (hSubset4 : ∀ i (T : Set X), IsCompact T → T ⊆ K i →
      IsZero ((SC X T).homology (C := ModuleCat.{u} ℚ) 4))
    (s : Finset ι) :
    ∀ z : H3 X (⋃ i ∈ s, K i),
      (∀ x : ↥(⋃ i ∈ s, K i),
        res3 r (Set.singleton_subset_iff.mpr x.prop) z = 0) → z = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro z _hz
      have hEmptyUnion : (⋃ i ∈ (∅ : Finset ι), K i) = (∅ : Set X) := by simp
      have h0 : IsZero (H3 X (⋃ i ∈ (∅ : Finset ι), K i)) := by
        rw [hEmptyUnion]
        exact M754EmptySupport.actual_empty_support_h3_isZero X
      exact isZero_element h0 z
  | @insert i s _hi ih =>
      have hUnion : (⋃ j ∈ insert i s, K j) = K i ∪ (⋃ j ∈ s, K j) := by
        ext x
        simp
      rw [hUnion]
      intro z hz
      let A : Set X := ⋃ j ∈ s, K j
      have hA : IsCompact A := s.isCompact_biUnion (fun j _hj => hK j)
      have hIA : IsCompact (K i ∩ A) := (hK i).inter hA
      have hzero4 := hSubset4 i (K i ∩ A) hIA Set.inter_subset_left
      apply mv_joint_kernel_zero X r hr (K i) A (hK i) hA hzero4 z
      · apply hPoint i
        intro x
        change res3 r (Set.singleton_subset_iff.mpr x.prop)
          (res3 r (Set.subset_union_left : K i ⊆ K i ∪ A) z) = 0
        rw [res3_comp X r hr (Set.singleton_subset_iff.mpr x.prop)
          (Set.subset_union_left : K i ⊆ K i ∪ A)]
        exact hz ⟨x.val, Set.subset_union_left x.prop⟩
      · apply ih
        intro x
        change res3 r (Set.singleton_subset_iff.mpr x.prop)
          (res3 r (Set.subset_union_right : A ⊆ K i ∪ A) z) = 0
        rw [res3_comp X r hr (Set.singleton_subset_iff.mpr x.prop)
          (Set.subset_union_right : A ⊆ K i ∪ A)]
        exact hz ⟨x.val, Set.subset_union_right x.prop⟩

end M773Internal

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualChartCompactPointDetection
open M773Internal

/-- Actual H3 point detection on any finite family of compact chart-ball supports. -/
theorem actual_chart_compact_point_detection :
  let E := EuclideanSpace ℝ (Fin 3)
  let Y : Type u := ULift.{u} E
  let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
  ∀ (X : Type u) [TopologicalSpace X] [T2Space X],
  let P : Set X → SSetPair.{u} := fun S =>
    KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair X (Sᶜ)
  ∃ r : ∀ (A B : Set X), A ⊆ B →
      ((P B).chainComplex (C := ModuleCat.{u} ℚ) R ⟶
        (P A).chainComplex (C := ModuleCat.{u} ℚ) R),
    (∀ (A B : Set X) (hAB : A ⊆ B),
      (P B).chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ r A B hAB =
        (P A).chainComplexπ (C := ModuleCat.{u} ℚ) R) ∧
    ∀ (n : ℕ) (K : Fin n → Set X)
      (e : Fin n → OpenPartialHomeomorph X Y) (c : Fin n → E) (ρ : Fin n → ℝ),
      (∀ i, IsCompact (K i)) →
      (∀ i, K i ⊆ (e i).source) →
      (∀ i, 0 < ρ i) →
      (∀ i, (e i) '' K i ⊆ (ULift.down : Y → E) ⁻¹' Metric.ball (c i) (ρ i)) →
      (∀ i, (ULift.down : Y → E) ⁻¹' Metric.ball (c i) (ρ i) ⊆ (e i).target) →
      ∀ z : ((P (⋃ i, K i)).chainComplex (C := ModuleCat.{u} ℚ) R).homology
          (C := ModuleCat.{u} ℚ) 3,
        (∀ x : ↥(⋃ i, K i),
          (HomologicalComplex.homologyMap
            (r ({x.val} : Set X) (⋃ i, K i) (Set.singleton_subset_iff.mpr x.prop)) 3).hom z = 0) →
        z = 0 := by
  classical
  dsimp only
  intro X instTop instT2
  obtain ⟨rX, rY, hrX, hrY, hCharts⟩ :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualChartSupportH3Naturality.actual_chart_support_h3_naturality.{u}
      X
  refine ⟨rX, hrX, ?_⟩
  have hChartDetect : ∀ (e : OpenPartialHomeomorph X Y3.{u})
      (S : Set X) (hS : IsCompact S) (hSU : S ⊆ e.source),
      ∀ z : H3 X S,
        (∀ x : ↥S, res3 rX (Set.singleton_subset_iff.mpr x.prop) z = 0) → z = 0 := by
    intro e S hS hSU z hz
    let J : Set X → Set Y3.{u} := ChartImage e
    obtain ⟨chi, hPacket, hNaturality⟩ := hCharts e
    obtain ⟨_hJeq, hJcompact, _hJtarget, _hLocalMaps⟩ := hPacket S hS hSU
    obtain ⟨rPoint, hrPoint, hDetect⟩ :=
      KnotHolonomy.ProofExecution20261021.Task0304ActualCompactSupportH3PointDetection.actual_compact_support_h3_point_detection.{u}
        (J S) hJcompact
    let w : H3 Y3.{u} (J S) := (chi S hS hSU).hom.hom z
    have hw : w = 0 := by
      apply hDetect
      intro y
      obtain ⟨x, hx, hxy⟩ := y.prop
      have hXS : ({x.val} : Set X) ⊆ S := Set.singleton_subset_iff.mpr hx
      have hXU : ({x.val} : Set X) ⊆ e.source :=
        Set.singleton_subset_iff.mpr x.prop
      have hJsingle : J ({x.val} : Set X) = ({y.val} : Set Y3.{u}) := by
        change ChartImage e ({x.val} : Set X) = _
        rw [chartImage_singleton e x]
        have hxy' : (e.toHomeomorphSourceTarget x).val = y.val := hxy
        exact congrArg (fun a : Y3.{u} => ({a} : Set Y3.{u})) hxy'
      have hn := hNaturality ({x.val} : Set X) S
        isCompact_singleton hS hXU hSU hXS
      have hzX : (HomologicalComplex.homologyMap
          (rX ({x.val} : Set X) S hXS) 3).hom z = 0 :=
        hz ⟨x.val, hx⟩
      have hnEval := congrArg
        (fun f : H3 X S ⟶ H3 Y3.{u} (J ({x.val} : Set X)) => f.hom z) hn
      have hJSubset : J ({x.val} : Set X) ⊆ J S := by
        rintro v ⟨a, ha, rfl⟩
        exact ⟨a, hXS ha, rfl⟩
      have hNatZero : res3 rY hJSubset w = 0 := by
        change res3 rY hJSubset w =
          (chi ({x.val} : Set X) isCompact_singleton hXU).hom.hom
            ((HomologicalComplex.homologyMap (rX ({x.val} : Set X) S hXS) 3).hom z)
          at hnEval
        rw [hzX, map_zero] at hnEval
        exact hnEval
      have hCanonicalZero : (HomologicalComplex.homologyMap
          (rY ({y.val} : Set Y3.{u}) (J S)
            (Set.singleton_subset_iff.mpr y.prop)) 3).hom w = 0 := by
        exact res3_zero_congr_left Y3.{u} rY hJsingle hJSubset
          (Set.singleton_subset_iff.mpr y.prop) w hNatZero
      have hp : (rPoint y : SC Y3.{u} (J S) ⟶ SC Y3.{u} ({y.val} : Set Y3.{u})) =
          rY ({y.val} : Set Y3.{u}) (J S)
            (Set.singleton_subset_iff.mpr y.prop) := by
        apply supportRestriction_eq_of_pi Y3.{u} ({y.val} : Set Y3.{u}) (J S)
        · exact hrPoint y
        · exact hrY ({y.val} : Set Y3.{u}) (J S)
            (Set.singleton_subset_iff.mpr y.prop)
      change (HomologicalComplex.homologyMap
        (rPoint y : SC Y3.{u} (J S) ⟶ SC Y3.{u} ({y.val} : Set Y3.{u})) 3).hom w = 0
      rw [hp]
      exact hCanonicalZero
    have hInjective : Function.Injective (chi S hS hSU).hom :=
      (ModuleCat.mono_iff_injective _).mp (inferInstance : Mono (chi S hS hSU).hom)
    apply hInjective
    simpa only [w, map_zero] using hw
  intro n K e c ρ hK hKS hρ hImage hBall
  have hPoint : ∀ i, ∀ z : H3 X (K i),
      (∀ x : ↥(K i), res3 rX (Set.singleton_subset_iff.mpr x.prop) z = 0) → z = 0 := by
    intro i
    exact hChartDetect (e i) (K i) (hK i) (hKS i)
  have hSubset4 : ∀ i (T : Set X), IsCompact T → T ⊆ K i →
      IsZero ((SC X T).homology (C := ModuleCat.{u} ℚ) 4) := by
    intro i T hT hTK
    apply chart_ball_h4_zero X (e i) T hT (hTK.trans (hKS i))
      (c i) (ρ i) (hρ i)
    · exact (Set.image_mono hTK).trans (hImage i)
    · exact hBall i
  change ∀ z : H3 X (⋃ i, K i),
    (∀ x : ↥(⋃ i, K i), res3 rX (Set.singleton_subset_iff.mpr x.prop) z = 0) → z = 0
  have hFinite := finite_chart_union_detection X rX hrX K hK hPoint hSubset4
    (Finset.univ : Finset (Fin n))
  have hAll : (⋃ i ∈ (Finset.univ : Finset (Fin n)), K i) = ⋃ i, K i := by
    ext x
    simp
  rw [hAll] at hFinite
  exact hFinite

end KnotHolonomy.ProofExecution20261021.Task0304ActualChartCompactPointDetection
