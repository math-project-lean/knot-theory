import KnotHolonomy.ProofExecution20261021.Task0304ActualClosedSupportH3Gluing
import Batteries.Tactic.OpenPrivate
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-! Actual closed-support MV connecting map in degrees four and three.
The original four normalized restriction maps are selected once from M691.
The new delta descends the actual signed quotient-row LES connecting map. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open private coefficient chainFunctor chains inclusion pair actual_quotient_row
  actual_union_small_image_factor_h2_h3
  from KnotHolonomy.ProofExecution20261021.Task0304ActualClosedSupportH3Gluing
open private actual_relative_cokernel_comparison actual_relative_cokernel_comparison_quotient
  from KnotHolonomy.ProofExecution20261021.Task0304ActualEuclideanRelativeH3

namespace M695H4Internal
/-! AUTHOR helper fragment for M695; inlined by the source owner.
Assumes enclosing universe u, noncomputable section, and
open CategoryTheory CategoryTheory.Limits.
Primary imports needed: HomologySequenceLemmas, HomologicalComplexAbelian,
ShortComplex.ModuleCat, and ConcreteCategory.EpiMono.
No native/import/printer/probe/test verification has been performed. -/

private theorem m695_cokernel_h4_epi_and_kernel_lift
    (S O X : ChainComplex (ModuleCat.{u} ℚ) ℕ)
    (a : S ⟶ X) (b : O ⟶ X) (i : S ⟶ O)
    (w : i ≫ b = a) [Mono a] [Mono b]
    (q : cokernel a ⟶ cokernel b)
    (hπq : cokernel.π a ≫ q = cokernel.π b)
    (h3 : IsIso (HomologicalComplex.homologyMap i 3)) :
    Epi (HomologicalComplex.homologyMap q 4) ∧
      ∀ v : (cokernel a).homology (C := ModuleCat.{u} ℚ) 4,
        (HomologicalComplex.homologyMap q 4).hom v = 0 →
        ∃ c : X.homology (C := ModuleCat.{u} ℚ) 4,
          (HomologicalComplex.homologyMap (cokernel.π a) 4).hom c = v := by
  letI : IsIso (HomologicalComplex.homologyMap i 3) := h3
  let S1 : ShortComplex (ChainComplex (ModuleCat.{u} ℚ) ℕ) :=
    ShortComplex.mk a (cokernel.π a) (cokernel.condition a)
  let S2 : ShortComplex (ChainComplex (ModuleCat.{u} ℚ) ℕ) :=
    ShortComplex.mk b (cokernel.π b) (cokernel.condition b)
  have hS1 : S1.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel S1 (cokernelIsCokernel a)
      mono_f := by
        change Mono a
        infer_instance
      epi_g := by
        change Epi (cokernel.π a)
        infer_instance }
  have hS2 : S2.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel S2 (cokernelIsCokernel b)
      mono_f := by
        change Mono b
        infer_instance
      epi_g := by
        change Epi (cokernel.π b)
        infer_instance }
  let φ : S1 ⟶ S2 :=
    { τ₁ := i
      τ₂ := 𝟙 X
      τ₃ := q
      comm₁₂ := by
        change i ≫ b = a ≫ 𝟙 X
        simpa only [Category.comp_id] using w
      comm₂₃ := by
        change (𝟙 X) ≫ cokernel.π b = cokernel.π a ≫ q
        simpa only [Category.id_comp] using hπq.symm }
  have hqEpi : Epi (HomologicalComplex.homologyMap q 4) := by
    change Epi (HomologicalComplex.homologyMap φ.τ₃ 4)
    apply HomologicalComplex.HomologySequence.epi_homologyMap_τ₃
      φ hS1 hS2 (4 : ℕ)
    · change Epi (HomologicalComplex.homologyMap (𝟙 X) 4)
      infer_instance
    · intro j hij
      have hj : j = 3 := by
        change Nat.succ j = Nat.succ 3 at hij
        exact Nat.succ.inj hij
      subst j
      change Epi (HomologicalComplex.homologyMap i 3)
      infer_instance
    · intro j _hij
      change Mono (HomologicalComplex.homologyMap (𝟙 X) j)
      infer_instance
  refine ⟨hqEpi, ?_⟩
  intro v hv
  have h43 : (ComplexShape.down ℕ).Rel 4 3 := by decide
  have hNat : hS1.δ 4 3 h43 ≫ HomologicalComplex.homologyMap i 3 =
      HomologicalComplex.homologyMap q 4 ≫ hS2.δ 4 3 h43 :=
    HomologicalComplex.HomologySequence.δ_naturality φ hS1 hS2 4 3 h43
  have hNatv := congrArg
    (fun f : (cokernel a).homology (C := ModuleCat.{u} ℚ) 4 ⟶
        O.homology (C := ModuleCat.{u} ℚ) 3 => f.hom v) hNat
  change
    (HomologicalComplex.homologyMap i 3).hom ((hS1.δ 4 3 h43).hom v) =
      (hS2.δ 4 3 h43).hom ((HomologicalComplex.homologyMap q 4).hom v)
    at hNatv
  have hNatRzero :
      (hS2.δ 4 3 h43).hom ((HomologicalComplex.homologyMap q 4).hom v) = 0 := by
    rw [hv, map_zero]
  have hinj : Function.Injective (HomologicalComplex.homologyMap i 3).hom :=
    (CategoryTheory.ConcreteCategory.bijective_of_isIso
      (HomologicalComplex.homologyMap i 3)).1
  have hδzero : (hS1.δ 4 3 h43).hom v = 0 := by
    apply hinj
    rw [map_zero]
    exact hNatv.trans hNatRzero
  have hExactPoint :=
    (CategoryTheory.ShortComplex.moduleCat_exact_iff _).mp
      (hS1.homology_exact₃ 4 3 h43)
  exact hExactPoint v hδzero

end M695H4Internal

/-!
M695 AUTHOR fragment: raw connecting-map exactness for the actual short exact row.
The enclosing source supplies universe u, a noncomputable section, and
open CategoryTheory CategoryTheory.Limits AlgebraicTopology.
Required existing APIs: HomologySequence, ShortComplex.ModuleCat,
HomologicalComplex.homologyMap_add/comp, and Preadditive.Biproducts.
This file is a source fragment; no native elaboration was run here.
-/

namespace M695RawDeltaInternal

private theorem m695_h4_projection_delta_zero
    (X D A B SQ : ChainComplex (ModuleCat.{u} ℚ) ℕ)
    (f : D ⟶ A ⊞ B) (g : A ⊞ B ⟶ SQ)
    (w : f ≫ g = 0)
    (hSE : (ShortComplex.mk f g w).ShortExact)
    (πA : X ⟶ A) (πS : X ⟶ SQ)
    (hπ : πA ≫ (biprod.inl : A ⟶ A ⊞ B) ≫ g = πS) :
    HomologicalComplex.homologyMap πS 4 ≫ hSE.δ 4 3 (by decide) = 0 := by
  calc
    HomologicalComplex.homologyMap πS 4 ≫ hSE.δ 4 3 (by decide) =
        HomologicalComplex.homologyMap πA 4 ≫
          HomologicalComplex.homologyMap (biprod.inl : A ⟶ A ⊞ B) 4 ≫
            (HomologicalComplex.homologyMap g 4 ≫ hSE.δ 4 3 (by decide)) := by
      rw [← hπ]
      simp only [HomologicalComplex.homologyMap_comp, Category.assoc]
    _ = 0 := by
      simp only [hSE.comp_δ 4 3 (by decide), comp_zero]

private theorem m695_h3_joint_kernel_iff_raw_delta_range
    (D A B SQ : ChainComplex (ModuleCat.{u} ℚ) ℕ)
    (f : D ⟶ A ⊞ B) (g : A ⊞ B ⟶ SQ)
    (w : f ≫ g = 0)
    (hSE : (ShortComplex.mk f g w).ShortExact)
    (z : D.homology (C := ModuleCat.{u} ℚ) 3) :
    ((HomologicalComplex.homologyMap
        (f ≫ (biprod.fst : A ⊞ B ⟶ A)) 3).hom z = 0 ∧
      (HomologicalComplex.homologyMap
        (f ≫ (biprod.snd : A ⊞ B ⟶ B)) 3).hom z = 0) ↔
      ∃ v : SQ.homology (C := ModuleCat.{u} ℚ) 4,
        (hSE.δ 4 3 (by decide)).hom v = z := by
  have hex :
      (ShortComplex.mk (hSE.δ 4 3 (by decide))
        (HomologicalComplex.homologyMap f 3)
        (hSE.δ_comp 4 3 (by decide))).Exact :=
    hSE.homology_exact₁ 4 3 (by decide)
  have liftδ :
      ∀ z' : D.homology (C := ModuleCat.{u} ℚ) 3,
        (HomologicalComplex.homologyMap f 3).hom z' = 0 →
          ∃ v : SQ.homology (C := ModuleCat.{u} ℚ) 4,
            (hSE.δ 4 3 (by decide)).hom v = z' :=
    (ShortComplex.moduleCat_exact_iff _).mp hex
  constructor
  · intro hz
    let t : (A ⊞ B).homology (C := ModuleCat.{u} ℚ) 3 :=
      (HomologicalComplex.homologyMap f 3).hom z
    have htfst :
        (HomologicalComplex.homologyMap (biprod.fst : A ⊞ B ⟶ A) 3).hom t = 0 := by
      simpa only [t, HomologicalComplex.homologyMap_comp,
        ModuleCat.hom_comp, LinearMap.comp_apply] using hz.1
    have htsnd :
        (HomologicalComplex.homologyMap (biprod.snd : A ⊞ B ⟶ B) 3).hom t = 0 := by
      simpa only [t, HomologicalComplex.homologyMap_comp,
        ModuleCat.hom_comp, LinearMap.comp_apply] using hz.2
    have ht : t = 0 := by
      have htotal := congrArg
        (fun k : A ⊞ B ⟶ A ⊞ B =>
          (HomologicalComplex.homologyMap k 3).hom t)
        (biprod.total (X := A) (Y := B))
      simpa only [HomologicalComplex.homologyMap_add,
        HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_id,
        ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_id,
        LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
        htfst, htsnd, map_zero, add_zero] using htotal.symm
    exact liftδ z ht
  · rintro ⟨v, hv⟩
    have hfz : (HomologicalComplex.homologyMap f 3).hom z = 0 := by
      rw [← hv]
      have hδf := congrArg
        (fun k : SQ.homology (C := ModuleCat.{u} ℚ) 4 ⟶
            (A ⊞ B).homology (C := ModuleCat.{u} ℚ) 3 => k.hom v)
        (hSE.δ_comp 4 3 (by decide))
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply,
        ModuleCat.hom_zero, LinearMap.zero_apply] using hδf
    constructor
    · simp only [HomologicalComplex.homologyMap_comp,
        ModuleCat.hom_comp, LinearMap.comp_apply, hfz, map_zero]
    · simp only [HomologicalComplex.homologyMap_comp,
        ModuleCat.hom_comp, LinearMap.comp_apply, hfz, map_zero]

end M695RawDeltaInternal


/-! AUTHOR support fragment for M695. Source only; no elaboration or kernel claim. -/

namespace M695DescentInternal

noncomputable section

open CategoryTheory


/-- Descent through the actual kernel quotient of a surjective linear map.
The exactness hypotheses are supplied internally by the concrete M695 chain maps. -/
private theorem m695_linear_descent_exact
    (M N P QA QB : ModuleCat.{u} ℚ)
    (q : M ⟶ N) (d : M ⟶ P) (FA : P ⟶ QA) (FB : P ⟶ QB)
    (hq : Function.Surjective q.hom)
    (hker : ∀ v : M, q.hom v = 0 → d.hom v = 0)
    (hexact : ∀ z : P, (FA.hom z = 0 ∧ FB.hom z = 0) ↔
      ∃ v : M, d.hom v = z) :
    ∃ delta : N ⟶ P, q ≫ delta = d ∧
      (∀ z : P, (FA.hom z = 0 ∧ FB.hom z = 0) ↔
        ∃ v : N, delta.hom v = z) := by
  have hker' : LinearMap.ker q.hom ≤ LinearMap.ker d.hom := by
    intro v hv
    change q.hom v = 0 at hv
    change d.hom v = 0
    exact hker v hv
  let deltaLin : N →ₗ[ℚ] P :=
    ((LinearMap.ker q.hom).liftQ d.hom hker').comp
      (q.hom.quotKerEquivOfSurjective hq).symm.toLinearMap
  let delta : N ⟶ P := ModuleCat.ofHom deltaLin
  have hdelta : ∀ v : M, delta.hom (q.hom v) = d.hom v := by
    intro v
    change (LinearMap.ker q.hom).liftQ d.hom hker'
      ((q.hom.quotKerEquivOfSurjective hq).symm (q.hom v)) = d.hom v
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply q.hom hq v]
    rfl
  have hfactor : q ≫ delta = d := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    change delta.hom (q.hom v) = d.hom v
    exact hdelta v
  refine ⟨delta, hfactor, ?_⟩
  intro z
  constructor
  · intro hz
    obtain ⟨v, hv⟩ := (hexact z).mp hz
    exact ⟨q.hom v, (hdelta v).trans hv⟩
  · rintro ⟨w, hw⟩
    obtain ⟨v, hv⟩ := hq w
    apply (hexact z).mpr
    refine ⟨v, ?_⟩
    calc
      d.hom v = delta.hom (q.hom v) := (hdelta v).symm
      _ = delta.hom w := congrArg delta.hom hv
      _ = z := hw

end

end M695DescentInternal

namespace M695TransportInternal
/-! AUTHOR transport helper fragment for M695; inlined by the source owner.
Assumes enclosing universe u, noncomputable section, and
open CategoryTheory CategoryTheory.Limits.
Primary API: Mathlib.Algebra.Category.ModuleCat.Basic, Iso.toLinearEquiv.
The transported delta is the literal displayed composition.
No native/import/printer/probe/test verification has been performed. -/

private def m695_iso_transport_delta
    {M N U V : ModuleCat.{u} ℚ}
    (eU : U ≅ M) (eV : V ≅ N) (bar : N ⟶ M) : V ⟶ U :=
  eV.hom ≫ bar ≫ eU.inv

private theorem m695_iso_transport_exact
    (M N U V A B AK BL : ModuleCat.{u} ℚ)
    (eU : U ≅ M) (eV : V ≅ N) (eA : AK ≅ A) (eB : BL ≅ B)
    (bar : N ⟶ M) (ra : M ⟶ A) (rb : M ⟶ B)
    (rK : U ⟶ AK) (rL : U ⟶ BL)
    (hA : eU.hom ≫ ra = rK ≫ eA.hom)
    (hB : eU.hom ≫ rb = rL ≫ eB.hom)
    (hexact : ∀ z : M,
      (ra.hom z = 0 ∧ rb.hom z = 0) ↔ ∃ w : N, bar.hom w = z) :
    ∀ z : U,
      (rK.hom z = 0 ∧ rL.hom z = 0) ↔
        ∃ w : V, (m695_iso_transport_delta eU eV bar).hom w = z := by
  let fU : U ≃ₗ[ℚ] M := eU.toLinearEquiv
  let fV : V ≃ₗ[ℚ] N := eV.toLinearEquiv
  let fA : AK ≃ₗ[ℚ] A := eA.toLinearEquiv
  let fB : BL ≃ₗ[ℚ] B := eB.toLinearEquiv
  have hAz (z : U) : ra.hom (fU z) = fA (rK.hom z) := by
    exact congrArg (fun f : U ⟶ A => f.hom z) hA
  have hBz (z : U) : rb.hom (fU z) = fB (rL.hom z) := by
    exact congrArg (fun f : U ⟶ B => f.hom z) hB
  intro z
  constructor
  · rintro ⟨hzK, hzL⟩
    have hza : ra.hom (fU z) = 0 := by
      rw [hAz z, hzK, map_zero]
    have hzb : rb.hom (fU z) = 0 := by
      rw [hBz z, hzL, map_zero]
    obtain ⟨w, hw⟩ := (hexact (fU z)).mp ⟨hza, hzb⟩
    refine ⟨fV.symm w, ?_⟩
    change fU.symm (bar.hom (fV (fV.symm w))) = z
    calc
      fU.symm (bar.hom (fV (fV.symm w))) = fU.symm (bar.hom w) :=
        congrArg (fun n : N => fU.symm (bar.hom n)) (fV.apply_symm_apply w)
      _ = fU.symm (fU z) := congrArg fU.symm hw
      _ = z := fU.symm_apply_apply z
  · rintro ⟨w, hw⟩
    have h := congrArg fU hw
    change fU (fU.symm (bar.hom (fV w))) = fU z at h
    have hpre : bar.hom (fV w) = fU z :=
      (fU.apply_symm_apply (bar.hom (fV w))).symm.trans h
    have hz := (hexact (fU z)).mpr ⟨fV w, hpre⟩
    constructor
    · apply fA.injective
      rw [map_zero]
      exact (hAz z).symm.trans hz.1
    · apply fB.injective
      rw [map_zero]
      exact (hBz z).symm.trans hz.2

private theorem m695_iso_transport_delta_normalization
    (M N U V T : ModuleCat.{u} ℚ)
    (eU : U ≅ M) (eV : V ≅ N) (bar : N ⟶ M)
    (q : T ⟶ N) (raw : T ⟶ M) (h : q ≫ bar = raw) :
    q ≫ eV.inv ≫ m695_iso_transport_delta eU eV bar ≫ eU.hom = raw := by
  calc
    q ≫ eV.inv ≫ m695_iso_transport_delta eU eV bar ≫ eU.hom =
        q ≫ ((eV.inv ≫ eV.hom) ≫ bar ≫ (eU.inv ≫ eU.hom)) := by
      simp only [m695_iso_transport_delta, Category.assoc]
    _ = q ≫ ((𝟙 N) ≫ bar ≫ (𝟙 M)) := by
      rw [eV.inv_hom_id, eU.inv_hom_id]
    _ = q ≫ bar :=
      congrArg (fun k : N ⟶ M => q ≫ k)
        ((Category.id_comp (bar ≫ 𝟙 M)).trans (Category.comp_id bar))
    _ = raw := h


private theorem m695_pi_normalized_map_commute
    (X P A M N : ChainComplex (ModuleCat.{u} ℚ) ℕ)
    (piP : X ⟶ P) (piA : X ⟶ A) (piM : X ⟶ M) (piN : X ⟶ N)
    [Epi piP] (eP : P ≅ M) (eA : A ≅ N) (r : P ⟶ A) (a : M ⟶ N)
    (hP : piP ≫ eP.hom = piM) (hA : piA ≫ eA.hom = piN)
    (hr : piP ≫ r = piA) (ha : piM ≫ a = piN) :
    eP.hom ≫ a = r ≫ eA.hom := by
  apply (cancel_epi piP).1
  calc
    piP ≫ (eP.hom ≫ a) = (piP ≫ eP.hom) ≫ a := (Category.assoc _ _ _).symm
    _ = piM ≫ a := congrArg (fun k : X ⟶ M => k ≫ a) hP
    _ = piN := ha
    _ = piA ≫ eA.hom := hA.symm
    _ = (piP ≫ r) ≫ eA.hom := congrArg (fun k : X ⟶ A => k ≫ eA.hom) hr.symm
    _ = piP ≫ (r ≫ eA.hom) := Category.assoc _ _ _

end M695TransportInternal

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualClosedSupportMVH4H3
open M695H4Internal M695RawDeltaInternal M695DescentInternal M695TransportInternal

theorem actual_closed_support_mv_h4_h3_exact :
    let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
    let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
      (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
    ∀ (X : Type u) [TopologicalSpace X] (K L : Set X),
      IsClosed K → IsClosed L →
      let PUnion :=
        KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair
          X (K ∪ L)ᶜ
      let PK :=
        KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair
          X Kᶜ
      let PL :=
        KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair
          X Lᶜ
      let PInter :=
        KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair
          X (K ∩ L)ᶜ
      ∃ rK : PUnion.chainComplex (C := ModuleCat.{u} ℚ) R ⟶
            PK.chainComplex (C := ModuleCat.{u} ℚ) R,
        ∃ rL : PUnion.chainComplex (C := ModuleCat.{u} ℚ) R ⟶
              PL.chainComplex (C := ModuleCat.{u} ℚ) R,
          ∃ sK : PK.chainComplex (C := ModuleCat.{u} ℚ) R ⟶
                PInter.chainComplex (C := ModuleCat.{u} ℚ) R,
            ∃ sL : PL.chainComplex (C := ModuleCat.{u} ℚ) R ⟶
                  PInter.chainComplex (C := ModuleCat.{u} ℚ) R,
              PUnion.chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ rK =
                PK.chainComplexπ (C := ModuleCat.{u} ℚ) R ∧
              PUnion.chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ rL =
                PL.chainComplexπ (C := ModuleCat.{u} ℚ) R ∧
              PK.chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ sK =
                PInter.chainComplexπ (C := ModuleCat.{u} ℚ) R ∧
              PL.chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ sL =
                PInter.chainComplexπ (C := ModuleCat.{u} ℚ) R ∧
              rK ≫ sK = rL ≫ sL ∧
              (∀ zK : (PK.chainComplex (C := ModuleCat.{u} ℚ) R).homology
                  (C := ModuleCat.{u} ℚ) 3,
                ∀ zL : (PL.chainComplex (C := ModuleCat.{u} ℚ) R).homology
                    (C := ModuleCat.{u} ℚ) 3,
                  (HomologicalComplex.homologyMap sK 3).hom zK =
                    (HomologicalComplex.homologyMap sL 3).hom zL →
                  ∃ z : (PUnion.chainComplex (C := ModuleCat.{u} ℚ) R).homology
                      (C := ModuleCat.{u} ℚ) 3,
                    (HomologicalComplex.homologyMap rK 3).hom z = zK ∧
                    (HomologicalComplex.homologyMap rL 3).hom z = zL) ∧
              ∃ δ : (PInter.chainComplex (C := ModuleCat.{u} ℚ) R).homology
                    (C := ModuleCat.{u} ℚ) 4 ⟶
                  (PUnion.chainComplex (C := ModuleCat.{u} ℚ) R).homology
                    (C := ModuleCat.{u} ℚ) 3,
                (∀ z : (PUnion.chainComplex (C := ModuleCat.{u} ℚ) R).homology
                    (C := ModuleCat.{u} ℚ) 3,
                  ((HomologicalComplex.homologyMap rK 3).hom z = 0 ∧
                    (HomologicalComplex.homologyMap rL 3).hom z = 0) ↔
                  ∃ v : (PInter.chainComplex (C := ModuleCat.{u} ℚ) R).homology
                      (C := ModuleCat.{u} ℚ) 4, δ.hom v = z) ∧
                let A : Set X := Kᶜ
                let B : Set X := Lᶜ
                let D : Set X := A ∩ B
                let O : Set X := A ∪ B
                let iD : TopCat.of ↥D ⟶ TopCat.of X :=
                  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
                let iA : TopCat.of ↥A ⟶ TopCat.of X :=
                  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
                let iB : TopCat.of ↥B ⟶ TopCat.of X :=
                  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
                let iO : TopCat.of ↥O ⟶ TopCat.of X :=
                  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
                let aD := C.map iD
                let aA := C.map iA
                let aB := C.map iB
                let aO := C.map iO
                let sumMap : C.obj (TopCat.of ↥A) ⊞ C.obj (TopCat.of ↥B) ⟶
                    C.obj (TopCat.of X) := biprod.desc aA aB
                let S := image sumMap
                let iS : S ⟶ C.obj (TopCat.of X) := image.ι sumMap
                let DQ := cokernel aD
                let AQ := cokernel aA
                let BQ := cokernel aB
                let SQ := cokernel iS
                let OQ := cokernel aO
                ∃ iSO : S ⟶ C.obj (TopCat.of ↥O),
                  iSO ≫ aO = iS ∧
                  IsIso (HomologicalComplex.homologyMap iSO 3) ∧
                  ∃ q : SQ ⟶ OQ,
                    cokernel.π iS ≫ q = cokernel.π aO ∧
                    Epi (HomologicalComplex.homologyMap q 4) ∧
                    ∃ (f : DQ ⟶ AQ ⊞ BQ) (g : AQ ⊞ BQ ⟶ SQ) (w : f ≫ g = 0),
                      cokernel.π aD ≫ f = biprod.lift (cokernel.π aA) (cokernel.π aB) ∧
                      cokernel.π aA ≫ biprod.inl ≫ g = cokernel.π iS ∧
                      cokernel.π aB ≫ biprod.inr ≫ g = -cokernel.π iS ∧
                      ∃ hSE : (ShortComplex.mk f g w).ShortExact,
                        ∃ eUnion : PUnion.chainComplex (C := ModuleCat.{u} ℚ) R ≅ DQ,
                          PUnion.chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ eUnion.hom =
                            cokernel.π aD ∧
                          ∃ eInter : PInter.chainComplex (C := ModuleCat.{u} ℚ) R ≅ OQ,
                            PInter.chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ eInter.hom =
                              cokernel.π aO ∧
                            HomologicalComplex.homologyMap q 4 ≫
                                HomologicalComplex.homologyMap eInter.inv 4 ≫ δ ≫
                                HomologicalComplex.homologyMap eUnion.hom 3 =
                              hSE.δ 4 3 (by decide) := by
  classical
  dsimp only
  intro X instX K L hK hL
  let R : ModuleCat.{u} ℚ := coefficient.{u}
  let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ := chainFunctor.{u}
  let PUnion := pair X (K ∪ L)ᶜ
  let PK := pair X Kᶜ
  let PL := pair X Lᶜ
  let PInter := pair X (K ∩ L)ᶜ
  obtain ⟨rK, rL, sK, sL, hrK, hrL, hsK, hsL, hSquare, hGlue⟩ :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualClosedSupportH3Gluing.actual_closed_support_h3_gluing.{u}
      X K L hK hL
  refine ⟨rK, rL, sK, sL, hrK, hrL, hsK, hsL, hSquare, hGlue, ?_⟩
  let A : Set X := Kᶜ
  let B : Set X := Lᶜ
  let D : Set X := A ∩ B
  let O : Set X := A ∪ B
  let aD : chains ↥D ⟶ chains X := inclusion X D
  let aA : chains ↥A ⟶ chains X := inclusion X A
  let aB : chains ↥B ⟶ chains X := inclusion X B
  let aO : chains ↥O ⟶ chains X := inclusion X O
  let sumMap : chains ↥A ⊞ chains ↥B ⟶ chains X := biprod.desc aA aB
  let S := image sumMap
  let iS : S ⟶ chains X := image.ι sumMap
  let DQ := cokernel aD
  let AQ := cokernel aA
  let BQ := cokernel aB
  let SQ := cokernel iS
  let OQ := cokernel aO
  let H3 := HomologicalComplex.homologyFunctor (ModuleCat.{u} ℚ) (ComplexShape.down ℕ) 3
  let H4 := HomologicalComplex.homologyFunctor (ModuleCat.{u} ℚ) (ComplexShape.down ℕ) 4
  have hA : IsOpen A := hK.isOpen_compl
  have hB : IsOpen B := hL.isOpen_compl
  obtain ⟨iSO, hiSO, _hiSO2, hiSO3⟩ := actual_union_small_image_factor_h2_h3 X A B hA hB
  change iSO ≫ aO = iS at hiSO
  change IsIso (HomologicalComplex.homologyMap iSO 3) at hiSO3
  haveI : Mono iS := inferInstance
  haveI : Mono aO := by
    dsimp only [aO, inclusion]
    infer_instance
  have hKill : iS ≫ cokernel.π aO = 0 := by
    rw [← hiSO, Category.assoc, cokernel.condition, CategoryTheory.Limits.comp_zero]
  let q : SQ ⟶ OQ := cokernel.desc iS (cokernel.π aO) hKill
  have hpiq : cokernel.π iS ≫ q = cokernel.π aO := by
    simpa only [q] using (cokernel.π_desc iS (cokernel.π aO) hKill)
  obtain ⟨hq4, hKernelLift⟩ := m695_cokernel_h4_epi_and_kernel_lift
    S (chains ↥O) (chains X) iS aO iSO hiSO q hpiq hiSO3
  obtain ⟨f, g, w, hpif, hpigA, hpigB, hSE⟩ := actual_quotient_row X A B
  change cokernel.π aD ≫ f = biprod.lift (cokernel.π aA) (cokernel.π aB) at hpif
  change cokernel.π aA ≫ biprod.inl ≫ g = cokernel.π iS at hpigA
  change cokernel.π aB ≫ biprod.inr ≫ g = -cokernel.π iS at hpigB
  let raw : SQ.homology (C := ModuleCat.{u} ℚ) 4 ⟶
      DQ.homology (C := ModuleCat.{u} ℚ) 3 := hSE.δ 4 3 (by decide)
  let q4 : H4.obj SQ ⟶ H4.obj OQ := H4.map q
  let ra : H3.obj DQ ⟶ H3.obj AQ := H3.map (f ≫ (biprod.fst : AQ ⊞ BQ ⟶ AQ))
  let rb : H3.obj DQ ⟶ H3.obj BQ := H3.map (f ≫ (biprod.snd : AQ ⊞ BQ ⟶ BQ))
  letI : Epi q4 := hq4
  have hqSurj : Function.Surjective q4.hom :=
    (ModuleCat.epi_iff_surjective q4).mp inferInstance
  have hAmbientZero : H4.map (cokernel.π iS) ≫ raw = 0 :=
    m695_h4_projection_delta_zero (chains X) DQ AQ BQ SQ f g w hSE
      (cokernel.π aA) (cokernel.π iS) hpigA
  have hRawKernel : ∀ v : H4.obj SQ, q4.hom v = 0 → raw.hom v = 0 := by
    intro v hv
    obtain ⟨c, hc⟩ := hKernelLift v hv
    have hz := congrArg
      (fun k : H4.obj (chains X) ⟶ H3.obj DQ => k.hom c) hAmbientZero
    change raw.hom ((H4.map (cokernel.π iS)).hom c) = 0 at hz
    have hcTyped : (H4.map (cokernel.π iS)).hom c = v := hc
    exact (congrArg raw.hom hcTyped).symm.trans hz
  have hRawExact : ∀ z : H3.obj DQ,
      (ra.hom z = 0 ∧ rb.hom z = 0) ↔ ∃ v : H4.obj SQ, raw.hom v = z := by
    intro z
    exact m695_h3_joint_kernel_iff_raw_delta_range DQ AQ BQ SQ f g w hSE z
  obtain ⟨bar, hBarFactor, hBarExact⟩ := m695_linear_descent_exact
    (H4.obj SQ) (H4.obj OQ) (H3.obj DQ) (H3.obj AQ) (H3.obj BQ)
    q4 raw ra rb hqSurj hRawKernel hRawExact
  have hDset : (K ∪ L)ᶜ = D := by
    dsimp only [D, A, B]
    exact Set.compl_union K L
  have hOset : (K ∩ L)ᶜ = O := by
    dsimp only [O, A, B]
    exact Set.compl_inter K L
  have hUnionCmp : ∃ eUnion : PUnion.chainComplex (C := ModuleCat.{u} ℚ) R ≅ DQ,
      PUnion.chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ eUnion.hom = cokernel.π aD := by
    dsimp only [PUnion]
    rw [hDset]
    exact ⟨actual_relative_cokernel_comparison X D R,
      actual_relative_cokernel_comparison_quotient X D R⟩
  have hInterCmp : ∃ eInter : PInter.chainComplex (C := ModuleCat.{u} ℚ) R ≅ OQ,
      PInter.chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ eInter.hom = cokernel.π aO := by
    dsimp only [PInter]
    rw [hOset]
    exact ⟨actual_relative_cokernel_comparison X O R,
      actual_relative_cokernel_comparison_quotient X O R⟩
  obtain ⟨eUnion, hpiUnion⟩ := hUnionCmp
  obtain ⟨eInter, hpiInter⟩ := hInterCmp
  let eK : PK.chainComplex (C := ModuleCat.{u} ℚ) R ≅ AQ :=
    actual_relative_cokernel_comparison X A R
  let eL : PL.chainComplex (C := ModuleCat.{u} ℚ) R ≅ BQ :=
    actual_relative_cokernel_comparison X B R
  have hpiK : PK.chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ eK.hom = cokernel.π aA :=
    actual_relative_cokernel_comparison_quotient X A R
  have hpiL : PL.chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ eL.hom = cokernel.π aB :=
    actual_relative_cokernel_comparison_quotient X B R
  have hRawA : cokernel.π aD ≫ (f ≫ (biprod.fst : AQ ⊞ BQ ⟶ AQ)) = cokernel.π aA := by
    calc
      _ = (cokernel.π aD ≫ f) ≫ biprod.fst := (Category.assoc _ _ _).symm
      _ = biprod.lift (cokernel.π aA) (cokernel.π aB) ≫ biprod.fst :=
        congrArg (fun k : chains X ⟶ AQ ⊞ BQ => k ≫ biprod.fst) hpif
      _ = cokernel.π aA := biprod.lift_fst _ _
  have hRawB : cokernel.π aD ≫ (f ≫ (biprod.snd : AQ ⊞ BQ ⟶ BQ)) = cokernel.π aB := by
    calc
      _ = (cokernel.π aD ≫ f) ≫ biprod.snd := (Category.assoc _ _ _).symm
      _ = biprod.lift (cokernel.π aA) (cokernel.π aB) ≫ biprod.snd :=
        congrArg (fun k : chains X ⟶ AQ ⊞ BQ => k ≫ biprod.snd) hpif
      _ = cokernel.π aB := biprod.lift_snd _ _
  have hCommK : eUnion.hom ≫ (f ≫ (biprod.fst : AQ ⊞ BQ ⟶ AQ)) = rK ≫ eK.hom :=
    m695_pi_normalized_map_commute (chains X)
      (PUnion.chainComplex (C := ModuleCat.{u} ℚ) R)
      (PK.chainComplex (C := ModuleCat.{u} ℚ) R) DQ AQ
      (PUnion.chainComplexπ (C := ModuleCat.{u} ℚ) R)
      (PK.chainComplexπ (C := ModuleCat.{u} ℚ) R) (cokernel.π aD) (cokernel.π aA)
      eUnion eK rK (f ≫ biprod.fst) hpiUnion hpiK hrK hRawA
  have hCommL : eUnion.hom ≫ (f ≫ (biprod.snd : AQ ⊞ BQ ⟶ BQ)) = rL ≫ eL.hom :=
    m695_pi_normalized_map_commute (chains X)
      (PUnion.chainComplex (C := ModuleCat.{u} ℚ) R)
      (PL.chainComplex (C := ModuleCat.{u} ℚ) R) DQ BQ
      (PUnion.chainComplexπ (C := ModuleCat.{u} ℚ) R)
      (PL.chainComplexπ (C := ModuleCat.{u} ℚ) R) (cokernel.π aD) (cokernel.π aB)
      eUnion eL rL (f ≫ biprod.snd) hpiUnion hpiL hrL hRawB
  let EU := H3.mapIso eUnion
  let EI := H4.mapIso eInter
  let EK := H3.mapIso eK
  let EL := H3.mapIso eL
  have hCommK3 : EU.hom ≫ ra = H3.map rK ≫ EK.hom := by
    change H3.map eUnion.hom ≫ H3.map (f ≫ biprod.fst) = H3.map rK ≫ H3.map eK.hom
    simpa only [H3.map_comp] using
      (congrArg
        (fun k : PUnion.chainComplex (C := ModuleCat.{u} ℚ) R ⟶ AQ => H3.map k) hCommK)
  have hCommL3 : EU.hom ≫ rb = H3.map rL ≫ EL.hom := by
    change H3.map eUnion.hom ≫ H3.map (f ≫ biprod.snd) = H3.map rL ≫ H3.map eL.hom
    simpa only [H3.map_comp] using
      (congrArg
        (fun k : PUnion.chainComplex (C := ModuleCat.{u} ℚ) R ⟶ BQ => H3.map k) hCommL)
  let δ : (PInter.chainComplex (C := ModuleCat.{u} ℚ) R).homology
      (C := ModuleCat.{u} ℚ) 4 ⟶
      (PUnion.chainComplex (C := ModuleCat.{u} ℚ) R).homology
        (C := ModuleCat.{u} ℚ) 3 := m695_iso_transport_delta EU EI bar
  have hExact : ∀ z : (PUnion.chainComplex (C := ModuleCat.{u} ℚ) R).homology
      (C := ModuleCat.{u} ℚ) 3,
      ((HomologicalComplex.homologyMap rK 3).hom z = 0 ∧
        (HomologicalComplex.homologyMap rL 3).hom z = 0) ↔
      ∃ v : (PInter.chainComplex (C := ModuleCat.{u} ℚ) R).homology
          (C := ModuleCat.{u} ℚ) 4, δ.hom v = z :=
    m695_iso_transport_exact
      (H3.obj DQ) (H4.obj OQ)
      (H3.obj (PUnion.chainComplex (C := ModuleCat.{u} ℚ) R))
      (H4.obj (PInter.chainComplex (C := ModuleCat.{u} ℚ) R))
      (H3.obj AQ) (H3.obj BQ)
      (H3.obj (PK.chainComplex (C := ModuleCat.{u} ℚ) R))
      (H3.obj (PL.chainComplex (C := ModuleCat.{u} ℚ) R))
      EU EI EK EL bar ra rb (H3.map rK) (H3.map rL) hCommK3 hCommL3 hBarExact
  refine ⟨δ, hExact, ?_⟩
  refine ⟨iSO, hiSO, hiSO3, q, hpiq, hq4, f, g, w, hpif, hpigA, hpigB, hSE,
    eUnion, hpiUnion, eInter, hpiInter, ?_⟩
  change q4 ≫ EI.inv ≫ δ ≫ EU.hom = raw
  exact m695_iso_transport_delta_normalization
    (H3.obj DQ) (H4.obj OQ)
    (H3.obj (PUnion.chainComplex (C := ModuleCat.{u} ℚ) R))
    (H4.obj (PInter.chainComplex (C := ModuleCat.{u} ℚ) R))
    (H4.obj SQ) EU EI bar q4 raw hBarFactor

end KnotHolonomy.ProofExecution20261021.Task0304ActualClosedSupportMVH4H3
