import KnotHolonomy.ProofExecution20261021.Task0304ActualRelativeH3Excision
import KnotHolonomy.ProofExecution20261021.Task0304ActualClosedSupportMVH4H3
import KnotHolonomy.ProofExecution20261021.Task0304ActualOpenE3H3Zero
import KnotHolonomy.ProofExecution20261021.Task0304ActualSmallUnionH4Epi
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Batteries.Tactic.OpenPrivate

/-! Source-only draft. Canonical relative chart transport with a coordinate-ball H4 branch.
No native elaboration, kernel, or canonical-adoption assertion accompanies this source. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair

open private M669Internal.qR M669Internal.qC M669Internal.qChains
  M669Internal.m669_subset_chain_mono M669Internal.m669_open_cover_pair_h3
  M669MVInternal.m669_doubleSubtypeRight
  M669MVInternal.m669_actual_nested_subset_small_shortExact
  M669H3Internal.actual_small_full_h3_comparison
  M669LESInternal.m669_relative_h3_cokernel_comparison
  M669QuotientInternal.m669_double_cokernel_iso
  from KnotHolonomy.ProofExecution20261021.Task0304ActualRelativeH3Excision
open private M661RelativeComparison.actual_relative_cokernel_comparison
  M661RelativeComparison.actual_relative_cokernel_comparison_quotient
  from KnotHolonomy.ProofExecution20261021.Task0304ActualEuclideanRelativeH3

namespace M760RelativeTransport

private theorem relative_cokernel_h4_epi
    (A S X : ChainComplex (ModuleCat.{u} ℚ) ℕ)
    (a : A ⟶ S) (b : A ⟶ X) (i : S ⟶ X)
    (w : a ≫ i = b) [Mono a] [Mono b]
    (q : cokernel a ⟶ cokernel b)
    (hq : cokernel.π a ≫ q = i ≫ cokernel.π b)
    (h4 : Epi (HomologicalComplex.homologyMap i 4))
    (h3 : Mono (HomologicalComplex.homologyMap i 3)) :
    Epi (HomologicalComplex.homologyMap q 4) := by
  let S1 : ShortComplex (ChainComplex (ModuleCat.{u} ℚ) ℕ) :=
    ShortComplex.mk a (cokernel.π a) (cokernel.condition a)
  let S2 : ShortComplex (ChainComplex (ModuleCat.{u} ℚ) ℕ) :=
    ShortComplex.mk b (cokernel.π b) (cokernel.condition b)
  have hS1 : S1.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel S1 (cokernelIsCokernel a)
      mono_f := by change Mono a; infer_instance
      epi_g := by change Epi (cokernel.π a); infer_instance }
  have hS2 : S2.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel S2 (cokernelIsCokernel b)
      mono_f := by change Mono b; infer_instance
      epi_g := by change Epi (cokernel.π b); infer_instance }
  let φ : S1 ⟶ S2 :=
    { τ₁ := 𝟙 A
      τ₂ := i
      τ₃ := q
      comm₁₂ := by
        change (𝟙 A) ≫ b = a ≫ i
        simpa only [Category.id_comp] using w.symm
      comm₂₃ := by
        change i ≫ cokernel.π b = cokernel.π a ≫ q
        exact hq.symm }
  letI : Epi (HomologicalComplex.homologyMap i 4) := h4
  letI : Mono (HomologicalComplex.homologyMap i 3) := h3
  change Epi (HomologicalComplex.homologyMap φ.τ₃ 4)
  apply HomologicalComplex.HomologySequence.epi_homologyMap_τ₃ φ hS1 hS2 (4 : ℕ)
  · change Epi (HomologicalComplex.homologyMap i 4)
    infer_instance
  · intro j hij
    have hj : j = 3 := by
      change Nat.succ j = Nat.succ 3 at hij
      exact Nat.succ.inj hij
    subst j
    change Epi (HomologicalComplex.homologyMap (𝟙 A) 3)
    infer_instance
  · intro j hij
    have hj : j = 3 := by
      change Nat.succ j = Nat.succ 3 at hij
      exact Nat.succ.inj hij
    subst j
    change Mono (HomologicalComplex.homologyMap i 3)
    infer_instance

private theorem open_cover_pair_h3_h4epi
    (X : Type u) [TopologicalSpace X] (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ) :
    let AU : Set ↥U := Set.ofPred (fun a : ↥U => a.val ∈ V)
    let PU := actualSingularPair ↥U AU
    let PX := actualSingularPair X V
    ∃ F : PU.chainComplex M669Internal.qR ⟶ PX.chainComplex M669Internal.qR,
      PU.chainComplexπ M669Internal.qR ≫ F = M669Internal.qC.map (actualSubsetInclusion X U) ≫ PX.chainComplexπ M669Internal.qR ∧
        IsIso (HomologicalComplex.homologyMap F 3) ∧
          Epi (HomologicalComplex.homologyMap F 4) := by
  classical
  dsimp only
  let AU : Set ↥U := Set.ofPred (fun a : ↥U => a.val ∈ V)
  let PU := actualSingularPair ↥U AU
  let PX := actualSingularPair X V
  let CU := M669Internal.qChains ↥U
  let CV := M669Internal.qChains ↥V
  let CX := M669Internal.qChains X
  let CA := M669Internal.qChains ↥AU
  let aU : CA ⟶ CU := M669Internal.qC.map (actualSubsetInclusion ↥U AU)
  let aV : CA ⟶ CV := M669Internal.qC.map (M669MVInternal.m669_doubleSubtypeRight X U V)
  let gU : CU ⟶ CX := M669Internal.qC.map (actualSubsetInclusion X U)
  let gV : CV ⟶ CX := M669Internal.qC.map (actualSubsetInclusion X V)
  let f : CU ⊞ CV ⟶ CX := biprod.desc gU gV
  let S := image f
  let σ : CU ⊞ CV ⟶ S := factorThruImage f
  let i : S ⟶ CX := image.ι f
  let v : CV ⟶ S := biprod.inr ≫ σ
  obtain ⟨hzero, hSES⟩ := M669MVInternal.m669_actual_nested_subset_small_shortExact X U V
  change (ShortComplex.mk (biprod.lift aU (-aV)) σ hzero).ShortExact at hSES
  haveI : Mono gV := M669Internal.m669_subset_chain_mono X V
  have hvfac : v ≫ i = gV := by
    simp only [v, Category.assoc, σ, i, image.fac, f, biprod.inr_desc]
  haveI : Mono (v ≫ i) := by rw [hvfac]; infer_instance
  letI : Mono v := mono_of_mono v i
  have h3 : IsIso (HomologicalComplex.homologyMap i 3) :=
    M669H3Internal.actual_small_full_h3_comparison.{u} X U V hU hV hcover
  have h2 : IsIso (HomologicalComplex.homologyMap i 2) :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualSmallFullH2Comparison.actual_small_full_h2_comparison.{u}
      X U V hU hV hcover
  letI : IsIso (HomologicalComplex.homologyMap i 2) := h2
  obtain ⟨q, hq, hqIso⟩ := M669LESInternal.m669_relative_h3_cokernel_comparison CV S CX
    v gV i hvfac h3 (inferInstance : Mono (HomologicalComplex.homologyMap i 2))
  have h4 : Epi (HomologicalComplex.homologyMap i 4) :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualSmallUnionH4Epi.actual_small_union_h4_epi.{u}
      X U V hU hV hcover
  letI : IsIso (HomologicalComplex.homologyMap i 3) := h3
  have hqEpi : Epi (HomologicalComplex.homologyMap q 4) :=
    relative_cokernel_h4_epi CV S CX v gV i hvfac q hq h4
      (inferInstance : Mono (HomologicalComplex.homologyMap i 3))
  obtain ⟨e, he⟩ := M669QuotientInternal.m669_double_cokernel_iso CA CU CV S aU aV σ hzero hSES
  let G : cokernel aU ⟶ cokernel gV := e.hom ≫ q
  have hGπ : cokernel.π aU ≫ G = gU ≫ cokernel.π gV := by
    calc
      cokernel.π aU ≫ G = (cokernel.π aU ≫ e.hom) ≫ q := by
        simp only [G, Category.assoc]
      _ = (biprod.inl ≫ σ ≫ cokernel.π v) ≫ q := by rw [he]
      _ = biprod.inl ≫ σ ≫ (cokernel.π v ≫ q) := by simp only [Category.assoc]
      _ = biprod.inl ≫ σ ≫ (i ≫ cokernel.π gV) := by rw [hq]
      _ = biprod.inl ≫ (σ ≫ i) ≫ cokernel.π gV := by simp only [Category.assoc]
      _ = biprod.inl ≫ f ≫ cokernel.π gV := by rw [show σ ≫ i = f from image.fac f]
      _ = gU ≫ cokernel.π gV := by
        exact (Category.assoc _ _ _).symm.trans
          (congrArg (fun k => k ≫ cokernel.π gV) (biprod.inl_desc gU gV))
  let eU : PU.chainComplex M669Internal.qR ≅ cokernel aU :=
    M661RelativeComparison.actual_relative_cokernel_comparison ↥U AU M669Internal.qR
  let eX : PX.chainComplex M669Internal.qR ≅ cokernel gV :=
    M661RelativeComparison.actual_relative_cokernel_comparison X V M669Internal.qR
  have hUπ : PU.chainComplexπ M669Internal.qR ≫ eU.hom = cokernel.π aU :=
    M661RelativeComparison.actual_relative_cokernel_comparison_quotient ↥U AU M669Internal.qR
  have hXπ : PX.chainComplexπ M669Internal.qR ≫ eX.hom = cokernel.π gV :=
    M661RelativeComparison.actual_relative_cokernel_comparison_quotient X V M669Internal.qR
  have hXπinv : cokernel.π gV ≫ eX.inv = PX.chainComplexπ M669Internal.qR := by
    rw [← hXπ, Category.assoc, eX.hom_inv_id, Category.comp_id]
  let F : PU.chainComplex M669Internal.qR ⟶ PX.chainComplex M669Internal.qR := eU.hom ≫ G ≫ eX.inv
  have hFπ : PU.chainComplexπ M669Internal.qR ≫ F = gU ≫ PX.chainComplexπ M669Internal.qR := by
    change PU.chainComplexπ M669Internal.qR ≫ (eU.hom ≫ (G ≫ eX.inv)) = _
    calc
      PU.chainComplexπ M669Internal.qR ≫ (eU.hom ≫ (G ≫ eX.inv)) =
          (PU.chainComplexπ M669Internal.qR ≫ eU.hom) ≫ (G ≫ eX.inv) :=
        (Category.assoc _ _ _).symm
      _ = cokernel.π aU ≫ (G ≫ eX.inv) :=
        congrArg (fun k => k ≫ (G ≫ eX.inv)) hUπ
      _ = (cokernel.π aU ≫ G) ≫ eX.inv := (Category.assoc _ _ _).symm
      _ = (gU ≫ cokernel.π gV) ≫ eX.inv :=
        congrArg (fun k => k ≫ eX.inv) hGπ
      _ = gU ≫ (cokernel.π gV ≫ eX.inv) := Category.assoc _ _ _
      _ = gU ≫ PX.chainComplexπ M669Internal.qR := congrArg (fun k => gU ≫ k) hXπinv
  letI : IsIso (HomologicalComplex.homologyMap q 3) := hqIso
  have hFIso : IsIso (HomologicalComplex.homologyMap F 3) := by
    dsimp only [F, G]
    simp only [HomologicalComplex.homologyMap_comp]
    infer_instance
  letI : Epi (HomologicalComplex.homologyMap q 4) := hqEpi
  have hFEpi : Epi (HomologicalComplex.homologyMap F 4) := by
    dsimp only [F, G]
    simp only [HomologicalComplex.homologyMap_comp]
    infer_instance
  exact ⟨F, hFπ, hFIso, hFEpi⟩

end M760RelativeTransport

/- AUTHOR support: actual chart-induced canonical pair isomorphism. -/
namespace M760ChartPairIsoSupport

private abbrev chartImage
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (U : Set X) (V : Set Y) (h : ↥U ≃ₜ ↥V) (K : Set X) : Set Y :=
  (fun x : ↥U => (h x).val) '' Set.ofPred (fun x : ↥U => x.val ∈ K)

/-- The ambient image J, with its actual subtype coercion, detects precisely
membership in K on the source chart. -/
private theorem chartImage_mem_iff
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (U : Set X) (V : Set Y) (h : ↥U ≃ₜ ↥V) (K : Set X) (x : ↥U) :
    x.val ∈ K ↔ (h x).val ∈ chartImage U V h K := by
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨z, hz, hzx⟩
    have hz_eq : z = x := h.injective (Subtype.ext hzx)
    have hzK : z.val ∈ K := hz
    simpa only [hz_eq] using hzK

private theorem chartImage_subset_target
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (U : Set X) (V : Set Y) (h : ↥U ≃ₜ ↥V) (K : Set X) :
    chartImage U V h K ⊆ V := by
  rintro y ⟨x, _hx, rfl⟩
  exact (h x).property

/-- The forward map is literally h on the inner subtype; this is not an
independently chosen homeomorphism of the complements. -/
private def chartComplementHomeomorph
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (U : Set X) (V : Set Y) (h : ↥U ≃ₜ ↥V) (K : Set X) :
    ↥(Set.ofPred (fun x : ↥U => x.val ∉ K)) ≃ₜ
      ↥(Set.ofPred (fun y : ↥V => y.val ∉ chartImage U V h K)) :=
  h.subtype
    (p := fun x : ↥U => x.val ∉ K)
    (q := fun y : ↥V => y.val ∉ chartImage U V h K)
    (fun x => not_congr (chartImage_mem_iff U V h K x))

/-- The actual canonical relative chain isomorphism induced by the chart.
T2, compactness, and K contained in the source are not needed for this branch.
They remain hypotheses of the main compact-support transport theorem. -/
private theorem actual_chart_pair_chain_iso
    (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) (K : Set X) :
    let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
    let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
      (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
    let U : Set X := e.source
    let V : Set Y := e.target
    let h : ↥U ≃ₜ ↥V := e.toHomeomorphSourceTarget
    let KS : Set ↥U := Set.ofPred (fun x : ↥U => x.val ∈ K)
    let J : Set Y := (fun x : ↥U => (h x).val) '' KS
    let AU : Set ↥U := Set.ofPred (fun x : ↥U => x.val ∉ K)
    let AV : Set ↥V := Set.ofPred (fun y : ↥V => y.val ∉ J)
    let PU := actualSingularPair ↥U AU
    let PV := actualSingularPair ↥V AV
    let chart : TopCat.of ↥U ⟶ TopCat.of ↥V :=
      TopCat.ofHom (h : C(↥U, ↥V))
    ∃ Phi : PU.chainComplex (C := ModuleCat.{u} ℚ) R ≅
        PV.chainComplex (C := ModuleCat.{u} ℚ) R,
      PU.chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ Phi.hom =
        C.map chart ≫ PV.chainComplexπ (C := ModuleCat.{u} ℚ) R := by
  dsimp only
  let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
  let U : Set X := e.source
  let V : Set Y := e.target
  let h : ↥U ≃ₜ ↥V := e.toHomeomorphSourceTarget
  let J : Set Y := chartImage U V h K
  let AU : Set ↥U := Set.ofPred (fun x : ↥U => x.val ∉ K)
  let AV : Set ↥V := Set.ofPred (fun y : ↥V => y.val ∉ J)
  let PU := actualSingularPair ↥U AU
  let PV := actualSingularPair ↥V AV
  let hA : ↥AU ≃ₜ ↥AV := chartComplementHomeomorph U V h K
  have hSquare :
      TopCat.ofHom (hA : C(↥AU, ↥AV)) ≫ actualSubsetInclusion ↥V AV =
        actualSubsetInclusion ↥U AU ≫ TopCat.ofHom (h : C(↥U, ↥V)) := by
    ext x
    rfl
  let leftIso : PU.left ≅ PV.left :=
    TopCat.toSSet.mapIso
      (TopCat.isoOfHomeo (X := TopCat.of ↥AU) (Y := TopCat.of ↥AV) hA)
  let rightIso : PU.right ≅ PV.right :=
    TopCat.toSSet.mapIso
      (TopCat.isoOfHomeo (X := TopCat.of ↥U) (Y := TopCat.of ↥V) h)
  let pairIso : PU ≅ PV :=
    MorphismProperty.Arrow.isoMk leftIso rightIso (by
      change TopCat.toSSet.map (TopCat.ofHom (hA : C(↥AU, ↥AV))) ≫
          TopCat.toSSet.map (actualSubsetInclusion ↥V AV) =
        TopCat.toSSet.map (actualSubsetInclusion ↥U AU) ≫
          TopCat.toSSet.map (TopCat.ofHom (h : C(↥U, ↥V)))
      rw [← TopCat.toSSet.map_comp, ← TopCat.toSSet.map_comp]
      exact congrArg (fun f : TopCat.of ↥AU ⟶ TopCat.of ↥V => TopCat.toSSet.map f) hSquare)
  let Rel : SSetPair.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
    (SSetPair.chainComplexFunctor (ModuleCat.{u} ℚ)).obj R
  let Phi : PU.chainComplex (C := ModuleCat.{u} ℚ) R ≅
      PV.chainComplex (C := ModuleCat.{u} ℚ) R := Rel.mapIso pairIso
  refine ⟨Phi, ?_⟩
  have hpi :=
    ((SSetPair.chainComplexFunctorπ (ModuleCat.{u} ℚ)).app R).naturality pairIso.hom
  change PU.chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ Rel.map pairIso.hom =
    SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (h : C(↥U, ↥V)))) R ≫
      PV.chainComplexπ (C := ModuleCat.{u} ℚ) R
  change SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (h : C(↥U, ↥V)))) R ≫
      PV.chainComplexπ (C := ModuleCat.{u} ℚ) R =
    PU.chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ Rel.map pairIso.hom at hpi
  exact hpi.symm

end M760ChartPairIsoSupport

namespace M760RelativeTransport

private theorem chart_image_eq
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) (K : Set X) (hK : K ⊆ e.source) :
    M760ChartPairIsoSupport.chartImage e.source e.target e.toHomeomorphSourceTarget K =
      e '' K := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.val, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hK hx⟩, hx, rfl⟩

private theorem cover_with_complement
    {X : Type u} (U K : Set X) (hK : K ⊆ U) : U ∪ Kᶜ = Set.univ := by
  classical
  ext x
  simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
  by_cases hx : x ∈ K
  · exact Or.inl (hK hx)
  · exact Or.inr hx

end M760RelativeTransport

namespace M760RelativeTransport

private theorem chart_h3_packet :
  let E := EuclideanSpace ℝ (Fin 3)
  let Y : Type u := ULift.{u} E
  let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
  let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
    (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
  ∀ (X : Type u) [TopologicalSpace X] [T2Space X]
    (e : OpenPartialHomeomorph X Y) (K : Set X), IsCompact K → K ⊆ e.source →
  let U : Set X := e.source
  let V : Set Y := e.target
  let h : ↥U ≃ₜ ↥V := e.toHomeomorphSourceTarget
  let KS : Set ↥U := Set.ofPred (fun x : ↥U => x.val ∈ K)
  let J : Set Y := (fun x : ↥U => (h x).val) '' KS
  let AU : Set ↥U := Set.ofPred (fun x : ↥U => x.val ∉ K)
  let AV : Set ↥V := Set.ofPred (fun y : ↥V => y.val ∉ J)
  let PU := KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair ↥U AU
  let PV := KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair ↥V AV
  let PX := KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair X (Kᶜ)
  let PY := KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair Y (Jᶜ)
  let iU : TopCat.of ↥U ⟶ TopCat.of X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let iV : TopCat.of ↥V ⟶ TopCat.of Y := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let chart : TopCat.of ↥U ⟶ TopCat.of ↥V := TopCat.ofHom ⟨h, h.continuous⟩
  J = e '' K ∧ IsCompact J ∧ J ⊆ V ∧
  ∃ (FX : PU.chainComplex (C := ModuleCat.{u} ℚ) R ⟶ PX.chainComplex (C := ModuleCat.{u} ℚ) R)
    (FY : PV.chainComplex (C := ModuleCat.{u} ℚ) R ⟶ PY.chainComplex (C := ModuleCat.{u} ℚ) R)
    (Phi : PU.chainComplex (C := ModuleCat.{u} ℚ) R ≅ PV.chainComplex (C := ModuleCat.{u} ℚ) R),
    PU.chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ FX =
      C.map iU ≫ PX.chainComplexπ (C := ModuleCat.{u} ℚ) R ∧
    PV.chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ FY =
      C.map iV ≫ PY.chainComplexπ (C := ModuleCat.{u} ℚ) R ∧
    PU.chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ Phi.hom =
      C.map chart ≫ PV.chainComplexπ (C := ModuleCat.{u} ℚ) R ∧
    IsIso (HomologicalComplex.homologyMap FX 3) ∧
    IsIso (HomologicalComplex.homologyMap FY 3) ∧
    ∃ chi3 : (PX.chainComplex (C := ModuleCat.{u} ℚ) R).homology 3 ≅
        (PY.chainComplex (C := ModuleCat.{u} ℚ) R).homology 3,
      HomologicalComplex.homologyMap FX 3 ≫ chi3.hom =
        HomologicalComplex.homologyMap Phi.hom 3 ≫ HomologicalComplex.homologyMap FY 3 := by
  classical
  dsimp only
  intro X _ _ e K hK hKsource
  let E := EuclideanSpace ℝ (Fin 3)
  let Y : Type u := ULift.{u} E
  let U : Set X := e.source
  let V : Set Y := e.target
  let h : ↥U ≃ₜ ↥V := e.toHomeomorphSourceTarget
  let J : Set Y := M760ChartPairIsoSupport.chartImage U V h K
  have hJeq : J = e '' K := chart_image_eq e K hKsource
  have hJcompact : IsCompact J := by
    rw [hJeq]
    exact hK.image_of_continuousOn (e.continuousOn.mono hKsource)
  have hJtarget : J ⊆ V := M760ChartPairIsoSupport.chartImage_subset_target U V h K
  have hUcover : U ∪ Kᶜ = Set.univ := cover_with_complement U K hKsource
  have hVcover : V ∪ Jᶜ = Set.univ := cover_with_complement V J hJtarget
  obtain ⟨FX, hFX, hFXiso⟩ := M669Internal.m669_open_cover_pair_h3 X U (Kᶜ)
    e.open_source hK.isClosed.isOpen_compl hUcover
  obtain ⟨FY, hFY, hFYiso⟩ := M669Internal.m669_open_cover_pair_h3 Y V (Jᶜ)
    e.open_target hJcompact.isClosed.isOpen_compl hVcover
  obtain ⟨Phi, hPhi⟩ := M760ChartPairIsoSupport.actual_chart_pair_chain_iso X Y e K
  letI : IsIso (HomologicalComplex.homologyMap FX 3) := hFXiso
  letI : IsIso (HomologicalComplex.homologyMap FY 3) := hFYiso
  let chi3 :=
    (asIso (HomologicalComplex.homologyMap FX 3)).symm ≪≫
      asIso (HomologicalComplex.homologyMap Phi.hom 3) ≪≫
      asIso (HomologicalComplex.homologyMap FY 3)
  refine ⟨hJeq, hJcompact, hJtarget, FX, FY, Phi,
    hFX, hFY, hPhi, hFXiso, hFYiso, chi3, ?_⟩
  simp [chi3, Category.assoc]

end M760RelativeTransport

/-!
M760 bounded AUTHOR fragment. Inline after the already closed
M760ChartPairIsoSupport.chartImage/chartImage_mem_iff and
M760RelativeTransport.chart_image_eq helpers. The enclosing source supplies
The enclosing noncomputable context, global u, and imports/opens are supplied.
The actual canonical pair LES is used directly.
-/

namespace M760BallPairZeroSupport

open private M661Internal.actual_higher_homology_zero_of_contractible
  from KnotHolonomy.ProofExecution20261021.Task0304ActualEuclideanRelativeH3

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev X3 : Type u := ULift.{u} E3
private abbrev RQ : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
private abbrev chainFunctor : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj RQ
private abbrev chains (T : Type u) [TopologicalSpace T] :
    ChainComplex (ModuleCat.{u} ℚ) ℕ := chainFunctor.obj (TopCat.of T)

private theorem actual_ball_pair_h4_zero
    (X : Type u) [TopologicalSpace X] [T2Space X]
    (e : OpenPartialHomeomorph X X3.{u}) (K : Set X)
    (hK : IsCompact K) (hKs : K ⊆ e.source)
    (c : E3) (r : ℝ) (hr : 0 < r)
    (hBt : Set.ofPred (fun y : X3.{u} => dist y.down c < r) ⊆ e.target)
    (_hJB :
      M760ChartPairIsoSupport.chartImage e.source e.target
        e.toHomeomorphSourceTarget K ⊆
          Set.ofPred (fun y : X3.{u} => dist y.down c < r)) :
    let B : Set X3.{u} := Set.ofPred (fun y : X3.{u} => dist y.down c < r)
    let UB : Set X := e.source ∩ e ⁻¹' B
    let AB : Set ↥UB := Set.ofPred (fun x : ↥UB => x.val ∉ K)
    let PB :=
      KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair
        ↥UB AB
    IsZero ((PB.chainComplex (C := ModuleCat.{u} ℚ) RQ).homology 4) := by
  dsimp only
  let B : Set X3.{u} := Set.ofPred (fun y : X3.{u} => dist y.down c < r)
  let UB : Set X := e.source ∩ e ⁻¹' B
  let AB : Set ↥UB := Set.ofPred (fun x : ↥UB => x.val ∉ K)
  let h : ↥e.source ≃ₜ ↥e.target := e.toHomeomorphSourceTarget
  let J : Set X3.{u} :=
    M760ChartPairIsoSupport.chartImage e.source e.target h K
  have hJcompact : IsCompact J := by
    change IsCompact
      (M760ChartPairIsoSupport.chartImage e.source e.target
        e.toHomeomorphSourceTarget K)
    rw [M760RelativeTransport.chart_image_eq e K hKs]
    exact hK.image_of_continuousOn (e.continuousOn.mono hKs)
  have hBopen : IsOpen B := by
    exact isOpen_lt (continuous_uliftDown.dist continuous_const) continuous_const
  let W : Set X3.{u} := B ∩ Jᶜ
  have hWopen : IsOpen W := hBopen.inter hJcompact.isClosed.isOpen_compl
  let eUB : ↥UB ≃ₜ ↥B :=
    (e.symm.homeomorphOfImageSubsetSource hBt
      (e.symm_image_eq_source_inter_preimage hBt)).symm
  let eBphys : ↥B ≃ₜ ↥(Metric.ball c r) :=
    (Homeomorph.ulift : X3.{u} ≃ₜ E3).subtype (fun _ => Iff.rfl)
  letI : ContractibleSpace ↥(Metric.ball c r) :=
    (convex_ball c r).contractibleSpace
      ⟨c, by change dist c c < r; simpa only [dist_self] using hr⟩
  letI : ContractibleSpace ↥UB := (eUB.trans eBphys).contractibleSpace
  have hUB4 : IsZero ((chains ↥UB).homology 4) :=
    M661Internal.actual_higher_homology_zero_of_contractible.{u} ↥UB 4 (by decide)
  let eAB0 : ↥AB ≃ₜ {y : ↥B // y.val ∉ J} :=
    eUB.subtype (fun x => by
      change x.val ∉ K ↔ (h ⟨x.val, x.prop.1⟩).val ∉ J
      exact not_congr
        (M760ChartPairIsoSupport.chartImage_mem_iff
          e.source e.target h K ⟨x.val, x.prop.1⟩))
  let flatten : {y : ↥B // y.val ∉ J} ≃ₜ ↥W :=
    { toFun := fun y => ⟨y.val.val, ⟨y.val.prop, y.prop⟩⟩
      invFun := fun y => ⟨⟨y.val, y.prop.1⟩, y.prop.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by
        exact
          (show Continuous
            (fun y : {y : ↥B // y.val ∉ J} => y.val.val) from
              continuous_subtype_val.comp continuous_subtype_val).subtype_mk
            (fun y => ⟨y.val.prop, y.prop⟩)
      continuous_invFun := by
        exact
          ((continuous_subtype_val : Continuous (fun y : ↥W => y.val)).subtype_mk
            (fun y => y.prop.1)).subtype_mk (fun y => y.prop.2) }
  let eAB : ↥AB ≃ₜ ↥W := eAB0.trans flatten
  have hOpen :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualOpenE3H3Zero.actual_open_e3_h3_zero.{u}
  dsimp only at hOpen
  have hW3 : IsZero ((chains ↥W).homology 3) := hOpen.1 W hWopen
  let homologyIso : (chains ↥AB).homology 3 ≅ (chains ↥W).homology 3 :=
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} ℚ)
      (ComplexShape.down ℕ) 3).mapIso
        (chainFunctor.mapIso
          (TopCat.isoOfHomeo
            (X := TopCat.of ↥AB) (Y := TopCat.of ↥W) eAB))
  have hAB3 : IsZero ((chains ↥AB).homology 3) := hW3.of_iso homologyIso
  let PB :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair
      ↥UB AB
  have hUB4' : IsZero (PB.right.homology (C := ModuleCat.{u} ℚ) RQ 4) := hUB4
  have hAB3' : IsZero (PB.left.homology (C := ModuleCat.{u} ℚ) RQ 3) := hAB3
  exact
    (PB.homology_exact₃ RQ 4 3 (by decide)).isZero_of_both_isZero hUB4' hAB3'

end M760BallPairZeroSupport

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualChartCompactSupportTransport
open M760RelativeTransport

/-- Canonical relative H3 transport through an actual chart, and the
coordinate-ball-contained H4-vanishing branch. -/
theorem actual_chart_compact_support_transport :
  let E := EuclideanSpace ℝ (Fin 3)
  let Y : Type u := ULift.{u} E
  let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
  let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
    (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
  ∀ (X : Type u) [TopologicalSpace X] [T2Space X]
    (e : OpenPartialHomeomorph X Y) (K : Set X), IsCompact K → K ⊆ e.source →
  let U : Set X := e.source
  let V : Set Y := e.target
  let h : ↥U ≃ₜ ↥V := e.toHomeomorphSourceTarget
  let KS : Set ↥U := Set.ofPred (fun x : ↥U => x.val ∈ K)
  let J : Set Y := (fun x : ↥U => (h x).val) '' KS
  let AU : Set ↥U := Set.ofPred (fun x : ↥U => x.val ∉ K)
  let AV : Set ↥V := Set.ofPred (fun y : ↥V => y.val ∉ J)
  let PU := KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair ↥U AU
  let PV := KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair ↥V AV
  let PX := KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair X (Kᶜ)
  let PY := KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair Y (Jᶜ)
  let iU : TopCat.of ↥U ⟶ TopCat.of X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let iV : TopCat.of ↥V ⟶ TopCat.of Y := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let chart : TopCat.of ↥U ⟶ TopCat.of ↥V := TopCat.ofHom ⟨h, h.continuous⟩
  J = e '' K ∧ IsCompact J ∧ J ⊆ V ∧
  ∃ (FX : PU.chainComplex (C := ModuleCat.{u} ℚ) R ⟶ PX.chainComplex (C := ModuleCat.{u} ℚ) R)
    (FY : PV.chainComplex (C := ModuleCat.{u} ℚ) R ⟶ PY.chainComplex (C := ModuleCat.{u} ℚ) R)
    (Phi : PU.chainComplex (C := ModuleCat.{u} ℚ) R ≅ PV.chainComplex (C := ModuleCat.{u} ℚ) R),
    PU.chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ FX =
      C.map iU ≫ PX.chainComplexπ (C := ModuleCat.{u} ℚ) R ∧
    PV.chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ FY =
      C.map iV ≫ PY.chainComplexπ (C := ModuleCat.{u} ℚ) R ∧
    PU.chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ Phi.hom =
      C.map chart ≫ PV.chainComplexπ (C := ModuleCat.{u} ℚ) R ∧
    IsIso (HomologicalComplex.homologyMap FX 3) ∧
    IsIso (HomologicalComplex.homologyMap FY 3) ∧
    ∃ chi3 : (PX.chainComplex (C := ModuleCat.{u} ℚ) R).homology 3 ≅
        (PY.chainComplex (C := ModuleCat.{u} ℚ) R).homology 3,
      HomologicalComplex.homologyMap FX 3 ≫ chi3.hom =
        HomologicalComplex.homologyMap Phi.hom 3 ≫ HomologicalComplex.homologyMap FY 3 ∧
      (∀ (c : E) (r : ℝ), 0 < r →
        let B : Set Y := Set.ofPred (fun y : Y => dist y.down c < r)
        B ⊆ e.target → J ⊆ B →
        let UB : Set X := e.source ∩ e ⁻¹' B
        let AB : Set ↥UB := Set.ofPred (fun x : ↥UB => x.val ∉ K)
        let PB := KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair ↥UB AB
        let iB : TopCat.of ↥UB ⟶ TopCat.of X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
        IsZero ((PB.chainComplex (C := ModuleCat.{u} ℚ) R).homology 4) ∧
        ∃ FB : PB.chainComplex (C := ModuleCat.{u} ℚ) R ⟶ PX.chainComplex (C := ModuleCat.{u} ℚ) R,
          PB.chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ FB =
            C.map iB ≫ PX.chainComplexπ (C := ModuleCat.{u} ℚ) R ∧
          Epi (HomologicalComplex.homologyMap FB 4) ∧
          IsZero ((PX.chainComplex (C := ModuleCat.{u} ℚ) R).homology 4)) := by
  classical
  dsimp only
  intro X _ _ e K hK hKsource
  let E := EuclideanSpace ℝ (Fin 3)
  let Y : Type u := ULift.{u} E
  let U : Set X := e.source
  let V : Set Y := e.target
  let h : ↥U ≃ₜ ↥V := e.toHomeomorphSourceTarget
  let J : Set Y := M760ChartPairIsoSupport.chartImage U V h K
  obtain ⟨hJeq, hJcompact, hJtarget, FX, FY, Phi,
    hFX, hFY, hPhi, hFXiso, hFYiso, chi3, hchi⟩ :=
      chart_h3_packet X e K hK hKsource
  refine ⟨hJeq, hJcompact, hJtarget, FX, FY, Phi,
    hFX, hFY, hPhi, hFXiso, hFYiso, chi3, hchi, ?_⟩
  intro c r hr
  intro hBtarget hJB
  let B : Set Y := Set.ofPred (fun y : Y => dist y.down c < r)
  let UB : Set X := e.source ∩ e ⁻¹' B
  have hBopen : IsOpen B :=
    isOpen_lt (continuous_uliftDown.dist continuous_const) continuous_const
  have hUBopen : IsOpen UB := e.isOpen_inter_preimage hBopen
  have hKUB : K ⊆ UB := by
    intro x hx
    refine ⟨hKsource hx, ?_⟩
    have hxJ : e x ∈ J := by
      have hJ : J = e '' K := hJeq
      rw [hJ]
      exact ⟨x, hx, rfl⟩
    exact hJB hxJ
  have hPBzero := M760BallPairZeroSupport.actual_ball_pair_h4_zero
    X e K hK hKsource c r hr hBtarget hJB
  obtain ⟨FB, hFB, _hFBiso3, hFBepi4⟩ :=
    open_cover_pair_h3_h4epi X UB (Kᶜ) hUBopen hK.isClosed.isOpen_compl
      (cover_with_complement UB K hKUB)
  letI : Epi (HomologicalComplex.homologyMap FB 4) := hFBepi4
  exact ⟨hPBzero, FB, hFB, hFBepi4,
    IsZero.of_epi (HomologicalComplex.homologyMap FB 4) hPBzero⟩

end KnotHolonomy.ProofExecution20261021.Task0304ActualChartCompactSupportTransport
