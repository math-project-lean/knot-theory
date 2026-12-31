import KnotHolonomy.ProofExecution20261113.OriginalComparisonProductsPatchWithTheirActualFirstRowsOnEveryOpenSubcover

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff NNReal ENNReal BigOperators Matrix Matrix.Norms.Elementwise Pointwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 Ball V)
open OriginalCoulombOverlapHasItsActualRelativeGauge
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 15000000
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (μ)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
open scoped BoundedContinuousFunction
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence
open OriginalGoodBallCoulombHasItsSameHolderFields (WholeWeakRow)
set_option maxHeartbeats 34000000
open OriginalWeakTransitionsRecoverTheirActualSmoothNativeRows (actualTransitionDerivative
  the_actual_four_matrix_rows_rebuild_their_real_continuous_derivative)
open scoped InnerProductSpace
set_option maxRecDepth 18000
open OriginalComparisonProductsPatchWithTheirActualFirstRowsOnEveryOpenSubcover

namespace KnotHolonomy.ProofExecution20261113.OriginalComparisonPatchesReadOneUniqueSpecialUnitaryValueThroughoutTheirInteriors

universe u

/-- Select a single value before considering any of the windows.  At points
without a witness the identity gives a total function.  Only points of
unique existence carry a pointwise characterization. -/
private theorem select_unitary_reading
    (P : E4 → SU2 → Prop) :
    ∃ G : E4 → SU2, ∀ x : E4,
      (∃! g : SU2, P x g) →
      ∀ g : SU2, P x g ↔ g = G x := by
  classical
  let G : E4 → SU2 := fun x =>
    if h : ∃ g : SU2, P x g then Classical.choose h else 1
  -- The two branches are kept local to this choice; the default
  -- never appears in the product on the good set.
  have hselected (x : E4) (h : ∃ g : SU2, P x g) :
      P x (G x) := by
    have hvalue : G x = Classical.choose h := by
      unfold G
      exact dite_eq_left h
    rw [hvalue]
    exact Classical.choose_spec h
  refine ⟨G, ?_⟩
  intro x hx
  obtain ⟨g₀, hg₀, hsingle⟩ := hx
  have hex : ∃ g : SU2, P x g := ⟨g₀, hg₀⟩
  have hG : P x (G x) := hselected x hex
  have hG₀ : G x = g₀ := hsingle (G x) hG
  intro g
  constructor
  · intro hg
    have hg' : g = g₀ := hsingle g hg
    exact hg'.trans hG₀.symm
  · intro heq
    rw [heq]
    exact hG

/-- The existential factor in a local matrix formula may depend on the
window.  Uniqueness identifies it with the previously selected value
on the very same full-measure set as the local formula. -/
private theorem read_one_patch
    (U : Set E4)
    (F : E4 → Matrix2)
    (L R G : E4 → SU2)
    (P : E4 → SU2 → Prop)
    (hchoice : ∀ x : E4,
      (∃! g : SU2, P x g) →
      ∀ g : SU2, P x g ↔ g = G x)
    (hlocal : ∀ᵐ x ∂(volume : Measure E4).restrict U,
      (∃! g : SU2, P x g) ∧
      ∃ g : SU2, P x g ∧
        F x = (L x : Matrix2) * (g : Matrix2) * (R x : Matrix2)) :
    ∀ᵐ x ∂(volume : Measure E4).restrict U,
      (∀ g : SU2, P x g ↔ g = G x) ∧
      F x = (L x : Matrix2) * (G x : Matrix2) * (R x : Matrix2) := by
  filter_upwards [hlocal] with x hx
  obtain ⟨hunique, g, hP, hF⟩ := hx
  have hread : ∀ t : SU2, P x t ↔ t = G x :=
    hchoice x hunique
  have hfactor : g = G x :=
    (hread g).mp hP
  have hmatrix : (g : Matrix2) = (G x : Matrix2) :=
    congrArg (fun t : SU2 => (t : Matrix2)) hfactor
  have hleft :
      (L x : Matrix2) * (g : Matrix2) =
      (L x : Matrix2) * (G x : Matrix2) :=
    congrArg (fun M : Matrix2 => (L x : Matrix2) * M) hmatrix
  refine ⟨hread, ?_⟩
  calc
    F x = (L x : Matrix2) * (g : Matrix2) * (R x : Matrix2) :=
      hF
    _ = (L x : Matrix2) * (G x : Matrix2) * (R x : Matrix2) :=
      congrArg (fun M : Matrix2 => M * (R x : Matrix2)) hleft

/-- Both restrictions must be moved to the intersection before their
exceptional sets can be combined.  The common matrix product need
not have a separate measurability hypothesis. -/
private theorem agree_through_common_product
    (U V' : Set E4)
    (F₁ F₂ : E4 → Matrix2)
    (L G R : E4 → SU2)
    (h₁ : ∀ᵐ x ∂(volume : Measure E4).restrict U,
      F₁ x = (L x : Matrix2) * (G x : Matrix2) * (R x : Matrix2))
    (h₂ : ∀ᵐ x ∂(volume : Measure E4).restrict V',
      F₂ x = (L x : Matrix2) * (G x : Matrix2) * (R x : Matrix2)) :
    F₁ =ᵐ[(volume : Measure E4).restrict (U ∩ V')] F₂ := by
  have hleft : U ∩ V' ⊆ U :=
    inter_subset_left
  have hright : U ∩ V' ⊆ V' :=
    inter_subset_right
  have hF₁ :
      ∀ᵐ x ∂(volume : Measure E4).restrict (U ∩ V'),
        F₁ x = (L x : Matrix2) * (G x : Matrix2) * (R x : Matrix2) :=
    ae_restrict_of_ae_restrict_of_subset hleft h₁
  have hF₂ :
      ∀ᵐ x ∂(volume : Measure E4).restrict (U ∩ V'),
        F₂ x = (L x : Matrix2) * (G x : Matrix2) * (R x : Matrix2) :=
    ae_restrict_of_ae_restrict_of_subset hright h₂
  have hboth :
      ∀ᵐ x ∂(volume : Measure E4).restrict (U ∩ V'),
        F₁ x = (L x : Matrix2) * (G x : Matrix2) * (R x : Matrix2) ∧
        F₂ x = (L x : Matrix2) * (G x : Matrix2) * (R x : Matrix2) :=
    hF₁.and hF₂
  filter_upwards [hboth] with x hx
  obtain ⟨hx₁, hx₂⟩ := hx
  calc
    F₁ x = (L x : Matrix2) * (G x : Matrix2) * (R x : Matrix2) :=
      hx₁
    _ = F₂ x :=
      hx₂.symm

/-- Countability enters when transporting the local reading to the
union.  The common representative replaces each original matrix before
passing to the union, so the predicate there has no free patch index. -/
private theorem read_representative_on_union
    {ι : Type u} [Countable ι]
    (U : ι → Set E4)
    (f : ι → E4 → Matrix2)
    (H : E4 → Matrix2)
    (L R G : E4 → SU2)
    (P : E4 → SU2 → Prop)
    (hpatch : ∀ i, ∀ᵐ x ∂(volume : Measure E4).restrict (U i),
      (∀ g : SU2, P x g ↔ g = G x) ∧
      f i x = (L x : Matrix2) * (G x : Matrix2) * (R x : Matrix2))
    (hrep : ∀ i, ∀ᵐ x ∂(volume : Measure E4).restrict (U i),
      H x = f i x) :
    ∀ᵐ x ∂(volume : Measure E4).restrict (⋃ i, U i),
      (∀ g : SU2, P x g ↔ g = G x) ∧
      H x = (L x : Matrix2) * (G x : Matrix2) * (R x : Matrix2) := by
  let Q : E4 → Prop := fun x =>
    (∀ g : SU2, P x g ↔ g = G x) ∧
    H x = (L x : Matrix2) * (G x : Matrix2) * (R x : Matrix2)
  have hQ (i : ι) :
      ∀ᵐ x ∂(volume : Measure E4).restrict (U i), Q x := by
    have hcommon :
        ∀ᵐ x ∂(volume : Measure E4).restrict (U i),
          ((∀ g : SU2, P x g ↔ g = G x) ∧
           f i x = (L x : Matrix2) * (G x : Matrix2) * (R x : Matrix2)) ∧
          H x = f i x :=
      (hpatch i).and (hrep i)
    filter_upwards [hcommon] with x hgood
    obtain ⟨hx, heq⟩ := hgood
    obtain ⟨hcharacter, hproduct⟩ := hx
    refine ⟨hcharacter, ?_⟩
    calc
      H x = f i x := heq
      _ = (L x : Matrix2) * (G x : Matrix2) * (R x : Matrix2) :=
        hproduct
  have hunion :
      (∀ᵐ x ∂(volume : Measure E4).restrict (⋃ i, U i), Q x) ↔
      ∀ i, ∀ᵐ x ∂(volume : Measure E4).restrict (U i), Q x :=
    ae_restrict_iUnion_iff U Q
  exact hunion.mpr hQ

/-- The universal quantifier over the group is inside the a.e.
statement.  It therefore applies to a varying competitor without
taking an uncountable intersection of full-measure sets. -/
private theorem unique_reading_ae
    (W : Set E4)
    (P : E4 → SU2 → Prop)
    (G : E4 → SU2)
    (hread : ∀ᵐ x ∂(volume : Measure E4).restrict W,
      ∀ g : SU2, P x g ↔ g = G x) :
    ∀ G' : E4 → SU2,
      (∀ᵐ x ∂(volume : Measure E4).restrict W, P x (G' x)) →
      G' =ᵐ[(volume : Measure E4).restrict W] G := by
  intro G' hG'
  filter_upwards [hread, hG'] with x hx hPx
  have htest : P x (G' x) ↔ G' x = G x :=
    hx (G' x)
  exact htest.mp hPx

theorem a_common_unique_unitary_reading_on_all_patches_glues_the_same_classical_comparison_and_its_first_rows :
  ∀ {ι : Type u} [Countable ι] (O K : ι → Set E4)
    (f : ι → E4 → Matrix2) (d : ι → Fin 4 → E4 → Matrix2)
    (w : ∀ i, ↥(K i) → Matrix2) (a : ∀ i, Fin 4 → ↥(K i) → Matrix2)
    (L R : E4 → SU2) (P : E4 → SU2 → Prop),
    let W := ⋃ i, interior (K i)
    (∀ i, K i ⊆ O i) →
    (∀ i, MemLp (f i) ⊤ ((volume : Measure E4).restrict (O i)) ∧
      (∀ k, MemLp (d i k) 6 ((volume : Measure E4).restrict (O i)) ∧
        overlapWeakDerivative (O i) (f i) (d i k) k) ∧
      Continuous (w i) ∧ (∀ k, Continuous (a i k)) ∧
      ∀ᵐ x ∂(volume : Measure E4).restrict (K i), ∀ hx : x ∈ K i,
        w i ⟨x,hx⟩ = f i x ∧ ∀ k, a i k ⟨x,hx⟩ = d i k x) →
    (∀ i, ∀ᵐ x ∂(volume : Measure E4).restrict (interior (K i)),
      (∃! g : SU2, P x g) ∧ ∃ g : SU2, P x g ∧
        f i x = (L x : Matrix2) * (g : Matrix2) * (R x : Matrix2)) →
    ∃ (G : E4 → SU2) (H : E4 → Matrix2), ContDiffOn ℝ 1 H W ∧
      (∀ i x, ∀ hx : x ∈ interior (K i),
        H x = w i ⟨x,interior_subset hx⟩ ∧
        ∀ k, fderiv ℝ H x (S4StereographicMetric.basis k) = a i k ⟨x,interior_subset hx⟩) ∧
      (∀ i, ∀ᵐ x ∂(volume : Measure E4).restrict (interior (K i)),
        H x = f i x ∧ ∀ k, fderiv ℝ H x (S4StereographicMetric.basis k) = d i k x) ∧
      (∀ᵐ x ∂(volume : Measure E4).restrict W,
        (∀ g, P x g ↔ g = G x) ∧ H x = (L x : Matrix2) * (G x : Matrix2) * (R x : Matrix2)) ∧
      ∀ G' : E4 → SU2, (∀ᵐ x ∂(volume : Measure E4).restrict W, P x (G' x)) →
        G' =ᵐ[(volume : Measure E4).restrict W] G := by
  intro ι inst O K f d w a L R P W hKO hdata hlocal
  let U : ι → Set E4 := fun i => interior (K i)
  obtain ⟨G, hchoice⟩ := select_unitary_reading P
  have hpatch (i : ι) :
      ∀ᵐ x ∂(volume : Measure E4).restrict (U i),
        (∀ g : SU2, P x g ↔ g = G x) ∧
        f i x = (L x : Matrix2) * (G x : Matrix2) * (R x : Matrix2) :=
    read_one_patch (U i) (f i) L R G P hchoice (hlocal i)
  have hformula (i : ι) :
      ∀ᵐ x ∂(volume : Measure E4).restrict (U i),
        f i x = (L x : Matrix2) * (G x : Matrix2) * (R x : Matrix2) := by
    filter_upwards [hpatch i] with x hx
    exact hx.2
  have hpair (i j : ι) :
      f i =ᵐ[(volume : Measure E4).restrict (U i ∩ U j)] f j :=
    agree_through_common_product
      (U i) (U j) (f i) (f j) L G R
      (hformula i) (hformula j)

  -- Retain the actual continuous values and the four prescribed rows
  -- from the same witness to the classical gluing theorem.
  have hglued :
      ∃ H : E4 → Matrix2, ContDiffOn ℝ 1 H W ∧
        (∀ i x, ∀ hx : x ∈ interior (K i),
          H x = w i ⟨x,interior_subset hx⟩ ∧
          ∀ k, fderiv ℝ H x (S4StereographicMetric.basis k) =
            a i k ⟨x,interior_subset hx⟩) ∧
        ∀ i, ∀ᵐ x ∂(volume : Measure E4).restrict (U i),
          H x = f i x ∧
          ∀ k, fderiv ℝ H x (S4StereographicMetric.basis k) = d i k x :=
    the_agreeing_weak_comparisons_have_one_classical_representative_reading_all_the_same_first_rows
      O K f d w a hKO hdata hpair
  obtain ⟨H, hC, hclassical, hrows⟩ := hglued
  have hrep (i : ι) :
      ∀ᵐ x ∂(volume : Measure E4).restrict (U i),
        H x = f i x := by
    filter_upwards [hrows i] with x hx
    exact hx.1
  have hwhole :
      ∀ᵐ x ∂(volume : Measure E4).restrict W,
        (∀ g : SU2, P x g ↔ g = G x) ∧
        H x = (L x : Matrix2) * (G x : Matrix2) * (R x : Matrix2) :=
    read_representative_on_union U f H L R G P hpatch hrep
  have hread :
      ∀ᵐ x ∂(volume : Measure E4).restrict W,
        ∀ g : SU2, P x g ↔ g = G x := by
    filter_upwards [hwhole] with x hx
    exact hx.1
  have hunique :
      ∀ G' : E4 → SU2,
        (∀ᵐ x ∂(volume : Measure E4).restrict W, P x (G' x)) →
        G' =ᵐ[(volume : Measure E4).restrict W] G :=
    unique_reading_ae W P G hread
  exact ⟨G, H,
    hC,
    hclassical,
    hrows,
    hwhole,
    hunique⟩

end KnotHolonomy.ProofExecution20261113.OriginalComparisonPatchesReadOneUniqueSpecialUnitaryValueThroughoutTheirInteriors
