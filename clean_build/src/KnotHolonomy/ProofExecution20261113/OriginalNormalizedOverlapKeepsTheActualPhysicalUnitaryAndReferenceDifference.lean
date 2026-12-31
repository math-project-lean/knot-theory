import KnotHolonomy.ProofExecution20261113.OriginalSignedAffineNormalizationsCarryTheActualSmoothOverlapAndAllFourRows
import KnotHolonomy.ProofExecution20261113.OriginalSmoothFourDimensionalOverlapTransfersAllActualCompactTests
import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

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
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
open OriginalSignedAffineNormalizationsCarryTheActualSmoothOverlapAndAllFourRows
open OriginalSmoothFourDimensionalOverlapTransfersAllActualCompactTests

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalizedOverlapKeepsTheActualPhysicalUnitaryAndReferenceDifference

private theorem affine_coordinates
    (L : E4 ≃L[ℝ] E4) (c : E4) (t : ℝ) (ht : 0 < t) :
    ∃ a : E4 ≃ₜ E4,
      (⇑a = fun x => L (L.symm c + t • x)) ∧
      ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ a.symm := by
  let f : E4 → E4 := fun x => L (L.symm c + t • x)
  let g : E4 → E4 := fun y => t⁻¹ • (L.symm y - L.symm c)
  have hleft : Function.LeftInverse g f := by
    intro x
    dsimp only [g, f]
    rw [L.symm_apply_apply, add_sub_cancel_left, inv_smul_smul₀ ht.ne']
  have hright : Function.RightInverse g f := by
    intro y
    dsimp only [g, f]
    rw [smul_inv_smul₀ ht.ne', add_comm, sub_add_cancel, L.apply_symm_apply]
  have hf_eq : f = fun x => c + t • L x := by
    funext x
    dsimp only [f]
    rw [map_add, map_smul, L.apply_symm_apply]
  have hf : ContDiff ℝ ∞ f := by
    rw [hf_eq]
    exact contDiff_const.add (ContDiff.const_smul t L.contDiff)
  have hg : ContDiff ℝ ∞ g :=
    ContDiff.const_smul t⁻¹ (L.symm.contDiff.sub (contDiff_const (c := L.symm c)))
  let a : E4 ≃ₜ E4 :=
    { toFun := f
      invFun := g
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hf.continuous
      continuous_invFun := hg.continuous }
  exact ⟨a, rfl, hf, hg⟩

private theorem null_transfer
    (G : OpenPartialHomeomorph E4 E4) (O : Set E4)
    (hg : ContDiffOn ℝ ∞ G G.source)
    (hi : ContDiffOn ℝ ∞ G.symm G.target)
    (ho : IsOpen O) (hb : O ⊆ Ball) (hs : closure O ⊆ G.source) :
    let ν := (volume : Measure E4).restrict O
    let η := (volume : Measure E4).restrict (G '' closure O)
    ∀ p : E4 → Prop, (∀ᵐ y ∂η, p y) → ∀ᵐ x ∂ν, p (G x) := by
  intro ν η p hp
  have h :=
    one_smooth_four_dimensional_overlap_pulls_back_the_actual_null_sets_lp_rows_and_weighted_test_limits
      G O hg hi ho hb hs
  exact h.2.2.2.1 p hp

private theorem global_null_transfer
    (a : E4 ≃ₜ E4) (O : Set E4)
    (ha : ContDiff ℝ ∞ a) (hi : ContDiff ℝ ∞ a.symm)
    (ho : IsOpen O) (hb : O ⊆ Ball) :
    let ν := (volume : Measure E4).restrict O
    let η := (volume : Measure E4).restrict (a '' closure O)
    ∀ p : E4 → Prop, (∀ᵐ y ∂η, p y) → ∀ᵐ x ∂ν, p (a x) := by
  let G := a.toOpenPartialHomeomorph
  have hg : ContDiffOn ℝ ∞ G G.source := ha.contDiffOn
  have hgi : ContDiffOn ℝ ∞ G.symm G.target := hi.contDiffOn
  have hs : closure O ⊆ G.source := subset_univ _
  exact null_transfer G O hg hgi ho hb hs

private theorem target_rows
    (H : OpenPartialHomeomorph E4 E4) (O : Set E4)
    (hH : ContDiffOn ℝ ∞ H H.source)
    (hHi : ContDiffOn ℝ ∞ H.symm H.target)
    (ho : IsOpen O) (hb : O ⊆ Ball) (hs : closure O ⊆ H.source)
    (hu : H '' closure O ⊆ Ball)
    (U W : Fin 4 → E4 → V) (h : ∀ i, U i =ᵐ[μ] W i) :
    ∀ᵐ x ∂(volume : Measure E4).restrict O, ∀ i, U i (H x) = W i (H x) := by
  have hrows : ∀ᵐ y ∂μ, ∀ i, U i y = W i y :=
    ae_all_iff.mpr fun i => h i
  have hsmall : ∀ᵐ y ∂(volume : Measure E4).restrict (H '' closure O),
      ∀ i, U i y = W i y :=
    ae_mono (Measure.restrict_mono hu le_rfl) hrows
  exact null_transfer H O hH hHi ho hb hs (fun y => ∀ i, U i y = W i y) hsmall

private theorem smooth_reference
    (α : E4 → E4) (hα : ContDiff ℝ ∞ α)
    (S : Set E4) (r : Fin 4 → E4 → V)
    (hr : ∀ i, ContDiffOn ℝ ∞ (r i) S)
    (t : ℝ) (w : Fin 4 → ℝ) :
    ContDiffOn ℝ ∞ (fun x => t • ∑ j, w j • r j (α x)) (α ⁻¹' S) := by
  have hm : MapsTo α (α ⁻¹' S) S := fun _ hx => hx
  let f : Fin 4 → E4 → V := fun j x => w j • r j (α x)
  have hf (j : Fin 4) : ContDiffOn ℝ ∞ (f j) (α ⁻¹' S) :=
    ContDiffOn.const_smul (w j) ((hr j).comp hα.contDiffOn hm)
  have hsum : ContDiffOn ℝ ∞ (fun x => ∑ j, f j x) (α ⁻¹' S) :=
    ContDiffOn.sum (f := f) (s := Finset.univ) fun j _ => hf j
  exact ContDiffOn.const_smul t hsum

theorem the_normalized_change_supplies_the_same_actual_frame_derivative_and_connection_difference_almost_everywhere :
  ∀ (F : OpenPartialHomeomorph E4 E4) (L L' : E4 ≃L[ℝ] E4)
    (c c' : E4) (t t' : ℝ),
    let e := S4StereographicMetric.basis
    let α := fun x => L (L.symm c + t • x)
    let β := fun x => L' (L'.symm c' + t' • x)
    let pull := fun (l : E4 ≃L[ℝ] E4) (s : ℝ) (A : Fin 4 → V) (i : Fin 4) =>
      s • ∑ j : Fin 4, (l (e i)).ofLp j • A j
    let jac := fun (f : E4 → E4) (x : E4) (i j : Fin 4) =>
      (fderiv ℝ f x (e i)).ofLp j
    0 < t → 0 < t' → ContDiffOn ℝ ∞ F F.source → ContDiffOn ℝ ∞ F.symm F.target →
    ∀ (τ : E4 → V ≃ₗᵢ[ℝ] V) (r : Fin 4 → E4 → V),
    let T := fun y => (τ y).toContinuousLinearEquiv.toContinuousLinearMap
    let σ := fun x => τ (α x)
    let R := fun i x => pull L t (fun j => r j (α x)) i
    ContDiffOn ℝ ∞ T F.source → (∀ i, ContDiffOn ℝ ∞ (r i) F.source) →
    ∃ H : OpenPartialHomeomorph E4 E4,
      H.source = α ⁻¹' F.source ∧ H.target = β ⁻¹' F.target ∧
      (∀ x, β (H x) = F (α x)) ∧
      (∀ y, α (H.symm y) = F.symm (β y)) ∧
      ContDiffOn ℝ ∞ H H.source ∧ ContDiffOn ℝ ∞ H.symm H.target ∧
      ContDiffOn ℝ ∞ (fun x => (σ x).toContinuousLinearEquiv.toContinuousLinearMap) H.source ∧
      (∀ i, ContDiffOn ℝ ∞ (R i) H.source) ∧
      ∀ (O : Set E4),
        let ν := (volume : Measure E4).restrict O
        let η := (volume : Measure E4).restrict (α '' closure O)
        IsOpen O → O ⊆ Ball → closure O ⊆ H.source →
        (∀ᵐ y ∂η, (∃ D : Matrix2, star D * D = 1 ∧ D * star D = 1 ∧
          ∀ a : V, matrixRead (τ y a) = D * matrixRead a * star D) ∧
          ∀ i a, (fderiv ℝ T y (e i)) a = bracket (τ y a) (r i y)) →
        (∀ᵐ x ∂ν, ∃ D : Matrix2, star D * D = 1 ∧ D * star D = 1 ∧
          ∀ a : V, matrixRead (σ x a) = D * matrixRead a * star D) ∧
        (∀ᵐ x ∂ν, ∀ i a, (fderiv ℝ (fun z => T (α z)) x (e i)) a =
          bracket (σ x a) (R i x)) ∧
        ∀ (A B A₀ B₀ : Fin 4 → E4 → V),
          (∀ᵐ y ∂η, ∀ i, A i y = τ y (∑ j, jac F y i j • B j (F y)) + r i y) →
          (∀ i, A₀ i =ᵐ[μ] fun x => pull L t (fun j => A j (α x)) i) →
          (∀ i, B₀ i =ᵐ[μ] fun x => pull L' t' (fun j => B j (β x)) i) →
          H '' closure O ⊆ Ball →
          ∀ᵐ x ∂ν, ∀ i, A₀ i x =
            σ x (∑ j : Fin 4, jac H x i j • B₀ j (H x)) + R i x := by
  intro F L L' c c' t t' e α β pull jac ht ht' hF hFi τ r T σ R hT hr
  obtain ⟨a, ea, ha, hai⟩ := affine_coordinates L c t ht
  have hea : ⇑a = α := ea
  have hα : ContDiff ℝ ∞ α := by
    rw [← hea]
    exact ha
  obtain ⟨H, hs, hu, hfwd, hinv, hH, hHi, hlaw⟩ :=
    two_independent_signed_linear_normalizations_keep_the_actual_coordinate_change_and_the_same_affine_connection_law
      F L L' c c' t t' ht ht' hF hFi
  have hm : MapsTo α H.source F.source := by
    intro x hx
    rw [hs] at hx
    exact hx
  have hσ : ContDiffOn ℝ ∞ (fun x => T (α x)) H.source :=
    hT.comp hα.contDiffOn hm
  have hR (i : Fin 4) : ContDiffOn ℝ ∞ (R i) H.source := by
    rw [hs]
    exact smooth_reference α hα F.source r hr t (fun j => (L (e i)).ofLp j)
  refine ⟨H, hs, hu, hfwd, hinv, hH, hHi, hσ, hR, ?_⟩
  intro O ν η ho hb hc hphysical
  have htransfer (p : E4 → Prop) (hp : ∀ᵐ y ∂η, p y) :
      ∀ᵐ x ∂ν, p (α x) := by
    change ∀ᵐ y ∂(volume : Measure E4).restrict (α '' closure O), p y at hp
    rw [← hea] at hp ⊢
    exact global_null_transfer a O ha hai ho hb p hp
  have hdom : ∀ᵐ x ∂ν, x ∈ H.source := by
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    exact hc (subset_closure hx)
  let unitary := fun y => ∃ D : Matrix2, star D * D = 1 ∧ D * star D = 1 ∧
    ∀ u : V, matrixRead (τ y u) = D * matrixRead u * star D
  let frame := fun y => ∀ i u,
    (fderiv ℝ T y (e i)) u = bracket (τ y u) (r i y)
  have hboth : ∀ᵐ x ∂ν, unitary (α x) ∧ frame (α x) :=
    htransfer (fun y => unitary y ∧ frame y) hphysical
  have hframe : ∀ᵐ x ∂ν, frame (α x) := hboth.mono fun _ hx => hx.2
  refine ⟨hboth.mono (fun _ hx => hx.1), ?_, ?_⟩
  · filter_upwards [hdom, hframe] with x hx hfx
    let q : Fin 4 → V := fun j => r j (α x)
    let Z : Fin 4 → V := fun _ => 0
    have hzero (i : Fin 4) :
        q i = τ (α x) (∑ j, jac F (α x) i j • Z j) + q i := by
      simp [Z]
    have hpoint := (hlaw x hx).2.2 τ q q Z hT hfx hzero
    exact hpoint.1
  · intro A B A₀ B₀ hAB ha₀ hb₀ htarget
    let W : Fin 4 → E4 → V := fun i x => pull L' t' (fun j => B j (β x)) i
    have hB : ∀ᵐ x ∂ν, ∀ i, B₀ i (H x) = W i (H x) :=
      target_rows H O hH hHi ho hb hc htarget B₀ W hb₀
    let U : Fin 4 → E4 → V := fun i x => pull L t (fun j => A j (α x)) i
    have hU : ∀ᵐ y ∂μ, ∀ i, A₀ i y = U i y :=
      ae_all_iff.mpr fun i => ha₀ i
    have hA : ∀ᵐ x ∂ν, ∀ i, A₀ i x = U i x :=
      ae_mono (Measure.restrict_mono hb le_rfl) hU
    let physical := fun y => ∀ i,
      A i y = τ y (∑ j, jac F y i j • B j (F y)) + r i y
    have hrows : ∀ᵐ x ∂ν, physical (α x) := htransfer physical hAB
    filter_upwards [hdom, hframe, hrows, hA, hB] with x hx hfx hpx hax hbx
    let q : Fin 4 → V := fun j => r j (α x)
    let C : Fin 4 → V := fun j => A j (α x)
    let D : Fin 4 → V := fun j => B j (F (α x))
    have hl := (hlaw x hx).2.2 τ q C D hT hfx hpx
    have htarget_row (j : Fin 4) : B₀ j (H x) = pull L' t' D j := by
      rw [hbx j]
      dsimp only [W]
      have he : β (H x) = F (α x) := hfwd x
      exact congrArg (fun y : E4 => pull L' t' (fun k => B k y) j) he
    intro i
    calc
      A₀ i x = pull L t C i := hax i
      _ = σ x (∑ j, jac H x i j • pull L' t' D j) + R i x := hl.2 i
      _ = σ x (∑ j, jac H x i j • B₀ j (H x)) + R i x := by
        simp only [htarget_row]

end KnotHolonomy.ProofExecution20261113.OriginalNormalizedOverlapKeepsTheActualPhysicalUnitaryAndReferenceDifference
