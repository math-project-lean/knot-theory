import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactOverlapTransfersSameMixedOrderedGaugeJets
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

namespace KnotHolonomy.ProofExecution20261113.OriginalSignedAffineNormalizationsCarryTheActualSmoothOverlapAndAllFourRows

private theorem affine_coordinates
    (L : E4 ≃L[ℝ] E4) (c : E4) (t : ℝ) (ht : 0 < t) :
    ∃ a : E4 ≃ₜ E4,
      (⇑a = fun x => L (L.symm c + t • x)) ∧
      ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ a.symm ∧
      ∀ x v, fderiv ℝ (fun z => a z) x v = t • L v := by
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
  refine ⟨a, rfl, hf, hg, ?_⟩
  intro x v
  change fderiv ℝ f x v = _
  rw [hf_eq]
  have hd : HasFDerivAt (fun z => c + t • L z)
      (t • L.toContinuousLinearMap) x :=
    (L.toContinuousLinearMap.hasFDerivAt.const_smul t).const_add c
  rw [hd.fderiv]
  rfl

private theorem normalized_overlap
    (F : OpenPartialHomeomorph E4 E4) (a b : E4 ≃ₜ E4)
    (ha : ContDiff ℝ ∞ a) (hai : ContDiff ℝ ∞ a.symm)
    (hb : ContDiff ℝ ∞ b) (hbi : ContDiff ℝ ∞ b.symm)
    (hF : ContDiffOn ℝ ∞ F F.source)
    (hFi : ContDiffOn ℝ ∞ F.symm F.target) :
    ∃ H : OpenPartialHomeomorph E4 E4,
      H.source = a ⁻¹' F.source ∧ H.target = b ⁻¹' F.target ∧
      (∀ x, b (H x) = F (a x)) ∧
      (∀ y, a (H.symm y) = F.symm (b y)) ∧
      ContDiffOn ℝ ∞ H H.source ∧ ContDiffOn ℝ ∞ H.symm H.target := by
  let H := a.toOpenPartialHomeomorph.trans (F.trans b.symm.toOpenPartialHomeomorph)
  have hs : H.source = a ⁻¹' F.source := by
    dsimp only [H]
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source]
    change (univ : Set E4) ∩ a ⁻¹' (F.source ∩ F ⁻¹' univ) = _
    rw [preimage_univ, inter_univ, univ_inter]
  have ht : H.target = b ⁻¹' F.target := by
    dsimp only [H]
    rw [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.trans_target]
    change ((univ : Set E4) ∩ b ⁻¹' F.target) ∩
      (fun y => F.symm (b y)) ⁻¹' univ = _
    rw [preimage_univ, inter_univ, univ_inter]
  refine ⟨H, hs, ht, ?_, ?_, ?_, ?_⟩
  · intro x
    exact b.apply_symm_apply (F (a x))
  · intro y
    exact a.apply_symm_apply (F.symm (b y))
  · rw [hs]
    have hm : MapsTo a (a ⁻¹' F.source) F.source := fun _ hx => hx
    have hcomp : ContDiffOn ℝ ∞ (F ∘ a) (a ⁻¹' F.source) :=
      hF.comp ha.contDiffOn hm
    exact hbi.comp_contDiffOn hcomp
  · rw [ht]
    have hm : MapsTo b (b ⁻¹' F.target) F.target := fun _ hy => hy
    have hcomp : ContDiffOn ℝ ∞ (F.symm ∘ b) (b ⁻¹' F.target) :=
      hFi.comp hb.contDiffOn hm
    exact hai.comp_contDiffOn hcomp

private theorem derivative_square
    (F H : OpenPartialHomeomorph E4 E4) (a b : E4 ≃ₜ E4)
    (L L' : E4 ≃L[ℝ] E4) (t t' : ℝ)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (da : ∀ x v, fderiv ℝ (fun z => a z) x v = t • L v)
    (db : ∀ x v, fderiv ℝ (fun z => b z) x v = t' • L' v)
    (eqn : ∀ x, b (H x) = F (a x))
    (hF : ContDiffOn ℝ ∞ F F.source)
    (hH : ContDiffOn ℝ ∞ H H.source)
    (x : E4) (hx : x ∈ H.source) (hax : a x ∈ F.source) (v : E4) :
    t' • L' (fderiv ℝ (fun z => H z) x v) =
      fderiv ℝ (fun z => F z) (a x) (t • L v) := by
  have dH : DifferentiableAt ℝ (fun z => H z) x :=
    (hH.differentiableOn (by simp) x hx).differentiableAt
      (H.open_source.mem_nhds hx)
  have dF : DifferentiableAt ℝ (fun z => F z) (a x) :=
    (hF.differentiableOn (by simp) (a x) hax).differentiableAt
      (F.open_source.mem_nhds hax)
  have ds := ha.differentiable (by simp) x
  have dt := hb.differentiable (by simp) (H x)
  have he : b ∘ H = F ∘ a := funext eqn
  calc
    _ = fderiv ℝ b (H x) (fderiv ℝ H x v) := (db _ _).symm
    _ = fderiv ℝ (b ∘ H) x v :=
      congrArg (fun D : E4 →L[ℝ] E4 => D v) (fderiv_comp x dt dH).symm
    _ = fderiv ℝ (F ∘ a) x v := by rw [he]
    _ = fderiv ℝ F (a x) (fderiv ℝ a x v) :=
      congrArg (fun D : E4 →L[ℝ] E4 => D v) (fderiv_comp x dF ds)
    _ = _ := congrArg (fderiv ℝ F (a x)) (da x v)

private theorem spatial_expansion (v : E4) :
    ∑ j, v.ofLp j • S4StereographicMetric.basis j = v := by
  simpa only [S4StereographicMetric.basis, EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v

private theorem transported_components
    (D P : E4 →L[ℝ] E4) (L L' : E4 ≃L[ℝ] E4) (t t' : ℝ)
    (v : E4) (h : t' • L' (D v) = P (t • L v)) (A : Fin 4 → V) :
    let e := S4StereographicMetric.basis
    (∑ j : Fin 4, (D v).ofLp j •
      (t' • ∑ k : Fin 4, (L' (e j)).ofLp k • A k)) =
      t • ∑ j : Fin 4, (L v).ofLp j •
        (∑ k : Fin 4, (P (e j)).ofLp k • A k) := by
  intro e
  let W : E4 →L[ℝ] V :=
    ∑ k : Fin 4, (EuclideanSpace.proj (𝕜 := ℝ) k).smulRight (A k)
  have hw (u : E4) : W u = ∑ k : Fin 4, u.ofLp k • A k := by
    dsimp only [W]
    rw [ContinuousLinearMap.sum_apply]
    rfl
  let R : E4 →L[ℝ] V := W.comp (t' • L'.toContinuousLinearMap)
  have hr (u : E4) : R u = t' • ∑ k : Fin 4, (L' u).ofLp k • A k := by
    change W (t' • L' u) = _
    rw [map_smul, hw]
  calc
    _ = ∑ j : Fin 4, (D v).ofLp j • R (e j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hr]
    _ = R (∑ j : Fin 4, (D v).ofLp j • e j) := by
      simp only [map_sum, map_smul]
    _ = R (D v) := congrArg R (spatial_expansion (D v))
    _ = W (P (t • L v)) := congrArg W h
    _ = t • W (P (L v)) := by rw [map_smul, map_smul]
    _ = t • W (P (∑ j : Fin 4, (L v).ofLp j • e j)) :=
      congrArg (fun u => t • W (P u)) (spatial_expansion (L v)).symm
    _ = _ := by
      simp only [map_sum, map_smul]
      exact congrArg (fun z : V => t • z)
        (Finset.sum_congr rfl fun j _ =>
          congrArg (fun z : V => (L v).ofLp j • z) (hw (P (e j))))

theorem two_independent_signed_linear_normalizations_keep_the_actual_coordinate_change_and_the_same_affine_connection_law :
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
    ∃ H : OpenPartialHomeomorph E4 E4,
      H.source = α ⁻¹' F.source ∧ H.target = β ⁻¹' F.target ∧
      (∀ x, β (H x) = F (α x)) ∧
      (∀ y, α (H.symm y) = F.symm (β y)) ∧
      ContDiffOn ℝ ∞ H H.source ∧ ContDiffOn ℝ ∞ H.symm H.target ∧
      ∀ x ∈ H.source,
        (∀ i : Fin 4, t' • L' (fderiv ℝ (fun y => H y) x (e i)) =
          fderiv ℝ (fun y => F y) (α x) (t • L (e i))) ∧
        (∀ (A : Fin 4 → V) (i : Fin 4),
          (∑ j : Fin 4, jac H x i j • pull L' t' A j) =
          pull L t (fun k => ∑ j : Fin 4, jac F (α x) k j • A j) i) ∧
        ∀ (τ : E4 → V ≃ₗᵢ[ℝ] V) (r A B : Fin 4 → V),
          let T := fun y => (τ y).toContinuousLinearEquiv.toContinuousLinearMap
          ContDiffOn ℝ ∞ T F.source →
          (∀ i a, (fderiv ℝ T (α x) (e i)) a = bracket (τ (α x) a) (r i)) →
          (∀ i, A i = τ (α x) (∑ j : Fin 4, jac F (α x) i j • B j) + r i) →
          (∀ i a, (fderiv ℝ (fun y => T (α y)) x (e i)) a =
            bracket (τ (α x) a) (pull L t r i)) ∧
          ∀ i, pull L t A i =
            τ (α x) (∑ j : Fin 4, jac H x i j • pull L' t' B j) + pull L t r i := by
  intro F L L' c c' t t' e α β pull jac ht ht' hF hFi
  obtain ⟨a, ea, ha, hai, da⟩ := affine_coordinates L c t ht
  obtain ⟨b, eb, hb, hbi, db⟩ := affine_coordinates L' c' t' ht'
  obtain ⟨H, hs, hu, eqn, inv, hH, hHi⟩ :=
    normalized_overlap F a b ha hai hb hbi hF hFi
  have ea' : ⇑a = α := ea
  have eb' : ⇑b = β := eb
  refine ⟨H, ?_, ?_, ?_, ?_, hH, hHi, ?_⟩
  · rw [hs, ea']
  · rw [hu, eb']
  · intro x
    rw [← ea', ← eb']
    exact eqn x
  · intro y
    rw [← ea', ← eb']
    exact inv y
  intro x hx
  have hax : a x ∈ F.source := by
    rw [hs] at hx
    exact hx
  have hd (i : Fin 4) :
      t' • L' (fderiv ℝ H x (e i)) = fderiv ℝ F (α x) (t • L (e i)) := by
    rw [← ea']
    exact derivative_square F H a b L L' t t' ha hb da db eqn hF hH x hx hax (e i)
  have hp (A : Fin 4 → V) (i : Fin 4) :
      (∑ j : Fin 4, jac H x i j • pull L' t' A j) =
        pull L t (fun k => ∑ j : Fin 4, jac F (α x) k j • A j) i :=
    transported_components (fderiv ℝ H x) (fderiv ℝ F (α x))
      L L' t t' (e i) (hd i) A
  refine ⟨hd, hp, ?_⟩
  intro τ r A B T hT hbr hA
  constructor
  · intro i u
    have hα : α x ∈ F.source := by rw [← ea']; exact hax
    have dT : DifferentiableAt ℝ T (α x) :=
      (hT.differentiableOn (by simp) (α x) hα).differentiableAt
        (F.open_source.mem_nhds hα)
    have dα : DifferentiableAt ℝ α x := by
      rw [← ea']
      exact ha.differentiable (by simp) x
    have hv : fderiv ℝ α x (e i) = t • L (e i) := by
      rw [← ea']
      exact da x (e i)
    let D := fderiv ℝ T (α x)
    calc
      _ = D (fderiv ℝ α x (e i)) u :=
        congrArg (fun M : E4 →L[ℝ] V →L[ℝ] V => M (e i) u)
          (fderiv_comp x dT dα)
      _ = D (t • L (e i)) u := by rw [hv]
      _ = D (t • ∑ j, (L (e i)).ofLp j • e j) u :=
        congrArg (fun v => D (t • v) u) (spatial_expansion (L (e i))).symm
      _ = t • ∑ j, (L (e i)).ofLp j • D (e j) u := by
        simp only [map_smul, map_sum, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.sum_apply]
      _ = t • ∑ j, (L (e i)).ofLp j • bracket (τ (α x) u) (r j) := by
        apply congrArg (fun z : V => t • z)
        apply Finset.sum_congr rfl
        intro j _
        exact congrArg (fun z : V => (L (e i)).ofLp j • z) (hbr j u)
      _ = bracket (τ (α x) u) (pull L t r i) := by
        dsimp only [pull]
        rw [map_smul, map_sum]
        simp only [map_smul]
  · intro i
    rw [hp B i]
    let C : Fin 4 → V := fun k => ∑ j : Fin 4, jac F (α x) k j • B j
    change pull L t A i = τ (α x) (pull L t C i) + pull L t r i
    have hrow (k : Fin 4) : A k = τ (α x) (C k) + r k := hA k
    dsimp only [pull]
    simp only [hrow, smul_add, Finset.sum_add_distrib, map_smul, map_sum]

end KnotHolonomy.ProofExecution20261113.OriginalSignedAffineNormalizationsCarryTheActualSmoothOverlapAndAllFourRows
