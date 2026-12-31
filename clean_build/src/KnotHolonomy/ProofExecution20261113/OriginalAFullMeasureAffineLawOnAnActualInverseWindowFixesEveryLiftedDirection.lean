import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff NNReal ENNReal BigOperators Matrix Matrix.Norms.Elementwise Pointwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (E4 V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
set_option maxRecDepth 25000
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket the_original_adjoint_rows_read_the_same_unitary_matrix)
open KnotHolonomy.Dots.SharedGeometry hiding E4
set_option maxRecDepth 44000
set_option maxHeartbeats 49000000
set_option synthInstance.maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalAFullMeasureAffineLawOnAnActualInverseWindowFixesEveryLiftedDirection

/-- The coordinates used in all three contractions refer to the same basis. -/
private theorem expand_velocity (v : E4) :
    (∑ i : Fin 4, v i • S4StereographicMetric.basis i) = v := by
  let basis := EuclideanSpace.basisFun (Fin 4) ℝ
  have hsame (i : Fin 4) : basis i = S4StereographicMetric.basis i :=
    EuclideanSpace.basisFun_apply _ _ i
  have hcoord (j : Fin 4) : basis.repr v j = v j :=
    EuclideanSpace.basisFun_repr (Fin 4) ℝ v j
  simpa only [hsame, hcoord] using basis.sum_repr v

/-- Both derivatives are computed using identities only on the given open set.
In particular, the second identity requires no inverse on the ambient space. -/
private theorem velocities_of_window
    (D : Set E4) (H G F : E4 → E4)
    (L : E4 ≃L[ℝ] E4) (t : ℝ) (c : E4)
    (ho : IsOpen D) (hH : ContDiffOn ℝ ∞ H D)
    (haff : ∀ z ∈ D, G z = L (L.symm c + t • H z))
    (hinv : ∀ z ∈ D, F (G z) = z)
    (hF : ∀ z ∈ D, ContDiffAt ℝ ∞ F (G z))
    (z : E4) (hz : z ∈ D) (v : E4) :
    fderiv ℝ G z v = t • L (fderiv ℝ H z v) ∧
    fderiv ℝ F (G z) (fderiv ℝ G z v) = v := by
  have hdH : DifferentiableAt ℝ H z :=
    (hH.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
  have hinner :
      HasFDerivAt (fun w => L.symm c + t • H w)
        (t • fderiv ℝ H z) z :=
    (hdH.hasFDerivAt.const_smul t).const_add (L.symm c)
  have hlocal : G =ᶠ[𝓝 z] (fun w => L (L.symm c + t • H w)) := by
    filter_upwards [ho.mem_nhds hz] with w hw
    exact haff w hw
  have hdG : HasFDerivAt G
      (L.toContinuousLinearMap.comp (t • fderiv ℝ H z)) z :=
    (L.toContinuousLinearMap.hasFDerivAt.comp z hinner).congr_of_eventuallyEq hlocal
  have hdF : DifferentiableAt ℝ F (G z) :=
    (hF z hz).differentiableAt (by simp)
  have heq : (id : E4 → E4) =ᶠ[𝓝 z] F ∘ G := by
    filter_upwards [ho.mem_nhds hz] with w hw
    exact (hinv w hw).symm
  have hdId : HasFDerivAt (id : E4 → E4)
      ((fderiv ℝ F (G z)).comp (fderiv ℝ G z)) z :=
    (hdF.hasFDerivAt.comp z hdG.differentiableAt.hasFDerivAt).congr_of_eventuallyEq heq
  constructor
  · rw [hdG.fderiv]
    change L (t • fderiv ℝ H z v) = _
    exact map_smul L t _
  · have hval := congrArg (fun p : E4 →L[ℝ] E4 => p v) hdId.fderiv
    rw [fderiv_id] at hval
    exact hval.symm

/-- Bundle the two families of rows at one point as linear maps of the
velocity. The inverse derivative then cancels inside the ordinary row. -/
private theorem affine_contraction
    (L : E4 ≃L[ℝ] E4) (t : ℝ) (τ : V ≃ₗᵢ[ℝ] V)
    (P : E4 →L[ℝ] E4) (U W S : Fin 4 → V)
    (u w v : E4)
    (hw : w = t • L u) (hp : P w = v)
    (hrow : ∀ j, U j = t • ∑ i : Fin 4,
      (L (S4StereographicMetric.basis j)) i •
        (τ (∑ k : Fin 4, (P (S4StereographicMetric.basis i)) k • W k) + S i)) :
    (∑ j : Fin 4, u j • U j) =
      τ (∑ k : Fin 4, v k • W k) + ∑ i : Fin 4, w i • S i := by
  let e := S4StereographicMetric.basis
  let read := fun C : Fin 4 → V =>
    ∑ i : Fin 4, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (C i)
  have hread (C : Fin 4 → V) (q : E4) :
      read C q = ∑ i : Fin 4, q i • C i := by
    unfold read
    rw [_root_.sum_apply]
    rfl
  let Q : E4 →L[ℝ] V :=
    τ.toContinuousLinearEquiv.toContinuousLinearMap.comp ((read W).comp P) + read S
  have hQ (q : E4) : Q q = τ (read W (P q)) + read S q := rfl
  have expand (q : E4) : Q q = ∑ i : Fin 4, q i • Q (e i) := by
    calc
      Q q = Q (∑ i : Fin 4, q i • e i) := congrArg Q (expand_velocity q).symm
      _ = _ := by simp only [map_sum, map_smul]
  have hcomponent (i : Fin 4) :
      Q (e i) = τ (∑ k : Fin 4, (P (e i)) k • W k) + S i := by
    rw [hQ, hread, hread]
    have hcoord (k : Fin 4) : e i k = if i = k then (1 : ℝ) else 0 := by
      change (EuclideanSpace.single i (1 : ℝ)) k = _
      simp [eq_comm]
    simp [hcoord]
  have hU (j : Fin 4) : U j = Q (t • L (e j)) := by
    rw [map_smul, expand (L (e j))]
    simp only [hcomponent]
    exact hrow j
  let J : E4 →L[ℝ] V := Q.comp (t • L.toContinuousLinearMap)
  have hJ (q : E4) : J q = Q (t • L q) := rfl
  calc
    (∑ j : Fin 4, u j • U j) =
        ∑ j : Fin 4, u j • J (e j) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [hJ, hU]
    _ = J (∑ j : Fin 4, u j • e j) := by simp only [map_sum, map_smul]
    _ = J u := congrArg J (expand_velocity u)
    _ = Q w := by rw [hJ, hw]
    _ = _ := by rw [hQ, hp, hread, hread]

/-- Contract the frame derivative with the lifted velocity before evaluation. -/
private theorem derivative_contraction
    (P : E4 →L[ℝ] V →L[ℝ] V) (τ : V ≃ₗᵢ[ℝ] V)
    (S : Fin 4 → V) (w : E4)
    (hrow : ∀ i y, P (S4StereographicMetric.basis i) y =
      bracket (τ y) (S i)) (y : V) :
    P w y = bracket (τ y) (∑ i : Fin 4, w i • S i) := by
  let e := S4StereographicMetric.basis
  calc
    P w y = P (∑ i : Fin 4, w i • e i) y :=
      congrArg (fun q => P q y) (expand_velocity w).symm
    _ = ∑ i : Fin 4, w i • P (e i) y := by
      simp only [map_sum, map_smul, _root_.sum_apply,
        _root_.smul_apply]
    _ = ∑ i : Fin 4, w i • bracket (τ y) (S i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show P (e i) y = _ from hrow i y]
    _ = _ := by simp only [map_sum, map_smul]

/-- A representative of the frame is needed only at a point of the
full-measure set. The covariance identity itself is intrinsic. -/
private theorem conjugation_covariance
    (τ : V ≃ₗᵢ[ℝ] V) (M : Matrix2)
    (hleft : star M * M = 1)
    (hread : ∀ a : V, matrixRead (τ a) = M * matrixRead a * star M)
    (x y : V) :
    τ (bracket x y) = bracket (τ x) (τ y) := by
  obtain ⟨hinj, _, _, hbr, _⟩ :=
    the_original_adjoint_rows_read_the_same_unitary_matrix
  have cancel (N : Matrix2) : star M * (M * N) = N := by
    rw [← mul_assoc, hleft, one_mul]
  apply hinj
  simp only [hbr, hread, mul_sub, sub_mul, mul_assoc]
  simp only [cancel]

theorem the_affine_rows_and_their_frame_derivative_hold_at_each_point_for_every_lifted_velocity_on_the_inverse_window :
  ∀ (D : Set E4) (H G F : E4 → E4) (L : E4 ≃L[ℝ] E4) (t : ℝ) (c : E4)
    (φ : E4 → V ≃ₗᵢ[ℝ] V) (r : Fin 4 → E4 → V)
    (A B : ℕ → Fin 4 → E4 → V),
    let e := S4StereographicMetric.basis
    let T := fun u => (φ u).toContinuousLinearEquiv.toContinuousLinearMap
    let σ := fun z => φ (G z)
    let a := fun n z (v : E4) => ∑ j : Fin 4, (fderiv ℝ H z v) j • A n j (H z)
    let b := fun n z (v : E4) => ∑ j : Fin 4, v j • B n j z
    let R := fun z (v : E4) => ∑ i : Fin 4, (fderiv ℝ G z v) i • r i (G z)
    IsOpen D → ContDiffOn ℝ ∞ H D → ContDiffOn ℝ ∞ G D →
    (∀ z ∈ D, G z = L (L.symm c + t • H z)) →
    (∀ z ∈ D, F (G z) = z) →
    (∀ z ∈ D, ContDiffAt ℝ ∞ F (G z)) →
    (∀ z ∈ D, ContDiffAt ℝ ∞ T (G z)) →
    (∀ i, ContinuousOn (fun z => r i (G z)) D) →
    (∀ n i, ContinuousOn (fun z => A n i (H z)) D ∧ ContinuousOn (B n i) D) →
    (∀ᵐ z ∂(volume : Measure E4).restrict D,
      (∃ M : Matrix2, star M * M = 1 ∧ M * star M = 1 ∧
        ∀ y : V, matrixRead (σ z y) = M * matrixRead y * star M) ∧
      (∀ i y, (fderiv ℝ T (G z) (e i)) y = bracket (σ z y) (r i (G z))) ∧
      ∀ n j, A n j (H z) = t • ∑ i : Fin 4, (L (e j)) i •
        (σ z (∑ k : Fin 4, (fderiv ℝ F (G z) (e i)) k • B n k z) + r i (G z))) →
    ∀ z ∈ D, ∀ v : E4,
      (∀ n, a n z v = σ z (b n z v) + R z v) ∧
      (∀ y, (fderiv ℝ (fun w => T (G w)) z v) y = bracket (σ z y) (R z v)) ∧
      ∀ x y, σ z (bracket x y) = bracket (σ z x) (σ z y) := by
  intro D H G F L t c φ r A B e T σ a b R
    ho hH hG haff hinv hF hT hr hAB hfull z hz v
  have hreg : D ⊆ closure (interior D) := by
    rw [ho.interior_eq]
    exact subset_closure
  have hGat (w : E4) (hw : w ∈ D) : ContDiffAt ℝ ∞ G w :=
    hG.contDiffAt (ho.mem_nhds hw)
  have hTG : ContDiffOn ℝ ∞ (fun w => T (G w)) D := by
    intro w hw
    exact ((hT w hw).comp w (hGat w hw)).contDiffWithinAt
  have hsig (f : E4 → V) (hf : ContinuousOn f D) :
      ContinuousOn (fun w => σ w (f w)) D :=
    hTG.continuousOn.clm_apply hf
  have hfixed (y : V) : ContinuousOn (fun w => σ w y) D :=
    hsig (fun _ => y) continuousOn_const
  have hcoord (K : E4 → E4) (hK : ContDiffOn ℝ ∞ K D) (i : Fin 4) :
      ContinuousOn (fun w => (fderiv ℝ K w v) i) D := by
    have hd : ContinuousOn (fun w => fderiv ℝ K w v) D :=
      (hK.continuousOn_fderiv_of_isOpen ho (by simp)).clm_apply continuousOn_const
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hd
  have hR : ContinuousOn (fun w => R w v) D := by
    unfold R
    refine continuousOn_finsetSum _ fun i _ => ?_
    exact (hcoord G hG i).smul (hr i)
  have hmem : ∀ᵐ w ∂(volume : Measure E4).restrict D, w ∈ D :=
    ae_restrict_mem ho.measurableSet
  refine ⟨?_, ?_, ?_⟩
  · intro n
    have ha : ContinuousOn (fun w => a n w v) D := by
      unfold a
      refine continuousOn_finsetSum _ fun i _ => ?_
      exact (hcoord H hH i).smul (hAB n i).1
    have hb : ContinuousOn (fun w => b n w v) D := by
      unfold b
      refine continuousOn_finsetSum _ fun i _ => ?_
      exact (show ContinuousOn (fun _ : E4 => v i) D from continuousOn_const).smul (hAB n i).2
    have hrhs : ContinuousOn (fun w => σ w (b n w v) + R w v) D :=
      (hsig _ hb).add hR
    have hae : (fun w => a n w v) =ᵐ[(volume : Measure E4).restrict D]
        (fun w => σ w (b n w v) + R w v) := by
      filter_upwards [hmem, hfull] with w hw h
      obtain ⟨hvel, hback⟩ :=
        velocities_of_window D H G F L t c ho hH haff hinv hF w hw v
      exact affine_contraction L t (σ w) (fderiv ℝ F (G w))
        (fun j => A n j (H w)) (fun k => B n k w) (fun i => r i (G w))
        (fderiv ℝ H w v) (fderiv ℝ G w v) v hvel hback (h.2.2 n)
    exact Measure.eqOn_of_ae_eq hae ha hrhs hreg hz
  · intro y
    have hder : ContinuousOn
        (fun w => fderiv ℝ (fun q => T (G q)) w v) D :=
      (hTG.continuousOn_fderiv_of_isOpen ho (by simp)).clm_apply continuousOn_const
    have hlhs : ContinuousOn
        (fun w => (fderiv ℝ (fun q => T (G q)) w v) y) D :=
      hder.clm_apply continuousOn_const
    have hrhs : ContinuousOn (fun w => bracket (σ w y) (R w v)) D :=
      (bracket.continuous.comp_continuousOn (hfixed y)).clm_apply hR
    have hae : (fun w => (fderiv ℝ (fun q => T (G q)) w v) y)
        =ᵐ[(volume : Measure E4).restrict D]
        (fun w => bracket (σ w y) (R w v)) := by
      filter_upwards [hmem, hfull] with w hw h
      have hchain :
          fderiv ℝ (fun q => T (G q)) w =
            (fderiv ℝ T (G w)).comp (fderiv ℝ G w) :=
        fderiv_comp w ((hT w hw).differentiableAt (by simp))
          ((hGat w hw).differentiableAt (by simp))
      rw [hchain]
      exact derivative_contraction (fderiv ℝ T (G w)) (σ w)
        (fun i => r i (G w)) (fderiv ℝ G w v) h.2.1 y
    exact Measure.eqOn_of_ae_eq hae hlhs hrhs hreg hz
  · intro x y
    have hrhs : ContinuousOn (fun w => bracket (σ w x) (σ w y)) D :=
      (bracket.continuous.comp_continuousOn (hfixed x)).clm_apply (hfixed y)
    have hae : (fun w => σ w (bracket x y)) =ᵐ[(volume : Measure E4).restrict D]
        (fun w => bracket (σ w x) (σ w y)) := by
      filter_upwards [hfull] with w h
      obtain ⟨M, hleft, _, hread⟩ := h.1
      exact conjugation_covariance (σ w) M hleft hread x y
    exact Measure.eqOn_of_ae_eq hae (hfixed (bracket x y)) hrhs hreg hz

end KnotHolonomy.ProofExecution20261113.OriginalAFullMeasureAffineLawOnAnActualInverseWindowFixesEveryLiftedDirection
