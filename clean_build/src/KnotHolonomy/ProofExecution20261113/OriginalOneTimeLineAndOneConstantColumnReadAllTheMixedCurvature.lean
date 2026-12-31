import KnotHolonomy.ProofExecution20261113.OriginalTheActualTwoSidedQuaternionConnectionIsMetricInTheOriginalFrames
import KnotHolonomy.ProofExecution20261113.OriginalTheActualRescaledTransportKillsTheQuaternionTimeRow

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100

open Filter
open scoped _root_.Topology Matrix Matrix.Norms.Elementwise InnerProductSpace
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalTheActualTwoSidedQuaternionConnectionIsMetricInTheOriginalFrames
open private recover_lie from
  KnotHolonomy.ProofExecution20261113.OriginalTheActualRescaledTransportKillsTheQuaternionTimeRow

namespace KnotHolonomy.ProofExecution20261113.OriginalOneTimeLineAndOneConstantColumnReadAllTheMixedCurvature

attribute [local instance] LieRing.ofAssociativeRing

/-- Fix the matrix realization once, before the chart or the sampled form is chosen.
The trace comparison concerns the Hilbert norm of the colour. -/
private theorem fixedRealization
    (ψ : Matrix2 →L[ℝ] Quaternion ℝ)
    (hψ : ∀ A : Matrix2, ψ A =
      (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) :
    let η := ψ.comp SU2HilbertTrace.toMatrix
    ∃ ρ : Quaternion ℝ →L[ℝ] Matrix2,
      (∀ q, ψ (ρ q) = q) ∧
      (∀ M ∈ su2, ρ (ψ M) = M) ∧
      (∀ k : SU2HilbertTrace.HilbertSU2,
        ρ (η k) = SU2HilbertTrace.toMatrix k ∧ ‖η k‖ = ‖k‖) ∧
      (∀ q r, ρ (q * r) = ρ q * ρ r) := by
  intro η
  obtain ⟨ρ, P, hρ, hP, hleft, hmul, _, _, htrace, _⟩ :=
    the_actual_two_sided_quaternion_connection_is_metric_in_the_original_frames
      0 0 su2.zero_mem su2.zero_mem
  have hread : (fun A => ψ A) = (fun A => P A) :=
    funext fun A => (hψ A).trans (hP A).symm
  have hinv : ∀ M ∈ su2, ρ (ψ M) = M :=
    fun M hM => recover_lie ρ ψ hρ hψ M hM
  refine ⟨ρ, fun q => (congrFun hread (ρ q)).trans (hleft q), hinv, ?_, hmul⟩
  intro k
  let M := SU2HilbertTrace.toMatrix k
  have hM : M ∈ su2 := (SU2HilbertTrace.toActual k).property
  have hrec : ρ (η k) = M := hinv M hM
  refine ⟨hrec, ?_⟩
  have hstar : star M = -M := by
    rw [Matrix.star_eq_conjTranspose]
    exact ((mem_su2 M).mp hM).1
  have hself := htrace (η k) (η k)
  rw [hrec, hstar, neg_mul, Matrix.trace_neg, Complex.neg_re,
    real_inner_self_eq_norm_sq] at hself
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
    (hself.symm.trans (SU2HilbertTrace.neg_trace_square_re k))

/-- A fixed column may be evaluated before differentiation. Along the line the
background term is constant, so its value contributes only to the zeroth jet. -/
private theorem lineJet
    (ρ : Quaternion ℝ →L[ℝ] Matrix2)
    (A : Model 4 → Model 4 →L[ℝ] Matrix2)
    (z u w : Model 4)
    (p v : ℝ × Model 3)
    (B : Quaternion ℝ)
    (L : ℝ × Model 3 → Quaternion ℝ)
    (hA : DifferentiableAt ℝ A z)
    (hL : DifferentiableAt ℝ L p)
    (hline : ∀ᶠ h : ℝ in 𝓝 0, A (z + h • u) w = ρ (B + L (p + h • v))) :
    A z w = ρ (B + L p) ∧
      (fderiv ℝ A z u) w = ρ (fderiv ℝ L p v) := by
  constructor
  · simpa only [zero_smul, add_zero] using hline.self_of_nhds
  let α := fun h : ℝ => z + h • u
  let β := fun h : ℝ => p + h • v
  have hα : HasDerivAt α u 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add z
  have hβ : HasDerivAt β v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p
  have hz : z = α 0 := by simp [α]
  have hp : p = β 0 := by simp [β]
  let ev : (Model 4 →L[ℝ] Matrix2) →L[ℝ] Matrix2 :=
    ContinuousLinearMap.apply ℝ Matrix2 w
  have hform : HasDerivAt (A ∘ α) (fderiv ℝ A z u) 0 :=
    hA.hasFDerivAt.comp_hasDerivAt_of_eq 0 hα hz
  have hcolumn : HasDerivAt (fun h => A (α h) w) ((fderiv ℝ A z u) w) 0 :=
    ev.hasFDerivAt.comp_hasDerivAt 0 hform
  have hrow : HasDerivAt (L ∘ β) (fderiv ℝ L p v) 0 :=
    hL.hasFDerivAt.comp_hasDerivAt_of_eq 0 hβ hp
  have hmatrix : HasDerivAt (fun h => ρ (B + L (β h))) (ρ (fderiv ℝ L p v)) 0 :=
    ρ.hasFDerivAt.comp_hasDerivAt 0 (hrow.const_add B)
  have heq : (fun h => A (α h) w) =ᶠ[𝓝 (0 : ℝ)] (fun h => ρ (B + L (β h))) :=
    hline
  exact hcolumn.unique (hmatrix.congr_of_eventuallyEq heq)

/-- Restrict the constant time column to each of the four lines in the split
coordinates. Only this column needs a neighbourhood identity. -/
private theorem constantColumn
    (ρ : Quaternion ℝ →L[ℝ] Matrix2)
    (D : Model 4 ≃L[ℝ] ℝ × Model 3)
    (p : ℝ × Model 3)
    (v : Fin 4 → ℝ × Model 3)
    (L : ℝ × Model 3 → Quaternion ℝ)
    (A : Model 4 → Model 4 →L[ℝ] Matrix2)
    (hL : DifferentiableAt ℝ L p) :
    let z := D.symm p
    let u := fun i => D.symm (v i)
    DifferentiableAt ℝ A z →
    (∀ᶠ s in 𝓝 z, A s (u 0) = ρ (L (D s))) →
    ∀ j, (fderiv ℝ A z (u j)) (u 0) = ρ (fderiv ℝ L p (v j)) := by
  intro z u hA hlocal j
  let γ := fun h : ℝ => z + h • u j
  have hγ : Continuous γ :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hzero : γ 0 = z := by simp [γ]
  have ht : Tendsto γ (𝓝 0) (𝓝 z) := by
    simpa only [hzero] using (hγ.tendsto 0)
  have hsplit (h : ℝ) : D (γ h) = p + h • v j := by
    change D (D.symm p + h • D.symm (v j)) = _
    rw [map_add, map_smul, D.apply_symm_apply, D.apply_symm_apply]
  have hline : ∀ᶠ h : ℝ in 𝓝 0,
      A (z + h • u j) (u 0) = ρ (0 + L (p + h • v j)) := by
    filter_upwards [ht.eventually hlocal] with h hh
    change A (γ h) (u 0) = ρ (L (D (γ h))) at hh
    rw [hsplit h] at hh
    rw [zero_add]
    exact hh
  exact (lineJet ρ A z (u j) (u 0) p (v j) 0 L hA hL hline).2

private theorem assembleMixed
    (ρ : Quaternion ℝ →L[ℝ] Matrix2)
    (hmul : ∀ q r, ρ (q * r) = ρ q * ρ r)
    (A : Model 4 → Model 4 →L[ℝ] Matrix2)
    (z u w : Model 4)
    (x y dx dy : Quaternion ℝ)
    (hx : A z u = ρ x)
    (hy : A z w = ρ y)
    (hdx : (fderiv ℝ A z w) u = ρ dx)
    (hdy : (fderiv ℝ A z u) w = ρ dy) :
    ρ (dy - dx + x * y - y * x) =
      GaugeGeometry.matrixFormCurvature A z u w := by
  calc
    ρ (dy - dx + x * y - y * x) =
        ρ (dy - dx + (x * y - y * x)) := by rw [add_sub_assoc]
    _ = ρ dy - ρ dx + (ρ x * ρ y - ρ y * ρ x) := by
      rw [map_add, map_sub, map_sub, hmul, hmul]
    _ = (fderiv ℝ A z u) w - (fderiv ℝ A z w) u +
        (A z u * A z w - A z w * A z u) := by
      rw [hx, hy, hdx, hdy]
    _ = GaugeGeometry.matrixFormCurvature A z u w := rfl

theorem one_time_line_and_one_constant_column_read_all_the_mixed_curvature :
    ∀ ψ : Matrix2 →L[ℝ] Quaternion ℝ,
    (∀ A : Matrix2, ψ A =
      (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    let η := ψ.comp SU2HilbertTrace.toMatrix
    ∃ ρ : Quaternion ℝ →L[ℝ] Matrix2,
      (∀ q, ψ (ρ q) = q) ∧
      (∀ M ∈ su2, ρ (ψ M) = M) ∧
      (∀ k : SU2HilbertTrace.HilbertSU2,
        ρ (η k) = SU2HilbertTrace.toMatrix k ∧ ‖η k‖ = ‖k‖) ∧
      let F := ℝ × Model 3
      ∀ (D : Model 4 ≃L[ℝ] F) (p : F) (v : Fin 4 → F)
        (B : Fin 4 → Quaternion ℝ) (L : Fin 4 → F → Quaternion ℝ)
        (A : Model 4 → Model 4 →L[ℝ] Matrix2),
      v 0 = (1, 0) → B 0 = 0 →
      (∀ i, DifferentiableAt ℝ (L i) p) →
      let z := D.symm p
      let u := fun i => D.symm (v i)
      DifferentiableAt ℝ A z →
      (∀ᶠ s in 𝓝 z, A s (u 0) = ρ (L 0 (D s))) →
      (∀ j, ∀ᶠ h : ℝ in 𝓝 0, A (z + h • u 0) (u j) = ρ (B j + L j (p + h • v 0))) →
      let curv := fun j =>
        fderiv ℝ (L j) p (1, 0) - fderiv ℝ (L 0) p (v j) +
          L 0 p * (B j + L j p) - (B j + L j p) * L 0 p
      ∀ j, ρ (curv j) = GaugeGeometry.matrixFormCurvature A z (u 0) (u j) ∧
        (∀ k : SU2HilbertTrace.HilbertSU2,
          GaugeGeometry.matrixFormCurvature A z (u 0) (u j) = SU2HilbertTrace.toMatrix k →
          curv j = η k ∧ ‖curv j‖ = ‖k‖) := by
  intro ψ hψ η
  obtain ⟨ρ, hleft, hright, hcolour, hmul⟩ := fixedRealization ψ hψ
  refine ⟨ρ, hleft, hright, hcolour, ?_⟩
  intro F D p v B L A hv hB hL z u hA hlocal hline curv
  have hjets (j : Fin 4) :
      A z (u j) = ρ (B j + L j p) ∧
        (fderiv ℝ A z (u 0)) (u j) = ρ (fderiv ℝ (L j) p (1, 0)) := by
    have h := lineJet ρ A z (u 0) (u j) p (v 0) (B j) (L j) hA (hL j) (hline j)
    refine ⟨h.1, ?_⟩
    exact h.2.trans (congrArg (fun d => ρ (fderiv ℝ (L j) p d)) hv)
  have htime : A z (u 0) = ρ (L 0 p) := by
    rw [(hjets 0).1, hB, zero_add]
  have htransverse : ∀ j,
      (fderiv ℝ A z (u j)) (u 0) = ρ (fderiv ℝ (L 0) p (v j)) :=
    constantColumn ρ D p v (L 0) A (hL 0) hA hlocal
  intro j
  obtain ⟨hspace, hforward⟩ := hjets j
  have hcurv : ρ (curv j) = GaugeGeometry.matrixFormCurvature A z (u 0) (u j) :=
    assembleMixed ρ hmul A z (u 0) (u j)
      (L 0 p) (B j + L j p)
      (fderiv ℝ (L 0) p (v j)) (fderiv ℝ (L j) p (1, 0))
      htime hspace (htransverse j) hforward
  refine ⟨hcurv, ?_⟩
  intro k hk
  have hread : curv j = η k := by
    calc
      curv j = ψ (ρ (curv j)) := (hleft _).symm
      _ = ψ (SU2HilbertTrace.toMatrix k) := congrArg ψ (hcurv.trans hk)
      _ = η k := rfl
  exact ⟨hread, (congrArg (fun q : Quaternion ℝ => ‖q‖) hread).trans (hcolour k).2⟩

private theorem checkedExpected :
  ∀ ψ : Matrix2 →L[ℝ] Quaternion ℝ,
    (∀ A : Matrix2, ψ A =
      (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    let η := ψ.comp SU2HilbertTrace.toMatrix
    ∃ ρ : Quaternion ℝ →L[ℝ] Matrix2,
      (∀ q, ψ (ρ q) = q) ∧
      (∀ M ∈ su2, ρ (ψ M) = M) ∧
      (∀ k : SU2HilbertTrace.HilbertSU2,
        ρ (η k) = SU2HilbertTrace.toMatrix k ∧ ‖η k‖ = ‖k‖) ∧
      let F := ℝ × Model 3
      ∀ (D : Model 4 ≃L[ℝ] F) (p : F) (v : Fin 4 → F)
        (B : Fin 4 → Quaternion ℝ) (L : Fin 4 → F → Quaternion ℝ)
        (A : Model 4 → Model 4 →L[ℝ] Matrix2),
      v 0 = (1, 0) → B 0 = 0 →
      (∀ i, DifferentiableAt ℝ (L i) p) →
      let z := D.symm p
      let u := fun i => D.symm (v i)
      DifferentiableAt ℝ A z →
      (∀ᶠ s in 𝓝 z, A s (u 0) = ρ (L 0 (D s))) →
      (∀ j, ∀ᶠ h : ℝ in 𝓝 0, A (z + h • u 0) (u j) = ρ (B j + L j (p + h • v 0))) →
      let curv := fun j =>
        fderiv ℝ (L j) p (1, 0) - fderiv ℝ (L 0) p (v j) +
          L 0 p * (B j + L j p) - (B j + L j p) * L 0 p
      ∀ j, ρ (curv j) = GaugeGeometry.matrixFormCurvature A z (u 0) (u j) ∧
        (∀ k : SU2HilbertTrace.HilbertSU2,
          GaugeGeometry.matrixFormCurvature A z (u 0) (u j) = SU2HilbertTrace.toMatrix k →
          curv j = η k ∧ ‖curv j‖ = ‖k‖) := one_time_line_and_one_constant_column_read_all_the_mixed_curvature

end KnotHolonomy.ProofExecution20261113.OriginalOneTimeLineAndOneConstantColumnReadAllTheMixedCurvature
