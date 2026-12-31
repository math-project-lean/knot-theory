import KnotHolonomy.ProofExecution20261113.OriginalTheActualContinuousWindowActionHasASpecialUnitaryReadingInTheOriginalEndFrame
import KnotHolonomy.ProofExecution20261113.OriginalEachAlignedActualSingleGradientIsCauchyAtTheTestPointOfTheEnd

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open scoped _root_.Topology ContDiff Manifold Bundle BigOperators NNReal ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.FullContracts20261013.CobordismPerturbations (EndRestrictionOutput EndRestrictionRelation)
open private endUnitary endUnitary_apply endSlice end_slice_smooth end_slice_derivative sliceParameter
  slice_off_axis slice_parameter_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions

open private actual_su_in_unitary_frame from
  KnotHolonomy.ProofExecution20261113.OriginalASDSmallGaugeHasItsActualNativeAdjointLogarithm
open private OriginalSU2 op ofOp op_ofOp operatorMatrix operatorMatrix_comp operatorMatrix_id
  operatorMatrix_adjoint operatorMatrix_injective matrix_entry actual_su2_matrix_conditions from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndFrobeniusHasItsSmoothEquivariantSU2Retraction
open private actual_matrix_of_operator from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualIntertwiningGaugeHasBothLiteralEndLimits
open OriginalUnitaryChangesOfChartFrameSupplyTheActualMatrixTransport
set_option synthInstance.maxHeartbeats 1600000
set_option maxRecDepth 58000
set_option maxHeartbeats 90000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations (SmoothGradientOutput)
open OriginalTheActualContinuousWindowActionHasASpecialUnitaryReadingInTheOriginalEndFrame
open OriginalEachAlignedActualSingleGradientIsCauchyAtTheTestPointOfTheEnd

namespace KnotHolonomy.ProofExecution20261113.OriginalAControllingEndFrameOnOneCompactWindowSufficesForTheActualAlignedSingleGradient

universe u

private theorem extend_closed_parameters
    (a : ℕ) :
    let I₀ := Icc (0 : ℝ) 1
    let Δ := {z : ℂ | ‖z‖ ≤ 1}
    let Y := ULift.{u} (Fin a × ↥Δ × ↥I₀)
    ∀ H : ℕ → Y → Matrix2,
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ y, ‖H m y - H n y‖ < ε) →
      ∃ D : ℕ → Fin a → ℂ → ℝ → Matrix2,
        (∀ n i z s (hz : ‖z‖ ≤ 1) (hs : s ∈ I₀),
          D n i z s = H n (ULift.up (i, ⟨z, hz⟩, ⟨s, hs⟩))) ∧
        (∀ n i z s, ¬ (‖z‖ ≤ 1 ∧ s ∈ I₀) → D n i z s = 0) ∧
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ i z s,
          ‖D m i z s - D n i z s‖ < ε := by
  classical
  intro I₀ Δ Y H hH
  let D (n : ℕ) (i : Fin a) (z : ℂ) (s : ℝ) : Matrix2 :=
    if h : ‖z‖ ≤ 1 ∧ s ∈ I₀ then
      H n (ULift.up (i, ⟨z, h.1⟩, ⟨s, h.2⟩))
    else 0
  have hin (n : ℕ) (i : Fin a) (z : ℂ) (s : ℝ)
      (hz : ‖z‖ ≤ 1) (hs : s ∈ I₀) :
      D n i z s = H n (ULift.up (i, ⟨z, hz⟩, ⟨s, hs⟩)) := by
    exact dite_eq_left (And.intro hz hs)
  have hout (n : ℕ) (i : Fin a) (z : ℂ) (s : ℝ)
      (h : ¬ (‖z‖ ≤ 1 ∧ s ∈ I₀)) : D n i z s = 0 :=
    dite_eq_right h
  refine ⟨D, hin, hout, ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := hH ε hε
  refine ⟨N, ?_⟩
  intro m hm n hn i z s
  by_cases h : ‖z‖ ≤ 1 ∧ s ∈ I₀
  · rw [hin m i z s h.1 h.2, hin n i z s h.1 h.2]
    exact hN m hm n hn (ULift.up (i, ⟨z, h.1⟩, ⟨s, h.2⟩))
  · rw [hout m i z s h, hout n i z s h, sub_self, norm_zero]
    exact hε

private theorem cancel_reading (K G : SU2) (B : Matrix2) :
    ((K : Matrix2) * star (G : Matrix2)) *
        ((G : Matrix2) * B * star (G : Matrix2)) *
        star ((K : Matrix2) * star (G : Matrix2)) =
      (K : Matrix2) * B * star (K : Matrix2) := by
  have hG : star (G : Matrix2) * (G : Matrix2) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp G.property).1
  have hl : ((K : Matrix2) * star (G : Matrix2)) * (G : Matrix2) = (K : Matrix2) := by
    rw [mul_assoc, hG, mul_one]
  have hr : star (G : Matrix2) * star ((K : Matrix2) * star (G : Matrix2)) =
      star (K : Matrix2) := by
    rw [← star_mul, hl]
  rw [← mul_assoc _ _ (star (G : Matrix2)), ← mul_assoc _ _ B, hl,
    mul_assoc _ (star (G : Matrix2)), hr]

private theorem relative_conjugation_preserves_cauchy
    (K G : ℕ → SU2) (B : ℕ → Matrix2)
    (hR : CauchySeq (fun n => (K n : Matrix2) * star (G n : Matrix2)))
    (hB : CauchySeq (fun n => (G n : Matrix2) * B n * star (G n : Matrix2))) :
    CauchySeq (fun n => (K n : Matrix2) * B n * star (K n : Matrix2)) := by
  let R (n : ℕ) := (K n : Matrix2) * star (G n : Matrix2)
  let F (n : ℕ) := (G n : Matrix2) * B n * star (G n : Matrix2)
  obtain ⟨r, hr⟩ := cauchySeq_tendsto_of_complete hR
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hB
  have hlim : Tendsto (fun n => R n * F n * star (R n)) atTop (𝓝 (r * b * star r)) :=
    (hr.mul hb).mul hr.star
  have heq : (fun n => R n * F n * star (R n)) =
      (fun n => (K n : Matrix2) * B n * star (K n : Matrix2)) := by
    funext n
    exact cancel_reading (K n) (G n) (B n)
  rw [heq] at hlim
  exact hlim.cauchySeq

theorem the_same_actual_closed_disk_and_test_point_control_the_single_gradient_in_the_preassigned_frame :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (side : Bool) (r : Completion.PositiveTime),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let E := S.bundle
    let Z := Complement (ASDGeometry.endKnot (K := Knot) side)
    let q := endSlice S.completion side r
    let act : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let P := ASDGeometry.Complement S.completion
    let X₀ := ASDWeightedGauge.OriginalTotal E
    let C := fun x => ASDReference.endCoefficient E side (q x)
    ∀ (U : Set P) (f : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p),
      IsOpen U →
      (∀ n p v w, E.Hermitian p (f n p v) (f n p w) = E.Hermitian p v w) →
      (∀ n p v w, E.Determinant p (f n p v) (f n p w) = E.Determinant p v w) →
      (∀ n, ContinuousOn (fun z : X₀ => (⟨z.proj, f n z.proj z.snd⟩ : X₀))
        ((fun z : X₀ => z.proj) ⁻¹' U)) →
      0 < (ν : ℝ) →
      ∀ (P₀ : WeightedFamily (ASDGeometry.endKnot (K := Knot) side)) (k : ℕ)
        (A₀ : ℕ → SmoothConnection (ASDGeometry.endKnot (K := Knot) side))
        (x : Z) (A : E.Fiber (q x) ≃ₗᵢ[ℂ] SU2Model) (V K : ℕ → SU2)
        (M : ℕ → Matrix2),
        let g := P₀.generator k
        let I₀ := Icc (0 : ℝ) 1
        let Δ := {z : ℂ | ‖z‖ ≤ 1}
        let Y := ULift.{u} (Fin g.arity × ↥Δ × ↥I₀)
        let τ := fun y : Y => y.down.2.2.val
        let β := fun y : Y => g.tori.curve y.down.1 y.down.2.1.val
        q x ∈ U →
        (∀ n w, act (K n : Matrix2) (C x w) =
          C x (A.symm (act (V n : Matrix2) (A w)))) →
        (∀ n w, act (M n) (A w) = A (f n (q x) w)) →
        CauchySeq (fun n => (V n : Matrix2) * star (M n)) →
        (∀ G : ℕ → Z → SU2, (∀ n z w, act (G n z : Matrix2) (C z w) = C z (f n (q z) w)) →
          ∃ H : ℕ → Y → Matrix2,
            (∀ n y, HasDerivWithinAt (fun s => (G n (β y s) : Matrix2))
              ((G n (β y (τ y)) : Matrix2) *
                (A₀ n).val (β y (τ y)) (realCurveTangent (𝓡 3) (β y) (τ y)) -
                  H n y * (G n (β y (τ y)) : Matrix2)) I₀ (τ y)) ∧
            (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ y, ‖H m y - H n y‖ < ε)) →
        ∀ (V₀ : SmoothGradientOutput ν P₀) (v : TangentSpace (𝓡 3) x),
          let b : Perturbation := lp.single 1 k (P₀.weight k)
          CauchySeq (fun n => (K n : Matrix2) * (V₀.gradient b (A₀ n)).val x v * star (K n : Matrix2)) := by
  intro Knot disk ν omega S side r E Z q act P X₀ C U f hU hH hD hf hν
    P₀ k A₀ x A V K M g I₀ Δ Y τ β hx hK hM hVM hcoeff V₀ v b
  obtain ⟨G, hread, hcont, hrelative⟩ :=
    the_same_window_automorphisms_are_continuous_in_the_end_frame_and_preserve_each_relative_cauchy_reading
      S side r U f hU hH hD hf
  have hR : CauchySeq (fun n => (K n : Matrix2) * star (G n x : Matrix2)) :=
    hrelative x A V K M hK hM hVM
  obtain ⟨H, hderiv, huniform⟩ := hcoeff G hread
  obtain ⟨D, hin, _, hDuniform⟩ :=
    extend_closed_parameters.{u} g.arity H huniform
  have hcurve (n : ℕ) (i : Fin g.arity) (z : ℂ) (s : ℝ)
      (hz : ‖z‖ ≤ 1) (hs : s ∈ I₀) :
      let γ := g.tori.curve i z
      HasDerivWithinAt (fun t => (G n (γ t) : Matrix2))
        ((G n (γ s) : Matrix2) * (A₀ n).val (γ s) (realCurveTangent (𝓡 3) γ s) -
          D n i z s * (G n (γ s) : Matrix2)) I₀ s := by
    intro γ
    rw [hin n i z s hz hs]
    exact hderiv n (ULift.up (i, ⟨z, hz⟩, ⟨s, hs⟩))
  have hclosed (ε : ℝ) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ i z s,
        ‖z‖ ≤ 1 → s ∈ I₀ → ‖D m i z s - D n i z s‖ < ε := by
    obtain ⟨N, hN⟩ := hDuniform ε hε
    exact ⟨N, fun m hm n hn i z s _ _ => hN m hm n hn i z s⟩
  let B (n : ℕ) := (V₀.gradient b (A₀ n)).val x v
  have hB : CauchySeq (fun n => (G n x : Matrix2) * B n * star (G n x : Matrix2)) :=
    one_actual_generator_has_all_its_aligned_spatial_limits_at_the_same_test_point
      (ASDGeometry.endKnot (K := Knot) side) ν hν P₀ k A₀ x G D
      (fun n => hcont n x hx) hcurve hclosed V₀ v
  exact relative_conjugation_preserves_cauchy K (fun n => G n x) B hR hB

end KnotHolonomy.ProofExecution20261113.OriginalAControllingEndFrameOnOneCompactWindowSufficesForTheActualAlignedSingleGradient
