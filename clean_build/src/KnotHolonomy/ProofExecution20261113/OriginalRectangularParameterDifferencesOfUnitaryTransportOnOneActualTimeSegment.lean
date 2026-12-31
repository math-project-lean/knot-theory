import KnotHolonomy.ProofExecution20261113.OriginalUniformlyCloseTransformedCoefficientsGiveTheSameCauchyTransportInTheFullUnitaryFrame
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomHasItsActualPhysicalMixedL2Hessian

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Topology
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.HolonomyPerturbation
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option maxRecDepth 30000
set_option maxHeartbeats 53000000
set_option synthInstance.maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.ProofExecution20261113
open private adjoint_derivative from KnotHolonomy.ProofExecution20261113.OriginalUniformlyCloseTransformedCoefficientsGiveTheSameCauchyTransportInTheFullUnitaryFrame
open private actual_su2_norm_le_one from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualAmbientClassDerivative
set_option maxHeartbeats 144000000
set_option maxRecDepth 42000
set_option synthInstance.maxSize 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalRectangularParameterDifferencesOfUnitaryTransportOnOneActualTimeSegment

/-- Entrywise multiplication bound with both factors majorized separately. -/
private theorem product_bound
    {k : ℝ} (hk : ‖matrixLeftMultiplication‖ ≤ k)
    {X Y : Matrix2} {x y : ℝ} (hx : ‖X‖ ≤ x) (hy : ‖Y‖ ≤ y) :
    ‖X * Y‖ ≤ k * x * y := by
  have hk0 : 0 ≤ k := (norm_nonneg matrixLeftMultiplication).trans hk
  have hx0 : 0 ≤ x := (norm_nonneg X).trans hx
  have hop : ‖matrixLeftMultiplication X‖ ≤ k * x :=
    (matrixLeftMultiplication.le_opNorm X).trans
      (mul_le_mul hk hx (norm_nonneg _) hk0)
  calc
    ‖X * Y‖ = ‖matrixLeftMultiplication X Y‖ := by
      rw [matrixLeftMultiplication_apply]
    _ ≤ ‖matrixLeftMultiplication X‖ * ‖Y‖ :=
      (matrixLeftMultiplication X).le_opNorm Y
    _ ≤ k * x * y :=
      mul_le_mul hop hy (norm_nonneg _) (mul_nonneg hk0 hx0)

/-- In the moving unitary frame only the forcing remains. Keep the
initial value in this frame, since later segments need not start at one. -/
private theorem inhomogeneous_bound
    {k : ℝ} (hk : ‖matrixLeftMultiplication‖ ≤ k)
    (Z D Y F : ℝ → Matrix2)
    (hZ : (∀ t ∈ Icc (0 : ℝ) 1, Z t ∈ SU2) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt Z (-(D t * Z t)) (Icc (0 : ℝ) 1) t)
    (hY : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt Y (-(D t * Y t) + F t) (Icc (0 : ℝ) 1) t)
    {a b : ℝ} (ha : ‖Y 0‖ ≤ a)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖F t‖ ≤ b)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖Y t‖ ≤ k * (k * b + k * a) := by
  let P := fun u => (Z u)ᴴ * Y u
  let Q := fun u => (Z u)ᴴ * F u
  have hP : ∀ u ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt P (Q u) (Icc (0 : ℝ) 1) u := by
    intro u hu
    have hstar := adjoint_derivative Z D hZ.1 hu (hZ.2 u hu)
    apply (matrix_hasDerivWithinAt_mul hstar (hY u hu)).congr_deriv
    dsimp only [Q]
    rw [mul_assoc, mul_add, mul_neg, ← add_assoc, add_neg_cancel, zero_add]
  have hstarNorm : ∀ u ∈ Icc (0 : ℝ) 1, ‖(Z u)ᴴ‖ ≤ 1 := by
    intro u hu
    rw [Matrix.norm_conjTranspose]
    exact actual_su2_norm_le_one ⟨Z u, hZ.1 u hu⟩
  have hQ : ∀ u ∈ Icc (0 : ℝ) 1, ‖Q u‖ ≤ k * b := by
    intro u hu
    have h := product_bound hk (hstarNorm u hu) (hb u hu)
    rw [mul_one] at h
    exact h
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hinit : ‖P 0‖ ≤ k * a := by
    have h := product_bound hk (hstarNorm 0 hzero) ha
    rw [mul_one] at h
    exact h
  have hdiff : ‖P t - P 0‖ ≤ k * b * ‖t - 0‖ :=
    (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      hP hQ hzero ht
  have htime : ‖t - 0‖ ≤ 1 := by
    rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2
  have hkb : 0 ≤ k * b := (norm_nonneg _).trans (hQ t ht)
  have hbound : ‖P t‖ ≤ k * b + k * a := by
    calc
      ‖P t‖ = ‖P t - P 0 + P 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖P t - P 0‖ + ‖P 0‖ := norm_add_le _ _
      _ ≤ k * b + k * a :=
        add_le_add (hdiff.trans (mul_le_of_le_one_right hkb htime)) hinit
  have hrestore : Z t * P t = Y t := by
    have hright : Z t * (Z t)ᴴ = 1 := (hZ.1 t ht).1.2
    dsimp only [P]
    rw [← mul_assoc, hright, one_mul]
  have hunit : ‖Z t‖ ≤ 1 := actual_su2_norm_le_one ⟨Z t, hZ.1 t ht⟩
  have h := product_bound hk hunit hbound
  rw [hrestore, mul_one] at h
  exact h

/-- An edge of the parameter rectangle, with arbitrary endpoint data. -/
private theorem first_increment
    {k : ℝ} (hk : ‖matrixLeftMultiplication‖ ≤ k)
    (U V A B : ℝ → Matrix2)
    (hU : (∀ t ∈ Icc (0 : ℝ) 1, U t ∈ SU2) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt U (-(A t * U t)) (Icc (0 : ℝ) 1) t)
    (hV : (∀ t ∈ Icc (0 : ℝ) 1, V t ∈ SU2) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt V (-(B t * V t)) (Icc (0 : ℝ) 1) t)
    {L p : ℝ} (hinit : ‖V 0 - U 0‖ ≤ L * p)
    (hcoef : ∀ t ∈ Icc (0 : ℝ) 1, ‖B t - A t‖ ≤ L * p)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖V t - U t‖ ≤ k * (k * (k * L) + k * L) * p := by
  let Y := fun u => V u - U u
  let F := fun u => -((B u - A u) * U u)
  have hY : ∀ u ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt Y (-(B u * Y u) + F u) (Icc (0 : ℝ) 1) u := by
    intro u hu
    apply ((hV.2 u hu).sub (hU.2 u hu)).congr_deriv
    dsimp only [Y, F]
    noncomm_ring
  have hF : ∀ u ∈ Icc (0 : ℝ) 1, ‖F u‖ ≤ k * (L * p) := by
    intro u hu
    have hunit : ‖U u‖ ≤ 1 := actual_su2_norm_le_one ⟨U u, hU.1 u hu⟩
    have h := product_bound hk (hcoef u hu) hunit
    dsimp only [F]
    rw [norm_neg]
    rw [mul_one] at h
    exact h
  calc
    ‖V t - U t‖ ≤ k * (k * (k * (L * p)) + k * (L * p)) :=
      inhomogeneous_bound hk V B Y F hV hY hinit hF t ht
    _ = k * (k * (k * L) + k * L) * p := by ring

/-- The two products of first increments use opposite directions,
so both are controlled by the same mixed scale. -/
private theorem mixed_forcing
    {k : ℝ} (hk : ‖matrixLeftMultiplication‖ ≤ k)
    {L N r s d : ℝ} (hL : 0 ≤ L) (hN : 0 ≤ N) (hrs : r * s ≤ d)
    {U V W A B C D : Matrix2}
    (hu : U ∈ SU2)
    (hv : ‖V - U‖ ≤ N * r)
    (hw : ‖W - U‖ ≤ N * s)
    (hr : ‖D - C‖ ≤ L * r)
    (hs : ‖D - B‖ ≤ L * s)
    (hd : ‖(D - C) - (B - A)‖ ≤ L * d) :
    ‖-((D - C) * (W - U) + (D - B) * (V - U) +
      ((D - C) - (B - A)) * U)‖ ≤
      (k * L * N + k * L * N + k * L) * d := by
  have hk0 : 0 ≤ k := (norm_nonneg matrixLeftMultiplication).trans hk
  have hscale := mul_le_mul_of_nonneg_left hrs
    (mul_nonneg (mul_nonneg hk0 hL) hN)
  have h₁ : ‖(D - C) * (W - U)‖ ≤ k * L * N * d := by
    calc
      _ ≤ k * (L * r) * (N * s) := product_bound hk hr hw
      _ = k * L * N * (r * s) := by ring
      _ ≤ k * L * N * d := hscale
  have h₂ : ‖(D - B) * (V - U)‖ ≤ k * L * N * d := by
    calc
      _ ≤ k * (L * s) * (N * r) := product_bound hk hs hv
      _ = k * L * N * (r * s) := by ring
      _ ≤ k * L * N * d := hscale
  have hunit : ‖U‖ ≤ 1 := actual_su2_norm_le_one ⟨U, hu⟩
  have h₃ : ‖((D - C) - (B - A)) * U‖ ≤ k * L * d := by
    calc
      _ ≤ k * (L * d) * 1 := product_bound hk hd hunit
      _ = k * L * d := by ring
  rw [norm_neg, add_mul, add_mul]
  exact (norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)

theorem the_same_unitary_equations_propagate_both_first_increments_and_the_mixed_increment_with_the_initial_values :
  ∀ L : ℝ, 0 ≤ L → ∃ M : ℝ, 0 < M ∧
    ∀ r s d : ℝ, 0 ≤ r → 0 ≤ s → r*s ≤ d →
      let I₀ := Icc (0 : ℝ) 1
      let solve := fun (U A : ℝ → Matrix2) =>
        (∀ t ∈ I₀, U t ∈ SU2) ∧
        ∀ t ∈ I₀, HasDerivWithinAt U (-(A t * U t)) I₀ t
      let rect := fun (K : ℝ) (P Q R S : Matrix2) =>
        ‖Q - P‖ ≤ K * r ∧ ‖S - R‖ ≤ K * r ∧
        ‖R - P‖ ≤ K * s ∧ ‖S - Q‖ ≤ K * s ∧
        ‖(S - R) - (Q - P)‖ ≤ K * d
      ∀ (U V W Z A B C D : ℝ → Matrix2),
      solve U A → solve V B → solve W C → solve Z D →
      rect L (U 0) (V 0) (W 0) (Z 0) →
      (∀ t ∈ I₀, rect L (A t) (B t) (C t) (D t)) →
        ∀ t ∈ I₀, rect M (U t) (V t) (W t) (Z t) := by
  intro L hL
  let k := ‖matrixLeftMultiplication‖
  have hk : ‖matrixLeftMultiplication‖ ≤ k := le_rfl
  have hk0 : 0 ≤ k := norm_nonneg matrixLeftMultiplication
  let N := k * (k * (k * L) + k * L)
  let H := k * L * N + k * L * N + k * L
  let J := k * (k * H + k * L)
  have hN : 0 ≤ N := by unfold N; positivity
  have hH : 0 ≤ H := by unfold H; positivity
  have hJ : 0 ≤ J := by unfold J; positivity
  let M := N + J + 1
  have hM : 0 < M := by unfold M; positivity
  have hNM : N ≤ M :=
    (le_add_of_nonneg_right hJ).trans (le_add_of_nonneg_right zero_le_one)
  have hJM : J ≤ M :=
    (le_add_of_nonneg_left hN).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨M, hM, ?_⟩
  intro r s d hr hs hrs I₀ solve rect U V W Z A B C D hU hV hW hZ hinit hcoef t ht
  have hd : 0 ≤ d := (mul_nonneg hr hs).trans hrs
  have hVU : ∀ u ∈ I₀, ‖V u - U u‖ ≤ N * r :=
    first_increment hk U V A B hU hV hinit.1 (fun u hu => (hcoef u hu).1)
  have hZW : ∀ u ∈ I₀, ‖Z u - W u‖ ≤ N * r :=
    first_increment hk W Z C D hW hZ hinit.2.1 (fun u hu => (hcoef u hu).2.1)
  have hWU : ∀ u ∈ I₀, ‖W u - U u‖ ≤ N * s :=
    first_increment hk U W A C hU hW hinit.2.2.1 (fun u hu => (hcoef u hu).2.2.1)
  have hZV : ∀ u ∈ I₀, ‖Z u - V u‖ ≤ N * s :=
    first_increment hk V Z B D hV hZ hinit.2.2.2.1
      (fun u hu => (hcoef u hu).2.2.2.1)
  have hMr := mul_le_mul_of_nonneg_right hNM hr
  have hMs := mul_le_mul_of_nonneg_right hNM hs
  refine ⟨(hVU t ht).trans hMr, (hZW t ht).trans hMr,
    (hWU t ht).trans hMs, (hZV t ht).trans hMs, ?_⟩
  let Y := fun u => (Z u - W u) - (V u - U u)
  let F := fun u =>
    -((D u - C u) * (W u - U u) + (D u - B u) * (V u - U u) +
      ((D u - C u) - (B u - A u)) * U u)
  have hY : ∀ u ∈ I₀,
      HasDerivWithinAt Y (-(D u * Y u) + F u) I₀ u := by
    intro u hu
    have hfirst := (hZ.2 u hu).sub (hW.2 u hu)
    have hsecond := (hV.2 u hu).sub (hU.2 u hu)
    apply (hfirst.sub hsecond).congr_deriv
    dsimp only [Y, F]
    noncomm_ring
  have hF : ∀ u ∈ I₀, ‖F u‖ ≤ H * d := by
    intro u hu
    have hc := hcoef u hu
    exact mixed_forcing hk hL hN hrs (hU.1 u hu) (hVU u hu) (hWU u hu)
      hc.2.1 hc.2.2.2.1 hc.2.2.2.2
  calc
    ‖Y t‖ ≤ k * (k * (H * d) + k * (L * d)) :=
      inhomogeneous_bound hk Z D Y F hZ hY hinit.2.2.2.2 hF t ht
    _ = J * d := by unfold J; ring
    _ ≤ M * d := mul_le_mul_of_nonneg_right hJM hd

end KnotHolonomy.ProofExecution20261113.OriginalRectangularParameterDifferencesOfUnitaryTransportOnOneActualTimeSegment
