import KnotHolonomy.ProofExecution20261113.OriginalFiniteChangesOfUnitaryFramesPreserveRectangularMixedIncrementsOfTheActualPath
import KnotHolonomy.ProofExecution20261113.OriginalRectangularParameterDifferencesOfUnitaryTransportOnOneActualTimeSegment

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
open private actual_su2_norm_le_one from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualAmbientClassDerivative
open OriginalRectangularParameterDifferencesOfUnitaryTransportOnOneActualTimeSegment
set_option maxHeartbeats 165000000
set_option maxRecDepth 47000
set_option synthInstance.maxSize 4096
open OriginalFiniteChangesOfUnitaryFramesPreserveRectangularMixedIncrementsOfTheActualPath
open private product_bound inhomogeneous_bound from KnotHolonomy.ProofExecution20261113.OriginalRectangularParameterDifferencesOfUnitaryTransportOnOneActualTimeSegment
set_option maxHeartbeats 580000000
set_option maxRecDepth 84000
set_option synthInstance.maxHeartbeats 4400000

namespace KnotHolonomy.ProofExecution20261113.OriginalEightCornerIncrementsOfTheCompleteUnitaryTransportWithAllItsFrameChanges

private abbrev Corners := Bool → Bool → Bool → Matrix2

private def delta (W : Corners) : Matrix2 :=
  ((W true true true - W false true true) - (W true false true - W false false true)) -
  ((W true true false - W false true false) - (W true false false - W false false false))

private def face (K a b : ℝ) (P Q R S : Matrix2) : Prop :=
  ‖Q - P‖ ≤ K * a ∧ ‖S - R‖ ≤ K * a ∧
  ‖R - P‖ ≤ K * b ∧ ‖S - Q‖ ≤ K * b ∧
  ‖(S - R) - (Q - P)‖ ≤ K * (a*b)

private def faces (K r s t : ℝ) (W : Corners) : Prop :=
  (∀ c, face K r s (W false false c) (W true false c) (W false true c) (W true true c)) ∧
  (∀ b, face K r t (W false b false) (W true b false) (W false b true) (W true b true)) ∧
  (∀ a, face K s t (W a false false) (W a true false) (W a false true) (W a true true))

private theorem sum_bound {X Y : Matrix2} {x y : ℝ} (hX : ‖X‖ ≤ x) (hY : ‖Y‖ ≤ y) :
    ‖X + Y‖ ≤ x + y := (norm_add_le _ _).trans (add_le_add hX hY)

private theorem cubic_remainder {k L H r s t : ℝ} (hk : ‖matrixLeftMultiplication‖ ≤ k)
    (X Y : Corners) (hX : faces L r s t X) (hY : faces H r s t Y)
    (hm : ‖delta X‖ ≤ L * (r*s*t)) (hu : Y false false false ∈ SU2) :
    ‖delta (fun a b c => X a b c * Y a b c) - X true true true * delta Y‖ ≤
      (k*L + 6*k*L*H) * (r*s*t) := by
  have heq : delta (fun a b c => X a b c * Y a b c) - X true true true * delta Y =
      delta X * Y false false false +
      ((X true true true - X false true true) - (X true false true - X false false true)) *
        (Y false false true - Y false false false) +
      ((X true true true - X false true true) - (X true true false - X false true false)) *
        (Y false true false - Y false false false) +
      ((X true true true - X true false true) - (X true true false - X true false false)) *
        (Y true false false - Y false false false) +
      (X true true true - X false true true) *
        ((Y false true true - Y false false true) - (Y false true false - Y false false false)) +
      (X true true true - X true false true) *
        ((Y true false true - Y false false true) - (Y true false false - Y false false false)) +
      (X true true true - X true true false) *
        ((Y true true false - Y false true false) - (Y true false false - Y false false false)) := by
    simp only [delta, sub_mul, mul_sub]
    abel
  have hu' : ‖Y false false false‖ ≤ 1 := actual_su2_norm_le_one ⟨_, hu⟩
  have h₀ := product_bound hk hm hu'
  have h₁ := product_bound hk (hX.1 true).2.2.2.2 (hY.2.1 false).2.2.1
  have h₂ := product_bound hk (hX.2.1 true).2.2.2.2 (hY.1 false).2.2.1
  have h₃ := product_bound hk (hX.2.2 true).2.2.2.2 (hY.1 false).1
  have h₄ := product_bound hk (hX.1 true).2.1 (hY.2.2 false).2.2.2.2
  have h₅ := product_bound hk (hX.1 true).2.2.2.1 (hY.2.1 false).2.2.2.2
  have h₆ := product_bound hk (hX.2.1 true).2.2.2.1 (hY.1 false).2.2.2.2
  rw [heq]
  exact (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound
    (sum_bound h₀ h₁) h₂) h₃) h₄) h₅) h₆).trans_eq (by ring)

theorem the_six_rectangular_estimates_and_one_cubic_identity_propagate_the_third_difference_across_the_entire_transport :
  ∀ (N : ℕ) (L : ℝ), 0 ≤ L → ∃ C : ℝ, 0 < C ∧
    ∀ r s t : ℝ, 0 ≤ r → 0 ≤ s → 0 ≤ t →
      let I₀ := Icc (0 : ℝ) 1
      let solve := fun (U A : ℝ → Matrix2) =>
        (∀ z ∈ I₀, U z ∈ SU2) ∧
        ∀ z ∈ I₀, HasDerivWithinAt U (-(A z * U z)) I₀ z
      let rect := fun (a b : ℝ) (P Q R S : Matrix2) =>
        ‖Q - P‖ ≤ L * a ∧ ‖S - R‖ ≤ L * a ∧
        ‖R - P‖ ≤ L * b ∧ ‖S - Q‖ ≤ L * b ∧
        ‖(S - R) - (Q - P)‖ ≤ L * (a*b)
      let mix := fun (W : Bool → Bool → Bool → Matrix2) =>
        ((W true true true - W false true true) - (W true false true - W false false true)) -
        ((W true true false - W false true false) - (W true false false - W false false false))
      let cube := fun (W : Bool → Bool → Bool → Matrix2) =>
        (∀ c, rect r s (W false false c) (W true false c) (W false true c) (W true true c)) ∧
        (∀ b, rect r t (W false b false) (W true b false) (W false b true) (W true b true)) ∧
        (∀ a, rect s t (W a false false) (W a true false) (W a false true) (W a true true)) ∧
        ‖mix W‖ ≤ L * (r*s*t)
      ∀ (U A : ℕ → Bool → Bool → Bool → ℝ → Matrix2)
        (G : ℕ → Bool → Bool → Bool → Matrix2),
      (∀ j ≤ N, (∀ a b c, solve (U j a b c) (A j a b c)) ∧
        (∀ z ∈ I₀, cube (fun a b c => A j a b c z)) ∧
        (∀ a b c, G j a b c ∈ SU2) ∧ cube (G j)) →
      cube (fun a b c => U 0 a b c 0) →
      (∀ j < N, ∀ a b c, U (j+1) a b c 0 = G j a b c * U j a b c 1) →
      ‖mix (fun a b c => G N a b c * U N a b c 1)‖ ≤ C * (r*s*t) := by
  intro N L hL
  obtain ⟨H, hH, transport⟩ :=
    one_constant_controls_every_segment_and_the_actual_final_frame_of_a_finite_unitary_transport
      N L hL
  let k := ‖matrixLeftMultiplication‖
  have hk : ‖matrixLeftMultiplication‖ ≤ k := le_rfl
  have hk0 : 0 ≤ k := norm_nonneg matrixLeftMultiplication
  let B := k*L + 6*k*L*H
  have hB : 0 ≤ B := by unfold B; positivity
  let step := fun x : ℝ => k * 1 * (k * (k * B + k * x)) + B
  let D : ℕ → ℝ := Nat.rec (motive := fun _ => ℝ) L (fun _ x => step x)
  have hD : ∀ n, 0 ≤ D n := by
    intro n
    induction n with
    | zero => exact hL
    | succ n ih =>
      change 0 ≤ step (D n)
      unfold step
      positivity
  refine ⟨D (N+1) + 1, add_pos_of_nonneg_of_pos (hD (N+1)) zero_lt_one, ?_⟩
  intro r s t hr hs ht I₀ solve rect mix cube U A G data initial jump
  have hall : ∀ j ≤ N, ∀ z ∈ I₀, faces H r s t (fun a b c => U j a b c z) := by
    intro j hj z hz
    refine ⟨?_, ?_, ?_⟩
    · intro e
      have h := transport r s (r*s) hr hs le_rfl
        (fun j => U j false false e) (fun j => U j true false e) (fun j => U j false true e) (fun j => U j true true e)
        (fun j => A j false false e) (fun j => A j true false e) (fun j => A j false true e) (fun j => A j true true e)
        (fun j hj => ⟨(data j hj).1 false false e, (data j hj).1 true false e, (data j hj).1 false true e, (data j hj).1 true true e,
          fun z hz => ((data j hj).2.1 z hz).1 e⟩)
        (initial.1 e)
        (fun j hj => by
          have g := (data j hj.le).2.2
          exact ⟨G j false false e, G j true false e, G j false true e, G j true true e,
            ⟨g.1 false false e, g.1 true false e, g.1 false true e, g.1 true true e, g.2.1 e⟩,
            jump j hj false false e, jump j hj true false e, jump j hj false true e, jump j hj true true e⟩)
      exact h.1 j hj z hz
    · intro e
      have h := transport r t (r*t) hr ht le_rfl
        (fun j => U j false e false) (fun j => U j true e false) (fun j => U j false e true) (fun j => U j true e true)
        (fun j => A j false e false) (fun j => A j true e false) (fun j => A j false e true) (fun j => A j true e true)
        (fun j hj => ⟨(data j hj).1 false e false, (data j hj).1 true e false, (data j hj).1 false e true, (data j hj).1 true e true,
          fun z hz => ((data j hj).2.1 z hz).2.1 e⟩)
        (initial.2.1 e)
        (fun j hj => by
          have g := (data j hj.le).2.2
          exact ⟨G j false e false, G j true e false, G j false e true, G j true e true,
            ⟨g.1 false e false, g.1 true e false, g.1 false e true, g.1 true e true, g.2.2.1 e⟩,
            jump j hj false e false, jump j hj true e false, jump j hj false e true, jump j hj true e true⟩)
      exact h.1 j hj z hz
    · intro e
      have h := transport s t (s*t) hs ht le_rfl
        (fun j => U j e false false) (fun j => U j e true false) (fun j => U j e false true) (fun j => U j e true true)
        (fun j => A j e false false) (fun j => A j e true false) (fun j => A j e false true) (fun j => A j e true true)
        (fun j hj => ⟨(data j hj).1 e false false, (data j hj).1 e true false, (data j hj).1 e false true, (data j hj).1 e true true,
          fun z hz => ((data j hj).2.1 z hz).2.2.1 e⟩)
        (initial.2.2.1 e)
        (fun j hj => by
          have g := (data j hj.le).2.2
          exact ⟨G j e false false, G j e true false, G j e false true, G j e true true,
            ⟨g.1 e false false, g.1 e true false, g.1 e false true, g.1 e true true, g.2.2.2.1 e⟩,
            jump j hj e false false, jump j hj e true false, jump j hj e false true, jump j hj e true true⟩)
      exact h.1 j hj z hz
  let q := r*s*t
  have hq : 0 ≤ q := mul_nonneg (mul_nonneg hr hs) ht
  have one : (1 : ℝ) ∈ I₀ := ⟨zero_le_one, le_rfl⟩
  have advance : ∀ j ≤ N,
      ‖mix (fun a b c => U j a b c 0)‖ ≤ D j * q →
      ‖mix (fun a b c => G j a b c * U j a b c 1)‖ ≤ D (j+1) * q := by
    intro j hj hin
    obtain ⟨sol, coef, unitG, frame⟩ := data j hj
    let V := fun z a b c => U j a b c z
    let Y := fun z => delta (V z)
    let F := fun z => -(delta (fun a b c => A j a b c z * U j a b c z) -
      A j true true true z * Y z)
    have hY : ∀ z ∈ I₀, HasDerivWithinAt Y (-(A j true true true z * Y z) + F z) I₀ z := by
      intro z hz
      have d := fun a b c => (sol a b c).2 z hz
      have d₁ := ((d true true true).sub (d false true true)).sub
        ((d true false true).sub (d false false true))
      have d₀ := ((d true true false).sub (d false true false)).sub
        ((d true false false).sub (d false false false))
      apply (d₁.sub d₀).congr_deriv
      dsimp only [F, Y, V, delta]
      abel
    have hF : ∀ z ∈ I₀, ‖F z‖ ≤ B * q := by
      intro z hz
      have h := coef z hz
      dsimp only [F]
      rw [norm_neg]
      exact cubic_remainder hk (fun a b c => A j a b c z) (V z)
        (show faces L r s t (fun a b c => A j a b c z) from ⟨h.1, h.2.1, h.2.2.1⟩) (hall j hj z hz) h.2.2.2
        ((sol false false false).1 z hz)
    have hout := inhomogeneous_bound hk (U j true true true) (A j true true true) Y F
      (sol true true true) hY hin hF 1 one
    have hg : ‖G j true true true‖ ≤ 1 :=
      actual_su2_norm_le_one ⟨_, unitG true true true⟩
    have hlead := product_bound hk hg hout
    have hrem := cubic_remainder hk (G j) (V 1)
      (show faces L r s t (G j) from ⟨frame.1, frame.2.1, frame.2.2.1⟩)
      (hall j hj 1 one) frame.2.2.2 ((sol false false false).1 1 one)
    have hsum := sum_bound hrem hlead
    change ‖(delta (fun a b c => G j a b c * V 1 a b c) - G j true true true * Y 1) +
      G j true true true * Y 1‖ ≤ B * q + k * 1 * (k * (k * (B * q) + k * (D j * q))) at hsum
    rw [sub_add_cancel] at hsum
    change ‖delta (fun a b c => G j a b c * V 1 a b c)‖ ≤ step (D j) * q
    exact hsum.trans_eq (by unfold step; ring)
  have incoming : ∀ j ≤ N, ‖mix (fun a b c => U j a b c 0)‖ ≤ D j * q := by
    intro j hj
    induction j with
    | zero => exact initial.2.2.2
    | succ j ih =>
      have hlt : j < N := hj
      have eq : (fun a b c => U (j+1) a b c 0) =
          (fun a b c => G j a b c * U j a b c 1) := by
        funext a b c
        exact jump j hlt a b c
      rw [eq]
      exact advance j hlt.le (ih hlt.le)
  exact (advance N le_rfl (incoming N le_rfl)).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hq)

end KnotHolonomy.ProofExecution20261113.OriginalEightCornerIncrementsOfTheCompleteUnitaryTransportWithAllItsFrameChanges
