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

namespace KnotHolonomy.ProofExecution20261113.OriginalFiniteChangesOfUnitaryFramesPreserveRectangularMixedIncrementsOfTheActualPath

/-- Entrywise multiplication bound with both factors majorized separately. -/
private theorem product_bound
    {k : ℝ} (hk : ‖matrixLeftMultiplication‖ ≤ k)
    {X Y : Matrix2} {x y : ℝ} (hx : ‖X‖ ≤ x) (hy : ‖Y‖ ≤ y) :
    ‖X * Y‖ ≤ k * x * y := by
  have hk0 := (norm_nonneg matrixLeftMultiplication).trans hk
  have hx0 := (norm_nonneg X).trans hx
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

/-- For either direction, split a change in a product into a change
of frame and a change of the transported matrix. -/
private theorem edge_product
    {k : ℝ} (hk : ‖matrixLeftMultiplication‖ ≤ k)
    {C p : ℝ} {J K U V : Matrix2}
    (hK : K ∈ SU2) (hU : U ∈ SU2)
    (hJK : ‖K - J‖ ≤ C * p) (hUV : ‖V - U‖ ≤ C * p) :
    ‖K * V - J * U‖ ≤ (k * C + k * C) * p := by
  have hK' : ‖K‖ ≤ 1 := actual_su2_norm_le_one ⟨K, hK⟩
  have hU' : ‖U‖ ≤ 1 := actual_su2_norm_le_one ⟨U, hU⟩
  have heq : K * V - J * U = K * (V - U) + (K - J) * U := by
    noncomm_ring
  calc
    _ = ‖K * (V - U) + (K - J) * U‖ := by rw [heq]
    _ ≤ ‖K * (V - U)‖ + ‖(K - J) * U‖ := norm_add_le _ _
    _ ≤ k * 1 * (C * p) + k * (C * p) * 1 :=
      add_le_add (product_bound hk hK' hUV) (product_bound hk hJK hU')
    _ = (k * C + k * C) * p := by ring

/-- Expanding the mixed increment leaves exactly two cross products.
They use different parameter directions and are controlled by d. -/
private theorem mixed_product
    {k : ℝ} (hk : ‖matrixLeftMultiplication‖ ≤ k)
    {C r s d : ℝ} (hC : 0 ≤ C) (hrs : r * s ≤ d)
    {J K R S U V W Z : Matrix2}
    (hS : S ∈ SU2) (hU : U ∈ SU2)
    (hSR : ‖S - R‖ ≤ C * r) (hSK : ‖S - K‖ ≤ C * s)
    (hframe : ‖(S - R) - (K - J)‖ ≤ C * d)
    (hVU : ‖V - U‖ ≤ C * r) (hWU : ‖W - U‖ ≤ C * s)
    (hpath : ‖(Z - W) - (V - U)‖ ≤ C * d) :
    ‖(S * Z - R * W) - (K * V - J * U)‖ ≤
      (k * C + k * C + (k * C * C + k * C * C)) * d := by
  have hk0 := (norm_nonneg matrixLeftMultiplication).trans hk
  have hS' : ‖S‖ ≤ 1 := actual_su2_norm_le_one ⟨S, hS⟩
  have hU' : ‖U‖ ≤ 1 := actual_su2_norm_le_one ⟨U, hU⟩
  have hscale := mul_le_mul_of_nonneg_left hrs
    (mul_nonneg (mul_nonneg hk0 hC) hC)
  have h₁ : ‖S * ((Z - W) - (V - U))‖ ≤ k * C * d := by
    calc
      _ ≤ k * 1 * (C * d) := product_bound hk hS' hpath
      _ = k * C * d := by ring
  have h₂ : ‖((S - R) - (K - J)) * U‖ ≤ k * C * d := by
    calc
      _ ≤ k * (C * d) * 1 := product_bound hk hframe hU'
      _ = k * C * d := by ring
  have h₃ : ‖(S - R) * (W - U)‖ ≤ k * C * C * d := by
    calc
      _ ≤ k * (C * r) * (C * s) := product_bound hk hSR hWU
      _ = k * C * C * (r * s) := by ring
      _ ≤ k * C * C * d := hscale
  have h₄ : ‖(S - K) * (V - U)‖ ≤ k * C * C * d := by
    calc
      _ ≤ k * (C * s) * (C * r) := product_bound hk hSK hVU
      _ = k * C * C * (r * s) := by ring
      _ ≤ k * C * C * d := hscale
  have heq : (S * Z - R * W) - (K * V - J * U) =
      S * ((Z - W) - (V - U)) + ((S - R) - (K - J)) * U +
      ((S - R) * (W - U) + (S - K) * (V - U)) := by
    noncomm_ring
  rw [heq, add_mul, add_mul, add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add h₁ h₂))
    ((norm_add_le _ _).trans (add_le_add h₃ h₄)))

private theorem enlarge
    {r s d x y : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hd : 0 ≤ d)
    (hxy : x ≤ y) {U V W Z : Matrix2} :
      let rect := fun (K : ℝ) (P Q R S : Matrix2) =>
        ‖Q - P‖ ≤ K * r ∧ ‖S - R‖ ≤ K * r ∧
        ‖R - P‖ ≤ K * s ∧ ‖S - Q‖ ≤ K * s ∧
        ‖(S - R) - (Q - P)‖ ≤ K * d
      rect x U V W Z → rect y U V W Z := by
  intro rect h
  have h₁ := mul_le_mul_of_nonneg_right hxy hr
  have h₂ := mul_le_mul_of_nonneg_right hxy hs
  have h₃ := mul_le_mul_of_nonneg_right hxy hd
  exact ⟨h.1.trans h₁, h.2.1.trans h₁, h.2.2.1.trans h₂,
    h.2.2.2.1.trans h₂, h.2.2.2.2.trans h₃⟩

/-- One segment with a possibly larger incoming bound E. Its outgoing
bound dominates E, and applies both before and after the final reset. -/
private theorem segment_and_reset
    (L E : ℝ) (hL : 0 ≤ L) (hLE : L ≤ E) :
    ∃ M : ℝ, 0 < M ∧ E ≤ M ∧
    ∀ r s d : ℝ, 0 ≤ r → 0 ≤ s → r*s ≤ d →
      let I₀ := Icc (0 : ℝ) 1
      let solve := fun (U A : ℝ → Matrix2) =>
        (∀ t ∈ I₀, U t ∈ SU2) ∧
        ∀ t ∈ I₀, HasDerivWithinAt U (-(A t * U t)) I₀ t
      let rect := fun (K : ℝ) (P Q R S : Matrix2) =>
        ‖Q - P‖ ≤ K * r ∧ ‖S - R‖ ≤ K * r ∧
        ‖R - P‖ ≤ K * s ∧ ‖S - Q‖ ≤ K * s ∧
        ‖(S - R) - (Q - P)‖ ≤ K * d
      let reset := fun (J K R S : Matrix2) =>
        J ∈ SU2 ∧ K ∈ SU2 ∧ R ∈ SU2 ∧ S ∈ SU2 ∧ rect L J K R S
      ∀ U V W Z A B C D : ℝ → Matrix2,
      solve U A ∧ solve V B ∧ solve W C ∧ solve Z D ∧
        (∀ t ∈ I₀, rect L (A t) (B t) (C t) (D t)) →
      rect E (U 0) (V 0) (W 0) (Z 0) →
      (∀ t ∈ I₀, rect M (U t) (V t) (W t) (Z t)) ∧
      ∀ J K R S : Matrix2, reset J K R S →
        rect M (J * U 1) (K * V 1) (R * W 1) (S * Z 1) := by
  have hE := hL.trans hLE
  obtain ⟨P, hP, transport⟩ :=
    the_same_unitary_equations_propagate_both_first_increments_and_the_mixed_increment_with_the_initial_values
      E hE
  let T := E + P
  have hET : E ≤ T := le_add_of_nonneg_right hP.le
  have hPT : P ≤ T := le_add_of_nonneg_left hE
  have hT : 0 < T := hP.trans_le hPT
  let k := ‖matrixLeftMultiplication‖
  have hk : ‖matrixLeftMultiplication‖ ≤ k := le_rfl
  have hk0 : 0 ≤ k := norm_nonneg matrixLeftMultiplication
  let X := k * T + k * T
  let Y := X + (k * T * T + k * T * T)
  have hX : 0 ≤ X := by unfold X; positivity
  have hXY : X ≤ Y := le_add_of_nonneg_right (by positivity)
  have hY := hX.trans hXY
  let M := T + Y
  have hTM : T ≤ M := le_add_of_nonneg_right hY
  have hYM : Y ≤ M := le_add_of_nonneg_left hT.le
  have hXM := hXY.trans hYM
  refine ⟨M, hT.trans_le hTM, hET.trans hTM, ?_⟩
  intro r s d hr hs hrs I₀ solve rect reset U V W Z A B C D hdata hinit
  obtain ⟨hU, hV, hW, hZ, hcoef⟩ := hdata
  have hd := (mul_nonneg hr hs).trans hrs
  have hpath : ∀ t ∈ I₀, rect P (U t) (V t) (W t) (Z t) :=
    transport r s d hr hs hrs U V W Z A B C D hU hV hW hZ hinit
      (fun t ht => enlarge hr hs hd hLE (hcoef t ht))
  constructor
  · intro t ht
    exact enlarge hr hs hd (hPT.trans hTM) (hpath t ht)
  intro J K R S hreset
  obtain ⟨_hJ, hK, hR, hS, hframe⟩ := hreset
  have h1 : (1 : ℝ) ∈ I₀ := ⟨zero_le_one, le_rfl⟩
  have hA : rect T J K R S := enlarge hr hs hd (hLE.trans hET) hframe
  have hB : rect T (U 1) (V 1) (W 1) (Z 1) :=
    enlarge hr hs hd hPT (hpath 1 h1)
  have hUr := hU.1 1 h1
  have hVr := hV.1 1 h1
  have hWr := hW.1 1 h1
  have hx := mul_le_mul_of_nonneg_right hXM hr
  have hy := mul_le_mul_of_nonneg_right hXM hs
  have hz := mul_le_mul_of_nonneg_right hYM hd
  exact ⟨(edge_product hk hK hUr hA.1 hB.1).trans hx,
    (edge_product hk hS hWr hA.2.1 hB.2.1).trans hx,
    (edge_product hk hR hUr hA.2.2.1 hB.2.2.1).trans hy,
    (edge_product hk hS hVr hA.2.2.2.1 hB.2.2.2.1).trans hy,
    (mixed_product hk hT.le hrs hS hUr hA.2.1 hA.2.2.2.1 hA.2.2.2.2
      hB.1 hB.2.2.1 hB.2.2.2.2).trans hz⟩

theorem one_constant_controls_every_segment_and_the_actual_final_frame_of_a_finite_unitary_transport :
  ∀ (N : ℕ) (L : ℝ), 0 ≤ L → ∃ M : ℝ, 0 < M ∧
    ∀ r s d : ℝ, 0 ≤ r → 0 ≤ s → r*s ≤ d →
      let I₀ := Icc (0 : ℝ) 1
      let solve := fun (U A : ℝ → Matrix2) =>
        (∀ t ∈ I₀, U t ∈ SU2) ∧
        ∀ t ∈ I₀, HasDerivWithinAt U (-(A t * U t)) I₀ t
      let rect := fun (K : ℝ) (P Q R S : Matrix2) =>
        ‖Q - P‖ ≤ K * r ∧ ‖S - R‖ ≤ K * r ∧
        ‖R - P‖ ≤ K * s ∧ ‖S - Q‖ ≤ K * s ∧
        ‖(S - R) - (Q - P)‖ ≤ K * d
      let reset := fun (J K R S : Matrix2) =>
        J ∈ SU2 ∧ K ∈ SU2 ∧ R ∈ SU2 ∧ S ∈ SU2 ∧ rect L J K R S
      ∀ U V W Z A B C D : ℕ → ℝ → Matrix2,
      (∀ j ≤ N, solve (U j) (A j) ∧ solve (V j) (B j) ∧
        solve (W j) (C j) ∧ solve (Z j) (D j) ∧
        ∀ t ∈ I₀, rect L (A j t) (B j t) (C j t) (D j t)) →
      rect L (U 0 0) (V 0 0) (W 0 0) (Z 0 0) →
      (∀ j < N, ∃ J K R S : Matrix2, reset J K R S ∧
        U (j+1) 0 = J * U j 1 ∧ V (j+1) 0 = K * V j 1 ∧
        W (j+1) 0 = R * W j 1 ∧ Z (j+1) 0 = S * Z j 1) →
      (∀ j ≤ N, ∀ t ∈ I₀, rect M (U j t) (V j t) (W j t) (Z j t)) ∧
      ∀ J K R S : Matrix2, reset J K R S →
        rect M (J * U N 1) (K * V N 1) (R * W N 1) (S * Z N 1) := by
  intro N L hL
  induction N with
  | zero =>
    obtain ⟨M, hM, _, step⟩ := segment_and_reset L L hL le_rfl
    refine ⟨M, hM, ?_⟩
    intro r s d hr hs hrs I₀ solve rect reset U V W Z A B C D hdata hinit _hglue
    have result := step r s d hr hs hrs (U 0) (V 0) (W 0) (Z 0)
      (A 0) (B 0) (C 0) (D 0) (hdata 0 le_rfl) hinit
    refine ⟨?_, result.2⟩
    intro j hj
    have hj0 := Nat.eq_zero_of_le_zero hj
    subst j
    exact result.1
  | succ N ih =>
    obtain ⟨P, hP, prev⟩ := ih
    let E := L + P
    have hLE : L ≤ E := le_add_of_nonneg_right hP.le
    have hPE : P ≤ E := le_add_of_nonneg_left hL
    obtain ⟨M, hM, hEM, step⟩ := segment_and_reset L E hL hLE
    refine ⟨M, hM, ?_⟩
    intro r s d hr hs hrs I₀ solve rect reset U V W Z A B C D hdata hinit hglue
    have hd := (mul_nonneg hr hs).trans hrs
    have earlier := prev r s d hr hs hrs U V W Z A B C D
      (fun j hj => hdata j (Nat.le_succ_of_le hj)) hinit
      (fun j hj => hglue j (Nat.lt_succ_of_lt hj))
    obtain ⟨J, K, R, S, hf, hU, hV, hW, hZ⟩ := hglue N (Nat.lt_succ_self N)
    have incoming : rect E (U (N+1) 0) (V (N+1) 0) (W (N+1) 0) (Z (N+1) 0) := by
      rw [hU, hV, hW, hZ]
      exact enlarge hr hs hd hPE (earlier.2 J K R S hf)
    have last := step r s d hr hs hrs
      (U (N+1)) (V (N+1)) (W (N+1)) (Z (N+1))
      (A (N+1)) (B (N+1)) (C (N+1)) (D (N+1))
      (hdata (N+1) le_rfl) incoming
    refine ⟨?_, last.2⟩
    intro j hj t ht
    rcases Nat.eq_or_lt_of_le hj with heq | hlt
    · subst j
      exact last.1 t ht
    · have hjN : j ≤ N := Nat.le_of_lt_succ hlt
      exact enlarge hr hs hd (hPE.trans hEM) (earlier.1 j hjN t ht)

end KnotHolonomy.ProofExecution20261113.OriginalFiniteChangesOfUnitaryFramesPreserveRectangularMixedIncrementsOfTheActualPath
