import KnotHolonomy.ProofExecution20261113.OriginalUniformlyCloseTransformedCoefficientsGiveTheSameCauchyTransportInTheFullUnitaryFrame
import KnotHolonomy.ProofExecution20261113.OriginalTwoConstantConjugateDirectionsHaveNearbyIncrementsOnTheirActualNonzeroSet

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise BigOperators ENNReal NNReal _root_.Topology
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.ProofExecution20261113
open OriginalBoundaryHolonomyAtomHasItsActualPhysicalMixedL2Hessian
open B2825ActualDiskDirectionMassPhysicalL2
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 6000000
open KnotHolonomy.Dots.Development.FlatCorrespondence
open B2825NativeVolterraTimeMassBounds
open scoped unitInterval
open private actual_su2_norm_le_one from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualAmbientClassDerivative
set_option maxRecDepth 30000
set_option maxHeartbeats 64000000
set_option synthInstance.maxHeartbeats 950000
set_option synthInstance.maxSize 4096
open OriginalUniformlyCloseTransformedCoefficientsGiveTheSameCauchyTransportInTheFullUnitaryFrame
open OriginalTwoConstantConjugateDirectionsHaveNearbyIncrementsOnTheirActualNonzeroSet
open B2822ExplicitDiskSecondRow
open KnotHolonomy.Dots.Development.GaugeGeometry
open OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedSecondVariation
set_option maxHeartbeats 110000000

namespace KnotHolonomy.ProofExecution20261113.OriginalAllConstantLocalTestsUseOneComparisonOfTheActualSolidTorusTransports

private theorem disk_lie (K : Representative) (g : IntrinsicGenerator K)
    (A : SmoothConnection K) (i : Fin g.arity) (z : UnitDisk) (u : I) :
    actualOriginalDiskCurve K g A i z u ∈ su2 := by
  simpa only [actualOriginalDiskCurve, curveCoefficientPath_apply] using
    A.property.1 (g.tori.curve i z.val u.val)
      (realCurveTangent (𝓡 3) (g.tori.curve i z.val) u.val)

private theorem uniform_prefixes (K : Representative) (g : IntrinsicGenerator K)
    (A : ℕ → SmoothConnection K) (G : ℕ → Complement K → SU2)
    (C : ℕ → Fin g.arity → ℂ → ℝ → Matrix2) :
    let γ := g.tori.curve
    let I₀ := Icc (0 : ℝ) 1
    (∀ n i z s, ‖z‖ ≤ 1 → s ∈ I₀ →
      let q := γ i z s
      let v := realCurveTangent (𝓡 3) (γ i z) s
      HasDerivWithinAt (fun t => (G n (γ i z t) : Matrix2))
        ((G n q : Matrix2) * (A n).val q v - C n i z s * (G n q : Matrix2)) I₀ s) →
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ i z s,
      ‖z‖ ≤ 1 → s ∈ I₀ → ‖C m i z s - C n i z s‖ < ε) →
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ∀ (i : Fin g.arity) (z : UnitDisk) (u : I),
      let P := fun k => (G k (γ i z.val u.val) : Matrix2) *
        nonflatMatrixTransport (actualOriginalDiskCurve K g (A k) i z)
          (disk_lie K g (A k) i z) u.val *
        star (G k (γ i z.val 0) : Matrix2)
      ‖P m - P n‖ ≤ ε / 3 := by
  intro γ I₀ hd hc ε hε
  let Y := Fin g.arity × UnitDisk
  let B (k : ℕ) (p : Y) := actualOriginalDiskCurve K g (A k) p.1 p.2
  have hB (k : ℕ) (p : Y) : ∀ u, B k p u ∈ su2 :=
    disk_lie K g (A k) p.1 p.2
  let F (k : ℕ) (p : Y) (s : ℝ) := G k (γ p.1 p.2.val s)
  let D (k : ℕ) (p : Y) := C k p.1 p.2.val
  have hF (k : ℕ) (p : Y) (s : ℝ) (hs : s ∈ I₀) :
      HasDerivWithinAt (fun r => (F k p r : Matrix2))
        ((F k p s : Matrix2) * matrixTimeExtend (B k p) s -
          D k p s * (F k p s : Matrix2)) I₀ s := by
    have he : matrixTimeExtend (B k p) s =
        (A k).val (γ p.1 p.2.val s)
          (realCurveTangent (𝓡 3) (γ p.1 p.2.val) s) := by
      exact (matrixTimeExtend_coe (B k p) (⟨s,hs⟩ : I)).trans (by
        simp only [B, actualOriginalDiskCurve, curveCoefficientPath_apply, γ])
    rw [he]
    exact hd k p.1 p.2.val s p.2.property hs
  obtain ⟨L, hL, hprefix, _⟩ :=
    the_actual_gauge_corrected_transports_are_uniformly_cauchy_along_the_whole_interval_with_the_same_endpoints
      Y B hB F D hF
  let δ := (ε / 3) / L
  have hδ : 0 < δ := div_pos (by positivity) hL
  obtain ⟨N,hN⟩ := hc δ hδ
  refine ⟨N, ?_⟩
  intro m hm n hn i z u P
  have hsmall (s : ℝ) (hs : s ∈ I₀) :
      ‖D m (i,z) s - D n (i,z) s‖ ≤ δ :=
    (hN m hm n hn i z.val s z.property hs).le
  have hp := hprefix m n (i,z) δ hδ.le hsmall u.val u.property
  exact hp.trans (show L * δ ≤ ε / 3 by
    rw [show L * δ = ε / 3 from mul_div_cancel₀ _ hL.ne'])

private theorem replace_gauge (L M a : SU2) (U : Matrix2) (hU : U ∈ SU2)
    (ε : ℝ) (h : ‖(L : Matrix2) - (M : Matrix2)‖ ≤ ε / 12) :
    ‖(L : Matrix2) * U * star (a : Matrix2) -
      (M : Matrix2) * U * star (a : Matrix2)‖ ≤ ε / 3 := by
  have hmul (A B : Matrix2) : ‖A * B‖ ≤ 2 * ‖A‖ * ‖B‖ := by
    have entry (T : Matrix2) (i j : Fin 2) : ‖T i j‖ ≤ ‖T‖ :=
      (Matrix.norm_le_iff (norm_nonneg T)).mp le_rfl i j
    apply (Matrix.norm_le_iff (show 0 ≤ (2 : ℝ) * ‖A‖ * ‖B‖ from by positivity)).2
    intro i j
    have term (k : Fin 2) : ‖A i k * B k j‖ ≤ ‖A‖ * ‖B‖ := by
      rw [norm_mul]
      exact mul_le_mul (entry A i k) (entry B k j) (norm_nonneg _) (norm_nonneg _)
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    calc
      _ ≤ ‖A i 0 * B 0 j‖ + ‖A i 1 * B 1 j‖ := norm_add_le _ _
      _ ≤ ‖A‖ * ‖B‖ + ‖A‖ * ‖B‖ := add_le_add (term 0) (term 1)
      _ = _ := by ring
  have hright (A : Matrix2) (B : SU2) : ‖A * (B : Matrix2)‖ ≤ 2 * ‖A‖ := by
    calc
      _ ≤ 2 * ‖A‖ * ‖(B : Matrix2)‖ := hmul _ _
      _ ≤ 2 * ‖A‖ * 1 :=
        mul_le_mul_of_nonneg_left (actual_su2_norm_le_one B) (by positivity)
      _ = _ := mul_one _
  let T := (L : Matrix2) - (M : Matrix2)
  rw [← sub_mul, ← sub_mul]
  calc
    _ ≤ 2 * ‖T * U‖ := hright (T * U) a⁻¹
    _ ≤ 2 * (2 * ‖T‖) :=
      mul_le_mul_of_nonneg_left (hright T ⟨U,hU⟩) (by norm_num)
    _ ≤ ε / 3 := by unfold T; linarith only [h]

private theorem conjugate_shift (K : Representative) (g : IntrinsicGenerator K)
    (A D W : SmoothConnection K) (L : SU2)
    (hD : ∀ x u, D.val x u = star (L : Matrix2) * W.val x u * (L : Matrix2))
    (i : Fin g.arity) (z : UnitDisk) (t : ℝ) (u : I) :
    actualOriginalDiskCurve K g (affineLine A D t) i z u =
      actualOriginalDiskCurve K g A i z u + t •
        (star (L : Matrix2) * actualOriginalDiskCurve K g W i z u * (L : Matrix2)) := by
  have hline (p : Complement K) (v : TangentSpace (𝓡 3) p) :
      (affineLine A D t).val p v = A.val p v + t • D.val p v := by
    change affineTangentForm (𝓡 3) A.val (fun _ : Fin 1 => D.val) (fun _ => t) p v = _
    simp only [affineTangentForm_apply, Fin.sum_univ_one]
  simp only [actualOriginalDiskCurve, curveCoefficientPath_apply, hline, hD]

theorem uniformly_cauchy_gauge_coefficients_control_all_actual_test_increments_in_a_neighborhood :
  ∀ (K : Representative) (g : IntrinsicGenerator K),
    let moved := fun (a : SU2) (H : Fin g.arity → SU2) i => a * H i * a⁻¹
    let diff := fun (U V : Fin g.arity → SU2) i => (U i)⁻¹ * V i
    ∀ (A : ℕ → SmoothConnection K) (y : Complement K) (G : ℕ → Complement K → SU2)
      (C : ℕ → Fin g.arity → ℂ → ℝ → Matrix2),
      let γ := g.tori.curve
      let I₀ := Icc (0 : ℝ) 1
      (∀ n, ContinuousAt (fun p => (G n p : Matrix2)) y) →
      (∀ n i z s, ‖z‖ ≤ 1 → s ∈ I₀ →
        let q := γ i z s
        let v := realCurveTangent (𝓡 3) (γ i z) s
        HasDerivWithinAt (fun t => (G n (γ i z t) : Matrix2))
          ((G n q : Matrix2) * (A n).val q v - C n i z s * (G n q : Matrix2)) I₀ s) →
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ i z s,
        ‖z‖ ≤ 1 → s ∈ I₀ → ‖C m i z s - C n i z s‖ < ε) →
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
        ∃ O ∈ 𝓝 y, ∀ W D D₀ : SmoothConnection K,
          (∀ x ∉ O, ∀ u : TangentSpace (𝓡 3) x, W.val x u = 0) →
          (∀ x u, D.val x u = star (G m y : Matrix2) * W.val x u * (G m y : Matrix2)) →
          (∀ x u, D₀.val x u = star (G n y : Matrix2) * W.val x u * (G n y : Matrix2)) →
          ∀ (t : ℝ) (z : ℂ) (hz : ‖z‖ ≤ 1), ∃ a b : SU2,
          let H := intrinsicHolonomyTuple g (A m) z hz
          let J := intrinsicHolonomyTuple g (affineLine (A m) D t) z hz
          let H₀ := intrinsicHolonomyTuple g (A n) z hz
          let J₀ := intrinsicHolonomyTuple g (affineLine (A n) D₀ t) z hz
          let Y := 64 * |t| * (∑ i : Fin g.arity, sameOriginalDiskTimeMass K g W i z)
          let U := moved a H
          let U₀ := moved b H₀
          let R := diff U (moved a J)
          let R₀ := diff U₀ (moved b J₀)
          (∀ i, ‖(U i : Matrix2) - (U₀ i : Matrix2)‖ ≤ ε) ∧
          (∀ i, ‖(R i : Matrix2) - 1‖ ≤ Y) ∧
          (∀ i, ‖(R i : Matrix2) - (R₀ i : Matrix2)‖ ≤ ε * Y) := by
  intro K g moved diff A y G C γ I₀ hcont hd hc ε hε
  obtain ⟨N,hN⟩ := uniform_prefixes K g A G C hd hc ε hε
  refine ⟨N, ?_⟩
  intro m hm n hn
  let S (k : ℕ) := {x | ‖(G k y : Matrix2) - (G k x : Matrix2)‖ ≤ ε / 12}
  have hS (k : ℕ) : S k ∈ 𝓝 y := by
    have hb : Metric.ball (G k y : Matrix2) (ε / 12) ∈ 𝓝 (G k y : Matrix2) :=
      Metric.ball_mem_nhds _ (by positivity)
    apply mem_of_superset ((hcont k).preimage_mem_nhds hb)
    intro x hx
    change dist (G k x : Matrix2) (G k y : Matrix2) < ε / 12 at hx
    rw [dist_comm, dist_eq_norm] at hx
    exact hx.le
  refine ⟨S m ∩ S n, inter_mem (hS m) (hS n), ?_⟩
  intro W D D₀ hW hD hD₀ t z hz
  let Z : UnitDisk := ⟨z,hz⟩
  let i₀ : Fin g.arity := ⟨0,g.arity_pos⟩
  let base := γ i₀ z 0
  let a := G m base
  let b := G n base
  refine ⟨a,b,?_⟩
  intro H J H₀ J₀ Y U U₀ R R₀
  let Q (B : SmoothConnection K) (i : Fin g.arity) := actualOriginalDiskCurve K g B i Z
  have hQ (B : SmoothConnection K) (i : Fin g.arity) : ∀ u, Q B i u ∈ su2 :=
    disk_lie K g B i Z
  let T (k : ℕ) (i : Fin g.arity) (u : I) :=
    nonflatMatrixTransport (Q (A k) i) (hQ (A k) i) u.val
  have hT (k : ℕ) (i : Fin g.arity) (u : I) : T k i u ∈ SU2 :=
    nonflatMatrixTransport_mem_SU2 _ _ u.property
  have hbase (i : Fin g.arity) : γ i z 0 = base :=
    g.tori.common_base_arc i i₀ 0 z (by simpa only [abs_zero] using g.tori.eta_pos) hz
  have hloop (i : Fin g.arity) : γ i z 1 = base := by
    refine Eq.trans ?_ (hbase i)
    simpa only [γ, IntrinsicTori.curve, zero_add] using g.tori.periodic i 0 z hz
  have hp (i : Fin g.arity) (u : I) :
      ‖(G m (γ i z u.val) : Matrix2) * T m i u * star (a : Matrix2) -
        (G n (γ i z u.val) : Matrix2) * T n i u * star (b : Matrix2)‖ ≤ ε / 3 := by
    have hh := hN m hm n hn i Z u
    change ‖(G m (γ i z u.val) : Matrix2) * T m i u * star (G m (γ i z 0) : Matrix2) -
        (G n (γ i z u.val) : Matrix2) * T n i u * star (G n (γ i z 0) : Matrix2)‖ ≤ ε / 3 at hh
    rw [hbase i] at hh
    exact hh
  refine ⟨?_,?_⟩
  · intro i
    have hh := hp i 1
    change ‖(G m (γ i z 1) : Matrix2) * T m i 1 * star (a : Matrix2) -
        (G n (γ i z 1) : Matrix2) * T n i 1 * star (b : Matrix2)‖ ≤ ε / 3 at hh
    rw [hloop i] at hh
    exact hh.trans (by linarith only [hε] : ε / 3 ≤ ε)
  have htest (i : Fin g.arity) (u : I) (hu : Q W i u ≠ 0) :
      ‖(G m y : Matrix2) * T m i u * star (a : Matrix2) -
        (G n y : Matrix2) * T n i u * star (b : Matrix2)‖ ≤ ε := by
    let x := γ i z u.val
    have hx : x ∈ S m ∩ S n := by
      by_contra hnz
      apply hu
      simpa only [Q, actualOriginalDiskCurve, curveCoefficientPath_apply, Z, x, γ] using
        hW x hnz (realCurveTangent (𝓡 3) (γ i z) u.val)
    let F (p : Complement K) := (G m p : Matrix2) * T m i u * star (a : Matrix2)
    let E (p : Complement K) := (G n p : Matrix2) * T n i u * star (b : Matrix2)
    have h₁ : ‖F y - F x‖ ≤ ε / 3 :=
      replace_gauge _ _ a _ (hT m i u) ε hx.1
    have h₂ : ‖E x - E y‖ ≤ ε / 3 := by
      rw [norm_sub_rev]
      exact replace_gauge _ _ b _ (hT n i u) ε hx.2
    have h₃ : ‖F x - E x‖ ≤ ε / 3 := hp i u
    have htri (a b c : Matrix2) : ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
      simpa only [dist_eq_norm] using dist_triangle a b c
    calc
      ‖F y - E y‖ ≤ ‖F y - F x‖ + ‖F x - E y‖ := htri _ _ _
      _ ≤ ε / 3 + (‖F x - E x‖ + ‖E x - E y‖) :=
        add_le_add h₁ (htri _ _ _)
      _ ≤ ε := by linarith only [h₂, h₃]
  have hmass (i : Fin g.arity) :
      0 ≤ sameOriginalDiskTimeMass K g W i z := by
    rw [sameOriginalDiskTimeMass, dite_eq_left hz]
    exact actualTimeCoefficientMass_nonnegative _
  have hinc (i : Fin g.arity) :
      ‖(R i : Matrix2) - 1‖ ≤ Y ∧ ‖(R i : Matrix2) - (R₀ i : Matrix2)‖ ≤ ε * Y := by
    have hsingle : actualTimeCoefficientMass (matrixMultiplicationPath (Q W i)) ≤
        ∑ j : Fin g.arity, sameOriginalDiskTimeMass K g W j z := by
      have hs : sameOriginalDiskTimeMass K g W i z ≤
          ∑ j : Fin g.arity, sameOriginalDiskTimeMass K g W j z :=
        Finset.single_le_sum (fun j _ => hmass j) (Finset.mem_univ i)
      rw [sameOriginalDiskTimeMass, dite_eq_left hz] at hs
      exact hs
    have hy : 64 * |t| * actualTimeCoefficientMass (matrixMultiplicationPath (Q W i)) ≤ Y :=
      mul_le_mul_of_nonneg_left hsingle (by positivity)
    obtain ⟨h₁,h₂⟩ :=
      closeness_only_where_the_test_is_nonzero_controls_both_true_transport_increments
        (Q (A m) i) (Q (affineLine (A m) D t) i)
        (Q (A n) i) (Q (affineLine (A n) D₀ t) i) (Q W i)
        (hQ _ i) (hQ _ i) (hQ _ i) (hQ _ i) a b
        (G m y) (G n y) t ε hε.le
        (conjugate_shift K g (A m) D W _ hD i Z t)
        (conjugate_shift K g (A n) D₀ W _ hD₀ i Z t)
        (htest i)
    exact ⟨h₁.trans hy, h₂.trans (mul_le_mul_of_nonneg_left hy hε.le)⟩
  exact ⟨fun i => (hinc i).1, fun i => (hinc i).2⟩

end KnotHolonomy.ProofExecution20261113.OriginalAllConstantLocalTestsUseOneComparisonOfTheActualSolidTorusTransports
