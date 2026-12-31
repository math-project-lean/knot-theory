import KnotHolonomy.ProofExecution20261113.OriginalEveryInnerPhysicalBallKeepsBothActualStrongColorReadingsAndAllRestrictedJets
import KnotHolonomy.ProofExecution20261113.OriginalEveryPairOfPhysicalConnectionRowsUsesTheSameQuaternionGauge

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Function MeasureTheory
open scoped _root_.Topology ContDiff ENNReal InnerProductSpace BigOperators Classical BoundedContinuousFunction
open KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra (Slots C physicalRestriction
  same_actual_ordered_weak_jets_restrict_to_the_smaller_patch
  same_physical_restriction_has_the_literal_read)
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (Flat OrderedWeakJets)
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts (StrongReadAt)
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (colorRead)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open scoped Matrix Matrix.Norms.Elementwise
set_option maxHeartbeats 180000000
open KnotHolonomy.Analysis.SU2AngularConnection (su2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open scoped MatrixOrder
open OriginalEveryPairOfPhysicalConnectionRowsUsesTheSameQuaternionGauge
open TheOrderedQuaternionEntriesRecoverTheOriginalSpecialUnitaryGroupAndItsLieAlgebra
open private read_on_ball from KnotHolonomy.ProofExecution20261113.OriginalEveryInnerPhysicalBallKeepsBothActualStrongColorReadingsAndAllRestrictedJets

namespace KnotHolonomy.ProofExecution20261113.OriginalOneClosedPhysicalWindowReadsAllItsStrongCoulombRowsInTheSameQuaternionGauge

private theorem regular_volume
    (T : Set E4) (H : E4 → Matrix (Fin 4) (Fin 4) ℝ)
    (hzero : H 0 = 1) (hs : ContDiffOn ℝ ∞ H T)
    (hp : ∀ z ∈ T, (H z).PosDef) :
    let vol := fun z => Real.sqrt (H z).det
    vol 0 = 1 ∧ ContDiffOn ℝ ∞ vol T ∧ ∀ z ∈ T, 0 < vol z := by
  intro vol
  have hdet : ContDiffOn ℝ ∞ (fun z => (H z).det) T := by
    simp_rw [Matrix.det_apply']
    apply ContDiffOn.sum
    intro σ _
    apply ContDiffOn.mul contDiffOn_const
    apply contDiffOn_prod
    intro k _
    exact contDiffOn_pi.mp (contDiffOn_pi.mp hs (σ k)) k
  have hd (z : E4) (hz : z ∈ T) : 0 < (H z).det := (hp z hz).det_pos
  refine ⟨?_, hdet.sqrt (fun z hz => (hd z hz).ne'), ?_⟩
  · change Real.sqrt (H 0).det = 1
    rw [hzero, Matrix.det_one, Real.sqrt_one]
  · exact fun z hz => Real.sqrt_pos.2 (hd z hz)

private theorem read_inside
    (b : OrthonormalBasis (Fin 3) ℝ V)
    (K T : Set E4) (hK : K ⊆ Ball) (hT : IsOpen T) (hTK : T ⊆ K)
    (W : ℕ → Fin 4 → (↥K →ᵇ V)) (w : Fin 4 → (↥K →ᵇ V))
    (hw : ∀ j, Tendsto (fun n => W n j) atTop (𝓝 (w j)))
    (v : ℕ → Slots T)
    (hv : ∀ n, OrderedWeakJets T 3 (v n) ∧
      ∀ᵐ z ∂Flat T, ∀ hz : z ∈ K, v n [] z =
        (WithLp.toLp 2 (fun p : Fin 3 × Fin 4 =>
          colorRead b p.1 (W n p.2 ⟨z,hz⟩)) : C))
    (hc : ∀ l : List (Fin 4), l.length ≤ 3 → CauchySeq (fun n => v n l)) :
    let Z := fun j n (z : E4) => if hz : z ∈ K then W n j ⟨z,hz⟩ else 0
    ∀ x ∈ T, ∀ j, StrongReadAt 3 x (fun n z => matrixRead (Z j n z)) := by
  intro Z x hx
  obtain ⟨R, hR, hRT⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hT.mem_nhds hx)
  let U := Metric.ball x R
  have hUT : U ⊆ T := Metric.ball_subset_closedBall.trans hRT
  have hμ : Flat U ≤ Flat T := Measure.restrict_mono hUT le_rfl
  let D := physicalRestriction T U hUT
  let u : ℕ → Slots U := fun n l => D (v n l)
  have hu (n : ℕ) : OrderedWeakJets U 3 (u n) :=
    same_actual_ordered_weak_jets_restrict_to_the_smaller_patch T U hUT 3
      (v n) (hv n).1
  have hread (n : ℕ) : (fun z => v n [] z) =ᵐ[Flat T] fun z =>
      (WithLp.toLp 2 (fun p : Fin 3 × Fin 4 => colorRead b p.1 (Z p.2 n z)) : C) := by
    filter_upwards [(hv n).2, ae_restrict_mem hT.measurableSet] with z hz hzt
    have hzk := hTK hzt
    simpa only [Z, dite_eq_left hzk] using hz hzk
  have he (n : ℕ) : (fun z => u n [] z) =ᵐ[Flat U] fun z =>
      (WithLp.toLp 2 (fun p : Fin 3 × Fin 4 => colorRead b p.1 (Z p.2 n z)) : C) :=
    (same_physical_restriction_has_the_literal_read T U hUT (v n [])).trans
      (ae_mono hμ (hread n))
  have hcu (l : List (Fin 4)) (hl : l.length ≤ 3) :
      CauchySeq (fun n => u n l) :=
    D.uniformContinuous.comp_cauchySeq (hc l hl)
  exact (read_on_ball b K hK x R hR (hRT.trans hTK) 3 W w hw u hu he hcu).2.1

private theorem inside_continuity
    (K T : Set E4) (h : T ⊆ K) (W : ↥K →ᵇ V) :
    ContinuousOn (fun z => if hz : z ∈ K then W ⟨z,hz⟩ else 0) T := by
  have hc : ContinuousOn (fun z => if hz : z ∈ K then W ⟨z,hz⟩ else 0) K := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have he : K.domRestrict (fun z => if hz : z ∈ K then W ⟨z,hz⟩ else 0) = ⇑W := by
      funext z
      change (if hz : z.val ∈ K then W ⟨z.val,hz⟩ else 0) = W z
      rw [dite_eq_left z.property]
    rw [he]
    exact W.continuous
  exact hc.mono h

private theorem matrix_equation
    (T O K : Set E4) (hTO : T ⊆ O) (hOK : O ⊆ K)
    (u : ℕ → E4 → SU2) (F : ℕ → Fin 4 → E4 → V)
    (W : ℕ → Fin 4 → (↥K →ᵇ V))
    (hu : ∀ n, ContDiffOn ℝ 1 (fun z => (u n z : Matrix2)) O ∧
      ∀ z, ∀ hz : z ∈ O, ∀ j,
        fderiv ℝ (fun y => (u n y : Matrix2)) z (S4StereographicMetric.basis j) =
          (u n z : Matrix2) * matrixRead (F n j z) -
            matrixRead (W n j ⟨z,hOK hz⟩) * (u n z : Matrix2)) :
    let Y := fun n z => (u n z : Matrix2)
    let Z := fun j n (z : E4) => if hz : z ∈ K then W n j ⟨z,hz⟩ else 0
    (∀ n, ContDiffOn ℝ 1 (Y n) T ∧
      ∀ z ∈ T, Y n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
    ∀ n z, z ∈ T → ∀ j,
      fderiv ℝ (Y n) z (EuclideanSpace.single j (1 : ℝ)) +
        matrixRead (Z j n z) * Y n z = Y n z * matrixRead (F n j z) := by
  intro Y Z
  refine ⟨fun n => ⟨(hu n).1.mono hTO, fun z _ => (u n z).property⟩, ?_⟩
  intro n z hz j
  have hzo := hTO hz
  have hzk := hOK hzo
  have he : Z j n z = W n j ⟨z,hzk⟩ := by
    dsimp only [Z]
    rw [dite_eq_left hzk]
  rw [he]
  exact eq_sub_iff_add_eq.mp ((hu n).2 z hzo j)

theorem one_closed_physical_window_reads_all_its_strong_coulomb_rows_in_the_same_quaternion_gauge :
  ∀ (b : OrthonormalBasis (Fin 3) ℝ V) (r : ℝ), 0 < r → r < 1 / 8 →
  let K₀ := Metric.closedBall (0 : E4) (1 / 8 : ℝ)
  let O := Metric.ball (0 : E4) (1 / 8 : ℝ)
  let T := Metric.ball (0 : E4) (r / 4)
  let e := S4StereographicMetric.basis
  let encode := fun Y : Fin 4 → V => (WithLp.toLp 2
    (fun p : Fin 3 × Fin 4 => colorRead b p.1 (Y p.2)) : C)
  ∀ H : E4 → Matrix (Fin 4) (Fin 4) ℝ, H 0 = 1 →
  Metric.closedBall (0 : E4) r ⊆ {z : E4 | ∀ j : Fin 4, z.ofLp j ∈ Ioo (-Real.pi) Real.pi} →
  ContDiffOn ℝ ∞ H (Metric.ball (0 : E4) r) →
  (∀ z ∈ Metric.closedBall (0 : E4) r, (H z).PosDef) →
  ∀ (W : ℕ → Fin 4 → (↥K₀ →ᵇ V)) (w : Fin 4 → (↥K₀ →ᵇ V)),
  ((∀ j, Tendsto (fun n => W n j) atTop (𝓝 (w j))) ∧
    ∃ v : ℕ → Slots T,
      (∀ n, OrderedWeakJets T 3 (v n) ∧
        ∀ᵐ z ∂(Flat T), ∀ hz : z ∈ K₀, v n [] z = encode (fun j => W n j ⟨z,hz⟩)) ∧
      ∀ l : List (Fin 4), l.length ≤ 3 → CauchySeq (fun n => v n l)) →
  ∀ (u₀ : ℕ → E4 → SU2) (F : ℕ → Fin 4 → E4 → V),
  (∀ n j, ContinuousOn (F n j) (Metric.closedBall (0 : E4) (1 / 4 : ℝ))) →
  (∀ n, ContDiffOn ℝ 1 (fun z => (u₀ n z : Matrix2)) O ∧
    ∀ z, ∀ hz : z ∈ O, ∀ j,
      fderiv ℝ (fun y => (u₀ n y : Matrix2)) z (e j) =
        (u₀ n z : Matrix2) * matrixRead (F n j z) -
          matrixRead (W n j ⟨z,Metric.ball_subset_closedBall hz⟩) * (u₀ n z : Matrix2)) →
  let vol := fun z => Real.sqrt (H z).det
  let Z := fun j n (z : E4) => if hz : z ∈ K₀ then W n j ⟨z,hz⟩ else 0
  T ⊆ Ball ∧
  Metric.closedBall (0 : E4) (r / 4) ⊆ {z : E4 | ∀ j : Fin 4, z.ofLp j ∈ Ioo (-Real.pi) Real.pi} ∧
  H 0 = 1 ∧ vol 0 = 1 ∧ ContDiffOn ℝ ∞ H T ∧ ContDiffOn ℝ ∞ vol T ∧
  (∀ z ∈ T, (H z).PosDef ∧ 0 < vol z) ∧
  ∃ (ρ : Quaternion ℝ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] Quaternion ℝ),
    (∀ q : Quaternion ℝ,
      ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
      ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
      ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) ∧
    (∀ A : Matrix2, ψ A =
      (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) ∧
    (∀ q, ψ (ρ q) = q) ∧
    (∀ q r, ρ (q * r) = ρ q * ρ r) ∧
    (∀ q, ρ (star q) = star (ρ q)) ∧
    (∀ q r, (Matrix.trace (star (ρ q) * ρ r)).re = 2 * ⟪q, r⟫_ℝ) ∧
    let Y := fun n z => ψ (u₀ n z : Matrix2)
    let A := fun n j z => ψ (matrixRead (F n j z))
    let C := fun j n z => ψ (matrixRead (Z j n z))
    (∀ j, StrongReadAt 3 0 (C j)) ∧
    (∀ x ∈ T, ∀ j, StrongReadAt 3 x (C j)) ∧
    (∀ n j, ContinuousOn (A n j) T ∧ ContinuousOn (C j n) T ∧
      ∀ z ∈ T, (A n j z).re = 0 ∧ (C j n z).re = 0) ∧
    ∀ n, ContDiffOn ℝ 1 (Y n) T ∧ ∀ z ∈ T,
      ‖Y n z‖ = 1 ∧ ρ (Y n z) = (u₀ n z : Matrix2) ∧
      ∀ j, fderiv ℝ (Y n) z (EuclideanSpace.single j (1 : ℝ)) +
        C j n z * Y n z = Y n z * A n j z ∧
        ρ (C j n z) = matrixRead (Z j n z) := by
  intro b r hr hr8 K₀ O T e encode H hzero hbox hH hp W w hW u₀ F hF hu vol Z
  obtain ⟨hw, v, hv, hc⟩ := hW
  have hsmall : r / 4 ≤ r := by linarith
  have hT : IsOpen T := Metric.isOpen_ball
  have h0 : (0 : E4) ∈ T := Metric.mem_ball_self (by positivity)
  have hTr : T ⊆ Metric.ball (0 : E4) r := Metric.ball_subset_ball hsmall
  have hTO : T ⊆ O := hTr.trans (Metric.ball_subset_ball hr8.le)
  have hTK : T ⊆ K₀ := hTO.trans Metric.ball_subset_closedBall
  have hK : K₀ ⊆ Ball := Metric.closedBall_subset_ball (by norm_num)
  have hball : T ⊆ Ball := hTK.trans hK
  have hQ : T ⊆ Metric.closedBall (0 : E4) (1 / 4 : ℝ) :=
    hTK.trans (Metric.closedBall_subset_closedBall (by norm_num))
  have hHs : ContDiffOn ℝ ∞ H T := hH.mono hTr
  have hpos (z : E4) (hz : z ∈ T) : (H z).PosDef :=
    hp z (Metric.ball_subset_closedBall (hTr hz))
  obtain ⟨hvol, hsvol, hpvol⟩ := regular_volume T H hzero hHs hpos
  refine ⟨hball, (Metric.closedBall_subset_closedBall hsmall).trans hbox,
    hzero, hvol, hHs, hsvol, fun z hz => ⟨hpos z hz, hpvol z hz⟩, ?_⟩
  let Yₘ := fun n z => (u₀ n z : Matrix2)
  let c := fun j n z => matrixRead (Z j n z)
  have hstrong : ∀ z ∈ T, ∀ j, StrongReadAt 3 z (c j) :=
    read_inside b K₀ T hK hT hTK W w hw v hv hc
  obtain ⟨hYₘ, heq⟩ := matrix_equation T O K₀ hTO Metric.ball_subset_closedBall u₀ F W hu
  have hzeroLie : (0 : Matrix2) ∈ su2 := by simp
  obtain ⟨ρ, ψ, hentries, hread, hleft, hmul, hstar, htrace, _, gauge⟩ :=
    every_pair_of_physical_connection_rows_uses_the_same_quaternion_gauge
      0 0 hzeroLie hzeroLie
  obtain ⟨hC, hY⟩ := gauge T Yₘ c F hT hball hYₘ hstrong heq
  obtain ⟨_, _, _, _, _, _, _, hLie, _⟩ :=
    the_ordered_quaternion_entries_are_faithful_multiplicative_and_recover_both_original_matrix_carriers
      ρ ψ hentries hread
  have him (v : V) : (ψ (matrixRead v)).re = 0 :=
    (hLie (matrixRead v) (AdjointModelIdentification.modelMatrix_mem_su2 v)).2
  obtain ⟨L, _, hL, _⟩ :=
    OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra.the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  have hcont (f : E4 → V) (hf : ContinuousOn f T) :
      ContinuousOn (fun z => ψ (matrixRead (f z))) T := by
    have hs : ContinuousOn (fun z => ψ (L (f z))) T :=
      ψ.continuous.comp_continuousOn (L.continuous.comp_continuousOn hf)
    simpa only [hL] using hs
  refine ⟨ρ, ψ, hentries, hread, hleft, hmul, hstar, htrace, ?_⟩
  intro Y A C
  refine ⟨hC 0 h0, hC, ?_, ?_⟩
  · intro n j
    have hZ : ContinuousOn (Z j n) T := inside_continuity K₀ T hTK (W n j)
    exact ⟨hcont (F n j) ((hF n j).mono hQ), hcont (Z j n) hZ,
      fun z _ => ⟨him (F n j z), him (Z j n z)⟩⟩
  · intro n
    refine ⟨(hY n).1, ?_⟩
    intro z hz
    obtain ⟨hnorm, hrep, hrow⟩ := (hY n).2 z hz
    refine ⟨hnorm, hrep, ?_⟩
    intro j
    exact ⟨(hrow j).1, (hrow j).2.2⟩

private theorem checkedExpected :
  ∀ (b : OrthonormalBasis (Fin 3) ℝ V) (r : ℝ), 0 < r → r < 1 / 8 →
  let K₀ := Metric.closedBall (0 : E4) (1 / 8 : ℝ)
  let O := Metric.ball (0 : E4) (1 / 8 : ℝ)
  let T := Metric.ball (0 : E4) (r / 4)
  let e := S4StereographicMetric.basis
  let encode := fun Y : Fin 4 → V => (WithLp.toLp 2
    (fun p : Fin 3 × Fin 4 => colorRead b p.1 (Y p.2)) : C)
  ∀ H : E4 → Matrix (Fin 4) (Fin 4) ℝ, H 0 = 1 →
  Metric.closedBall (0 : E4) r ⊆ {z : E4 | ∀ j : Fin 4, z.ofLp j ∈ Ioo (-Real.pi) Real.pi} →
  ContDiffOn ℝ ∞ H (Metric.ball (0 : E4) r) →
  (∀ z ∈ Metric.closedBall (0 : E4) r, (H z).PosDef) →
  ∀ (W : ℕ → Fin 4 → (↥K₀ →ᵇ V)) (w : Fin 4 → (↥K₀ →ᵇ V)),
  ((∀ j, Tendsto (fun n => W n j) atTop (𝓝 (w j))) ∧
    ∃ v : ℕ → Slots T,
      (∀ n, OrderedWeakJets T 3 (v n) ∧
        ∀ᵐ z ∂(Flat T), ∀ hz : z ∈ K₀, v n [] z = encode (fun j => W n j ⟨z,hz⟩)) ∧
      ∀ l : List (Fin 4), l.length ≤ 3 → CauchySeq (fun n => v n l)) →
  ∀ (u₀ : ℕ → E4 → SU2) (F : ℕ → Fin 4 → E4 → V),
  (∀ n j, ContinuousOn (F n j) (Metric.closedBall (0 : E4) (1 / 4 : ℝ))) →
  (∀ n, ContDiffOn ℝ 1 (fun z => (u₀ n z : Matrix2)) O ∧
    ∀ z, ∀ hz : z ∈ O, ∀ j,
      fderiv ℝ (fun y => (u₀ n y : Matrix2)) z (e j) =
        (u₀ n z : Matrix2) * matrixRead (F n j z) -
          matrixRead (W n j ⟨z,Metric.ball_subset_closedBall hz⟩) * (u₀ n z : Matrix2)) →
  let vol := fun z => Real.sqrt (H z).det
  let Z := fun j n (z : E4) => if hz : z ∈ K₀ then W n j ⟨z,hz⟩ else 0
  T ⊆ Ball ∧
  Metric.closedBall (0 : E4) (r / 4) ⊆ {z : E4 | ∀ j : Fin 4, z.ofLp j ∈ Ioo (-Real.pi) Real.pi} ∧
  H 0 = 1 ∧ vol 0 = 1 ∧ ContDiffOn ℝ ∞ H T ∧ ContDiffOn ℝ ∞ vol T ∧
  (∀ z ∈ T, (H z).PosDef ∧ 0 < vol z) ∧
  ∃ (ρ : Quaternion ℝ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] Quaternion ℝ),
    (∀ q : Quaternion ℝ,
      ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
      ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
      ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) ∧
    (∀ A : Matrix2, ψ A =
      (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) ∧
    (∀ q, ψ (ρ q) = q) ∧
    (∀ q r, ρ (q * r) = ρ q * ρ r) ∧
    (∀ q, ρ (star q) = star (ρ q)) ∧
    (∀ q r, (Matrix.trace (star (ρ q) * ρ r)).re = 2 * ⟪q, r⟫_ℝ) ∧
    let Y := fun n z => ψ (u₀ n z : Matrix2)
    let A := fun n j z => ψ (matrixRead (F n j z))
    let C := fun j n z => ψ (matrixRead (Z j n z))
    (∀ j, StrongReadAt 3 0 (C j)) ∧
    (∀ x ∈ T, ∀ j, StrongReadAt 3 x (C j)) ∧
    (∀ n j, ContinuousOn (A n j) T ∧ ContinuousOn (C j n) T ∧
      ∀ z ∈ T, (A n j z).re = 0 ∧ (C j n z).re = 0) ∧
    ∀ n, ContDiffOn ℝ 1 (Y n) T ∧ ∀ z ∈ T,
      ‖Y n z‖ = 1 ∧ ρ (Y n z) = (u₀ n z : Matrix2) ∧
      ∀ j, fderiv ℝ (Y n) z (EuclideanSpace.single j (1 : ℝ)) +
        C j n z * Y n z = Y n z * A n j z ∧
        ρ (C j n z) = matrixRead (Z j n z) := one_closed_physical_window_reads_all_its_strong_coulomb_rows_in_the_same_quaternion_gauge

end KnotHolonomy.ProofExecution20261113.OriginalOneClosedPhysicalWindowReadsAllItsStrongCoulombRowsInTheSameQuaternionGauge
