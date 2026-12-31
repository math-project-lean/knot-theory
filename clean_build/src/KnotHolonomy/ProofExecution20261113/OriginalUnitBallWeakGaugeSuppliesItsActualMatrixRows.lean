import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry
import KnotHolonomy.ProofExecution20261113.OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallBilinearProductsPreserveTheirActualSecondGraph
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallWeakJetsKeepTheirActualLinearReads

noncomputable section
open Set MeasureTheory Matrix
open scoped ENNReal _root_.Topology ContDiff Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallWeakGaugeSuppliesItsActualMatrixRows

open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (E4 μ Jet weakJet)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (Sphere σ)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (actualTraceGraph)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualGaugeRows)
open OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra (actualSpecialUnitaryVelocity)

abbrev V := ASDAdjoint.AdjointModel
abbrev FirstJet := OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace.Jet 3

def ExpectedActualWeakSpecialUnitaryInverse : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (S : Submodule ℝ (Jet Matrix2)), (S : Set (Jet Matrix2)) = {a | weakJet a} →
  ∀ (G : S) (U : E4 → SU2),
    ((fun x : E4 => G.val.1 x) =ᵐ[μ] fun x => (U x : Matrix2)) →
    ∃ Q : S,
      ((fun x : E4 => Q.val.1 x) =ᵐ[μ] fun x => ((U x)⁻¹ : SU2).val) ∧
      (∀ i, ((fun x : E4 => Q.val.2.1 i x) =ᵐ[μ] fun x => star (G.val.2.1 i x)) ∧
        ((fun x : E4 => Q.val.2.1 i x) =ᵐ[μ] fun x =>
          -(((U x)⁻¹ : SU2).val * G.val.2.1 i x * ((U x)⁻¹ : SU2).val))) ∧
      (∀ i j, (fun x : E4 => Q.val.2.2 i j x) =ᵐ[μ] fun x => star (G.val.2.2 i j x)) ∧
      ∀ᵐ x ∂μ, ∀ i, actualSpecialUnitaryVelocity (U x) (G.val.2.1 i x)

def ExpectedActualSameWeakGaugeTransformRows : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (S : Submodule ℝ (Jet Matrix2)), (S : Set (Jet Matrix2)) = {a | weakJet a} →
  ∀ (X : Submodule ℝ FirstJet) (tr : X →L[ℝ] Lp V 3 σ), actualTraceGraph X tr →
  ∀ (G : S) (U : E4 → SU2) (A : Fin 4 → E4 → V),
    ((fun x : E4 => G.val.1 x) =ᵐ[μ] fun x => (U x : Matrix2)) →
    (∀ i, ContDiff ℝ ∞ (A i)) →
    ∃ a : Fin 4 → X,
      ∀ᵐ x ∂μ, actualGaugeRows (U x)
        (fun i => A i x)
        (fun k i => fderiv ℝ (A i) x (S4StereographicMetric.basis k))
        (fun i => G.val.2.1 i x)
        (fun k i => G.val.2.2 i k x)
        (fun i => (a i).val.1 x)
        (fun k i => (a i).val.2 k x)


open Filter
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry
  (Ball L3 weak the_same_bounded_weak_test_is_an_actual_continuous_linear_map
    the_same_actual_second_weak_graph_is_closed_and_complete
    the_same_actual_second_weak_jets_have_symmetric_mixed_rows)
open OriginalUnitBallStrongWeakJetsHaveTheirActualBilinearRows (D smoothCore)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore
  (the_same_unit_ball_second_weak_jets_have_their_actual_critical_core)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (matrixRead transformedValue transformedDerivative)
open OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra
  (firstDet the_actual_su2_matrix_algebra_has_its_real_continuous_maps
    the_actual_adjoint_matrix_read_has_its_skew_trace_projection
    the_same_special_unitary_velocity_has_its_actual_inverse_and_adjoint_rows
    the_same_special_unitary_transformed_matrix_has_its_actual_adjoint_value)
open OriginalUnitBallBilinearProductsPreserveTheirActualSecondGraph
  (ExpectedActualMixedBilinearJetInL3 ExpectedActualBilinearMapOfSecondGraphs)
open OriginalUnitBallWeakJetsKeepTheirActualLinearReads
  (mapL3 mapJet ExpectedActualLinearReadOfWeakRows ExpectedActualConstantWeakSecondJet
    ExpectedActualFixedLinearRangeKeepsWeakRows)

open private memLp_three_of_continuous directional_continuous smooth_directional_ibp from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallStrongWeakJetsHaveTheirActualBilinearRows
open private compact_test_bound from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry

set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

private lemma member_weak {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {S : Submodule ℝ (Jet W)} (hS : (S : Set (Jet W)) = {a | weakJet a}) (a : S) :
    weakJet a.val := by
  have h : a.val ∈ (S : Set (Jet W)) := a.property
  rwa [hS] at h

private lemma of_weak_mem {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {S : Submodule ℝ (Jet W)} (hS : (S : Set (Jet W)) = {a | weakJet a})
    {a : Jet W} (ha : weakJet a) : a ∈ S := by
  change a ∈ (S : Set (Jet W))
  rw [hS]
  exact ha

private lemma D_smooth {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : E4 → W} (hF : ContDiff ℝ ∞ F) (i : Fin 4) : ContDiff ℝ ∞ (D F i) :=
  (hF.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)

private lemma D_linear_read {W : Type*} {Z : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (T : W →L[ℝ] Z)
    {F : E4 → W} (hF : ContDiff ℝ ∞ F) (i : Fin 4) (x : E4) :
    D (T ∘ F) i x = T (D F i x) := by
  change fderiv ℝ (T ∘ F) x (S4StereographicMetric.basis i) = _
  rw [(T.hasFDerivAt.comp x ((hF.differentiable (by simp) x).hasFDerivAt)).fderiv]
  rfl

private lemma weak_of_smooth_reads {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : E4 → W} {f d : L3 W} (hF : ContDiff ℝ ∞ F) (i : Fin 4)
    (hf : (fun x : E4 => f x) =ᵐ[μ] F) (hd : (fun x : E4 => d x) =ᵐ[μ] D F i) :
    weak f d i := by
  intro ψ hψ hc hB
  calc
    _ = ∫ x : E4, ψ x • D F i x ∂μ :=
      integral_congr_ae (hd.mono fun x hx => congrArg (fun z : W => ψ x • z) hx)
    _ = -(∫ x : E4, D ψ i x • F x ∂μ) := smooth_directional_ibp hF hψ hc hB i
    _ = _ := congrArg Neg.neg (integral_congr_ae
      (hf.mono fun x hx => congrArg (fun z : W => D ψ i x • z) hx)).symm

private theorem smooth_matrix_jet {S : Submodule ℝ (Jet Matrix2)}
    (hS : (S : Set (Jet Matrix2)) = {a | weakJet a})
    {F : E4 → Matrix2} (hF : ContDiff ℝ ∞ F) :
    ∃ a : S, (fun x : E4 => a.val.1 x) =ᵐ[μ] F ∧
      ∀ i, (fun x : E4 => a.val.2.1 i x) =ᵐ[μ] D F i := by
  have hf := memLp_three_of_continuous hF.continuous
  have hd (i : Fin 4) := memLp_three_of_continuous (D_smooth hF i).continuous
  have hdd (i j : Fin 4) := memLp_three_of_continuous (D_smooth (D_smooth hF i) j).continuous
  let a : Jet Matrix2 := (hf.toLp F,
    ((fun i => (hd i).toLp (D F i)), fun i j => (hdd i j).toLp (D (D F i) j)))
  have hRead₀ : (fun x : E4 => a.1 x) =ᵐ[μ] F := hf.coeFn_toLp
  have hRead₁ (i : Fin 4) : (fun x : E4 => a.2.1 i x) =ᵐ[μ] D F i := (hd i).coeFn_toLp
  have ha : weakJet a :=
    ⟨fun i => weak_of_smooth_reads hF i hRead₀ (hRead₁ i),
      fun i j => weak_of_smooth_reads (D_smooth hF i) j (hRead₁ i) (hdd i j).coeFn_toLp⟩
  exact ⟨⟨a, of_weak_mem hS ha⟩, hRead₀, hRead₁⟩

private lemma integral_test_sub {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] (ψ : E4 → ℝ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (a b : L3 W) :
    (∫ x : E4, ψ x • (a - b) x ∂μ) =
      (∫ x : E4, ψ x • a x ∂μ) - ∫ x : E4, ψ x • b x ∂μ := by
  obtain ⟨C, _, hPair⟩ := the_same_bounded_weak_test_is_an_actual_continuous_linear_map W
  obtain ⟨M, hM, hBound⟩ := compact_test_bound ψ hψ hc
  obtain ⟨T, hRead, _⟩ := hPair ψ M hψ.aestronglyMeasurable hM
    (Filter.Eventually.of_forall hBound)
  simp_rw [← hRead]
  exact map_sub T a b

private lemma weak_sub_read {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] {a b da db : L3 W} {i : Fin 4}
    (ha : weak a da i) (hb : weak b db i) : weak (a - b) (da - db) i := by
  intro ψ hψ hc hB
  rw [integral_test_sub ψ hψ.continuous hc, integral_test_sub (D ψ i)
    (directional_continuous hψ i) (hc.fderiv_apply ℝ _), ha ψ hψ hc hB, hb ψ hψ hc hB]
  abel

private lemma firstDet_comm (A B : Matrix2) : firstDet A B = firstDet B A := by
  unfold firstDet
  ring

private lemma constant_first_row {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] (hConst : ExpectedActualConstantWeakSecondJet.{0})
    {S : Submodule ℝ (Jet W)} (hS : (S : Set (Jet W)) = {a | weakJet a})
    (a : S) (w : W) (h : (fun x : E4 => a.val.1 x) =ᵐ[μ] fun _ => w) (i : Fin 4) :
    (fun x : E4 => a.val.2.1 i x) =ᵐ[μ] fun _ => 0 := by
  obtain ⟨K, _, _, _, hK⟩ := hConst W S hS
  have hk := hK w
  have ha := hk.2.2 a h
  have hi : a.val.2.1 i = (0 : L3 W) := by rw [ha, hk.2.1]; rfl
  rw [hi]
  exact Lp.coeFn_zero W 3 μ

private theorem inverse_using
    (hBilin : ExpectedActualBilinearMapOfSecondGraphs.{0,0,0})
    (hLinear : ExpectedActualLinearReadOfWeakRows.{0,0})
    (hConst : ExpectedActualConstantWeakSecondJet.{0}) :
    ExpectedActualWeakSpecialUnitaryInverse := by
  intro S hS G U hG
  obtain ⟨mulR, starR, detR, hMul, hStar, hDet, hDiag⟩ :=
    the_actual_su2_matrix_algebra_has_its_real_continuous_maps
  have hWeakG := member_weak hS G
  obtain ⟨hStarRead, _, hStarMap⟩ := hLinear Matrix2 Matrix2 starR
  let Q : S := ⟨mapJet starR G.val, of_weak_mem hS (hStarMap G.val hWeakG)⟩
  have hQ₀ : (fun x : E4 => Q.val.1 x) =ᵐ[μ] fun x => ((U x)⁻¹ : SU2).val := by
    filter_upwards [hStarRead G.val.1, hG] with x hr hg
    exact hr.trans ((hStar _).trans (congrArg star hg))
  have hQ₁ (i : Fin 4) : (fun x : E4 => Q.val.2.1 i x) =ᵐ[μ]
      fun x => star (G.val.2.1 i x) :=
    (hStarRead (G.val.2.1 i)).mono fun _ hx => hx.trans (hStar _)
  have hQ₂ (i j : Fin 4) : (fun x : E4 => Q.val.2.2 i j x) =ᵐ[μ]
      fun x => star (G.val.2.2 i j x) :=
    (hStarRead (G.val.2.2 i j)).mono fun _ hx => hx.trans (hStar _)
  obtain ⟨_, _, hMulGraph⟩ := hBilin Matrix2 Matrix2 Matrix2 S S S hS hS hS
  obtain ⟨m, _, hm⟩ := hMulGraph mulR
  obtain ⟨C, hC, _, _, _, _, _⟩ := the_same_actual_second_weak_graph_is_closed_and_complete ℂ
  obtain ⟨_, _, hDetGraph⟩ := hBilin Matrix2 Matrix2 ℂ S S C hS hS hC
  obtain ⟨d, _, hd⟩ := hDetGraph detR
  have hUnit₀ : (fun x : E4 => (m G Q).val.1 x) =ᵐ[μ] fun _ => (1 : Matrix2) := by
    filter_upwards [(hm G Q).1, hG, hQ₀] with x h hg hq
    calc
      _ = mulR (G.val.1 x) (Q.val.1 x) := h
      _ = G.val.1 x * Q.val.1 x := hMul _ _
      _ = _ := by
        rw [hg, hq]
        change ((U x * (U x)⁻¹ : SU2) : Matrix2) = 1
        rw [mul_inv_cancel]
        rfl
  have hDet₀ : (fun x : E4 => (d G G).val.1 x) =ᵐ[μ] fun _ => (2 : ℂ) := by
    filter_upwards [(hd G G).1, hG] with x h hg
    have hdet : (U x : Matrix2).det = 1 := (U x).property.2
    calc
      _ = detR (G.val.1 x) (G.val.1 x) := h
      _ = 2 * (G.val.1 x).det := hDiag _
      _ = _ := by rw [hg, hdet, mul_one]
  have hVel (i : Fin 4) : ∀ᵐ x ∂μ, actualSpecialUnitaryVelocity (U x) (G.val.2.1 i x) := by
    filter_upwards [hG, hQ₀, hQ₁ i, (hm G Q).2.1 i,
      constant_first_row hConst hS (m G Q) 1 hUnit₀ i,
      (hd G G).2.1 i, constant_first_row hConst hC (d G G) 2 hDet₀ i] with
        x hg hq hq₁ hm₁ hmZero hd₁ hdZero
    constructor
    · have h := (congrArg₂ (· + ·) (hMul (G.val.2.1 i x) (Q.val.1 x))
          (hMul (G.val.1 x) (Q.val.2.1 i x))).symm.trans (hm₁.symm.trans hmZero)
      rw [hg, hq, hq₁] at h
      exact h
    · have h := (congrArg₂ (· + ·) (hDet (G.val.2.1 i x) (G.val.1 x))
          (hDet (G.val.1 x) (G.val.2.1 i x))).symm.trans (hd₁.symm.trans hdZero)
      rw [hg, firstDet_comm (G.val.2.1 i x), ← two_mul] at h
      exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  refine ⟨Q, hQ₀, fun i => ⟨hQ₁ i, ?_⟩, hQ₂, ae_all_iff.2 hVel⟩
  filter_upwards [hQ₁ i, hVel i] with x hq hv
  exact hq.trans (the_same_special_unitary_velocity_has_its_actual_inverse_and_adjoint_rows
    (U x) (G.val.2.1 i x) hv).2.1




private lemma sub_read {W : Type*} [NormedAddCommGroup W] {a b : L3 W} {F G : E4 → W}
    (ha : (fun x : E4 => a x) =ᵐ[μ] F) (hb : (fun x : E4 => b x) =ᵐ[μ] G) :
    (fun x : E4 => (a - b) x) =ᵐ[μ] fun x => F x - G x := by
  filter_upwards [Lp.coeFn_sub a b, ha, hb] with x h hx hy
  simpa only [Pi.sub_apply, hx, hy] using h

private theorem project_first_rows
    (hLinear : ExpectedActualLinearReadOfWeakRows.{0,0})
    (hFixed : ExpectedActualFixedLinearRangeKeepsWeakRows.{0})
    (read : V →L[ℝ] Matrix2) (project : Matrix2 →L[ℝ] V)
    (hRead : ∀ A, read A = matrixRead A)
    {X : Submodule ℝ FirstJet} {tr : X →L[ℝ] Lp V 3 σ} (hX : actualTraceGraph X tr)
    (v : L3 Matrix2) (dv : Fin 4 → L3 Matrix2) (hv : ∀ k, weak v (dv k) k)
    (hFix : (fun x : E4 => (read.comp project) (v x)) =ᵐ[μ] fun x => v x) :
    ∃ a : X, (fun x : E4 => matrixRead (a.val.1 x)) =ᵐ[μ] (fun x => v x) ∧
      ∀ k, (fun x : E4 => matrixRead (a.val.2 k x)) =ᵐ[μ] (fun x => dv k x) := by
  obtain ⟨hMapRead, hMapWeak, _⟩ := hLinear Matrix2 V project
  let a : FirstJet := (mapL3 project v, fun k => mapL3 project (dv k))
  have ha : a ∈ X := by
    change a ∈ (X : Set FirstJet)
    rw [hX.1]
    intro ψ hψ hc hb k
    exact hMapWeak v (dv k) k (hv k) ψ hψ hc hb
  have hdFix (k : Fin 4) :
      (fun x : E4 => (read.comp project) (dv k x)) =ᵐ[μ] fun x => dv k x :=
    (hFixed Matrix2 (read.comp project)).1 v (dv k) k (hv k) hFix
  refine ⟨⟨a, ha⟩, ?_, ?_⟩
  · filter_upwards [hMapRead v, hFix] with x hx hfix
    change matrixRead (mapL3 project v x) = v x
    exact (hRead _).symm.trans ((congrArg read hx).trans hfix)
  · intro k
    filter_upwards [hMapRead (dv k), hdFix k] with x hx hfix
    change matrixRead (mapL3 project (dv k) x) = dv k x
    exact (hRead _).symm.trans ((congrArg read hx).trans hfix)

private theorem transform_using
    (hBilin : ExpectedActualBilinearMapOfSecondGraphs.{0,0,0})
    (hMixed : ExpectedActualMixedBilinearJetInL3.{0,0,0})
    (hLinear : ExpectedActualLinearReadOfWeakRows.{0,0})
    (hFixed : ExpectedActualFixedLinearRangeKeepsWeakRows.{0})
    (hInverse : ExpectedActualWeakSpecialUnitaryInverse) :
    ExpectedActualSameWeakGaugeTransformRows := by
  intro S hS X tr hX G U A hG hA
  obtain ⟨mulR, _, _, hMul, _, _, _⟩ := the_actual_su2_matrix_algebra_has_its_real_continuous_maps
  obtain ⟨read, project, hRead, _, hRetract, _⟩ :=
    the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  obtain ⟨Q, hQ, hQ₁, _, hVel⟩ := hInverse S hS G U hG
  have hWeakG := member_weak hS G
  obtain ⟨_, _, hMulGraph⟩ := hBilin Matrix2 Matrix2 Matrix2 S S S hS hS hS
  obtain ⟨m, _, hm⟩ := hMulGraph mulR
  have hValue (a b : S) : (fun x : E4 => (m a b).val.1 x) =ᵐ[μ]
      fun x => a.val.1 x * b.val.1 x :=
    (hm a b).1.mono fun _ hx => hx.trans (hMul _ _)
  have hFirst (a b : S) (k : Fin 4) : (fun x : E4 => (m a b).val.2.1 k x) =ᵐ[μ]
      fun x => a.val.2.1 k x * b.val.1 x + a.val.1 x * b.val.2.1 k x :=
    ((hm a b).2.1 k).mono fun _ hx => hx.trans (congrArg₂ (· + ·) (hMul _ _) (hMul _ _))
  choose B hB₀ hB₁ using fun i => smooth_matrix_jet hS (read.contDiff.comp (hA i))
  have hA₀ (i : Fin 4) : (fun x : E4 => (B i).val.1 x) =ᵐ[μ] fun x => matrixRead (A i x) :=
    (hB₀ i).mono fun _ hx => hx.trans (hRead _)
  have hA₁ (i k : Fin 4) :
      (fun x : E4 => (B i).val.2.1 k x) =ᵐ[μ] fun x => matrixRead (D (A i) k x) :=
    (hB₁ i k).mono fun x hx => hx.trans ((D_linear_read read (hA i) k x).trans (hRead _))
  let H (i : Fin 4) : S := m (m G (B i)) Q
  have hH₀ (i : Fin 4) : (fun x : E4 => (H i).val.1 x) =ᵐ[μ]
      fun x => (U x : Matrix2) * matrixRead (A i x) * ((U x)⁻¹ : SU2).val := by
    filter_upwards [hValue (m G (B i)) Q, hValue G (B i), hG, hA₀ i, hQ] with x hx hy hg ha hq
    change (m (m G (B i)) Q).val.1 x = _
    rw [hx, hy, hg, ha, hq]
  have hH₁ (i k : Fin 4) : (fun x : E4 => (H i).val.2.1 k x) =ᵐ[μ]
      fun x => (G.val.2.1 k x * matrixRead (A i x) +
          (U x : Matrix2) * matrixRead (D (A i) k x)) * ((U x)⁻¹ : SU2).val +
        ((U x : Matrix2) * matrixRead (A i x)) *
          (-(((U x)⁻¹ : SU2).val * G.val.2.1 k x * ((U x)⁻¹ : SU2).val)) := by
    filter_upwards [hFirst (m G (B i)) Q k, hFirst G (B i) k, hValue G (B i),
      hG, hA₀ i, hA₁ i k, hQ, (hQ₁ k).2] with x hx hy hz hg ha haj hq hdq
    change (m (m G (B i)) Q).val.2.1 k x = _
    rw [hx, hy, hz, hg, ha, haj, hq, hdq]
  obtain ⟨_, _, hCritical⟩ := the_same_unit_ball_second_weak_jets_have_their_actual_critical_core Matrix2
  obtain ⟨_, _, hP₁₂, F, hF, _, _, hDF, hDDF⟩ :=
    hCritical G.val.1 G.val.2.1 G.val.2.2 hWeakG.1 hWeakG.2
  obtain ⟨_, _, hMixedProduct⟩ := hMixed Matrix2 Matrix2 Matrix2
  have hProduct (i : Fin 4) :
      ∃ (v : L3 Matrix2) (dv : Fin 4 → L3 Matrix2),
        ((fun x : E4 => v x) =ᵐ[μ] fun x => G.val.2.1 i x * ((U x)⁻¹ : SU2).val) ∧
        ∀ k, ((fun x : E4 => dv k x) =ᵐ[μ]
          fun x => G.val.2.2 i k x * ((U x)⁻¹ : SU2).val +
            G.val.2.1 i x * (-(((U x)⁻¹ : SU2).val * G.val.2.1 k x * ((U x)⁻¹ : SU2).val))) ∧
          weak v (dv k) k := by
    have hCore : smoothCore (G.val.2.1 i) (G.val.2.2 i) (fun n => D (F n) i) :=
      ⟨fun n => D_smooth (hF n).1 i, (hDF i).1, hDDF i⟩
    obtain ⟨v, dv, hv, hdv, _⟩ := hMixedProduct mulR (G.val.2.1 i) (G.val.2.2 i)
      (fun n => D (F n) i) Q.val hCore (hP₁₂ i).1 (member_weak hS Q)
    refine ⟨v, dv, ?_, fun k => ⟨?_, (hdv k).2⟩⟩
    · filter_upwards [hv, hQ] with x hx hq
      exact hx.trans ((hMul _ _).trans (congrArg (fun z : Matrix2 => G.val.2.1 i x * z) hq))
    · filter_upwards [(hdv k).1, hQ, (hQ₁ k).2] with x hx hq hdq
      calc
        _ = mulR (G.val.2.2 i k x) (Q.val.1 x) +
            mulR (G.val.2.1 i x) (Q.val.2.1 k x) := hx
        _ = G.val.2.2 i k x * Q.val.1 x + G.val.2.1 i x * Q.val.2.1 k x :=
          congrArg₂ (· + ·) (hMul _ _) (hMul _ _)
        _ = _ := by rw [hq, hdq]
  choose P dP hP hdP using hProduct
  let v (i : Fin 4) : L3 Matrix2 := (H i).val.1 - P i
  let dv (i k : Fin 4) : L3 Matrix2 := (H i).val.2.1 k - dP i k
  have hv (i k : Fin 4) : weak (v i) (dv i k) k :=
    weak_sub_read ((member_weak hS (H i)).1 k) ((hdP i k).2)
  have hV (i : Fin 4) : (fun x : E4 => v i x) =ᵐ[μ]
      fun x => transformedValue (U x) (A i x) (G.val.2.1 i x) :=
    sub_read (hH₀ i) (hP i)
  have hDV (i k : Fin 4) : (fun x : E4 => dv i k x) =ᵐ[μ]
      fun x => transformedDerivative (U x) (A i x) (D (A i) k x)
        (G.val.2.1 k x) (G.val.2.1 i x) (G.val.2.2 i k x) :=
    sub_read (hH₁ i k) ((hdP i k).1)
  have hFixedV (i : Fin 4) : (fun x : E4 => (read.comp project) (v i x)) =ᵐ[μ]
      fun x => v i x := by
    filter_upwards [hV i, hVel] with x hx hVelx
    obtain ⟨a, ha, _⟩ := the_same_special_unitary_transformed_matrix_has_its_actual_adjoint_value
      (U x) (A i x) (G.val.2.1 i x) (hVelx i)
    have hval : v i x = read a := hx.trans (ha.symm.trans (hRead a).symm)
    have hr : project (read a) = a := congrArg (fun T : V →L[ℝ] V => T a) hRetract
    change read (project (v i x)) = v i x
    rw [hval, hr]
  choose a ha₀ ha₁ using fun i => project_first_rows hLinear hFixed read project hRead hX
    (v i) (dv i) (hv i) (hFixedV i)
  have hSym := (the_same_actual_second_weak_jets_have_symmetric_mixed_rows Matrix2 G.val hWeakG).2
  refine ⟨a, ?_⟩
  filter_upwards [ae_all_iff.2 (fun k => ae_all_iff.2 (fun i => hSym i k)),
    ae_all_iff.2 (fun i => (ha₀ i).trans (hV i)),
    ae_all_iff.2 (fun k => ae_all_iff.2 (fun i => (ha₁ i k).trans (hDV i k)))] with x hs h0 h1
  exact ⟨hs, h0, h1⟩

-- Published product and linear-read proofs specialize the two constructors above.
theorem the_same_actual_weak_special_unitary_field_has_its_inverse_rows :
    ExpectedActualWeakSpecialUnitaryInverse :=
  inverse_using
    OriginalUnitBallBilinearProductsPreserveTheirActualSecondGraph.the_same_bilinear_product_acts_on_the_actual_second_weak_graph
    OriginalUnitBallWeakJetsKeepTheirActualLinearReads.the_same_actual_linear_read_preserves_the_weak_rows
    OriginalUnitBallWeakJetsKeepTheirActualLinearReads.the_same_actual_constant_field_has_its_zero_second_jet

theorem the_same_actual_weak_gauge_has_its_actual_transformed_rows :
    ExpectedActualSameWeakGaugeTransformRows :=
  transform_using
    OriginalUnitBallBilinearProductsPreserveTheirActualSecondGraph.the_same_bilinear_product_acts_on_the_actual_second_weak_graph
    OriginalUnitBallBilinearProductsPreserveTheirActualSecondGraph.the_same_l12_and_second_graph_have_their_actual_l3_bilinear_product_jet
    OriginalUnitBallWeakJetsKeepTheirActualLinearReads.the_same_actual_linear_read_preserves_the_weak_rows
    OriginalUnitBallWeakJetsKeepTheirActualLinearReads.the_same_actual_fixed_linear_range_keeps_the_weak_rows
    the_same_actual_weak_special_unitary_field_has_its_inverse_rows



end KnotHolonomy.ProofExecution20261113.OriginalUnitBallWeakGaugeSuppliesItsActualMatrixRows
