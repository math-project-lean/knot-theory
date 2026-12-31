import KnotHolonomy.ProofExecution20261113.OriginalAdjointTransportDeterminesTheActualSpecialUnitaryCocycle
import KnotHolonomy.ProofExecution20261113.OriginalSmoothFourDimensionalOverlapTransfersAllActualCompactTests
import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
import KnotHolonomy.ProofExecution20261113.OriginalRelativeCoulombOverlapKeepsItsActualLimit
import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapWindowsShareTheirActualSubsequence
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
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
open scoped BoundedContinuousFunction
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence
open OriginalGoodBallCoulombHasItsSameHolderFields (WholeWeakRow)
private abbrev tripleOperatorGroup : NormedAddCommGroup (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] tripleOperatorGroup
open OriginalSmoothFourDimensionalOverlapTransfersAllActualCompactTests
open OriginalAdjointTransportDeterminesTheActualSpecialUnitaryCocycle
set_option maxHeartbeats 26000000

namespace KnotHolonomy.ProofExecution20261113.OriginalTripleGaugeWindowsKeepTheActualMatrixTransportInTheLimit

open private window_rep_restrict window_ambient_tendsto from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapWindowsShareTheirActualSubsequence

/-- First identify the composed action on the Lie algebra. The factor we
transport is the entire middle quotient, including its inverse. -/
private theorem compose_at_one_frame
    (τ σ κ : V ≃ₗᵢ[ℝ] V)
    (T P Q : Matrix2 →L[ℝ] Matrix2)
    (Ψ Φ Χ : SU2 → SU2)
    (hcomp : ∀ v, τ (σ v) = κ v)
    (hT : ∀ v, T (matrixRead v) = matrixRead (τ v))
    (hΨ : ∀ w : SU2, T (w : Matrix2) = (Ψ w : Matrix2))
    (mT : ∀ M N : Matrix2, T (M * N) = T M * T N)
    (hP : ∀ v, P (matrixRead v) = matrixRead (σ v))
    (hΦ : ∀ w : SU2, P (w : Matrix2) = (Φ w : Matrix2))
    (mP : ∀ M N : Matrix2, P (M * N) = P M * P N)
    (hQ : ∀ v, Q (matrixRead v) = matrixRead (κ v))
    (hΧ : ∀ w : SU2, Q (w : Matrix2) = (Χ w : Matrix2))
    (mQ : ∀ M N : Matrix2, Q (M * N) = Q M * Q N)
    (u v z : SU2) :
    ((u * (Ψ v)⁻¹ : SU2) : Matrix2) *
      T ((v * (Φ z)⁻¹ : SU2) : Matrix2) =
    ((u * (Χ z)⁻¹ : SU2) : Matrix2) := by
  have hread : ∀ a, Q (matrixRead a) = matrixRead (τ (σ a)) := by
    intro a
    calc
      Q (matrixRead a) = matrixRead (κ a) := hQ a
      _ = matrixRead (τ (σ a)) := congrArg matrixRead (hcomp a).symm
  have action :=
    the_same_adjoint_transport_agrees_with_every_actual_frame_and_cancels_on_triple_overlaps
      τ T Ψ hT hΨ mT
  have triple := action.2.2 σ P Q Φ Χ hP hread hΦ hΧ mP mQ
  have cancel : (u * (Ψ v)⁻¹) * Ψ (v * (Φ z)⁻¹) = u * (Χ z)⁻¹ :=
    triple.2 u v z
  rw [hΨ (v * (Φ z)⁻¹)]
  exact congrArg (fun a : SU2 => (a : Matrix2)) cancel

/-- Before passing to representatives we can work with the original
gauge values at x, F x and H x. The coordinate relation is only needed
where the three actions are given. -/
private theorem physical_product_ae
    (O : Set E4) (F G H : E4 → E4)
    (τ σ κ : E4 → V ≃ₗᵢ[ℝ] V)
    (T P Q : E4 → Matrix2 →L[ℝ] Matrix2)
    (Ψ Φ Χ : E4 → SU2 → SU2)
    (U Z W : E4 → SU2) :
    let acts := fun (t : V ≃ₗᵢ[ℝ] V) (A : Matrix2 →L[ℝ] Matrix2) (φ : SU2 → SU2) =>
      (∀ v, A (matrixRead v) = matrixRead (t v)) ∧
      (∀ w : SU2, A (w : Matrix2) = (φ w : Matrix2)) ∧
      ∀ M N : Matrix2, A (M * N) = A M * A N
    (∀ᵐ x ∂(volume : Measure E4).restrict O, G (F x) = H x ∧
      (∀ v, τ x (σ (F x) v) = κ x v) ∧
      acts (τ x) (T x) (Ψ x) ∧ acts (σ (F x)) (P (F x)) (Φ (F x)) ∧
      acts (κ x) (Q x) (Χ x)) →
    ∀ᵐ x ∂(volume : Measure E4).restrict O,
      overlapGaugeValue U (fun a => Ψ a (Z (F a))) x *
        T x (overlapGaugeValue Z (fun b => Φ b (W (G b))) (F x)) =
      overlapGaugeValue U (fun a => Χ a (W (H a))) x := by
  intro acts hacts
  filter_upwards [hacts] with x hx
  obtain ⟨hcoord, hcomp, ht, hp, hq⟩ := hx
  obtain ⟨htRead, htUnit, htMul⟩ := ht
  obtain ⟨hpRead, hpUnit, hpMul⟩ := hp
  obtain ⟨hqRead, hqUnit, hqMul⟩ := hq
  change ((U x * (Ψ x (Z (F x)))⁻¹ : SU2) : Matrix2) *
      T x ((Z (F x) * (Φ (F x) (W (G (F x))))⁻¹ : SU2) : Matrix2) =
    ((U x * (Χ x (W (H x)))⁻¹ : SU2) : Matrix2)
  rw [hcoord]
  exact compose_at_one_frame
    (τ x) (σ (F x)) (κ x)
    (T x) (P (F x)) (Q x)
    (Ψ x) (Φ (F x)) (Χ x)
    hcomp htRead htUnit htMul hpRead hpUnit hpMul hqRead hqUnit hqMul
    (U x) (Z (F x)) (W (H x))

/-- Restrict on the image of the closure first. The exceptional set is
measured in that image, whereas continuity is pulled back by composition. -/
private theorem read_middle_window
    {O K : Set E4} (F : OpenPartialHomeomorph E4 E4)
    (hO : IsOpen O) (hBall : O ⊆ Ball)
    (hsrc : closure O ⊆ F.source)
    (hF : ContDiffOn ℝ ∞ F F.source)
    (hFinv : ContDiffOn ℝ ∞ F.symm F.target)
    (hK : IsCompact K) (himg : F '' closure O ⊆ K)
    {f : E4 → Matrix2} {w : K →ᵇ Matrix2}
    (hw : MatrixRep K f w) :
    (∀ᵐ x ∂(volume : Measure E4).restrict O, onAmbient w (F x) = f (F x)) ∧
    ContinuousOn (fun x => onAmbient w (F x)) O := by
  have restricted := window_rep_restrict hK himg hw
  have hEq : ∀ᵐ y ∂(volume : Measure E4).restrict (F '' closure O),
      onAmbient w y = f y :=
    restricted.1
  have hCont : ContinuousOn (onAmbient w) (F '' closure O) :=
    restricted.2
  have transfer :=
    one_smooth_four_dimensional_overlap_pulls_back_the_actual_null_sets_lp_rows_and_weighted_test_limits
      F O hF hFinv hO hBall hsrc
  have hMaps : MapsTo F O (F '' closure O) := by
    intro x hx
    exact ⟨x, subset_closure hx, rfl⟩
  have hSource : O ⊆ F.source := subset_closure.trans hsrc
  have hBase : ContinuousOn F O := hF.continuousOn.mono hSource
  constructor
  · exact transfer.2.2.2.1 (fun y => onAmbient w y = f y) hEq
  · exact hCont.comp hBase hMaps

/-- Apply the moving linear operator to the continuous representative.
This step uses continuity of T in the operator norm on O. -/
private theorem extend_representative_product
    {O K₁ K₃ : Set E4}
    (T : E4 → Matrix2 →L[ℝ] Matrix2)
    (hO : IsOpen O) (hT : ContinuousOn T O)
    (hK₁ : IsCompact K₁) (hK₃ : IsCompact K₃)
    (h₁ : O ⊆ K₁) (h₃ : O ⊆ K₃)
    {f g h b : E4 → Matrix2}
    {a : K₁ →ᵇ Matrix2} {c : K₃ →ᵇ Matrix2}
    (ha : MatrixRep K₁ f a)
    (hb : ∀ᵐ x ∂(volume : Measure E4).restrict O, b x = g x)
    (hbc : ContinuousOn b O)
    (hc : MatrixRep K₃ h c)
    (hprod : ∀ᵐ x ∂(volume : Measure E4).restrict O,
      f x * T x (g x) = h x) :
    EqOn (fun x => onAmbient a x * T x (b x)) (onAmbient c) O := by
  obtain ⟨hae, hac⟩ := window_rep_restrict hK₁ h₁ ha
  obtain ⟨hce, hcc⟩ := window_rep_restrict hK₃ h₃ hc
  have hTransport : ContinuousOn (fun x => T x (b x)) O :=
    hT.clm_apply hbc
  have hLeft : ContinuousOn (fun x => onAmbient a x * T x (b x)) O :=
    hac.mul hTransport
  have hAgreement :
      (fun x => onAmbient a x * T x (b x)) =ᵐ[(volume : Measure E4).restrict O]
        onAmbient c := by
    filter_upwards [hae, hb, hce, hprod] with x hax hbx hcx heq
    change onAmbient a x * T x (b x) = onAmbient c x
    calc
      onAmbient a x * T x (b x) = f x * T x (g x) := by rw [hax, hbx]
      _ = h x := heq
      _ = onAmbient c x := hcx.symm
  exact Measure.eqOn_open_of_ae_eq hAgreement hO hLeft hcc

/-- At a fixed x the transport no longer varies with the sequence index.
The three evaluations use membership in their own compact windows. -/
private theorem pass_product_at_one_point
    {K₁ K₂ K₃ : Set E4}
    (L₁ : OverlapWindowLimit K₁)
    (L₂ : OverlapWindowLimit K₂)
    (L₃ : OverlapWindowLimit K₃)
    (x y : E4) (A : Matrix2 →L[ℝ] Matrix2)
    (hx₁ : x ∈ K₁) (hy : y ∈ K₂) (hx₃ : x ∈ K₃)
    (h₁ : Tendsto L₁.rep atTop (𝓝 L₁.value))
    (h₂ : Tendsto L₂.rep atTop (𝓝 L₂.value))
    (h₃ : Tendsto L₃.rep atTop (𝓝 L₃.value))
    (heq : ∀ n, onAmbient (L₁.rep n) x * A (onAmbient (L₂.rep n) y) =
      onAmbient (L₃.rep n) x) :
    onAmbient L₁.value x * A (onAmbient L₂.value y) =
      onAmbient L₃.value x := by
  have left :
      Tendsto (fun n => onAmbient (L₁.rep n) x) atTop
        (𝓝 (onAmbient L₁.value x)) :=
    window_ambient_tendsto h₁ hx₁
  have middle :
      Tendsto (fun n => onAmbient (L₂.rep n) y) atTop
        (𝓝 (onAmbient L₂.value y)) :=
    window_ambient_tendsto h₂ hy
  have right :
      Tendsto (fun n => onAmbient (L₃.rep n) x) atTop
        (𝓝 (onAmbient L₃.value x)) :=
    window_ambient_tendsto h₃ hx₃
  have transported :
      Tendsto (fun n => A (onAmbient (L₂.rep n) y)) atTop
        (𝓝 (A (onAmbient L₂.value y))) :=
    (A.continuous.tendsto (onAmbient L₂.value y)).comp middle
  have product :
      Tendsto (fun n => onAmbient (L₁.rep n) x * A (onAmbient (L₂.rep n) y))
        atTop (𝓝 (onAmbient L₁.value x * A (onAmbient L₂.value y))) :=
    left.mul transported
  exact tendsto_nhds_unique_of_forall product right heq

theorem the_three_continuous_matrix_representatives_and_their_limits_keep_the_actual_transported_triple_law :
  ∀ (O K₁ K₂ K₃ : Set E4) (F : OpenPartialHomeomorph E4 E4) (G H : E4 → E4)
    (τ σ κ : E4 → V ≃ₗᵢ[ℝ] V)
    (T P Q : E4 → Matrix2 →L[ℝ] Matrix2) (Ψ Φ Χ : E4 → SU2 → SU2)
    (U Z W : ℕ → E4 → SU2) (D₁ D₂ D₃ : ℕ → Fin 4 → E4 → Matrix2)
    (L₁ : OverlapWindowLimit K₁) (L₂ : OverlapWindowLimit K₂) (L₃ : OverlapWindowLimit K₃),
    let h₁ := fun n => overlapGaugeValue (U n) (fun x => Ψ x (Z n (F x)))
    let h₂ := fun n => overlapGaugeValue (Z n) (fun y => Φ y (W n (G y)))
    let h₃ := fun n => overlapGaugeValue (U n) (fun x => Χ x (W n (H x)))
    let acts := fun (t : V ≃ₗᵢ[ℝ] V) (A : Matrix2 →L[ℝ] Matrix2) (φ : SU2 → SU2) =>
      (∀ v, A (matrixRead v) = matrixRead (t v)) ∧
      (∀ w : SU2, A (w : Matrix2) = (φ w : Matrix2)) ∧
      ∀ M N : Matrix2, A (M * N) = A M * A N
    IsOpen O → O ⊆ Ball → closure O ⊆ F.source →
    ContDiffOn ℝ ∞ F F.source → ContDiffOn ℝ ∞ F.symm F.target →
    IsCompact K₁ → IsCompact K₂ → IsCompact K₃ →
    O ⊆ K₁ → F '' closure O ⊆ K₂ → O ⊆ K₃ →
    ContinuousOn T O →
    (∀ᵐ x ∂(volume : Measure E4).restrict O, G (F x) = H x ∧
      (∀ v, τ x (σ (F x) v) = κ x v) ∧
      acts (τ x) (T x) (Ψ x) ∧ acts (σ (F x)) (P (F x)) (Φ (F x)) ∧
      acts (κ x) (Q x) (Χ x)) →
    OverlapWindowLimitOf h₁ D₁ L₁ → OverlapWindowLimitOf h₂ D₂ L₂ →
    OverlapWindowLimitOf h₃ D₃ L₃ →
      (∀ n x, x ∈ O → onAmbient (L₁.rep n) x * T x (onAmbient (L₂.rep n) (F x)) =
        onAmbient (L₃.rep n) x) ∧
      ∀ x ∈ O, onAmbient L₁.value x * T x (onAmbient L₂.value (F x)) =
        onAmbient L₃.value x := by
  intro O K₁ K₂ K₃ F G H τ σ κ T P Q Ψ Φ Χ U Z W D₁ D₂ D₃ L₁ L₂ L₃
  intro h₁ h₂ h₃ acts
  intro hO hBall hsrc hF hFinv hK₁ hK₂ hK₃ hOK₁ hImg hOK₃ hT hacts
  intro hL₁ hL₂ hL₃
  have hRep₁ : ∀ n, MatrixRep K₁ (h₁ n) (L₁.rep n) :=
    hL₁.1
  have hRep₂ : ∀ n, MatrixRep K₂ (h₂ n) (L₂.rep n) :=
    hL₂.1
  have hRep₃ : ∀ n, MatrixRep K₃ (h₃ n) (L₃.rep n) :=
    hL₃.1
  have hLim₁ : Tendsto L₁.rep atTop (𝓝 L₁.value) := hL₁.2.2.1
  have hLim₂ : Tendsto L₂.rep atTop (𝓝 L₂.value) := hL₂.2.2.1
  have hLim₃ : Tendsto L₃.rep atTop (𝓝 L₃.value) := hL₃.2.2.1
  have physical (n : ℕ) :
      ∀ᵐ x ∂(volume : Measure E4).restrict O,
        h₁ n x * T x (h₂ n (F x)) = h₃ n x :=
    physical_product_ae O F G H τ σ κ T P Q Ψ Φ Χ
      (U n) (Z n) (W n) hacts
  have middle (n : ℕ) :
      (∀ᵐ x ∂(volume : Measure E4).restrict O,
        onAmbient (L₂.rep n) (F x) = h₂ n (F x)) ∧
      ContinuousOn (fun x => onAmbient (L₂.rep n) (F x)) O :=
    read_middle_window F hO hBall hsrc hF hFinv hK₂ hImg (hRep₂ n)
  have representatives :
      ∀ n x, x ∈ O →
        onAmbient (L₁.rep n) x * T x (onAmbient (L₂.rep n) (F x)) =
          onAmbient (L₃.rep n) x := by
    intro n x hx
    obtain ⟨hMiddleEq, hMiddleCont⟩ := middle n
    have onOpen :=
      extend_representative_product T hO hT hK₁ hK₃ hOK₁ hOK₃
        (f := h₁ n) (g := fun a => h₂ n (F a)) (h := h₃ n)
        (b := fun a => onAmbient (L₂.rep n) (F a))
        (hRep₁ n) hMiddleEq hMiddleCont (hRep₃ n) (physical n)
    exact onOpen hx
  refine ⟨representatives, ?_⟩
  intro x hx
  have hx₁ : x ∈ K₁ := hOK₁ hx
  have hx₂ : F x ∈ K₂ := hImg ⟨x, subset_closure hx, rfl⟩
  have hx₃ : x ∈ K₃ := hOK₃ hx
  exact pass_product_at_one_point L₁ L₂ L₃ x (F x) (T x)
    hx₁ hx₂ hx₃
    hLim₁ hLim₂ hLim₃
    (fun n => representatives n x hx)

end KnotHolonomy.ProofExecution20261113.OriginalTripleGaugeWindowsKeepTheActualMatrixTransportInTheLimit
