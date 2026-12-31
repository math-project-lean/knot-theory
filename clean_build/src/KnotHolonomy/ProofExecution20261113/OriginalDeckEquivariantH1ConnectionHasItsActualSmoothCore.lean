import KnotHolonomy.ProofExecution20261113.OriginalOrthogonalPullbackKeepsItsActualWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace
import KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualCriticalValues
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallQuadraticCurvatureHasItsActualCriticalProducts
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 220000

namespace KnotHolonomy.ProofExecution20261113.OriginalDeckEquivariantH1ConnectionHasItsActualSmoothCore

universe u

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V ClosedBall Sphere μ σ)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph smoothRead)
open OriginalOrthogonalPullbackKeepsItsActualWeakJets (rotationEntry)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd curvatureRow)
open OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy (originalCurvature)

def ExpectedActualDeckEquivariantH1ConnectionHasSmoothCoreAndCurvatureLimit : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (Γ : Type u) [Group Γ] [Fintype Γ]
    (O : Γ → E4 ≃ₗᵢ[ℝ] E4) (τ : Γ → SU2),
    (∀ (γ δ : Γ) x, O (γ * δ) x = O γ (O δ x)) →
    (∀ (γ δ : Γ) v, actualAd (τ (γ * δ))⁻¹ v =
      actualAd (τ δ)⁻¹ (actualAd (τ γ)⁻¹ v)) →
    ∀ (X : Submodule ℝ (Jet 2)) (tr : X →L[ℝ] Lp V 2 σ),
      actualTraceGraph X tr →
      ∀ a : Fin 4 → X,
        (∀ (γ : Γ) i, (fun x : E4 => (a i).val.1 x) =ᵐ[μ] fun x =>
          ∑ j : Fin 4, rotationEntry (O γ) j i • actualAd (τ γ)⁻¹ ((a j).val.1 (O γ x))) →
        ∃ (A : ℕ → Fin 4 → E4 → V) (aₙ : ℕ → Fin 4 → X)
          (q : Fin 4 → Lp V 4 μ) (qₙ : ℕ → Fin 4 → Lp V 4 μ)
          (F : Fin 4 → Fin 4 → Lp V 2 μ) (Fₙ : ℕ → Fin 4 → Fin 4 → Lp V 2 μ),
          (∀ m i, ContDiff ℝ ∞ (A m i) ∧ HasCompactSupport (A m i) ∧
            smoothRead (aₙ m i).val (A m i)) ∧
          (∀ (m : ℕ) (γ : Γ) x i, A m i x =
            ∑ j : Fin 4, rotationEntry (O γ) j i • actualAd (τ γ)⁻¹ (A m j (O γ x))) ∧
          Tendsto aₙ atTop (nhds a) ∧
          (∀ i, (fun x : E4 => q i x) =ᵐ[μ] fun x => (a i).val.1 x) ∧
          (∀ m i, (fun x : E4 => qₙ m i x) =ᵐ[μ] A m i) ∧
          Tendsto qₙ atTop (nhds q) ∧
          (∀ i j, (fun x : E4 => F i j x) =ᵐ[μ] fun x =>
            curvatureRow (fun k => (a k).val.1 x) (fun l k => (a k).val.2 l x) i j) ∧
          (∀ m i j, (fun x : E4 => Fₙ m i j x) =ᵐ[μ] originalCurvature (A m) i j) ∧
          Tendsto Fₙ atTop (nhds F)

open Function
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (Ball)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (weakJet)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (TestDerivative)
open OriginalCompactGaugeLimitKeepsItsActualDeckAction
  (the_actual_orthogonal_unit_ball_preserves_its_restricted_volume)
open private ball_preimage basis_rotation inverse_test_chain rotateRows rotateRows_apply from
  KnotHolonomy.ProofExecution20261113.OriginalOrthogonalPullbackKeepsItsActualWeakJets
open private test_derivative_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry
open private compact_smooth_jet_mem from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallNormalZeroGraphHasItsActualSmoothCore

set_option Elab.async false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : IsFiniteMeasure μ := by
  apply isFiniteMeasure_restrict.mpr
  exact ne_of_lt ((measure_mono Metric.ball_subset_closedBall).trans_lt
    ((isCompact_closedBall (0 : E4) 1).measure_lt_top (μ := volume)))

private abbrev Orthogonal := E4 ≃ₗᵢ[ℝ] E4
private abbrev L₂ (W : Type*) [NormedAddCommGroup W] := Lp W 2 μ
private abbrev First (W : Type*) [NormedAddCommGroup W] := L₂ W × (Fin 4 → L₂ W)

section Pullback
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem testIntegrable {ψ : E4 → ℝ} (hψ : Continuous ψ) (f : L₂ W) :
    Integrable (fun x : E4 => ψ x • f x) μ := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E4) 1).exists_bound_of_continuousOn hψ.continuousOn
  apply ((Lp.memLp f).integrable (by norm_num)).bdd_smul M hψ.aestronglyMeasurable
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  exact hM x (Metric.ball_subset_closedBall hx)

private def pairTest (ψ : E4 → ℝ) (hψ : Continuous ψ) : L₂ W →ₗ[ℝ] W where
  toFun f := ∫ x : E4, ψ x • f x ∂μ
  map_add' f g := by
    change (∫ x : E4, ψ x • (f + g) x ∂μ) =
      (∫ x : E4, ψ x • f x ∂μ) + ∫ x : E4, ψ x • g x ∂μ
    rw [← integral_add (testIntegrable hψ f) (testIntegrable hψ g)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add f g] with x hx
    rw [show (f + g) x = f x + g x from hx, smul_add]
  map_smul' r f := by
    change (∫ x : E4, ψ x • (r • f) x ∂μ) = r • ∫ x : E4, ψ x • f x ∂μ
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul r f] with x hx
    change ψ x • (r • f) x = r • (ψ x • f x)
    rw [show (r • f) x = r • f x from hx, smul_comm]

private theorem pairTest_apply (ψ : E4 → ℝ) (hψ : Continuous ψ) (f : L₂ W) :
    pairTest ψ hψ f = ∫ x : E4, ψ x • f x ∂μ := rfl

private theorem weight_read {ι : Type*} [Fintype ι] (c : ι → ℝ)
    (f : ι → L₂ W) (F : ι → E4 → W) (h : ∀ i, (fun x : E4 => f i x) =ᵐ[μ] F i) :
    (fun x : E4 => (∑ i, c i • f i) x) =ᵐ[μ] fun x => ∑ i, c i • F i x := by
  have hTerms : ∀ᵐ x ∂μ, ∀ i, (c i • f i) x = c i • F i x :=
    eventually_all.2 (fun i => (Lp.coeFn_smul (c i) (f i)).trans
      ((h i).mono (fun _ hx => congrArg (fun v : W => c i • v) hx)))
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => c i • f i), hTerms] with x hs ht
  rw [Finset.sum_apply] at hs
  exact hs.trans (Finset.sum_congr rfl (fun i _ => ht i))

private def pullSlot (R : Orthogonal) (C : W →L[ℝ] W) : L₂ W →L[ℝ] L₂ W :=
  (Lp.compMeasurePreservingₗᵢ ℝ (fun x : E4 => R x)
    (the_actual_orthogonal_unit_ball_preserves_its_restricted_volume R)).toContinuousLinearMap.comp
      (C.compLpL 2 μ)

private theorem pullSlot_read (R : Orthogonal) (C : W →L[ℝ] W) (f : L₂ W) :
    (fun x : E4 => pullSlot R C f x) =ᵐ[μ] fun x => C (f (R x)) := by
  have hR := the_actual_orthogonal_unit_ball_preserves_its_restricted_volume R
  exact (Lp.coeFn_compMeasurePreserving (C.compLpL 2 μ f) hR).trans
    (hR.quasiMeasurePreserving.ae_eq_comp (C.coeFn_compLpL f))

private theorem pullSlot_integral [CompleteSpace W] (R : Orthogonal) (C : W →L[ℝ] W)
    (ψ : E4 → ℝ) (hψ : Continuous ψ) (f : L₂ W) :
    (∫ x : E4, ψ x • pullSlot R C f x ∂μ) =
      C (∫ x : E4, ψ (R.symm x) • f x ∂μ) := by
  let H (y : E4) : W := ψ (R.symm y) • f y
  calc
    _ = ∫ x : E4, C (H (R x)) ∂μ := by
      apply integral_congr_ae
      filter_upwards [pullSlot_read R C f] with x hx
      simp only [H, R.symm_apply_apply, map_smul, hx]
    _ = ∫ y : E4, C (H y) ∂μ :=
      (the_actual_orthogonal_unit_ball_preserves_its_restricted_volume R).integral_comp
        R.toHomeomorph.measurableEmbedding (fun y => C (H y))
    _ = _ := C.integral_comp_comm (testIntegrable (hψ.comp R.symm.continuous) f)

private theorem rotated_test_integral (R : Orthogonal) {ψ : E4 → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (f : L₂ W) (i : Fin 4) :
    (∫ x : E4, TestDerivative ψ i (R.symm x) • f x ∂μ) =
      ∑ j : Fin 4, rotationEntry R j i • ∫ x : E4, TestDerivative (ψ ∘ R.symm) j x • f x ∂μ := by
  let φ := ψ ∘ R.symm
  have hφ : ContDiff ℝ ∞ φ := hψ.comp R.symm.toContinuousLinearEquiv.contDiff
  calc
    _ = ∫ x : E4, ∑ j : Fin 4, rotationEntry R j i • (TestDerivative φ j x • f x) ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun x => by
        simp only [inverse_test_chain R hψ i x, Finset.sum_smul, smul_smul, φ])
    _ = ∑ j : Fin 4, ∫ x : E4, rotationEntry R j i • (TestDerivative φ j x • f x) ∂μ := by
      apply integral_finsetSum
      intro j _
      exact (testIntegrable (test_derivative_smooth hφ j).continuous f).smul _
    _ = _ := by simp only [integral_smul, φ]

private def pullJet (R : Orthogonal) (C : W →L[ℝ] W) : First W →L[ℝ] First W :=
  (pullSlot R C).prodMap (rotateRows R (pullSlot R C))

end Pullback

private theorem pullJet_weak (R : Orthogonal) (C : V →L[ℝ] V) {a : Jet 2}
    (ha : weakJet a) : weakJet (pullJet R C a) := by
  intro ψ hψ hK hB i
  let φ := ψ ∘ R.symm
  have hφ : ContDiff ℝ ∞ φ := hψ.comp R.symm.toContinuousLinearEquiv.contDiff
  have hKφ : HasCompactSupport φ := hK.comp_homeomorph R.symm.toHomeomorph
  have hBφ : tsupport φ ⊆ Ball := by
    change tsupport (ψ ∘ R.symm.toHomeomorph) ⊆ Ball
    rw [tsupport_comp_eq_preimage]
    exact (preimage_mono hB).trans_eq (ball_preimage R.symm)
  change (∫ x : E4, ψ x • (rotateRows R (pullSlot R C) a.2 i) x ∂μ) =
    -(∫ x : E4, TestDerivative ψ i x • pullSlot R C a.1 x ∂μ)
  rw [rotateRows_apply, ← pairTest_apply ψ hψ.continuous, map_sum]
  simp only [map_smul, pairTest_apply]
  calc
    _ = ∑ j : Fin 4, rotationEntry R j i • C (∫ x : E4, φ x • a.2 j x ∂μ) := by
      exact Finset.sum_congr rfl (fun j _ => congrArg
        (fun v : V => rotationEntry R j i • v) (pullSlot_integral R C ψ hψ.continuous (a.2 j)))
    _ = -(C (∑ j : Fin 4, rotationEntry R j i •
        ∫ x : E4, TestDerivative φ j x • a.1 x ∂μ)) := by
      simp only [fun j => ha φ hφ hKφ hBφ j, map_sum, map_smul, map_neg, smul_neg,
        Finset.sum_neg_distrib]
    _ = _ := by
      rw [← rotated_test_integral R hψ a.1 i,
        pullSlot_integral R C (TestDerivative ψ i) (test_derivative_smooth hψ i).continuous a.1]

private def pullGraph (X : Submodule ℝ (Jet 2)) (hX : (X : Set (Jet 2)) = {a | weakJet a})
    (R : Orthogonal) (C : V →L[ℝ] V) : X →L[ℝ] X :=
  ((pullJet R C).comp X.subtypeL).codRestrict X fun a => by
    have ha : weakJet a.val := by
      have h := a.property
      change a.val ∈ (X : Set (Jet 2)) at h
      rwa [hX] at h
    change pullJet R C a.val ∈ (X : Set (Jet 2))
    rw [hX]
    exact pullJet_weak R C ha

private theorem weakGraph_value_injective (X : Submodule ℝ (Jet 2))
    (hX : (X : Set (Jet 2)) = {a | weakJet a}) {a b : X} (h : a.val.1 = b.val.1) : a = b := by
  have hMem (q : X) : weakJet q.val := by
    have hq := q.property
    change q.val ∈ (X : Set (Jet 2)) at hq
    rwa [hX] at hq
  apply Subtype.ext
  refine Prod.ext h (funext fun i => ?_)
  have hInt : Integrable (fun x : E4 => a.val.2 i x - b.val.2 i x) μ :=
    ((Lp.memLp (a.val.2 i)).integrable (by norm_num)).sub
      ((Lp.memLp (b.val.2 i)).integrable (by norm_num))
  have hSep := Metric.isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hInt.locallyIntegrable.locallyIntegrableOn Ball)
    (fun ψ hψ hK hB => by
      simp_rw [smul_sub]
      rw [integral_sub (testIntegrable hψ.continuous _) (testIntegrable hψ.continuous _),
        hMem a ψ hψ hK hB i, hMem b ψ hψ hK hB i, h, sub_self])
  apply Lp.ext
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet, hSep] with x hx hz
  exact sub_eq_zero.mp (hz hx)

set_option backward.isDefEq.respectTransparency true

private abbrev Field := Fin 4 → E4 → V

private abbrev adjointRead (T : SU2) : V →L[ℝ] V :=
  (actualAd T⁻¹).toContinuousLinearEquiv.toContinuousLinearMap

private def deckFunctions (R : Orthogonal) (C : V →L[ℝ] V) : Field →ₗ[ℝ] Field where
  toFun F i x := ∑ j : Fin 4, rotationEntry R j i • C (F j (R x))
  map_add' F G := by
    funext i x
    change (∑ j, rotationEntry R j i • C (F j (R x) + G j (R x))) = _
    simp only [map_add, smul_add, Finset.sum_add_distrib]
    rfl
  map_smul' c F := by
    funext i x
    change (∑ j, rotationEntry R j i • C (c • F j (R x))) =
      c • ∑ j, rotationEntry R j i • C (F j (R x))
    simp only [map_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl (fun j _ => smul_comm (rotationEntry R j i) c _)

private theorem rotation_product (R S T : Orthogonal) (h : ∀ x, T x = R (S x)) (i j : Fin 4) :
    rotationEntry T i j = ∑ k : Fin 4, rotationEntry R i k * rotationEntry S k j := by
  calc
    _ = inner ℝ (S4StereographicMetric.basis i) (R
        (∑ k : Fin 4, rotationEntry S k j • S4StereographicMetric.basis k)) := by
      rw [basis_rotation, rotationEntry, h]
    _ = _ := by
      simp only [map_sum, map_smul, inner_sum, inner_smul_right, rotationEntry,
        mul_comm]

private theorem deckFunctions_comp {Γ : Type u} [Group Γ] (O : Γ → Orthogonal) (τ : Γ → SU2)
    (hO : ∀ (γ δ : Γ) x, O (γ * δ) x = O γ (O δ x))
    (hAd : ∀ (γ δ : Γ) v, actualAd (τ (γ * δ))⁻¹ v =
      actualAd (τ δ)⁻¹ (actualAd (τ γ)⁻¹ v)) (γ δ : Γ) (F : Field) :
    deckFunctions (O γ) (adjointRead (τ γ)) (deckFunctions (O δ) (adjointRead (τ δ)) F) =
      deckFunctions (O (δ * γ)) (adjointRead (τ (δ * γ))) F := by
  funext i x
  change (∑ j : Fin 4, rotationEntry (O γ) j i •
      actualAd (τ γ)⁻¹ (∑ k : Fin 4, rotationEntry (O δ) k j •
        actualAd (τ δ)⁻¹ (F k (O δ (O γ x))))) =
    ∑ k : Fin 4, rotationEntry (O (δ * γ)) k i • actualAd (τ (δ * γ))⁻¹ (F k (O (δ * γ) x))
  simp only [map_sum, map_smul, Finset.smul_sum, smul_smul, ← hAd δ γ, ← hO δ γ]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [rotation_product (O δ) (O γ) (O (δ * γ)) (hO δ γ), Finset.sum_smul]
  exact Finset.sum_congr rfl (fun j _ => by rw [mul_comm (rotationEntry (O γ) j i)])

private theorem deckFunctions_smooth (R : Orthogonal) (C : V →L[ℝ] V) (F : Field)
    (hF : ∀ i, ContDiff ℝ ∞ (F i) ∧ HasCompactSupport (F i)) (i : Fin 4) :
    ContDiff ℝ ∞ (deckFunctions R C F i) ∧ HasCompactSupport (deckFunctions R C F i) := by
  let f (j : Fin 4) (x : E4) : V := rotationEntry R j i • C (F j (R x))
  have hSmooth (j : Fin 4) : ContDiff ℝ ∞ (f j) := by
    have hComp : ContDiff ℝ ∞ (fun x : E4 => C (F j (R x))) :=
      C.contDiff.comp ((hF j).1.comp R.toContinuousLinearEquiv.contDiff)
    exact (contDiff_const : ContDiff ℝ ∞ (fun _ : E4 => rotationEntry R j i)).smul hComp
  have hSupport (j : Fin 4) : HasCompactSupport (f j) := by
    have hBase : HasCompactSupport (fun x : E4 => F j (R x)) :=
      (hF j).2.comp_homeomorph R.toHomeomorph
    exact hBase.comp_left (g := fun v : V => rotationEntry R j i • C v)
      (by rw [map_zero, smul_zero])
  have hSum : deckFunctions R C F i = ∑ j, f j := by
    funext x
    simp only [Finset.sum_apply, f]
    rfl
  rw [hSum]
  exact ⟨ContDiff.sum (s := Finset.univ) (fun j _ => hSmooth j),
    HasCompactSupport.finset_sum (s := Finset.univ) (fun j _ => hSupport j)⟩

private def firstSlot (X : Submodule ℝ (Jet 2)) : X →L[ℝ] L₂ V :=
  (ContinuousLinearMap.fst ℝ (L₂ V) (Fin 4 → L₂ V)).comp X.subtypeL

set_option backward.isDefEq.respectTransparency false in
private def deckJets (X : Submodule ℝ (Jet 2)) (hX : (X : Set (Jet 2)) = {a | weakJet a})
    (R : Orthogonal) (C : V →L[ℝ] V) : (Fin 4 → X) →L[ℝ] (Fin 4 → X) :=
  rotateRows (A := X) (B := X) R (pullGraph X hX R C)

set_option backward.isDefEq.respectTransparency false in
private theorem deckJets_read (X : Submodule ℝ (Jet 2)) (hX : (X : Set (Jet 2)) = {a | weakJet a})
    (R : Orthogonal) (C : V →L[ℝ] V) (a : Fin 4 → X) (F : Field)
    (hF : ∀ i, (fun x : E4 => (a i).val.1 x) =ᵐ[μ] F i) (i : Fin 4) :
    (fun x : E4 => (deckJets X hX R C a i).val.1 x) =ᵐ[μ] deckFunctions R C F i := by
  have hR := (the_actual_orthogonal_unit_ball_preserves_its_restricted_volume R).quasiMeasurePreserving
  have hRead (j : Fin 4) :
      (fun x : E4 => firstSlot X (pullGraph X hX R C (a j)) x) =ᵐ[μ]
        (fun x => C (F j (R x))) := by
    change (fun x : E4 => pullSlot R C (a j).val.1 x) =ᵐ[μ] _
    exact (pullSlot_read R C (a j).val.1).trans
      ((hR.ae_eq_comp (hF j)).mono fun _ hx => congrArg C hx)
  have hSlot : firstSlot X (deckJets X hX R C a i) =
      ∑ j : Fin 4, rotationEntry R j i • firstSlot X (pullGraph X hX R C (a j)) := by
    unfold deckJets
    rw [rotateRows_apply, map_sum]
    simp only [map_smul]
  change (fun x : E4 => firstSlot X (deckJets X hX R C a i) x) =ᵐ[μ] _
  rw [hSlot]
  exact weight_read (fun j => rotationEntry R j i)
    (fun j => firstSlot X (pullGraph X hX R C (a j)))
    (fun j x => C (F j (R x))) hRead

private def averageFunctions {Γ : Type u} [Fintype Γ] (O : Γ → Orthogonal) (τ : Γ → SU2)
    (F : Field) : Field :=
  (Fintype.card Γ : ℝ)⁻¹ • ∑ γ, deckFunctions (O γ) (adjointRead (τ γ)) F

private def averageJets {Γ : Type u} [Fintype Γ] (X : Submodule ℝ (Jet 2))
    (hX : (X : Set (Jet 2)) = {a | weakJet a}) (O : Γ → Orthogonal) (τ : Γ → SU2) :
    (Fin 4 → X) →L[ℝ] (Fin 4 → X) :=
  (Fintype.card Γ : ℝ)⁻¹ • ∑ γ, deckJets X hX (O γ) (adjointRead (τ γ))

private theorem averageFunctions_equivariant {Γ : Type u} [Group Γ] [Fintype Γ]
    (O : Γ → Orthogonal) (τ : Γ → SU2) (hO : ∀ (γ δ : Γ) x, O (γ * δ) x = O γ (O δ x))
    (hAd : ∀ (γ δ : Γ) v, actualAd (τ (γ * δ))⁻¹ v =
      actualAd (τ δ)⁻¹ (actualAd (τ γ)⁻¹ v)) (F : Field) (γ : Γ) :
    deckFunctions (O γ) (adjointRead (τ γ)) (averageFunctions O τ F) = averageFunctions O τ F := by
  unfold averageFunctions
  rw [map_smul, map_sum]
  simp only [deckFunctions_comp O τ hO hAd]
  exact congrArg (fun f : Field => (Fintype.card Γ : ℝ)⁻¹ • f)
    (Equiv.sum_comp (Equiv.mulRight γ) (fun δ => deckFunctions (O δ) (adjointRead (τ δ)) F))

private theorem averageFunctions_smooth {Γ : Type u} [Fintype Γ] (O : Γ → Orthogonal)
    (τ : Γ → SU2) (F : Field) (hF : ∀ i, ContDiff ℝ ∞ (F i) ∧ HasCompactSupport (F i)) (i : Fin 4) :
    ContDiff ℝ ∞ (averageFunctions O τ F i) ∧ HasCompactSupport (averageFunctions O τ F i) := by
  let f (γ : Γ) := deckFunctions (O γ) (adjointRead (τ γ)) F i
  have h (γ : Γ) : ContDiff ℝ ∞ (f γ) ∧ HasCompactSupport (f γ) :=
    deckFunctions_smooth (O γ) (adjointRead (τ γ)) F hF i
  have heq : averageFunctions O τ F i =
      (Fintype.card Γ : ℝ)⁻¹ • (∑ γ, f γ) := by
    simp only [averageFunctions, Pi.smul_apply, Finset.sum_apply, f]
  rw [heq]
  have hDiff : ContDiff ℝ ∞ (fun x : E4 => ∑ γ, f γ x) :=
    ContDiff.sum (s := Finset.univ) (fun γ _ => (h γ).1)
  have hSmooth : ContDiff ℝ ∞ (∑ γ, f γ) := by
    rw [show (∑ γ, f γ) = (fun x : E4 => ∑ γ, f γ x) by
      funext x
      rw [Finset.sum_apply]]
    exact hDiff
  have hSupport : HasCompactSupport (∑ γ, f γ) :=
    HasCompactSupport.finset_sum (s := Finset.univ) (fun γ _ => (h γ).2)
  exact ⟨(contDiff_const : ContDiff ℝ ∞ (fun _ : E4 => (Fintype.card Γ : ℝ)⁻¹)).smul hSmooth,
    hSupport.comp_left (g := fun v : V => (Fintype.card Γ : ℝ)⁻¹ • v) (smul_zero _)⟩

private theorem averageJets_read {Γ : Type u} [Fintype Γ] (X : Submodule ℝ (Jet 2))
    (hX : (X : Set (Jet 2)) = {a | weakJet a}) (O : Γ → Orthogonal) (τ : Γ → SU2)
    (a : Fin 4 → X) (F : Field) (hF : ∀ i, (fun x : E4 => (a i).val.1 x) =ᵐ[μ] F i)
    (i : Fin 4) :
    (fun x : E4 => (averageJets X hX O τ a i).val.1 x) =ᵐ[μ] averageFunctions O τ F i := by
  change (fun x : E4 => firstSlot X (averageJets X hX O τ a i) x) =ᵐ[μ] _
  simp only [averageJets, _root_.smul_apply, _root_.sum_apply, Pi.smul_apply, Finset.sum_apply,
    map_smul, map_sum, Finset.smul_sum]
  have h := weight_read (W := V) (fun _ : Γ => (Fintype.card Γ : ℝ)⁻¹)
    (fun γ => firstSlot X (deckJets X hX (O γ) (adjointRead (τ γ)) a i))
    (fun γ => deckFunctions (O γ) (adjointRead (τ γ)) F i)
    (fun γ => deckJets_read X hX (O γ) (adjointRead (τ γ)) a F hF i)
  have heq : averageFunctions O τ F i =
      fun x : E4 => ∑ γ, (Fintype.card Γ : ℝ)⁻¹ • deckFunctions (O γ) (adjointRead (τ γ)) F i x := by
    funext x
    simp only [averageFunctions, Pi.smul_apply, Finset.sum_apply, Finset.smul_sum]
  rw [heq]
  exact h

private theorem averageJets_fixed {Γ : Type u} [Group Γ] [Fintype Γ] (X : Submodule ℝ (Jet 2))
    (hX : (X : Set (Jet 2)) = {a | weakJet a}) (O : Γ → Orthogonal) (τ : Γ → SU2)
    (a : Fin 4 → X)
    (ha : ∀ γ i, (fun x : E4 => (a i).val.1 x) =ᵐ[μ]
      deckFunctions (O γ) (adjointRead (τ γ)) (fun j x => (a j).val.1 x) i) :
    averageJets X hX O τ a = a := by
  have hDeck (γ : Γ) : deckJets X hX (O γ) (adjointRead (τ γ)) a = a := by
    funext i
    apply weakGraph_value_injective X hX
    apply Lp.ext
    exact (deckJets_read X hX (O γ) (adjointRead (τ γ)) a _ (fun _ => .rfl) i).trans (ha γ i).symm
  have hCard : (Fintype.card Γ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [averageJets, _root_.smul_apply, _root_.sum_apply, hDeck, Finset.sum_const,
    Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hCard, one_smul]

private theorem continuous_memLp_two {F : E4 → V} (hF : Continuous F) : MemLp F 2 μ := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E4) 1).exists_bound_of_continuousOn hF.continuousOn
  exact (memLp_top_of_bound hF.aestronglyMeasurable M
    ((ae_restrict_mem Metric.isOpen_ball.measurableSet : ∀ᵐ x ∂μ, x ∈ Ball).mono
      fun x hx => hM x (Metric.ball_subset_closedBall hx))).mono_exponent le_top

private theorem smooth_graph_rep (X : Submodule ℝ (Jet 2)) (hX : (X : Set (Jet 2)) = {a | weakJet a})
    (F : E4 → V) (hF : ContDiff ℝ ∞ F) : ∃ a : X, smoothRead a.val F := by
  have hValue := continuous_memLp_two hF.continuous
  have hDerivative (i : Fin 4) : MemLp (fun x : E4 => fderiv ℝ F x (S4StereographicMetric.basis i)) 2 μ :=
    continuous_memLp_two (((hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous)
  let z : Jet 2 := (hValue.toLp F, fun i => (hDerivative i).toLp _)
  have hz : smoothRead z F := ⟨hValue.coeFn_toLp, fun i => (hDerivative i).coeFn_toLp⟩
  have hMem : z ∈ X := by
    change z ∈ (X : Set (Jet 2))
    rw [hX]
    exact compact_smooth_jet_mem z F hF hz
  exact ⟨⟨z, hMem⟩, hz⟩

private theorem averaged_approximation {Γ : Type u} [Group Γ] [Fintype Γ]
    (O : Γ → Orthogonal) (τ : Γ → SU2)
    (hO : ∀ (γ δ : Γ) x, O (γ * δ) x = O γ (O δ x))
    (hAd : ∀ (γ δ : Γ) v, actualAd (τ (γ * δ))⁻¹ v =
      actualAd (τ δ)⁻¹ (actualAd (τ γ)⁻¹ v))
    (X : Submodule ℝ (Jet 2)) (tr : X →L[ℝ] Lp V 2 σ) (hX : actualTraceGraph X tr)
    (a : Fin 4 → X) (ha : ∀ γ i, (fun x : E4 => (a i).val.1 x) =ᵐ[μ]
      deckFunctions (O γ) (adjointRead (τ γ)) (fun j x => (a j).val.1 x) i) :
    ∃ (A : ℕ → Field) (aₙ : ℕ → Fin 4 → X),
      (∀ m i, ContDiff ℝ ∞ (A m i) ∧ HasCompactSupport (A m i) ∧ smoothRead (aₙ m i).val (A m i)) ∧
      (∀ m γ, deckFunctions (O γ) (adjointRead (τ γ)) (A m) = A m) ∧
      Tendsto aₙ atTop (nhds a) := by
  choose F b hb hbLim using fun i : Fin 4 => hX.2.2 (a i)
  let A (n : ℕ) : Field := averageFunctions O τ (fun i => F i n)
  let P := averageJets X hX.1 O τ
  let aₙ (n : ℕ) : Fin 4 → X := P (fun i => b i n)
  have hLim : Tendsto (fun n i => b i n) atTop (nhds a) := tendsto_pi_nhds.2 hbLim
  have hFix : P a = a := averageJets_fixed X hX.1 O τ a ha
  refine ⟨A, aₙ, ?_, fun n γ => averageFunctions_equivariant O τ hO hAd _ γ, ?_⟩
  · intro n i
    obtain ⟨hSmooth, hCompact⟩ := averageFunctions_smooth O τ (fun j => F j n)
      (fun j => ⟨(hb j n).1, (hb j n).2.1⟩) i
    have hRead := averageJets_read X hX.1 O τ (fun j => b j n) (fun j => F j n)
      (fun j => (hb j n).2.2.1) i
    obtain ⟨z, hz⟩ := smooth_graph_rep X hX.1 (A n i) hSmooth
    have heq : aₙ n i = z := weakGraph_value_injective X hX.1 (Lp.ext (hRead.trans hz.1.symm))
    exact ⟨hSmooth, hCompact, heq.symm ▸ hz⟩
  · have hh := (P.continuous.tendsto a).comp hLim
    rw [hFix] at hh
    exact hh

open OriginalMetricNormalZeroGraphHasItsActualCriticalValues
  (the_same_unit_ball_weak_first_jet_has_its_actual_critical_value)
open OriginalUnitBallQuadraticCurvatureHasItsActualCriticalProducts
  (the_actual_ball_quadratic_curvature_has_its_l2_lipschitz_estimate)

private abbrev L₄ := Lp V 4 μ
private abbrev Curvature := Fin 4 → Fin 4 → L₂ V

private theorem critical_read (X : Submodule ℝ (Jet 2)) (hX : (X : Set (Jet 2)) = {a | weakJet a}) :
    ∃ K : X →L[ℝ] L₄, ∀ a : X, (fun x : E4 => K a x) =ᵐ[μ] fun x => a.val.1 x := by
  obtain ⟨C, hC, hCrit⟩ := the_same_unit_ball_weak_first_jet_has_its_actual_critical_value
    2 4 (Or.inl ⟨rfl, rfl⟩)
  have hMem (a : X) : weakJet a.val := by
    have h := a.property
    change a.val ∈ (X : Set (Jet 2)) at h
    rwa [hX] at h
  choose q hRead hBound using fun a : X => hCrit a.val.1 a.val.2 (hMem a)
  let L : X →ₗ[ℝ] L₄ :=
    { toFun := q
      map_add' := by
        intro a b
        apply Lp.ext
        filter_upwards [hRead (a + b), hRead a, hRead b, Lp.coeFn_add (q a) (q b),
          Lp.coeFn_add a.val.1 b.val.1] with x hSum ha hb hFour hTwo
        change q (a + b) x = (q a + q b) x
        calc
          _ = (a + b).val.1 x := hSum
          _ = a.val.1 x + b.val.1 x := hTwo
          _ = _ := by rw [show (q a + q b) x = q a x + q b x from hFour, ha, hb]
      map_smul' := by
        intro c a
        apply Lp.ext
        filter_upwards [hRead (c • a), hRead a, Lp.coeFn_smul c (q a),
          Lp.coeFn_smul c a.val.1] with x hSmul ha hFour hTwo
        change q (c • a) x = (c • q a) x
        calc
          _ = (c • a).val.1 x := hSmul
          _ = c • a.val.1 x := hTwo
          _ = _ := by rw [show (c • q a) x = c • q a x from hFour, ha] }
  have hK (a : X) : ‖L a‖ ≤ (5 * C) * ‖a‖ := by
    change ‖q a‖ ≤ (5 * C) * ‖a.val‖
    calc
      _ ≤ C * (‖a.val.1‖ + ∑ i : Fin 4, ‖a.val.2 i‖) := hBound a
      _ ≤ C * (‖a.val‖ + ∑ _i : Fin 4, ‖a.val‖) := by
        apply mul_le_mul_of_nonneg_left _ hC.le
        exact add_le_add (norm_fst_le a.val) (Finset.sum_le_sum fun i _ =>
          (norm_le_pi_norm a.val.2 i).trans (norm_snd_le a.val))
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  let K : X →L[ℝ] L₄ := LinearMap.mkContinuous (E := X) (F := L₄)
    (σ := RingHom.id ℝ) L (5 * C) hK
  exact ⟨K, fun a => hRead a⟩

private def derivativeSlot (X : Submodule ℝ (Jet 2)) (i : Fin 4) : X →L[ℝ] L₂ V :=
  (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd ℝ (L₂ V) (Fin 4 → L₂ V)).comp X.subtypeL)

private def weakCurvature (X : Submodule ℝ (Jet 2))
    (Q : (Fin 4 → L₄) → Curvature) (a : Fin 4 → X) (q : Fin 4 → L₄) : Curvature :=
  fun i j => derivativeSlot X i (a j) - derivativeSlot X j (a i) + Q q i j

private theorem weakCurvature_read (X : Submodule ℝ (Jet 2))
    (Q : (Fin 4 → L₄) → Curvature)
    (hQ : ∀ q i j, (fun x : E4 => Q q i j x) =ᵐ[μ] fun x =>
      OriginalUnitBallQuadraticCurvatureHasItsActualCriticalProducts.bracket (q i x) (q j x))
    (a : Fin 4 → X) (q : Fin 4 → L₄)
    (hq : ∀ i, (fun x : E4 => q i x) =ᵐ[μ] fun x => (a i).val.1 x) (i j : Fin 4) :
    (fun x : E4 => weakCurvature X Q a q i j x) =ᵐ[μ] fun x =>
      curvatureRow (fun k => (a k).val.1 x) (fun l k => (a k).val.2 l x) i j := by
  let di := derivativeSlot X i (a j)
  let dj := derivativeSlot X j (a i)
  filter_upwards [Lp.coeFn_add (di - dj) (Q q i j), Lp.coeFn_sub di dj, hQ q i j, hq i, hq j]
    with x hAdd hSub hBracket hi hj
  change (di - dj + Q q i j) x = _
  rw [show (di - dj + Q q i j) x = (di - dj) x + Q q i j x from hAdd,
    show (di - dj) x = di x - dj x from hSub, hBracket, hi, hj]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem quadratic_limit (Q : (Fin 4 → L₄) → Curvature) {M : ℝ}
    (hQ : ∀ a b, ‖Q a - Q b‖ ≤ M * (‖a‖ + ‖b‖) * ‖a - b‖)
    {qₙ : ℕ → Fin 4 → L₄} {q : Fin 4 → L₄} (h : Tendsto qₙ atTop (nhds q)) :
    Tendsto (fun n => Q (qₙ n)) atTop (nhds (Q q)) := by
  have hConst : Tendsto (fun _ : ℕ => q) atTop (nhds q) := tendsto_const_nhds
  have hNorm : Continuous (fun a : Fin 4 → L₄ => ‖a‖) := @continuous_norm (Fin 4 → L₄) inferInstance
  have hZero : ‖(0 : Fin 4 → L₄)‖ = 0 := norm_zero
  have hSmall : Tendsto (fun n => ‖qₙ n - q‖) atTop (nhds 0) := by
    have ht := (hNorm.tendsto (q - q)).comp (h.sub hConst)
    change Tendsto (fun n => ‖qₙ n - q‖) atTop (nhds ‖q - q‖) at ht
    rwa [sub_self, hZero] at ht
  have hValueNorm : Tendsto (fun n => ‖qₙ n‖) atTop (nhds ‖q‖) :=
    (hNorm.tendsto q).comp h
  have hM : Tendsto (fun _ : ℕ => M) atTop (nhds M) := tendsto_const_nhds
  have hBound : Tendsto (fun n => M * (‖qₙ n‖ + ‖q‖) * ‖qₙ n - q‖) atTop (nhds 0) := by
    simpa only [mul_zero] using (hM.mul (hValueNorm.add (tendsto_const_nhds (x := ‖q‖)))).mul hSmall
  apply (tendsto_iff_norm_sub_tendsto_zero (f := fun n => Q (qₙ n)) (b := Q q)).2
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => hQ (qₙ n) q) hBound

private theorem weakCurvature_limit (X : Submodule ℝ (Jet 2)) (Q : (Fin 4 → L₄) → Curvature)
    {aₙ : ℕ → Fin 4 → X} {a : Fin 4 → X} (ha : Tendsto aₙ atTop (nhds a))
    {qₙ : ℕ → Fin 4 → L₄} {q : Fin 4 → L₄} (hq : Tendsto (fun n => Q (qₙ n)) atTop (nhds (Q q))) :
    Tendsto (fun n => weakCurvature X Q (aₙ n) (qₙ n)) atTop (nhds (weakCurvature X Q a q)) := by
  have hD (i j : Fin 4) :
      Tendsto (fun n => derivativeSlot X i (aₙ n j)) atTop (nhds (derivativeSlot X i (a j))) :=
    ((derivativeSlot X i).continuous.tendsto _).comp (tendsto_pi_nhds.1 ha j)
  apply tendsto_pi_nhds.2
  intro i
  apply tendsto_pi_nhds.2
  intro j
  exact ((hD i j).sub (hD j i)).add (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hq i) j)

theorem the_same_actual_deck_equivariant_h1_connection_has_its_actual_smooth_core_and_curvature_limit :
    ExpectedActualDeckEquivariantH1ConnectionHasSmoothCoreAndCurvatureLimit.{u} := by
  intro Γ _ _ O τ hO hAd X tr hX a ha
  obtain ⟨A, aₙ, hSmooth, hDeck, hStrong⟩ := averaged_approximation O τ hO hAd X tr hX a ha
  obtain ⟨K, hRead⟩ := critical_read X hX.1
  let q (i : Fin 4) := K (a i)
  let qₙ (n : ℕ) (i : Fin 4) := K (aₙ n i)
  have hqₙ : Tendsto qₙ atTop (nhds q) := tendsto_pi_nhds.2 fun i =>
    (K.continuous.tendsto _).comp (tendsto_pi_nhds.1 hStrong i)
  obtain ⟨Q, hQRead, _, _, hQBound⟩ := the_actual_ball_quadratic_curvature_has_its_l2_lipschitz_estimate μ
  let F := weakCurvature X Q a q
  let Fₙ (n : ℕ) := weakCurvature X Q (aₙ n) (qₙ n)
  refine ⟨A, aₙ, q, qₙ, F, Fₙ, hSmooth, ?_, hStrong, fun i => hRead (a i), ?_, hqₙ,
    weakCurvature_read X Q hQRead a q (fun i => hRead (a i)), ?_,
    weakCurvature_limit X Q hStrong (quadratic_limit Q hQBound hqₙ)⟩
  · intro m γ x i
    exact (congrArg (fun f : Field => f i x) (hDeck m γ)).symm
  · intro m i
    exact (hRead (aₙ m i)).trans (hSmooth m i).2.2.1
  · intro m i j
    have hF := weakCurvature_read X Q hQRead (aₙ m) (qₙ m) (fun k => hRead (aₙ m k)) i j
    filter_upwards [hF, (hSmooth m i).2.2.1, (hSmooth m j).2.2.1,
      (hSmooth m j).2.2.2 i, (hSmooth m i).2.2.2 j] with x hx hi hj hid hjd
    simpa only [curvatureRow, originalCurvature, hi, hj, hid, hjd] using hx

#print axioms the_same_actual_deck_equivariant_h1_connection_has_its_actual_smooth_core_and_curvature_limit

end KnotHolonomy.ProofExecution20261113.OriginalDeckEquivariantH1ConnectionHasItsActualSmoothCore
