import KnotHolonomy.ProofExecution20261113.OriginalCoulombColorRowsHaveTheirActualLocalCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalLocalOrderedWeakRowsHaveTheirActualSupportedSmoothCore
import KnotHolonomy.ProofExecution20261113.OriginalBilinearOrderedWeakRowsKeepTheirActualSobolevLimit
import KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeHasItsActualFourCoordinateRows
import KnotHolonomy.ProofExecution20261113.OriginalAffineWeakConnectionEntersItsActualCoulombGraph

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalFlatCoulombForcingKeepsItsActualOrderedWeakRows

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (Gram quadraticRead nativePairRead sameSDRead)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)

def ExpectedActualFlatCoulombForcingKeepsItsSameOrderedWeakRows : Prop :=
  ∀ (d : ℕ) (_b : OrthonormalBasis (Fin d) ℝ V) (x₀ : E4) (R r : ℝ)
    (m : ℕ) (J : List (Fin 4) → Fin 4 → E4 → V),
    let W := Metric.ball x₀ R
    let O := Metric.ball x₀ r
    let μW := (volume : Measure E4).restrict W
    let μO := (volume : Measure E4).restrict O
    let splits := fun (s : List (Fin 4)) =>
      s.foldr (fun i (ps : List (List (Fin 4) × List (Fin 4))) =>
        (ps.map (fun p => (i :: p.1, p.2))) ++ (ps.map (fun p => (p.1, i :: p.2)))) [([], [])]
    let H := fun s i j x => ((splits s).map (fun p =>
      bracket (J p.1 i x) (J p.2 j x))).sum
    let Q := fun s a x => -Fin.cases 0 (sameSDRead (1 : Gram) (nativePairRead (fun i j => H s i j x))) a
    0 < r → r < R → Metric.closedBall x₀ R ⊆ Ball → 3 ≤ m →
    (∀ s, s.length ≤ m → ∀ i, MemLp (J s i) 2 μW) →
    (∀ s, s.length < m → OriginalNativeAffineWeakRows W W (J s) (fun i => J (i :: s))) →
    (∀ a x, Q [] a x = -quadraticRead (1 : Gram) (fun i => J [] i x) a) ∧
    (∀ s, s.length ≤ m → ∀ i, MemLp (Q s i) 2 μO) ∧
    (∀ s, s.length < m → OriginalNativeAffineWeakRows O O (Q s) (fun i => Q (i :: s)))

set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

open OriginalLocalOrderedWeakRowsHaveTheirActualSupportedSmoothCore
  (the_actual_local_ordered_weak_rows_have_their_same_supported_smooth_core)
open OriginalBilinearOrderedWeakRowsKeepTheirActualSobolevLimit
  (the_actual_bilinear_ordered_weak_rows_keep_their_same_sobolev_limit)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (D)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows
  (the_same_coulomb_euclidean_operator_is_its_actual_flat_symbol)

private abbrev Word := List (Fin 4)

universe u v

private def orderedDerivative {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (s : Word) (f : E4 → X) : E4 → X :=
  s.foldr (fun i g x => fderiv ℝ g x (S4StereographicMetric.basis i)) f

private theorem orderedSmooth {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : E4 → X} (hf : ContDiff ℝ ∞ f) (s : Word) :
    ContDiff ℝ ∞ (orderedDerivative s f) := by
  induction s with
  | nil => exact hf
  | cons i s ih =>
    exact (ih.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)

private theorem orderedMap {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : E4 → X} (hf : ContDiff ℝ ∞ f) (L : X →L[ℝ] Y) (s : Word) :
    orderedDerivative s (L ∘ f) = L ∘ orderedDerivative s f := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    funext x
    change fderiv ℝ (orderedDerivative s (L ∘ f)) x (S4StereographicMetric.basis i) = _
    rw [ih, (L.hasFDerivAt.comp x ((orderedSmooth hf s).differentiable (by simp) x).hasFDerivAt).fderiv]
    rfl

private theorem testIntegrable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {O : Set E4} {f : E4 → X} (hf : MemLp f 2 (volume.restrict O))
    {φ : E4 → ℝ} (hφ : Continuous φ) (hC : HasCompactSupport φ) :
    Integrable (fun x => φ x • f x) (volume.restrict O) := by
  have hφ2 : MemLp φ 2 (volume.restrict O) :=
    (hφ.memLp_of_hasCompactSupport (μ := volume) hC).restrict O
  exact memLp_one_iff_integrable.mp (hφ2.smul hf)

private theorem mapWeakDirection {O : Set E4} {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {f g : E4 → X} {i : Fin 4} (L : X →L[ℝ] Y)
    (hf : MemLp f 2 (volume.restrict O)) (hg : MemLp g 2 (volume.restrict O))
    (h : weakSixLocalDirection O f g i) :
    weakSixLocalDirection O (L ∘ f) (L ∘ g) i := by
  intro φ hφ hC hT
  have hD : Continuous (D φ i) := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDC : HasCompactSupport (D φ i) := hC.fderiv_apply ℝ _
  have hl := L.integral_comp_comm (testIntegrable hg hφ.continuous hC)
  have hr := L.integral_comp_comm (testIntegrable hf hD hDC)
  simpa only [Function.comp_apply, map_smul, map_neg, ← hl, ← hr] using
    congrArg L (h φ hφ hC hT)

private theorem mapOrderedNorm {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X ≃ₗᵢ[ℝ] Y) (s : Word) {f a : E4 → X} (hf : ContDiff ℝ ∞ f)
    (hDf : MemLp (orderedDerivative s f) 2 volume) (ha : MemLp a 2 volume) :
    eLpNorm (fun x => orderedDerivative s (L ∘ f) x - L (a x)) 2 volume =
      eLpNorm (fun x => orderedDerivative s f x - a x) 2 volume := by
  let T := L.toContinuousLinearEquiv.toContinuousLinearMap
  have hMap := orderedMap hf T s
  change eLpNorm (fun x => orderedDerivative s (T ∘ f) x - T (a x)) 2 volume = _
  rw [hMap]
  exact eLpNorm_congr_norm_ae
    ((T.comp_memLp' hDf).sub (T.comp_memLp' ha)).aestronglyMeasurable
    (hDf.sub ha).aestronglyMeasurable
    (ae_of_all _ fun x => by
      change ‖L (orderedDerivative s f x) - L (a x)‖ = _
      rw [← map_sub, L.norm_map])

private theorem restrictTestIntegral {O : Set E4} (hO : MeasurableSet O)
    {f g : E4 → V} {φ : E4 → ℝ} (hOn : EqOn f g O) (hSupp : Function.support φ ⊆ O) :
    (∫ x, φ x • f x) = ∫ x in O, φ x • g x := by
  rw [← integral_indicator hO]
  congr 1
  funext x
  by_cases hx : x ∈ O
  · simp only [indicator_of_mem hx, hOn hx]
  · have hφ : φ x = 0 := not_not.mp (fun hne => hx (hSupp hne))
    simp [hx, hφ]

private theorem weakDirectionOnSubwindow {O : Set E4} (hO : MeasurableSet O)
    {f₁ f₂ g₁ g₂ : E4 → V} {i : Fin 4}
    (hF : EqOn f₁ f₂ O) (hG : EqOn g₁ g₂ O)
    (h : weakSixLocalDirection Set.univ f₁ g₁ i) :
    weakSixLocalDirection O f₂ g₂ i := by
  intro φ hφ hC hSupp
  have hL : Function.support φ ⊆ O := (subset_tsupport φ).trans hSupp
  have hR : Function.support (D φ i) ⊆ O :=
    (subset_tsupport _).trans ((tsupport_fderiv_apply_subset ℝ (S4StereographicMetric.basis i)).trans hSupp)
  have hGlobal := h φ hφ hC (subset_univ _)
  simpa only [Measure.restrict_univ, restrictTestIntegral hO hG hL, restrictTestIntegral hO hF hR]
    using hGlobal

private def flatRead (b : Fin 4 → Fin 4 → V) (a : Fin 4) : V :=
  -Fin.cases 0 (sameSDRead (1 : Gram) (nativePairRead b)) a

private theorem flatPairRead (b : Fin 4 → Fin 4 → V) (a : Fin 3) :
    sameSDRead (1 : Gram) (nativePairRead b) a =
      Fin.cases (b 0 1 + b 2 3) (Fin.cases (b 0 2 + b 3 1) (fun _ => b 0 3 + b 1 2)) a := by
  have h := the_same_coulomb_euclidean_operator_is_its_actual_flat_symbol.2 b
  fin_cases a
  · exact h.1
  · exact h.2.1
  · exact h.2.2

private theorem flatReadLp {O : Set E4} {f : Fin 4 → Fin 4 → E4 → V}
    (h : ∀ i j, MemLp (f i j) 2 (volume.restrict O)) (a : Fin 4) :
    MemLp (fun x => flatRead (fun i j => f i j x) a) 2 (volume.restrict O) := by
  refine a.cases ?_ (fun a => ?_)
  · simp only [flatRead, Fin.cases_zero, neg_zero]
    exact MemLp.zero'
  · refine a.cases ?_ (fun t => ?_)
    · simp only [flatRead, Fin.cases_succ, Fin.cases_zero, flatPairRead]
      change MemLp (-(f 0 1 + f 2 3)) 2 (volume.restrict O)
      exact ((h 0 1).add (h 2 3)).neg
    · refine t.cases ?_ (fun a => ?_)
      · simp only [flatRead, Fin.cases_succ, Fin.cases_zero, flatPairRead]
        change MemLp (-(f 0 2 + f 3 1)) 2 (volume.restrict O)
        exact ((h 0 2).add (h 3 1)).neg
      · simp only [flatRead, Fin.cases_succ, flatPairRead]
        change MemLp (-(f 0 3 + f 1 2)) 2 (volume.restrict O)
        exact ((h 0 3).add (h 1 2)).neg

private theorem negAddWeak {O : Set E4} {f g f' g' : E4 → V} {i : Fin 4}
    (hf : MemLp f 2 (volume.restrict O)) (hg : MemLp g 2 (volume.restrict O))
    (hf' : MemLp f' 2 (volume.restrict O)) (hg' : MemLp g' 2 (volume.restrict O))
    (h : weakSixLocalDirection O f g i) (h' : weakSixLocalDirection O f' g' i) :
    weakSixLocalDirection O (fun x => -(f x + f' x)) (fun x => -(g x + g' x)) i := by
  intro φ hφ hC hSupp
  have hD : Continuous (D φ i) := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDC : HasCompactSupport (D φ i) := hC.fderiv_apply ℝ _
  simp only [smul_neg, smul_add, integral_neg]
  rw [integral_add (testIntegrable hg hφ.continuous hC) (testIntegrable hg' hφ.continuous hC),
    integral_add (testIntegrable hf hD hDC) (testIntegrable hf' hD hDC),
    h φ hφ hC hSupp, h' φ hφ hC hSupp, ← neg_add]

private theorem flatReadWeak {O : Set E4} {f g : Fin 4 → Fin 4 → E4 → V} {j : Fin 4}
    (hf : ∀ i l, MemLp (f i l) 2 (volume.restrict O))
    (hg : ∀ i l, MemLp (g i l) 2 (volume.restrict O))
    (h : ∀ i l, weakSixLocalDirection O (f i l) (g i l) j) (a : Fin 4) :
    weakSixLocalDirection O
      (fun x => flatRead (fun i l => f i l x) a) (fun x => flatRead (fun i l => g i l x) a) j := by
  refine a.cases ?_ (fun a => ?_)
  · intro φ _ _ _
    simp [flatRead]
  · refine a.cases ?_ (fun t => ?_)
    · simpa only [flatRead, Fin.cases_succ, Fin.cases_zero, flatPairRead] using
        negAddWeak (hf 0 1) (hg 0 1) (hf 2 3) (hg 2 3) (h 0 1) (h 2 3)
    · refine t.cases ?_ (fun a => ?_)
      · simpa only [flatRead, Fin.cases_succ, Fin.cases_zero, flatPairRead] using
          negAddWeak (hf 0 2) (hg 0 2) (hf 3 1) (hg 3 1) (h 0 2) (h 3 1)
      · simpa only [flatRead, Fin.cases_succ, Fin.cases_zero, flatPairRead] using
          negAddWeak (hf 0 3) (hg 0 3) (hf 1 2) (hg 1 2) (h 0 3) (h 1 2)

theorem the_actual_flat_coulomb_forcing_keeps_its_same_ordered_weak_rows :
    ExpectedActualFlatCoulombForcingKeepsItsSameOrderedWeakRows := by
  intro d b x₀ R r m J W O μW μO splits H Q hr hrR hBall hm hLp hWeak
  let K := Metric.closedBall x₀ r
  have hR : 0 < R := hr.trans hrR
  have hKW : K ⊆ W := Metric.closedBall_subset_ball hrR
  have hWB : W ⊆ Ball := Metric.ball_subset_closedBall.trans hBall
  have hOK : O ⊆ K := Metric.ball_subset_closedBall
  have hO : MeasurableSet O := Metric.isOpen_ball.measurableSet
  have hsuc (s : Word) (i : Fin 4) (hs : s.length < m) : (i :: s).length ≤ m :=
    Nat.succ_le_of_lt hs
  let e := b.repr
  let L := e.toContinuousLinearEquiv.toContinuousLinearMap
  let L' := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let j := fun (a : Fin 4) (s : Word) x => L (J s a x)
  obtain ⟨χ, η, _, _, _, _, _, hηW, _, _, hApprox⟩ :=
    the_actual_local_ordered_weak_rows_have_their_same_supported_smooth_core
      d x₀ R K hR hBall (isCompact_closedBall _ _) hKW
  have hCoordinate (a : Fin 4) := hApprox m (j a)
    (fun s hs => L.comp_memLp' (hLp s hs a))
    (fun s i hs => mapWeakDirection L (hLp s hs.le a) (hLp (i :: s) (hsuc s i hs) a)
      (fun φ hφ hC hT => (hWeak s hs).2.2 φ hφ hC hT i a))
  choose F hF using hCoordinate

  let Fv := fun a n => L' ∘ F a n
  let A := fun (a : Fin 4) (s : Word) x =>
    ((splits s).map (fun p => orderedDerivative p.1 χ x • j a p.2 x)).sum
  let Av := fun a s => L' ∘ A a s
  have hSmooth (a : Fin 4) (n : ℕ) :
      ContDiff ℝ ∞ (Fv a n) ∧ HasCompactSupport (Fv a n) ∧ tsupport (Fv a n) ⊆ Ball := by
    obtain ⟨hS, hC, hSupport⟩ := (hF a).1 n
    have hSub : tsupport (Fv a n) ⊆ tsupport (F a n) := by
      apply closure_mono
      intro x hx hzero
      exact hx (by simp only [Fv, Function.comp_apply, hzero, map_zero])
    exact ⟨L'.contDiff.comp hS, hC.of_isClosed_subset (isClosed_tsupport _) hSub,
      hSub.trans (hSupport.trans (hηW.trans hWB))⟩
  have hSame (a : Fin 4) (s : Word) (hs : s.length ≤ m) :
      EqOn (Av a s) (J s a) O := by
    intro x hx
    have hEq : A a s x = j a s x := ((hF a).2 s hs).1 (hOK hx)
    change e.symm (A a s x) = J s a x
    rw [hEq]
    exact e.symm_apply_apply _
  have hOrdered (a : Fin 4) (s : Word) (hs : s.length ≤ m) :
      MemLp (Av a s) 2 volume ∧
        Tendsto (fun n => eLpNorm (fun x => orderedDerivative s (Fv a n) x - Av a s x) 2 volume)
          atTop (𝓝 0) := by
    obtain ⟨_, _, hA, hFs, hLim⟩ := (hF a).2 s hs
    refine ⟨L'.comp_memLp' hA, hLim.congr' ?_⟩
    filter_upwards with n
    exact (mapOrderedNorm e.symm s ((hF a).1 n).1 (hFs n) hA).symm
  let HC := fun s a b x => ((splits s).map (fun p =>
    bracket (Av a p.1 x) (Av b p.2 x))).sum
  have hProduct (a b : Fin 4) :=
    the_actual_bilinear_ordered_weak_rows_keep_their_same_sobolev_limit
      V V V m bracket (Fv a) (Fv b) (Av a) (Av b)
      hm (hSmooth a) (hSmooth b) (hOrdered a) (hOrdered b)
  have hLengths (s : Word) : ∀ p ∈ splits s, p.1.length ≤ s.length ∧ p.2.length ≤ s.length := by
    induction s with
    | nil =>
      intro p hp
      simp only [splits, List.foldr_nil, List.mem_singleton] at hp
      subst p
      exact ⟨by simp, by simp⟩
    | cons i s ih =>
      intro p hp
      change p ∈ (splits s).map (fun a => (i :: a.1, a.2)) ++
        (splits s).map (fun a => (a.1, i :: a.2)) at hp
      rcases List.mem_append.mp hp with hLeft | hRight
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hLeft
        exact ⟨Nat.succ_le_succ (ih q hq).1, ((ih q hq).2).trans (Nat.le_succ _)⟩
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hRight
        exact ⟨((ih q hq).1).trans (Nat.le_succ _), Nat.succ_le_succ (ih q hq).2⟩
  have hProductsAgree (s : Word) (hs : s.length ≤ m) (a b : Fin 4) :
      EqOn (HC s a b) (H s a b) O := by
    intro x hx
    change ((splits s).map (fun p => bracket (Av a p.1 x) (Av b p.2 x))).sum =
      ((splits s).map (fun p => bracket (J p.1 a x) (J p.2 b x))).sum
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    rw [hSame a p.1 ((hLengths s p hp).1.trans hs) hx,
      hSame b p.2 ((hLengths s p hp).2.trans hs) hx]
  have hPairLp (s : Word) (hs : s.length ≤ m) (a b : Fin 4) : MemLp (H s a b) 2 μO := by
    have hHC : MemLp (HC s a b) 2 μO := MemLp.restrict O ((hProduct a b).1 s hs).1
    exact MemLp.ae_eq ((ae_restrict_mem hO).mono fun _ hx => hProductsAgree s hs a b hx) hHC
  have hPairWeak (s : Word) (i : Fin 4) (hs : s.length < m) (a b : Fin 4) :
      weakSixLocalDirection O (H s a b) (H (i :: s) a b) i :=
    weakDirectionOnSubwindow hO (hProductsAgree s hs.le a b) (hProductsAgree (i :: s) (hsuc s i hs) a b)
      ((hProduct a b).2 s i hs)
  have hQLp (s : Word) (hs : s.length ≤ m) (a : Fin 4) : MemLp (Q s a) 2 μO :=
    flatReadLp (hPairLp s hs) a
  refine ⟨?_, hQLp, ?_⟩
  · intro a x
    simp [Q, H, splits, quadraticRead]
  · intro s hs
    refine ⟨hQLp s hs.le, fun i a => hQLp (i :: s) (hsuc s i hs) a, ?_⟩
    intro φ hφ hC hT i a
    exact flatReadWeak (hPairLp s hs.le) (hPairLp (i :: s) (hsuc s i hs))
      (hPairWeak s i hs) a φ hφ hC hT

end KnotHolonomy.ProofExecution20261113.OriginalFlatCoulombForcingKeepsItsActualOrderedWeakRows
