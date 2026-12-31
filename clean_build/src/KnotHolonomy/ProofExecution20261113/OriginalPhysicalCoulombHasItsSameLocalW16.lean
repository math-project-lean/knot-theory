import KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalQuantitativeLocalBootstrap
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open Set MeasureTheory
open scoped ENNReal ContDiff _root_.Topology Matrix BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoulombHasItsSameLocalW16

def physicalVolume (O : Set E4) (d : E4 → ℝ) : Measure E4 :=
  (volume.restrict O).withDensity (fun x => ENNReal.ofReal (d x))

def coordinateDerivative (φ : E4 → ℝ) (i : Fin 4) (x : E4) : ℝ :=
  fderiv ℝ φ x (basis i)

def physicalWeakJet (O : Set E4) (d u J : E4 → ℝ) (i : Fin 4) : Prop :=
  let μ := physicalVolume O d
  ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
    Integrable (fun x => J x * φ x) μ ∧
    Integrable (fun x => u x * (coordinateDerivative φ i x +
      φ x * (coordinateDerivative d i x / d x))) μ ∧
    (∫ x, J x * φ x ∂μ) =
      -(∫ x, u x * (coordinateDerivative φ i x + φ x * (coordinateDerivative d i x / d x)) ∂μ)

def lebesgueWeakJet (O : Set E4) (u J : E4 → ℝ) (i : Fin 4) : Prop :=
  let μ : Measure E4 := volume.restrict O
  ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
    Integrable (fun x => J x * φ x) μ ∧
    Integrable (fun x => u x * coordinateDerivative φ i x) μ ∧
    (∫ x, J x * φ x ∂μ) = -(∫ x, u x * coordinateDerivative φ i x ∂μ)

private theorem finset_one_sub_bump_prod_props
    (r : E4 → ℝ) (f : ∀ c : E4, ContDiffBump c)
    (hrIn : ∀ c, (f c).rIn = r c) (hrOut : ∀ c, (f c).rOut = 2 * r c)
    (s : Finset E4) :
    ContDiff ℝ ∞ (fun x : E4 => ∏ c ∈ s, (1 - (f c) x)) ∧
    (∀ x : E4, 0 ≤ ∏ c ∈ s, (1 - (f c) x) ∧ ∏ c ∈ s, (1 - (f c) x) ≤ 1) ∧
    (∀ x ∈ ⋃ c ∈ s, Metric.ball c (r c), ∏ c ∈ s, (1 - (f c) x) = 0) ∧
    (∀ x : E4, (∀ c ∈ s, x ∉ Metric.closedBall c (2 * r c)) →
      ∏ c ∈ s, (1 - (f c) x) = 1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using (contDiff_const (c := (1 : ℝ))), fun _ => by simp, ?_, fun _ _ => by simp⟩
    intro x hx
    simp at hx
  | @insert c s hcs ih =>
    obtain ⟨ihSmooth, ihBounds, ihZero, ihOne⟩ := ih
    have hFacSmooth : ContDiff ℝ ∞ (fun x : E4 => 1 - (f c) x) :=
      contDiff_const.sub ((f c).contDiff (n := (⊤ : ℕ∞)))
    have hFacBounds : ∀ x : E4, 0 ≤ 1 - (f c) x ∧ 1 - (f c) x ≤ 1 := fun x =>
      ⟨sub_nonneg.mpr (f c).le_one, sub_le_self 1 (f c).nonneg⟩
    have hProdEq : (fun x : E4 => ∏ y ∈ insert c s, (1 - (f y) x)) =
        (fun x : E4 => (1 - (f c) x) * ∏ y ∈ s, (1 - (f y) x)) := by
      funext x
      exact Finset.prod_insert hcs
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hProdEq]
      exact hFacSmooth.mul ihSmooth
    · intro x
      rw [Finset.prod_insert hcs]
      obtain ⟨h1, h2⟩ := hFacBounds x
      obtain ⟨h3, h4⟩ := ihBounds x
      exact ⟨mul_nonneg h1 h3, by nlinarith⟩
    · intro x hx
      rw [Finset.prod_insert hcs]
      simp only [Set.mem_iUnion, Finset.mem_insert, exists_prop] at hx
      rcases hx with ⟨y, rfl | hys, hxy⟩
      · have hxCl : x ∈ Metric.closedBall y (f y).rIn := by
          rw [hrIn y]
          exact Metric.ball_subset_closedBall hxy
        rw [(f y).one_of_mem_closedBall hxCl, sub_self, zero_mul]
      · have hxU : x ∈ ⋃ z ∈ s, Metric.ball z (r z) := by
          simp only [Set.mem_iUnion, exists_prop]
          exact ⟨y, hys, hxy⟩
        rw [ihZero x hxU, mul_zero]
    · intro x hxOut
      rw [Finset.prod_insert hcs]
      have hxNotC : x ∉ Metric.closedBall c (2 * r c) := hxOut c (Finset.mem_insert_self c s)
      have hxNotSupp : x ∉ tsupport (f c) := by
        rw [(f c).tsupport_eq, hrOut c]
        exact hxNotC
      have hfc0 : (f c) x = 0 := by
        by_contra hne
        exact hxNotSupp (subset_closure hne)
      have ih1 : ∏ y ∈ s, (1 - (f y) x) = 1 :=
        ihOne x (fun y hy => hxOut y (Finset.mem_insert_of_mem hy))
      rw [hfc0, sub_zero, ih1, mul_one]

theorem the_same_density_has_a_positive_smooth_extension_near_each_test :
  ∀ (O K : Set E4) (d : E4 → ℝ), IsOpen O → IsCompact K → K ⊆ O →
    ContDiffOn ℝ ∞ d O → (∀ x ∈ O, 0 < d x) →
    ∃ (U : Set E4) (D : E4 → ℝ),
      IsOpen U ∧ K ⊆ U ∧ U ⊆ O ∧ ContDiff ℝ ∞ D ∧ (∀ x, 0 < D x) ∧ EqOn D d U := by
  intro O K d hO hK hKO hd hdPos
  classical
  have hRadEx : ∀ x : E4, ∃ r : ℝ, 0 < r ∧ (x ∈ O → Metric.closedBall x (2 * r) ⊆ O) := by
    intro x
    by_cases hx : x ∈ O
    · obtain ⟨δ, hδ, hBall⟩ := Metric.isOpen_iff.mp hO x hx
      refine ⟨δ / 3, by linarith, fun _ => ?_⟩
      exact (Metric.closedBall_subset_ball (by linarith : 2 * (δ / 3) < δ)).trans hBall
    · exact ⟨1, zero_lt_one, fun h => absurd h hx⟩
  let r : E4 → ℝ := fun x => Classical.choose (hRadEx x)
  have hrPos : ∀ x : E4, 0 < r x := fun x => (Classical.choose_spec (hRadEx x)).1
  have hrSub : ∀ x ∈ O, Metric.closedBall x (2 * r x) ⊆ O :=
    fun x hx => (Classical.choose_spec (hRadEx x)).2 hx
  let f : ∀ c : E4, ContDiffBump c := fun c =>
    { rIn := r c
      rOut := 2 * r c
      rIn_pos := hrPos c
      rIn_lt_rOut := by linarith [hrPos c] }
  have hCover : K ⊆ ⋃ c : K, Metric.ball (c : E4) (r c) := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hrPos x)⟩
  obtain ⟨t, htCover⟩ := hK.elim_finite_subcover
    (fun c : K => Metric.ball (c : E4) (r c))
    (fun _ => Metric.isOpen_ball) hCover
  let s : Finset E4 := t.image Subtype.val
  have hsMemK : ∀ c ∈ s, c ∈ K := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨⟨y, hy⟩, _, rfl⟩
    exact hy
  let U : Set E4 := ⋃ c ∈ s, Metric.ball c (r c)
  have hUOpen : IsOpen U := isOpen_biUnion (fun _ _ => Metric.isOpen_ball)
  have hKU : K ⊆ U := by
    intro x hx
    have hx' := htCover hx
    simp only [Set.mem_iUnion, exists_prop] at hx'
    rcases hx' with ⟨⟨c, hcK⟩, hct, hxc⟩
    simp only [U, Set.mem_iUnion, exists_prop]
    exact ⟨c, Finset.mem_image_of_mem Subtype.val hct, hxc⟩
  let S : Set E4 := ⋃ c ∈ s, Metric.closedBall c (2 * r c)
  have hSClosed : IsClosed S := by
    dsimp [S]
    induction s using Finset.induction_on with
    | empty => simp
    | @insert c t _ ih =>
      have heq : (⋃ x ∈ insert c t, Metric.closedBall x (2 * r x)) =
          Metric.closedBall c (2 * r c) ∪ ⋃ x ∈ t, Metric.closedBall x (2 * r x) := by
        ext y
        simp
      rw [heq]
      exact Metric.isClosed_closedBall.union ih
  have hSO : S ⊆ O := by
    intro x hx
    simp only [S, Set.mem_iUnion, exists_prop] at hx
    rcases hx with ⟨c, hcs, hxc⟩
    exact hrSub c (hKO (hsMemK c hcs)) hxc
  have hUO : U ⊆ O := by
    intro x hx
    simp only [U, Set.mem_iUnion, exists_prop] at hx
    rcases hx with ⟨c, hcs, hxc⟩
    have hxCl : x ∈ Metric.closedBall c (2 * r c) :=
      (Metric.ball_subset_ball (by linarith [hrPos c] : r c ≤ 2 * r c)).trans
        Metric.ball_subset_closedBall hxc
    exact hrSub c (hKO (hsMemK c hcs)) hxCl
  obtain ⟨hProdSmooth, hProdBounds, hProdZero, hProdOne⟩ :=
    finset_one_sub_bump_prod_props r f (fun _ => rfl) (fun _ => rfl) s
  let η : E4 → ℝ := fun x => 1 - ∏ c ∈ s, (1 - (f c) x)
  have hηSmooth : ContDiff ℝ ∞ η := contDiff_const.sub hProdSmooth
  have hηBounds : ∀ x : E4, 0 ≤ η x ∧ η x ≤ 1 := fun x => by
    obtain ⟨h1, h2⟩ := hProdBounds x
    exact ⟨sub_nonneg.mpr h2, sub_le_self 1 h1⟩
  have hηOneU : ∀ x ∈ U, η x = 1 := fun x hx => by
    dsimp [η]
    rw [hProdZero x hx, sub_zero]
  have hηSuppSub : tsupport η ⊆ S := by
    have hSub : Function.support η ⊆ S := by
      intro x hx
      by_contra hxS
      have hOut : ∀ c ∈ s, x ∉ Metric.closedBall c (2 * r c) := by
        intro c hcs hxc
        exact hxS (Set.mem_biUnion hcs hxc)
      have hη0 : η x = 0 := by
        dsimp [η]
        rw [hProdOne x hOut, sub_self]
      exact hx hη0
    exact closure_minimal hSub hSClosed
  have hηSuppO : tsupport η ⊆ O := hηSuppSub.trans hSO
  let D : E4 → ℝ := fun x => η x * d x + (1 - η x)
  have hDSmooth : ContDiff ℝ ∞ D := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxO : x ∈ O
    · exact (hηSmooth.contDiffAt.mul (hd.contDiffAt (hO.mem_nhds hxO))).add
        (contDiffAt_const.sub hηSmooth.contDiffAt)
    · have hxNotSupp : x ∉ tsupport η := fun h => hxO (hηSuppO h)
      have hOpenCompl : IsOpen (tsupport η)ᶜ := (isClosed_tsupport η).isOpen_compl
      have hEq1 : D =ᶠ[𝓝 x] (fun _ : E4 => (1 : ℝ)) := by
        filter_upwards [hOpenCompl.mem_nhds hxNotSupp] with y hy
        have hηy : η y = 0 := by
          by_contra hne
          exact hy (subset_closure hne)
        simp only [D, hηy, zero_mul, sub_zero, zero_add]
      exact contDiffAt_const.congr_of_eventuallyEq hEq1
  have hDPos : ∀ x : E4, 0 < D x := by
    intro x
    by_cases hxO : x ∈ O
    · obtain ⟨h0, h1⟩ := hηBounds x
      have hdx : 0 < d x := hdPos x hxO
      by_cases hη0 : η x = 0
      · simp [D, hη0]
      · have hηpos : 0 < η x := lt_of_le_of_ne h0 (Ne.symm hη0)
        have h1' : 0 ≤ 1 - η x := sub_nonneg.mpr h1
        have h2' : 0 < η x * d x := mul_pos hηpos hdx
        dsimp [D]
        linarith
    · have hxNotSupp : x ∉ tsupport η := fun h => hxO (hηSuppO h)
      have hη0 : η x = 0 := by
        by_contra hne
        exact hxNotSupp (subset_closure hne)
      simp [D, hη0]
  have hDEq : EqOn D d U := by
    intro x hx
    simp only [D, hηOneU x hx, one_mul, sub_self, add_zero]
  exact ⟨U, D, hUOpen, hKU, hUO, hDSmooth, hDPos, hDEq⟩

private theorem physical_lebesgue_pointwise_identities
    {O U : Set E4} {d D u J φ ψ : E4 → ℝ} (i : Fin 4)
    (hU : IsOpen U) (hφSupp : tsupport φ ⊆ U)
    (hdPos : ∀ x ∈ O, 0 < d x)
    (hφSmooth : ContDiff ℝ ∞ φ) (hDSmooth : ContDiff ℝ ∞ D)
    (hDEq : EqOn D d U) (hψEq : ∀ x : E4, ψ x = φ x * D x) :
    (∀ x ∈ O, d x * (J x * φ x) = J x * ψ x) ∧
    (∀ x ∈ O, d x * (u x * (coordinateDerivative φ i x +
      φ x * (coordinateDerivative d i x / d x))) = u x * coordinateDerivative ψ i x) := by
  have hψSuppSub : tsupport ψ ⊆ tsupport φ := by
    apply closure_mono
    intro x hx
    rw [Function.mem_support, hψEq x] at hx
    exact left_ne_zero_of_mul hx
  constructor
  · intro x hxO
    by_cases hxU : x ∈ U
    · rw [hψEq x, hDEq hxU]
      ring
    · have hxNotφ : x ∉ tsupport φ := fun h => hxU (hφSupp h)
      have hxNotψ : x ∉ tsupport ψ := fun h => hxNotφ (hψSuppSub h)
      have hφ0 : φ x = 0 := by by_contra h; exact hxNotφ (subset_closure h)
      have hψ0 : ψ x = 0 := by by_contra h; exact hxNotψ (subset_closure h)
      rw [hφ0, hψ0]
      ring
  · intro x hxO
    by_cases hxU : x ∈ U
    · have hφAt : HasFDerivAt φ (fderiv ℝ φ x) x :=
        (hφSmooth.differentiable (by simp)).differentiableAt.hasFDerivAt
      have hDAt : HasFDerivAt D (fderiv ℝ D x) x :=
        (hDSmooth.differentiable (by simp)).differentiableAt.hasFDerivAt
      have hψAt : HasFDerivAt ψ (φ x • fderiv ℝ D x + D x • fderiv ℝ φ x) x := by
        have hfun : ψ = φ * D := funext hψEq
        rw [hfun]
        exact hφAt.mul hDAt
      have hEvD : D =ᶠ[𝓝 x] d := Filter.mem_of_superset (hU.mem_nhds hxU) hDEq
      have hFDerivD : fderiv ℝ D x = fderiv ℝ d x := hEvD.fderiv_eq (𝕜 := ℝ)
      have hDerivψ : coordinateDerivative ψ i x =
          φ x * coordinateDerivative d i x + d x * coordinateDerivative φ i x := by
        unfold coordinateDerivative
        rw [hψAt.fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
          hFDerivD, hDEq hxU]
      have hdxNe : d x ≠ 0 := ne_of_gt (hdPos x hxO)
      rw [hDerivψ]
      field_simp [hdxNe]
      ring
    · have hxNotφ : x ∉ tsupport φ := fun h => hxU (hφSupp h)
      have hxNotψ : x ∉ tsupport ψ := fun h => hxNotφ (hψSuppSub h)
      have hφ0 : φ x = 0 := by by_contra h; exact hxNotφ (subset_closure h)
      have hDφ0 : coordinateDerivative φ i x = 0 := by
        unfold coordinateDerivative
        rw [fderiv_of_notMem_tsupport ℝ hxNotφ, zero_apply]
      have hDψ0 : coordinateDerivative ψ i x = 0 := by
        unfold coordinateDerivative
        rw [fderiv_of_notMem_tsupport ℝ hxNotψ, zero_apply]
      rw [hφ0, hDφ0, hDψ0]
      ring

theorem the_same_physical_density_preserves_the_actual_weak_jet :
  ∀ (O : Set E4) (d : E4 → ℝ) (a b : ℝ), IsOpen O → ContDiffOn ℝ ∞ d O →
    0 < a → (∀ x ∈ O, a ≤ d x ∧ d x ≤ b) →
    let μ : Measure E4 := volume.restrict O
    let μd := physicalVolume O d
    μd ≪ μ ∧ μ ≪ μd ∧
    (∀ (f : E4 → ℝ) (p : ℝ≥0∞), MemLp f p μd ↔ MemLp f p μ) ∧
    (∀ f : E4 → ℝ, eLpNorm f ⊤ μd = eLpNorm f ⊤ μ) ∧
    (∀ (f : E4 → ℝ) (p : ℝ≥0∞), p ≠ ⊤ →
      eLpNorm f p μ ≤ ENNReal.ofReal (a⁻¹) ^ p.toReal⁻¹ * eLpNorm f p μd ∧
      eLpNorm f p μd ≤ ENNReal.ofReal b ^ p.toReal⁻¹ * eLpNorm f p μ) ∧
    (∀ (u J : E4 → ℝ) (i : Fin 4), physicalWeakJet O d u J i ↔ lebesgueWeakJet O u J i) := by
  intro O d a b hO hd ha hab μ μd
  have hμd_ac : μd ≪ μ := withDensity_absolutelyContinuous μ _
  have hdAE : ∀ᵐ x ∂μ, a ≤ d x ∧ d x ≤ b := by
    filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
    exact hab x hx
  have hLeLower : ENNReal.ofReal a • μ ≤ μd := by
    rw [Measure.le_iff]
    intro s hs
    dsimp only [μd, physicalVolume]
    rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hs]
    have hAE : ∀ᵐ x ∂(μ.restrict s), ENNReal.ofReal a ≤ ENNReal.ofReal (d x) := by
      filter_upwards [ae_restrict_of_ae (s := s) hdAE] with x hx
      exact ENNReal.ofReal_le_ofReal hx.1
    calc
      ENNReal.ofReal a * μ s = ∫⁻ _ in s, ENNReal.ofReal a ∂μ := by
        rw [setLIntegral_const]
      _ ≤ ∫⁻ x in s, ENNReal.ofReal (d x) ∂μ := lintegral_mono_ae hAE
  have hLeUpper : μd ≤ ENNReal.ofReal b • μ := by
    rw [Measure.le_iff]
    intro s hs
    dsimp only [μd, physicalVolume]
    rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hs]
    have hAE : ∀ᵐ x ∂(μ.restrict s), ENNReal.ofReal (d x) ≤ ENNReal.ofReal b := by
      filter_upwards [ae_restrict_of_ae (s := s) hdAE] with x hx
      exact ENNReal.ofReal_le_ofReal hx.2
    calc
      ∫⁻ x in s, ENNReal.ofReal (d x) ∂μ ≤ ∫⁻ _ in s, ENNReal.ofReal b ∂μ :=
        lintegral_mono_ae hAE
      _ = ENNReal.ofReal b * μ s := by rw [setLIntegral_const]
  have hLeInv : μ ≤ ENNReal.ofReal (a⁻¹) • μd := by
    rw [Measure.le_iff']
    intro s
    have h1 := Measure.le_iff'.mp hLeLower s
    rw [Measure.smul_apply, smul_eq_mul] at h1 ⊢
    have hMul : ENNReal.ofReal (a⁻¹) * ENNReal.ofReal a = 1 := by
      rw [← ENNReal.ofReal_mul (le_of_lt (inv_pos.mpr ha)), inv_mul_cancel₀ (ne_of_gt ha),
        ENNReal.ofReal_one]
    calc
      μ s = 1 * μ s := (one_mul _).symm
      _ = (ENNReal.ofReal (a⁻¹) * ENNReal.ofReal a) * μ s := by rw [hMul]
      _ = ENNReal.ofReal (a⁻¹) * (ENNReal.ofReal a * μ s) := by rw [mul_assoc]
      _ ≤ ENNReal.ofReal (a⁻¹) * μd s := mul_le_mul' le_rfl h1
  have hμ_ac : μ ≪ μd := Measure.AbsolutelyContinuous.mk fun s _ hs =>
    le_antisymm ((Measure.le_iff'.mp hLeInv s).trans (by simp [Measure.smul_apply, hs])) zero_le
  have hAInvNe : ENNReal.ofReal (a⁻¹) ≠ 0 := by
    simpa [ENNReal.ofReal_eq_zero] using inv_pos.mpr ha
  have hLpBounds : ∀ (f : E4 → ℝ) (p : ℝ≥0∞), p ≠ ⊤ →
      eLpNorm f p μ ≤ ENNReal.ofReal (a⁻¹) ^ p.toReal⁻¹ * eLpNorm f p μd ∧
      eLpNorm f p μd ≤ ENNReal.ofReal b ^ p.toReal⁻¹ * eLpNorm f p μ := by
    intro f p _hpTop
    rcases O.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · have hμ0 : μ = 0 := by simp [μ]
      have hμd0 : μd = 0 := by simp [μd, physicalVolume]
      simp [hμ0, hμd0]
    · have hbPos : 0 < b := lt_of_lt_of_le ha ((hab x₀ hx₀).1.trans (hab x₀ hx₀).2)
      have hbNe : ENNReal.ofReal b ≠ 0 := by
        simpa [ENNReal.ofReal_eq_zero] using hbPos
      have hExp : (1 / p).toReal = p.toReal⁻¹ := by
        rw [one_div, ENNReal.toReal_inv]
      constructor
      · calc
          eLpNorm f p μ ≤ eLpNorm f p (ENNReal.ofReal (a⁻¹) • μd) :=
            eLpNorm_mono_measure f hLeInv
          _ = ENNReal.ofReal (a⁻¹) ^ (1 / p).toReal • eLpNorm f p μd :=
            eLpNorm_smul_measure_of_ne_zero hAInvNe f p μd
          _ = ENNReal.ofReal (a⁻¹) ^ p.toReal⁻¹ * eLpNorm f p μd := by
            rw [hExp, smul_eq_mul]
      · calc
          eLpNorm f p μd ≤ eLpNorm f p (ENNReal.ofReal b • μ) :=
            eLpNorm_mono_measure f hLeUpper
          _ = ENNReal.ofReal b ^ (1 / p).toReal • eLpNorm f p μ :=
            eLpNorm_smul_measure_of_ne_zero hbNe f p μ
          _ = ENNReal.ofReal b ^ p.toReal⁻¹ * eLpNorm f p μ := by
            rw [hExp, smul_eq_mul]
  have hTopEq : ∀ f : E4 → ℝ, eLpNorm f ⊤ μd = eLpNorm f ⊤ μ := by
    intro f
    rcases O.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · have hμ0 : μ = 0 := by simp [μ]
      have hμd0 : μd = 0 := by simp [μd, physicalVolume]
      simp [hμ0, hμd0]
    · have hbPos : 0 < b := lt_of_lt_of_le ha ((hab x₀ hx₀).1.trans (hab x₀ hx₀).2)
      have hbNe : ENNReal.ofReal b ≠ 0 := by
        simpa [ENNReal.ofReal_eq_zero] using hbPos
      apply le_antisymm
      · calc
          eLpNorm f ⊤ μd ≤ eLpNorm f ⊤ (ENNReal.ofReal b • μ) :=
            eLpNorm_mono_measure f hLeUpper
          _ = ENNReal.ofReal b ^ (1 / (⊤ : ℝ≥0∞)).toReal • eLpNorm f ⊤ μ :=
            eLpNorm_smul_measure_of_ne_zero hbNe f ⊤ μ
          _ = eLpNorm f ⊤ μ := by simp
      · calc
          eLpNorm f ⊤ μ ≤ eLpNorm f ⊤ (ENNReal.ofReal (a⁻¹) • μd) :=
            eLpNorm_mono_measure f hLeInv
          _ = ENNReal.ofReal (a⁻¹) ^ (1 / (⊤ : ℝ≥0∞)).toReal • eLpNorm f ⊤ μd :=
            eLpNorm_smul_measure_of_ne_zero hAInvNe f ⊤ μd
          _ = eLpNorm f ⊤ μd := by simp
  have hMemIff : ∀ (f : E4 → ℝ) (p : ℝ≥0∞), MemLp f p μd ↔ MemLp f p μ := by
    intro f p
    constructor
    · intro hf
      by_cases hpTop : p = ⊤
      · subst hpTop
        change eLpNorm f ⊤ μ < ⊤
        rw [← hTopEq f]
        exact hf.eLpNorm_lt_top
      · exact lt_of_le_of_lt (hLpBounds f p hpTop).1
          (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
            hf.eLpNorm_lt_top)
    · intro hf
      by_cases hpTop : p = ⊤
      · subst hpTop
        change eLpNorm f ⊤ μd < ⊤
        rw [hTopEq f]
        exact hf.eLpNorm_lt_top
      · exact lt_of_le_of_lt (hLpBounds f p hpTop).2
          (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
            hf.eLpNorm_lt_top)
  have hdAEMeas : AEMeasurable d μ := hd.continuousOn.aemeasurable hO.measurableSet
  have hdNNMeas : AEMeasurable (fun x : E4 => Real.toNNReal (d x)) μ :=
    hdAEMeas.real_toNNReal
  have hdENNMeas : AEMeasurable (fun x : E4 => ENNReal.ofReal (d x)) μ :=
    hdAEMeas.ennreal_ofReal
  have hdENNFin : ∀ᵐ x ∂μ, ENNReal.ofReal (d x) < ⊤ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  have hWithDensityBridge : ∀ (g h : E4 → ℝ),
      (∀ x ∈ O, d x * g x = h x) →
      (Integrable g μd ↔ Integrable h μ) ∧ (∫ x, g x ∂μd) = (∫ x, h x ∂μ) := by
    intro g h hgh
    have hEqNN : (fun x : E4 => Real.toNNReal (d x) • g x) =ᵐ[μ] h := by
      filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
      have hdxNonneg : 0 ≤ d x := le_of_lt (lt_of_lt_of_le ha (hab x hx).1)
      change (Real.toNNReal (d x) : ℝ) * g x = h x
      rw [Real.coe_toNNReal (d x) hdxNonneg]
      exact hgh x hx
    have hEqToReal : (fun x : E4 => (ENNReal.ofReal (d x)).toReal • g x) =ᵐ[μ] h := by
      filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
      have hdxNonneg : 0 ≤ d x := le_of_lt (lt_of_lt_of_le ha (hab x hx).1)
      rw [smul_eq_mul, ENNReal.toReal_ofReal hdxNonneg]
      exact hgh x hx
    constructor
    · calc
        Integrable g μd
            ↔ Integrable (fun x : E4 => Real.toNNReal (d x) • g x) μ :=
              integrable_withDensity_iff_integrable_smul₀ hdNNMeas
        _ ↔ Integrable h μ := integrable_congr hEqNN
    · calc
        (∫ x, g x ∂μd) = ∫ x, (ENNReal.ofReal (d x)).toReal • g x ∂μ :=
          integral_withDensity_eq_integral_toReal_smul₀ hdENNMeas hdENNFin g
        _ = ∫ x, h x ∂μ := integral_congr_ae hEqToReal
  have hWeakIff : ∀ (u J : E4 → ℝ) (i : Fin 4),
      physicalWeakJet O d u J i ↔ lebesgueWeakJet O u J i := by
    intro u J i
    have hdPos : ∀ x ∈ O, 0 < d x := fun x hx => lt_of_lt_of_le ha (hab x hx).1
    constructor
    · intro hPhys ψ hψSmooth hψSupp hψSub
      obtain ⟨U, D, hUOpen, hψU, hUO, hDSmooth, hDPos, hDEq⟩ :=
        the_same_density_has_a_positive_smooth_extension_near_each_test
          O (tsupport ψ) d hO hψSupp hψSub hd hdPos
      let φ : E4 → ℝ := fun x => ψ x / D x
      have hφSmooth : ContDiff ℝ ∞ φ := hψSmooth.div hDSmooth (fun x => ne_of_gt (hDPos x))
      have hφMul : φ = ψ * fun x => (D x)⁻¹ := by
        funext x
        exact div_eq_mul_inv (ψ x) (D x)
      have hφSupp : HasCompactSupport φ := by
        rw [hφMul]
        exact hψSupp.mul_right
      have hφSubψ : tsupport φ ⊆ tsupport ψ := by
        apply closure_mono
        intro x hx
        rw [Function.mem_support, hφMul] at hx
        exact left_ne_zero_of_mul hx
      have hφSubO : tsupport φ ⊆ O := hφSubψ.trans hψSub
      have hψEq : ∀ x : E4, ψ x = φ x * D x := fun x =>
        (div_mul_cancel₀ (ψ x) (ne_of_gt (hDPos x))).symm
      obtain ⟨hPt1, hPt2⟩ := physical_lebesgue_pointwise_identities i hUOpen
        (hφSubψ.trans hψU) hdPos hφSmooth hDSmooth hDEq hψEq
      obtain ⟨hInt1, hEq1⟩ := hWithDensityBridge
        (fun x => J x * φ x) (fun x => J x * ψ x) hPt1
      obtain ⟨hInt2, hEq2⟩ := hWithDensityBridge
        (fun x => u x * (coordinateDerivative φ i x +
          φ x * (coordinateDerivative d i x / d x)))
        (fun x => u x * coordinateDerivative ψ i x) hPt2
      obtain ⟨hJφ, huφ, hIdφ⟩ := hPhys φ hφSmooth hφSupp hφSubO
      exact ⟨hInt1.mp hJφ, hInt2.mp huφ, hEq1.symm.trans (hIdφ.trans (congrArg Neg.neg hEq2))⟩
    · intro hLeb φ hφSmooth hφSupp hφSub
      obtain ⟨U, D, hUOpen, hφU, hUO, hDSmooth, _hDPos, hDEq⟩ :=
        the_same_density_has_a_positive_smooth_extension_near_each_test
          O (tsupport φ) d hO hφSupp hφSub hd hdPos
      let ψ : E4 → ℝ := fun x => φ x * D x
      have hψSmooth : ContDiff ℝ ∞ ψ := hφSmooth.mul hDSmooth
      have hψSupp : HasCompactSupport ψ := hφSupp.mul_right
      have hψSubφ : tsupport ψ ⊆ tsupport φ := by
        apply closure_mono
        intro x hx
        rw [Function.mem_support] at hx
        exact left_ne_zero_of_mul hx
      have hψSubO : tsupport ψ ⊆ O := hψSubφ.trans hφSub
      obtain ⟨hPt1, hPt2⟩ := physical_lebesgue_pointwise_identities i hUOpen
        hφU hdPos hφSmooth hDSmooth hDEq (fun _ => rfl)
      obtain ⟨hInt1, hEq1⟩ := hWithDensityBridge
        (fun x => J x * φ x) (fun x => J x * ψ x) hPt1
      obtain ⟨hInt2, hEq2⟩ := hWithDensityBridge
        (fun x => u x * (coordinateDerivative φ i x +
          φ x * (coordinateDerivative d i x / d x)))
        (fun x => u x * coordinateDerivative ψ i x) hPt2
      obtain ⟨hJψ, huψ, hIdψ⟩ := hLeb ψ hψSmooth hψSupp hψSubO
      exact ⟨hInt1.mpr hJψ, hInt2.mpr huψ, hEq1.trans (hIdψ.trans (congrArg Neg.neg hEq2.symm))⟩
  exact ⟨hμd_ac, hμ_ac, hMemIff, hTopEq, hLpBounds, hWeakIff⟩

theorem the_actual_unit_ball_has_the_nested_bootstrap_cutoffs :
  (
    let O := Metric.ball (0 : E4) 1
    let O₁ := Metric.ball (0 : E4) (1 / 2)
    let O₂ := Metric.ball (0 : E4) (1 / 4)
    let K := Metric.closedBall (0 : E4) (3 / 4)
    let K₁ := Metric.closedBall (0 : E4) (3 / 8)
    let K_E := Metric.closedBall (0 : E4) 1
    IsOpen O ∧ IsOpen O₁ ∧ IsOpen O₂ ∧ IsCompact K ∧ IsCompact K₁ ∧ IsCompact K_E ∧
    K ⊆ O ∧ K₁ ⊆ O₁ ∧ O₁ ⊆ K ∧ O₂ ⊆ O₁ ∧ K ⊆ K_E ∧
    ∃ (χ₀ ρ χ₁ : E4 → ℝ),
      ContDiff ℝ ∞ χ₀ ∧ ContDiff ℝ ∞ ρ ∧ ContDiff ℝ ∞ χ₁ ∧
      tsupport χ₀ ⊆ K ∧ tsupport ρ ⊆ K ∧ tsupport χ₁ ⊆ K₁ ∧
      (∀ x, 0 ≤ ρ x ∧ ρ x ≤ 1) ∧
      (∀ x, χ₀ x ≠ 0 → ρ x = 1) ∧
      (∀ x ∈ O₁, χ₀ x = 1) ∧ (∀ x ∈ O₂, χ₁ x = 1)
  ) := by
  dsimp only
  refine ⟨Metric.isOpen_ball, Metric.isOpen_ball, Metric.isOpen_ball,
    isCompact_closedBall 0 (3 / 4), isCompact_closedBall 0 (3 / 8), isCompact_closedBall 0 1,
    Metric.closedBall_subset_ball (by norm_num),
    Metric.closedBall_subset_ball (by norm_num),
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num)),
    Metric.ball_subset_ball (by norm_num),
    Metric.closedBall_subset_closedBall (by norm_num), ?_⟩
  let bχ₀ : ContDiffBump (0 : E4) :=
    { rIn := 1 / 2
      rOut := 5 / 8
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  let bρ : ContDiffBump (0 : E4) :=
    { rIn := 5 / 8
      rOut := 3 / 4
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  let bχ₁ : ContDiffBump (0 : E4) :=
    { rIn := 1 / 4
      rOut := 3 / 8
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  refine ⟨bχ₀, bρ, bχ₁,
    bχ₀.contDiff (n := (⊤ : ℕ∞)), bρ.contDiff (n := (⊤ : ℕ∞)), bχ₁.contDiff (n := (⊤ : ℕ∞)),
    ?_, ?_, ?_,
    fun x => ⟨bρ.nonneg, bρ.le_one⟩, ?_, ?_, ?_⟩
  · rw [bχ₀.tsupport_eq]
    exact Metric.closedBall_subset_closedBall (by norm_num)
  · rw [bρ.tsupport_eq]
  · rw [bχ₁.tsupport_eq]
  · intro x hx
    have hxMem : x ∈ Metric.closedBall (0 : E4) bρ.rIn := by
      have h1 : x ∈ tsupport (bχ₀ : E4 → ℝ) := subset_closure hx
      rw [bχ₀.tsupport_eq] at h1
      exact h1
    exact bρ.one_of_mem_closedBall hxMem
  · intro x hx
    exact bχ₀.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
  · intro x hx
    exact bχ₁.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)

theorem the_same_local_coefficient_has_its_supported_linfty_extension :
  ∀ (O : Set E4) (f : E4 → ℝ) (C : ℝ), MeasurableSet O → AEMeasurable f (volume.restrict O) →
    0 ≤ C → (∀ᵐ x ∂(volume.restrict O), ‖f x‖ ≤ C) →
    ∃ F : Lp ℝ ⊤ (volume : Measure E4),
      ‖F‖ ≤ C ∧ (fun x : E4 => F x) =ᵐ[volume.restrict O] f ∧
      (fun x : E4 => F x) =ᵐ[volume.restrict Oᶜ] (0 : E4 → ℝ) := by
  intro O f C hO hf hC hBound
  let g : E4 → ℝ := O.indicator f
  have hgAEMeas : AEMeasurable g (volume : Measure E4) := by
    refine ⟨O.indicator (hf.mk f), hf.measurable_mk.indicator hO, ?_⟩
    have hEqO : ∀ᵐ x ∂(volume : Measure E4), x ∈ O → f x = hf.mk f x :=
      (ae_restrict_iff' hO).mp hf.ae_eq_mk
    filter_upwards [hEqO] with x hx
    by_cases hxO : x ∈ O
    · simp only [g, Set.indicator_of_mem hxO, hx hxO]
    · simp only [g, Set.indicator_of_notMem hxO]
  have hBoundGlobal : ∀ᵐ x ∂(volume : Measure E4), ‖g x‖ ≤ C := by
    have hBO : ∀ᵐ x ∂(volume : Measure E4), x ∈ O → ‖f x‖ ≤ C :=
      (ae_restrict_iff' hO).mp hBound
    filter_upwards [hBO] with x hx
    by_cases hxO : x ∈ O
    · simpa only [g, Set.indicator_of_mem hxO] using hx hxO
    · simpa only [g, Set.indicator_of_notMem hxO, norm_zero] using hC
  have hgMem : MemLp g ⊤ (volume : Measure E4) :=
    memLp_top_of_bound hgAEMeas.aestronglyMeasurable C hBoundGlobal
  let F : Lp ℝ ⊤ (volume : Measure E4) := hgMem.toLp g
  refine ⟨F, ?_, ?_, ?_⟩
  · dsimp [F]
    rw [Lp.norm_toLp, eLpNorm_exponent_top hgAEMeas.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (eLpNormEssSup_le_of_ae_bound hBoundGlobal)).trans_eq (ENNReal.toReal_ofReal hC)
  · filter_upwards [ae_restrict_of_ae (s := O) hgMem.coeFn_toLp, ae_restrict_mem hO] with x hx hxO
    simpa only [F, g, Set.indicator_of_mem hxO] using hx
  · filter_upwards [ae_restrict_of_ae (s := Oᶜ) hgMem.coeFn_toLp, ae_restrict_mem hO.compl] with x hx hxOc
    simpa only [F, g, Set.indicator_of_notMem hxOc, Pi.zero_apply] using hx

theorem the_same_physical_weak_coulomb_solution_has_its_local_w16 :
  (
    let μ : Measure E4 := volume;
      let S := fun (ξ : Fin 4 → ℝ) =>
        (!![-ξ 0, -ξ 1, -ξ 2, -ξ 3;
           -ξ 1,  ξ 0, -ξ 3,  ξ 2;
           -ξ 2,  ξ 3,  ξ 0, -ξ 1;
           -ξ 3, -ξ 2,  ξ 1,  ξ 0] : Matrix (Fin 4) (Fin 4) ℝ);
      let A := fun k : Fin 4 => S (Pi.single k (1 : ℝ));
      ∀ (p₂' p₃' r₄' r₁₂' p₆' : ENNReal)
        [Fact (1 ≤ (3 : ENNReal))] [Fact (1 ≤ (4 : ENNReal))]
        [Fact (1 ≤ (6 : ENNReal))] [Fact (1 ≤ (12 : ENNReal))]
        [Fact (1 ≤ (⊤ : ENNReal))]
        [Fact (1 ≤ p₂')] [Fact (1 ≤ p₃')] [Fact (1 ≤ r₄')]
        [Fact (1 ≤ r₁₂')] [Fact (1 ≤ p₆')]
        [ENNReal.HolderConjugate 2 p₂'] [ENNReal.HolderConjugate 3 p₃']
        [ENNReal.HolderConjugate 4 r₄'] [ENNReal.HolderConjugate 12 r₁₂']
        [ENNReal.HolderConjugate 6 p₆']
        [ENNReal.HolderTriple ⊤ 2 2] [ENNReal.HolderTriple ⊤ 3 3]
        [ENNReal.HolderTriple ⊤ 4 4] [ENNReal.HolderTriple ⊤ 6 6]
        [ENNReal.HolderTriple ⊤ 12 12] [ENNReal.HolderTriple 4 4 2]
        [ENNReal.HolderTriple 4 12 3] [ENNReal.HolderTriple 12 12 6],
      let X₃ := FourCoordinateWeakSobolevGraph.originalFourCoordinateWeakSobolevGraph 3 p₃' 12 r₁₂';
      let X₆ := FourCoordinateWeakSobolevGraph.originalFourCoordinateWeakSobolevGraph 6 p₆' 6 p₆';
      ∀ (m : ℕ), ∃ T : ℝ, 0 < T ∧
        let O := Metric.ball (0 : E4) 1;
        let O₁ := Metric.ball (0 : E4) (1 / 2);
        let O₂ := Metric.ball (0 : E4) (1 / 4);
        let K_E := Metric.closedBall (0 : E4) 1;
        ∀ (d : E4 → ℝ) (a b : ℝ), ContDiffOn ℝ ∞ d O → 0 < a →
          (∀ x ∈ O, a ≤ d x ∧ d x ≤ b) →
        let μd := physicalVolume O d;
        ∃ C₃ C₆ C_sec : ℝ, 0 < C₃ ∧ 0 < C₆ ∧ 0 < C_sec ∧
        ∀ (E : Fin m → Fin 4 → Fin m → Fin 4 → Fin 4 → Lp ℝ ⊤ μ)
          (Z : Fin m → Fin 4 → Fin m → Fin 4 → Lp ℝ ⊤ μ)
          (q : Fin m → Fin 4 → Fin m → Fin 4 → Fin m → Fin 4 → Lp ℝ ⊤ μ)
          (ζ u : Fin m → Fin 4 → E4 → ℝ)
          (J : Fin m → Fin 4 → Fin 4 → E4 → ℝ) (M_E M_Z M_q M_ζ M_u_phys : ℝ),
          0 ≤ M_E → 0 ≤ M_Z → 0 ≤ M_q → 0 ≤ M_ζ → 0 ≤ M_u_phys →
          let M_u := (a⁻¹) ^ (1 / 4 : ℝ) * M_u_phys;
          (∀ c a d j i, ‖E c a d j i‖ ≤ M_E) →
          (∀ c a d j i, (fun x : E4 => E c a d j i x) =ᵐ[μ.restrict K_Eᶜ] (0 : E4 → ℝ)) →
          (∀ c a d i, ‖Z c a d i‖ ≤ M_Z) →
          (∀ c a d j e i, ‖q c a d j e i‖ ≤ M_q) →
          (∀ c a, MemLp (ζ c a) ⊤ μd) →
          (∀ c a, eLpNorm (ζ c a) ⊤ μd ≤ ENNReal.ofReal M_ζ) →
          (∀ c i, MemLp (u c i) 4 μd) →
          (∀ c i, eLpNorm (u c i) 4 μd ≤ ENNReal.ofReal M_u_phys) →
          (∀ c j i, MemLp (J c j i) 2 μd) →
          (∀ c j i, physicalWeakJet O d (u c i) (J c j i) j) →
          (∀ c a, (fun x : E4 => ∑ j : Fin 4, ∑ i : Fin 4, A j a i * J c j i x) =ᵐ[μd]
            (fun x : E4 => ζ c a x +
              (∑ d : Fin m, ∑ j : Fin 4, ∑ i : Fin 4, E c a d j i x * J d j i x) +
              (∑ d : Fin m, ∑ i : Fin 4, Z c a d i x * u d i x) -
              (∑ d : Fin m, ∑ j : Fin 4, ∑ e : Fin m, ∑ i : Fin 4, q c a d j e i x * u d j x * u e i x))) →
          let M_B := ((4 * m : ℕ) : ℝ) * (M_q * M_u);
          T * ((m : ℝ) * (16 * M_E + 4 * M_B)) ≤ (1 / 2 : ℝ) →
          let R₃ := C₃ * (M_ζ + (1 + M_E + M_Z) * M_u);
          let R₆ := C₆ * (M_ζ + (1 + M_E + M_Z) * R₃ + M_q * R₃ ^ 2);
          ∃ (hu₁ : ∀ c i, MemLp (u c i) 12 (μ.restrict O₁))
            (hJ₁ : ∀ c j i, MemLp (J c j i) 3 (μ.restrict O₁))
            (hu₂ : ∀ c i, MemLp (u c i) 6 (μ.restrict O₂))
            (hJ₂ : ∀ c j i, MemLp (J c j i) 6 (μ.restrict O₂)),
            (∀ c i, ‖(hu₁ c i).toLp (u c i)‖ ≤ R₃) ∧
            (∀ c j i, ‖(hJ₁ c j i).toLp (J c j i)‖ ≤ R₃) ∧
            (∀ c i, ‖(hu₂ c i).toLp (u c i)‖ ≤ C_sec * R₃) ∧
            (∀ c j i, ‖(hJ₂ c j i).toLp (J c j i)‖ ≤ R₆) ∧
            (∀ c i, MemLp (u c i) 12 (physicalVolume O₁ d)) ∧
            (∀ c j i, MemLp (J c j i) 3 (physicalVolume O₁ d)) ∧
            (∀ c i, MemLp (u c i) 6 (physicalVolume O₂ d)) ∧
            (∀ c j i, MemLp (J c j i) 6 (physicalVolume O₂ d)) ∧
            ∃ (v₃ : Fin m → X₃) (v₆ : Fin m → X₆),
              ‖v₃‖ ≤ R₃ ∧
              (∀ c i, (fun x : E4 => (WithLp.ofLp (v₃ c).1).1 i x) =ᵐ[μ.restrict O₁] u c i) ∧
              (∀ c j i, (fun x : E4 => (WithLp.ofLp (v₃ c).1).2 j i x) =ᵐ[μ.restrict O₁] J c j i) ∧
              (∀ c i, (fun x : E4 => (WithLp.ofLp (v₆ c).1).1 i x) =ᵐ[μ.restrict O₂] u c i) ∧
              (∀ c j i, (fun x : E4 => (WithLp.ofLp (v₆ c).1).2 j i x) =ᵐ[μ.restrict O₂] J c j i)
  ) := by
  intro μ S A p₂' p₃' r₄' r₁₂' p₆' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X₃ X₆ m
  obtain ⟨T, hT, hB413⟩ :=
    FourCoordinatePhysicalQuantitativeLocalBootstrap.original_physical_local_weak_coulomb_uniform_bootstrap
      p₂' p₃' r₄' r₁₂' p₆' m
  refine ⟨T, hT, ?_⟩
  intro O O₁ O₂ K_E d a b hd ha hab μd
  obtain ⟨hO, hO₁, hO₂, hK, hK₁, hK_E, hKO, hK₁O₁, hO₁K, hO₂O₁, hKK_E,
    χ₀, ρ, χ₁, hχ₀, hρ, hχ₁, hχ₀K, hρK, hχ₁K₁, hρBounds, hρOne, hχ₀One, hχ₁One⟩ :=
    the_actual_unit_ball_has_the_nested_bootstrap_cutoffs
  let K := Metric.closedBall (0 : E4) (3 / 4)
  let K₁ := Metric.closedBall (0 : E4) (3 / 8)
  obtain ⟨C₃, C₆, C_sec, hC₃, hC₆, hC_sec, hBootstrap⟩ :=
    hB413 O O₁ O₂ K K₁ K_E hO hO₁ hO₂ hK hK₁ hK_E hKO hK₁O₁ hO₁K hO₂O₁ hKK_E
      χ₀ ρ χ₁ hχ₀ hρ hχ₁ hχ₀K hρK hχ₁K₁ hρBounds hρOne hχ₀One hχ₁One
  refine ⟨C₃, C₆, C_sec, hC₃, hC₆, hC_sec, ?_⟩
  intro E Z q ζ u J M_E M_Z M_q M_ζ M_u_phys hME hMZ hMq hMζ hMuPhys M_u
    hEbound hEsupp hZbound hq hζMem hζNorm huMem huNorm hJMem hPhysWeak hOrigEq
    M_B hSmall R₃ R₆
  obtain ⟨_hμd_ac, hμ_ac, hMemIff, hTopEq, hLpBounds, hWeakIff⟩ :=
    the_same_physical_density_preserves_the_actual_weak_jet O d a b hO hd ha hab
  have hMu : 0 ≤ M_u := by dsimp [M_u]; positivity
  have hζLeb : ∀ c k, MemLp (ζ c k) ⊤ (μ.restrict O) :=
    fun c k => (hMemIff (ζ c k) ⊤).mp (hζMem c k)
  have hζNormLeb : ∀ c k, ‖(hζLeb c k).toLp (ζ c k)‖ ≤ M_ζ := by
    intro c k
    rw [Lp.norm_toLp, ← hTopEq (ζ c k)]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hζNorm c k)).trans_eq
      (ENNReal.toReal_ofReal hMζ)
  have huLeb : ∀ c i, MemLp (u c i) 4 (μ.restrict O) :=
    fun c i => (hMemIff (u c i) 4).mp (huMem c i)
  have huNormLeb : ∀ c i, ‖(huLeb c i).toLp (u c i)‖ ≤ M_u := by
    intro c i
    rw [Lp.norm_toLp]
    have h1 : eLpNorm (u c i) 4 (μ.restrict O) ≤
        ENNReal.ofReal (a⁻¹) ^ (4 : ENNReal).toReal⁻¹ * eLpNorm (u c i) 4 μd :=
      (hLpBounds (u c i) 4 (by norm_num)).1
    have h2 : ENNReal.ofReal (a⁻¹) ^ (4 : ENNReal).toReal⁻¹ * eLpNorm (u c i) 4 μd ≤
        ENNReal.ofReal (a⁻¹) ^ (4 : ENNReal).toReal⁻¹ * ENNReal.ofReal M_u_phys :=
      mul_le_mul' le_rfl (huNorm c i)
    have h3 : ENNReal.ofReal (a⁻¹) ^ (4 : ENNReal).toReal⁻¹ * ENNReal.ofReal M_u_phys =
        ENNReal.ofReal M_u := by
      have hFour : (4 : ENNReal).toReal⁻¹ = (1 / 4 : ℝ) := by norm_num
      rw [hFour, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr ha),
        ← ENNReal.ofReal_mul (by positivity)]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (h1.trans (h2.trans_eq h3))).trans_eq
      (ENNReal.toReal_ofReal hMu)
  have hJLeb : ∀ c j i, MemLp (J c j i) 2 (μ.restrict O) :=
    fun c j i => (hMemIff (J c j i) 2).mp (hJMem c j i)
  have hLebWeak : ∀ (c : Fin m) (i j : Fin 4) (φ : E4 → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
        Integrable (fun x : E4 => J c j i x * φ x) (μ.restrict O) ∧
        Integrable (fun x : E4 => u c i x * fderiv ℝ φ x (basis j)) (μ.restrict O) ∧
        (∫ x : E4, J c j i x * φ x ∂(μ.restrict O)) =
          -(∫ x : E4, u c i x * fderiv ℝ φ x (basis j) ∂(μ.restrict O)) :=
    fun c i j φ hφ hφs hφsub =>
      (hWeakIff (u c i) (J c j i) j).mp (hPhysWeak c j i) φ hφ hφs hφsub
  have hOrigLeb : ∀ c k,
      (fun x : E4 => ∑ j : Fin 4, ∑ i : Fin 4, A j k i * J c j i x) =ᵐ[μ.restrict O]
      (fun x : E4 => ζ c k x +
        (∑ d : Fin m, ∑ j : Fin 4, ∑ i : Fin 4, E c k d j i x * J d j i x) +
        (∑ d : Fin m, ∑ i : Fin 4, Z c k d i x * u d i x) -
        (∑ d : Fin m, ∑ j : Fin 4, ∑ e : Fin m, ∑ i : Fin 4,
          q c k d j e i x * u d j x * u e i x)) :=
    fun c k => hμ_ac.ae_eq (hOrigEq c k)
  obtain ⟨hu₁, hJ₁, hu₂, hJ₂, hNormU₁, hNormJ₁, hNormU₂, hNormJ₂,
    v₃, v₆, hv₃Norm, hv₃u, hv₃J, hv₆u, hv₆J⟩ :=
    hBootstrap E Z q ζ u J M_E M_Z M_q M_ζ M_u hME hMZ hMq hMζ hMu
      hEbound hEsupp hZbound hq hζLeb hζNormLeb huLeb huNormLeb hJLeb hLebWeak hOrigLeb hSmall
  have hO₁O : O₁ ⊆ O := hO₁K.trans hKO
  have hO₂O : O₂ ⊆ O := hO₂O₁.trans hO₁O
  have hMemIff₁ :=
    (the_same_physical_density_preserves_the_actual_weak_jet O₁ d a b hO₁
      (hd.mono hO₁O) ha (fun x hx => hab x (hO₁O hx))).2.2.1
  have hMemIff₂ :=
    (the_same_physical_density_preserves_the_actual_weak_jet O₂ d a b hO₂
      (hd.mono hO₂O) ha (fun x hx => hab x (hO₂O hx))).2.2.1
  exact ⟨hu₁, hJ₁, hu₂, hJ₂, hNormU₁, hNormJ₁, hNormU₂, hNormJ₂,
    fun c i => (hMemIff₁ (u c i) 12).mpr (hu₁ c i),
    fun c j i => (hMemIff₁ (J c j i) 3).mpr (hJ₁ c j i),
    fun c i => (hMemIff₂ (u c i) 6).mpr (hu₂ c i),
    fun c j i => (hMemIff₂ (J c j i) 6).mpr (hJ₂ c j i),
    v₃, v₆, hv₃Norm, hv₃u, hv₃J, hv₆u, hv₆J⟩

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoulombHasItsSameLocalW16
