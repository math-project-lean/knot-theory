import KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeHasItsActualFourCoordinateRows
import KnotHolonomy.ProofExecution20261113.OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows
import KnotHolonomy.ProofExecution20261113.OriginalCoulombSameFieldHasItsActualHigherWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore

import KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombLimitSatisfiesItsActualFlatWeakEquation
import KnotHolonomy.ProofExecution20261113.OriginalStoredFlatCoulombForcingHasItsActualFirstWeakJet

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalStoredFlatCoulombHasItsActualCompactWeakEquation

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows
  (Gram flatPrincipal quadraticRead nativePairRead sameSDRead)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
  (NativeCoulombStage NativeCoulombLimit NativeCoulombLimitOf)
open OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows
  (nativeLimitValue nativeLimitOrderedJet)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (colorRead)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (D)
open OriginalCoulombSameFieldHasItsActualHigherWeakJets (C4 firstWeakJet weakFirstOrder)

def ExpectedActualInteriorCoulombPointHasItsTwoClosedBuffers : Prop :=
  ∀ (W : Set E4) (x₀ : E4), IsOpen W → x₀ ∈ W →
    ∃ (r R : ℝ) (χ : E4 → ℝ), 0 < r ∧ r < R ∧ Metric.closedBall x₀ R ⊆ W ∧
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      tsupport χ ⊆ Metric.closedBall x₀ R ∧ EqOn χ (fun _ => 1) (Metric.closedBall x₀ r)

def ExpectedActualStoredFlatCoulombHasItsSameCutoffWeakRows : Prop :=
  ∀ {K U P Kc W : Set E4} {m : ℕ} (basis : OrthonormalBasis (Fin m) ℝ V)
    {X : Submodule ℝ (Jet 2)} (stage : ℕ → NativeCoulombStage X)
    (L : NativeCoulombLimit K m) (χ : E4 → ℝ) (c : Fin m)
    (coord : (Fin 2 × Fin 2) ≃ Fin 4) (M : Fin 4 → C4 →L[ℂ] C4),
    let A := nativeLimitValue basis L
    let J := nativeLimitOrderedJet basis L
    let Q := fun (r : Fin 4) x => -quadraticRead (1 : Gram) (fun i => A i x) r
    let DQ := fun (r k : Fin 4) x =>
      -Fin.cases 0 (sameSDRead (1 : Gram) (nativePairRead (fun i j =>
        bracket (J k i x) (A j x) + bracket (A i x) (J k j x)))) r
    let row := fun (a : Fin 4 → E4 → V) x =>
      (WithLp.toLp 2 (fun s : Fin 2 × Fin 2 => (colorRead basis c (a (coord s) x) : ℂ)) : C4)
    let a := row A
    let ja := fun j => row (J j)
    let q := row Q
    let jq := fun j => row (fun r => DQ r j)
    let dχ : Fin 4 → E4 → ℝ := fun j => D χ j
    let ddχ : Fin 4 → Fin 4 → E4 → ℝ := fun i j => D (dχ i) j
    let v := fun x => (χ x : ℂ) • a x
    let v₁ := fun j x => (Complex.ofReal (dχ j x)) • a x + (χ x : ℂ) • ja j x
    let g := fun x => (χ x : ℂ) • q x + ∑ i : Fin 4, M i ((Complex.ofReal (dχ i x)) • a x)
    let g₁ := fun j x =>
      (Complex.ofReal (dχ j x)) • q x + (χ x : ℂ) • jq j x +
        ∑ i : Fin 4, M i ((Complex.ofReal (ddχ i j x)) • a x + (Complex.ofReal (dχ i x)) • ja j x)
    let K₁ := tsupport χ
    IsCompact K → IsOpen U → U ⊆ K → U ⊆ Ball →
    IsCompact Kc → Kc ⊆ U → IsOpen W → W ⊆ Kc →
    NativeCoulombLimitOf U P basis stage L →
    ContDiff ℝ ∞ χ → HasCompactSupport χ → K₁ ⊆ W →
    (∀ j (u : C4) s, (M j u) s =
      ∑ i : Fin 2 × Fin 2, (flatPrincipal (coord s) j (coord i) : ℂ) * u i) →
    IsCompact K₁ ∧
    (Function.support v ⊆ K₁ ∧ MemLp v 2 volume) ∧
    (Function.support g ⊆ K₁ ∧ MemLp g 2 volume) ∧
    (∀ j, Function.support (v₁ j) ⊆ K₁ ∧ MemLp (v₁ j) 2 volume ∧ firstWeakJet v (v₁ j) j) ∧
    (∀ j, Function.support (g₁ j) ⊆ K₁ ∧ MemLp (g₁ j) 2 volume ∧ firstWeakJet g (g₁ j) j) ∧
    weakFirstOrder (fun j _ => M j) (fun _ => 0) v g

open OriginalStoredCoulombLimitSatisfiesItsActualFlatWeakEquation
  (the_actual_stored_coulomb_limit_gives_its_same_color_weak_flat_rows)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (WeakFirstJet)

open OriginalStoredFlatCoulombForcingHasItsActualFirstWeakJet (the_actual_stored_flat_coulomb_forcing_has_its_same_local_first_weak_jet)

private abbrev Coord := Fin 2 × Fin 2
private abbrev Op := C4 →L[ℂ] C4

private def ScalarRow (W : Set E4) (f F : E4 → ℝ) (k : Fin 4) : Prop :=
  ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ W →
    (∫ x in W, ψ x * F x) = -(∫ x in W, D ψ k x * f x)

private def WholeScalarRow (f F : E4 → ℝ) (k : Fin 4) : Prop :=
  ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    (∫ x, ψ x * F x) = -(∫ x, D ψ k x * f x)

private def pack (f : Coord → E4 → ℝ) (x : E4) : C4 :=
  WithLp.toLp 2 (fun s => (f s x : ℂ))

private theorem smooth_D {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E4 → E} (hf : ContDiff ℝ ∞ f) (k : Fin 4) :
    ContDiff ℝ ∞ (D f k) :=
  (hf.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)

private theorem compact_D {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E4 → E} (hf : HasCompactSupport f) (k : Fin 4) :
    HasCompactSupport (D f k) :=
  hf.fderiv_apply ℝ (S4StereographicMetric.basis k)

private theorem support_D {f : E4 → ℝ} (k : Fin 4) : tsupport (D f k) ⊆ tsupport f :=
  tsupport_fderiv_apply_subset ℝ (S4StereographicMetric.basis k)

private theorem D_mul {α ψ : E4 → ℝ} (hα : ContDiff ℝ ∞ α) (hψ : ContDiff ℝ ∞ ψ)
    (k : Fin 4) (x : E4) :
    D (fun y => α y * ψ y) k x = D α k x * ψ x + α x * D ψ k x := by
  have hαx := (hα.differentiable (by simp) x).hasFDerivAt
  have hψx := (hψ.differentiable (by simp) x).hasFDerivAt
  have hprod : HasFDerivAt (fun y => α y * ψ y) _ x := hαx.mul hψx
  rw [D, hprod.fderiv, _root_.add_apply, _root_.smul_apply, _root_.smul_apply]
  simp only [D, smul_eq_mul]
  ring

theorem the_actual_interior_coulomb_point_has_its_two_closed_buffers :
    ExpectedActualInteriorCoulombPointHasItsTwoClosedBuffers := by
  intro W x₀ hW hx₀
  obtain ⟨ρ, hρ, hBall⟩ := Metric.isOpen_iff.mp hW x₀ hx₀
  let b : ContDiffBump x₀ := ⟨ρ / 4, ρ / 2, by positivity, by linarith⟩
  refine ⟨b.rIn, b.rOut, b, b.rIn_pos, b.rIn_lt_rOut, ?_, b.contDiff, b.hasCompactSupport,
    fun _ => ⟨b.nonneg, b.le_one⟩, b.tsupport_eq.le, ?_⟩
  · intro x hx
    exact hBall (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (by dsimp [b]; linarith)))
  · intro x hx
    exact b.one_of_mem_closedBall hx

private theorem cutoff_scalar_memLp {W : Set E4} (hW : MeasurableSet W)
    {α f : E4 → ℝ} (hα : Continuous α) (hαc : HasCompactSupport α) (hαW : tsupport α ⊆ W)
    (hf : MemLp f 2 (volume.restrict W)) :
    MemLp (fun x => α x * f x) 2 volume := by
  have hProd : MemLp (fun x => α x * f x) 2 (volume.restrict W) :=
    (hα.memLp_top_of_hasCompactSupport hαc (volume.restrict W)).smul hf
  have hInd := (memLp_indicator_iff_restrict hW).2 hProd
  have hEq : W.indicator (fun x => α x * f x) = fun x => α x * f x := by
    funext x
    by_cases hx : x ∈ W
    · exact Set.indicator_of_mem hx _
    · rw [Set.indicator_of_notMem hx]
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hαW h)), zero_mul]
  rwa [hEq] at hInd

private theorem cutoff_scalar_row {W : Set E4} (hW : MeasurableSet W)
    {α f F : E4 → ℝ} {k : Fin 4} (hα : ContDiff ℝ ∞ α)
    (hαc : HasCompactSupport α) (hαW : tsupport α ⊆ W)
    (hf : MemLp f 2 (volume.restrict W)) (hF : MemLp F 2 (volume.restrict W))
    (hRow : ScalarRow W f F k) :
    WholeScalarRow (fun x => α x * f x) (fun x => D α k x * f x + α x * F x) k := by
  intro ψ hψ hψc
  let P := fun x => α x * f x
  let J := fun x => α x * F x
  let R := fun x => D α k x * f x
  have hP := cutoff_scalar_memLp hW hα.continuous hαc hαW hf
  have hJ := cutoff_scalar_memLp hW hα.continuous hαc hαW hF
  have hR := cutoff_scalar_memLp hW (smooth_D hα k).continuous (compact_D hαc k)
    ((support_D k).trans hαW) hf
  have hLψ : MemLp ψ 2 volume := hψ.continuous.memLp_of_hasCompactSupport hψc
  have hDψ : MemLp (D ψ k) 2 volume :=
    (smooth_D hψ k).continuous.memLp_of_hasCompactSupport (compact_D hψc k)
  have hTest : HasCompactSupport (fun x => α x * ψ x) := hαc.mul_right
  have hTestW : tsupport (fun x => α x * ψ x) ⊆ W :=
    (tsupport_mul_subset_left (f := α) (g := ψ)).trans hαW
  have hWeak := hRow (fun x => α x * ψ x) (hα.mul hψ) hTest hTestW
  have hαZ {x : E4} (hx : x ∉ W) : α x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hαW h))
  have hDZ {x : E4} (hx : x ∉ W) : D α k x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hαW (support_D k h)))
  have hLocL : (∫ x in W, (α x * ψ x) * F x) = ∫ x, ψ x * J x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hαZ hx])]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by dsimp [J]; ring
  have hLocR : (∫ x in W, D (fun y => α y * ψ y) k x * f x) =
      (∫ x, ψ x * R x) + (∫ x, D ψ k x * P x) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by simp [D_mul hα hψ, hαZ hx, hDZ hx])]
    have hIR : Integrable (fun x => ψ x * R x) := hLψ.integrable_mul hR
    have hIP : Integrable (fun x => D ψ k x * P x) := hDψ.integrable_mul hP
    calc
      _ = ∫ x, ψ x * R x + D ψ k x * P x := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by dsimp [P, R]; rw [D_mul hα hψ]; ring
      _ = _ := integral_add hIR hIP
  rw [hLocL, hLocR] at hWeak
  change (∫ x, ψ x * (R x + J x)) = -(∫ x, D ψ k x * P x)
  simp_rw [mul_add]
  have hIR : Integrable (fun x => ψ x * R x) := hLψ.integrable_mul hR
  have hIJ : Integrable (fun x => ψ x * J x) := hLψ.integrable_mul hJ
  rw [integral_add hIR hIJ]
  linarith

private theorem pack_memLp {f : Coord → E4 → ℝ} {μ : Measure E4}
    (h : ∀ s, MemLp (f s) 2 μ) : MemLp (pack f) 2 μ := by
  classical
  let e (s : Coord) : C4 := PiLp.single 2 s (1 : ℂ)
  let T (s : Coord) : ℂ →L[ℂ] C4 := (ContinuousLinearMap.id ℂ ℂ).smulRight (e s)
  have hEq : pack f = fun x => ∑ s : Coord, T s (f s x : ℂ) := by
    funext x
    apply PiLp.ext
    intro i
    change (f i x : ℂ) = (∑ s : Coord, T s (f s x : ℂ)).ofLp i
    simp only [WithLp.ofLp_sum, Finset.sum_apply, T, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, PiLp.smul_apply, smul_eq_mul, e, PiLp.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hEq]
  exact memLp_finsetSum' Finset.univ fun s _ =>
    (T s).comp_memLp' (Complex.ofRealCLM.comp_memLp' (h s))

private theorem integrable_pair {f g : E4 → C4} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) : Integrable (fun x => inner ℂ (f x) (g x)) := by
  apply (L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  rw [hfx, hgx]

private def reCoord (s : Coord) : C4 →L[ℝ] ℝ :=
  Complex.reCLM.comp (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Coord => ℂ) s)

private def imCoord (s : Coord) : C4 →L[ℝ] ℝ :=
  Complex.imCLM.comp (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Coord => ℂ) s)

private theorem real_clm_D {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : C4 →L[ℝ] E) {φ : E4 → C4} (hφ : ContDiff ℝ ∞ φ) (k : Fin 4) (x : E4) :
    D (fun y => T (φ y)) k x = T (D φ k x) := by
  change fderiv ℝ (T ∘ φ) x (S4StereographicMetric.basis k) = _
  rw [(T.hasFDerivAt.comp x ((hφ.differentiable (by simp)) x).hasFDerivAt).fderiv]
  rfl

private theorem compact_clm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : C4 →L[ℝ] E) {φ : E4 → C4} (hφ : HasCompactSupport φ) :
    HasCompactSupport (fun x => T (φ x)) :=
  hφ.mono (fun x hx hz => hx (show T (φ x) = 0 by rw [hz, map_zero]))

private theorem pair_pack_re {φ : E4 → C4} {f : Coord → E4 → ℝ}
    (hφ : MemLp φ 2 volume) (hf : ∀ s, MemLp (f s) 2 volume) :
    (∫ x, inner ℂ (φ x) (pack f x)).re =
      ∑ s : Coord, ∫ x, reCoord s (φ x) * f s x := by
  have h := integrable_pair hφ (pack_memLp hf)
  calc
    _ = ∫ x, (inner ℂ (φ x) (pack f x)).re :=
      (Complex.reCLM.integral_comp_comm h).symm
    _ = ∫ x, ∑ s : Coord, reCoord s (φ x) * f s x := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        simp only [PiLp.inner_apply, Complex.re_sum]
        apply Finset.sum_congr rfl
        intro s _
        change (inner ℂ (φ x s) (f s x : ℂ)).re = _
        simp [reCoord, RCLike.inner_apply, Complex.mul_re, mul_comm]
    _ = _ := integral_finsetSum _ fun s _ => ((reCoord s).comp_memLp' hφ).integrable_mul (hf s)

private theorem pair_pack_im {φ : E4 → C4} {f : Coord → E4 → ℝ}
    (hφ : MemLp φ 2 volume) (hf : ∀ s, MemLp (f s) 2 volume) :
    (∫ x, inner ℂ (φ x) (pack f x)).im =
      -(∑ s : Coord, ∫ x, imCoord s (φ x) * f s x) := by
  have h := integrable_pair hφ (pack_memLp hf)
  calc
    _ = ∫ x, (inner ℂ (φ x) (pack f x)).im :=
      (Complex.imCLM.integral_comp_comm h).symm
    _ = ∫ x, -(∑ s : Coord, imCoord s (φ x) * f s x) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        simp only [PiLp.inner_apply, Complex.im_sum, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro s _
        change (inner ℂ (φ x s) (f s x : ℂ)).im = _
        simp [imCoord, RCLike.inner_apply, Complex.mul_im, mul_comm]
    _ = _ := by
      rw [integral_neg]
      congr 1
      exact integral_finsetSum _ fun s _ => ((imCoord s).comp_memLp' hφ).integrable_mul (hf s)

private theorem packed_weak_jet {f F : Coord → E4 → ℝ} {k : Fin 4}
    (hf : ∀ s, MemLp (f s) 2 volume) (hF : ∀ s, MemLp (F s) 2 volume)
    (hRow : ∀ s, WholeScalarRow (f s) (F s) k) :
    firstWeakJet (pack f) (pack F) k := by
  intro φ hφ hφc
  have hLφ : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hφc
  have hDφ : MemLp (D φ k) 2 volume :=
    (smooth_D hφ k).continuous.memLp_of_hasCompactSupport (compact_D hφc k)
  have hEq (T : Coord → C4 →L[ℝ] ℝ) (s : Coord) :
      (∫ x, T s (φ x) * F s x) = -(∫ x, T s (D φ k x) * f s x) := by
    have ht := hRow s (fun x => T s (φ x)) ((T s).contDiff.comp hφ) (compact_clm (T s) hφc)
    simpa only [real_clm_D (T s) hφ k] using ht
  change (∫ x, inner ℂ (φ x) (pack F x)) = -(∫ x, inner ℂ (D φ k x) (pack f x))
  apply Complex.ext
  · simp only [Complex.neg_re, pair_pack_re hLφ hF, pair_pack_re hDφ hf, hEq reCoord,
      Finset.sum_neg_distrib]
  · simp only [Complex.neg_im, pair_pack_im hLφ hF, pair_pack_im hDφ hf, hEq imCoord,
      Finset.sum_neg_distrib]

private theorem cutoff_packed {W : Set E4} (hW : MeasurableSet W)
    {a : Coord → E4 → ℝ} {ja : Fin 4 → Coord → E4 → ℝ}
    {α : E4 → ℝ} (hα : ContDiff ℝ ∞ α) (hαc : HasCompactSupport α) (hαW : tsupport α ⊆ W)
    (ha : ∀ s, MemLp (a s) 2 (volume.restrict W))
    (hja : ∀ k s, MemLp (ja k s) 2 (volume.restrict W))
    (h : ∀ k s, ScalarRow W (a s) (ja k s) k) :
    MemLp (fun x => (α x : ℂ) • pack a x) 2 volume ∧
    ∀ k, MemLp (fun x => Complex.ofReal (D α k x) • pack a x + (α x : ℂ) • pack (ja k) x) 2 volume ∧
      firstWeakJet (fun x => (α x : ℂ) • pack a x)
        (fun x => Complex.ofReal (D α k x) • pack a x + (α x : ℂ) • pack (ja k) x) k := by
  let v := fun s x => α x * a s x
  let j := fun k s x => D α k x * a s x + α x * ja k s x
  have hv (s) := cutoff_scalar_memLp hW hα.continuous hαc hαW (ha s)
  have hj (k s) : MemLp (j k s) 2 volume :=
    (cutoff_scalar_memLp hW (smooth_D hα k).continuous (compact_D hαc k)
      ((support_D k).trans hαW) (ha s)).add
        (cutoff_scalar_memLp hW hα.continuous hαc hαW (hja k s))
  have ev : pack v = fun x => (α x : ℂ) • pack a x := by
    funext x
    ext s
    simp [v, pack]
  have ej (k) : pack (j k) = fun x => Complex.ofReal (D α k x) • pack a x + (α x : ℂ) • pack (ja k) x := by
    funext x
    ext s
    simp [j, pack]
  refine ⟨ev ▸ pack_memLp hv, fun k => ?_⟩
  rw [← ev, ← ej k]
  exact ⟨pack_memLp (hj k), packed_weak_jet hv (hj k) fun s =>
    cutoff_scalar_row hW hα hαc hαW (ha s) (hja k s) (h k s)⟩


private theorem pair_add_right {u v w : E4 → C4} (hu : MemLp u 2 volume)
    (hv : MemLp v 2 volume) (hw : MemLp w 2 volume) :
    (∫ x, inner ℂ (u x) (v x + w x)) =
      (∫ x, inner ℂ (u x) (v x)) + (∫ x, inner ℂ (u x) (w x)) := by
  simp only [inner_add_right]
  exact integral_add (integrable_pair hu hv) (integrable_pair hu hw)

private theorem add_first_weak {u v U V' : E4 → C4} {k : Fin 4}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (hU : MemLp U 2 volume) (hV : MemLp V' 2 volume)
    (h₁ : firstWeakJet u U k) (h₂ : firstWeakJet v V' k) :
    firstWeakJet (fun x => u x + v x) (fun x => U x + V' x) k := by
  intro φ hφ hφc
  have hLφ : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hφc
  have hDφ : MemLp (D φ k) 2 volume :=
    (smooth_D hφ k).continuous.memLp_of_hasCompactSupport (compact_D hφc k)
  change (∫ x, inner ℂ (φ x) (U x + V' x)) = -(∫ x, inner ℂ (D φ k x) (u x + v x))
  rw [pair_add_right hLφ hU hV, pair_add_right hDφ hu hv,
    h₁ φ hφ hφc, h₂ φ hφ hφc, neg_add_rev, add_comm]

private theorem sum_first_weak {ι : Type} {s : Finset ι} {a A : ι → E4 → C4} {k : Fin 4}
    (ha : ∀ i ∈ s, MemLp (a i) 2 volume) (hA : ∀ i ∈ s, MemLp (A i) 2 volume)
    (h : ∀ i ∈ s, firstWeakJet (a i) (A i) k) :
    firstWeakJet (fun x => ∑ i ∈ s, a i x) (fun x => ∑ i ∈ s, A i x) k := by
  intro φ hφ hφc
  have hLφ : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hφc
  have hDφ : MemLp (D φ k) 2 volume :=
    (smooth_D hφ k).continuous.memLp_of_hasCompactSupport (compact_D hφc k)
  change (∫ x, inner ℂ (φ x) (∑ i ∈ s, A i x)) =
    -(∫ x, inner ℂ (D φ k x) (∑ i ∈ s, a i x))
  simp only [inner_sum]
  rw [integral_finsetSum s (fun i hi => integrable_pair hLφ (hA i hi)),
    integral_finsetSum s (fun i hi => integrable_pair hDφ (ha i hi)), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i hi => h i hi φ hφ hφc

private theorem const_op_first_weak (M : Op) {a A : E4 → C4} {k : Fin 4}
    (h : firstWeakJet a A k) :
    firstWeakJet (fun x => M (a x)) (fun x => M (A x)) k := by
  intro φ hφ hφc
  let T := M.adjoint.restrictScalars ℝ
  have ht := h (fun x => T (φ x)) (T.contDiff.comp hφ) (compact_clm T hφc)
  change (∫ x, inner ℂ (φ x) (M (A x))) = -(∫ x, inner ℂ (D φ k x) (M (a x)))
  change (∫ x, inner ℂ (T (φ x)) (A x)) =
    -(∫ x, inner ℂ (D (fun y => T (φ y)) k x) (a x)) at ht
  have hDT : D (fun y => T (φ y)) k = fun x => T (D φ k x) :=
    funext (real_clm_D T hφ k)
  rw [hDT] at ht
  simpa only [T, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.adjoint_inner_left] using ht

private theorem constant_row_from_first_jets (M : Fin 4 → Op) {v g : E4 → C4}
    {J : Fin 4 → E4 → C4} (hv : MemLp v 2 volume) (hg : MemLp g 2 volume)
    (hJ : ∀ j, MemLp (J j) 2 volume ∧ firstWeakJet v (J j) j)
    (hEq : (fun x => ∑ j, M j (J j x)) =ᵐ[volume] g) :
    weakFirstOrder (fun j _ => M j) (fun _ => 0) v g := by
  intro φ hφ hφc
  dsimp only
  let t (j : Fin 4) (x : E4) := (M j).adjoint (φ x)
  have htS (j) : ContDiff ℝ ∞ (t j) := ((M j).adjoint.restrictScalars ℝ).contDiff.comp hφ
  have htC (j) : HasCompactSupport (t j) := compact_clm ((M j).adjoint.restrictScalars ℝ) hφc
  have ht (j) : MemLp (D (t j) j) 2 volume :=
    (smooth_D (htS j) j).continuous.memLp_of_hasCompactSupport (compact_D (htC j) j)
  have hT : MemLp (fun x => -(∑ j, D (t j) j x)) 2 volume :=
    (memLp_finsetSum' Finset.univ fun j _ => ht j).neg
  have hφLp : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hφc
  have h0 : (0 : Op).adjoint = 0 := by simp
  simp only [h0, _root_.zero_apply, add_zero]
  change Integrable (fun x => inner ℂ (φ x) (g x)) ∧
    Integrable (fun x => inner ℂ (-(∑ j, D (t j) j x)) (v x)) ∧
    (∫ x, inner ℂ (φ x) (g x)) = ∫ x, inner ℂ (-(∑ j, D (t j) j x)) (v x)
  refine ⟨integrable_pair hφLp hg, integrable_pair hT hv, ?_⟩
  have hRow (j : Fin 4) :
      (∫ x, inner ℂ (φ x) (M j (J j x))) = -(∫ x, inner ℂ (D (t j) j x) (v x)) := by
    have h := (hJ j).2 (t j) (htS j) (htC j)
    simpa only [t, ContinuousLinearMap.adjoint_inner_left] using h
  calc
    _ = ∫ x, inner ℂ (φ x) (∑ j, M j (J j x)) :=
      integral_congr_ae (hEq.symm.mono fun x hx => congrArg (inner ℂ (φ x)) hx)
    _ = _ := by
      simp only [inner_sum, inner_neg_left, sum_inner, integral_neg]
      have hI (j : Fin 4) : Integrable (fun x => inner ℂ (φ x) (M j (J j x))) :=
        integrable_pair hφLp ((M j).comp_memLp' (hJ j).1)
      rw [integral_finsetSum _ (fun j _ => hI j),
        integral_finsetSum _ (fun j _ => integrable_pair (ht j) hv), ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun j _ => hRow j)

private theorem color_force_scalar_row
    {W : Set E4} {q : E4 → V} {jq : Fin 4 → E4 → V}
    (h : WeakFirstJet W q jq) (T : V →L[ℝ] ℝ) (k : Fin 4) :
    ScalarRow W (fun x => T (q x)) (fun x => T (jq k x)) k := by
  intro ψ hψ hψc hψW
  obtain ⟨hLeft, hRight, hEq⟩ := (h.2 k).2 ψ hψ hψc hψW
  calc
    _ = T (∫ x in W, ψ x • jq k x) := by
      simpa only [Function.comp_apply, map_smul, smul_eq_mul] using T.integral_comp_comm hLeft
    _ = -T (∫ x in W, D ψ k x • q x) := by rw [← map_neg]; exact congrArg T hEq
    _ = _ := by
      congr 1
      have hR : Integrable (fun x => D ψ k x • q x) (volume.restrict W) := hRight
      simpa only [Function.comp_apply, map_smul, smul_eq_mul] using (T.integral_comp_comm hR).symm

private theorem row_sum_coord
    (coord : Coord ≃ Fin 4) (M : Fin 4 → Op)
    (hM : ∀ j (u : C4) s, (M j u) s =
      ∑ i : Coord, (flatPrincipal (coord s) j (coord i) : ℂ) * u i)
    (J : Fin 4 → Fin 4 → ℝ) (q : Fin 4 → ℝ)
    (h : ∀ r, (∑ j : Fin 4, ∑ i : Fin 4, flatPrincipal r j i * J j i) = q r) :
    (∑ j : Fin 4, M j (WithLp.toLp 2 (fun s : Coord => (J j (coord s) : ℂ)))) =
      (WithLp.toLp 2 (fun s : Coord => (q (coord s) : ℂ)) : C4) := by
  ext s
  change (∑ j : Fin 4, M j (WithLp.toLp 2 (fun t : Coord => (J j (coord t) : ℂ)))) s =
    (q (coord s) : ℂ)
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  change (∑ j : Fin 4, (M j (WithLp.toLp 2 (fun t : Coord => (J j (coord t) : ℂ)))) s) =
    (q (coord s) : ℂ)
  simp only [hM]
  have hChange (j : Fin 4) :
      (∑ i : Coord, (flatPrincipal (coord s) j (coord i) : ℂ) * (J j (coord i) : ℂ)) =
        ∑ i : Fin 4, (flatPrincipal (coord s) j i : ℂ) * (J j i : ℂ) :=
    coord.sum_comp (fun i : Fin 4 => (flatPrincipal (coord s) j i : ℂ) * (J j i : ℂ))
  simp_rw [hChange]
  exact_mod_cast h (coord s)

theorem the_actual_stored_flat_coulomb_has_its_same_cutoff_weak_rows :
    ExpectedActualStoredFlatCoulombHasItsSameCutoffWeakRows := by
  intro K U P Kc W m basis X stage L χ c coord M A J Q DQ row a ja q jq dχ ddχ
    v v₁ g g₁ K₁ hK hU hUK hUB hKc hKcU hW hWKc hL hχ hχc hχW hM
  have hWU := hWKc.trans hKcU
  let ν : Measure E4 := volume.restrict W
  let _ : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hWKc).trans_lt hKc.measure_lt_top⟩
  obtain ⟨hA, hJ, hQ, hEq, hRows⟩ :=
    the_actual_stored_coulomb_limit_gives_its_same_color_weak_flat_rows basis stage L hK hW hWU hUK hL
  obtain ⟨_, _, _, _, hForce⟩ :=
    the_actual_stored_flat_coulomb_forcing_has_its_same_local_first_weak_jet
      basis stage L hK hU hUK hUB hKc hKcU hW hWKc hL
  let aR : Coord → E4 → ℝ := fun s x => colorRead basis c (A (coord s) x)
  let jaR : Fin 4 → Coord → E4 → ℝ := fun j s x => colorRead basis c (J j (coord s) x)
  let qR : Coord → E4 → ℝ := fun s x => colorRead basis c (Q (coord s) x)
  let jqR : Fin 4 → Coord → E4 → ℝ := fun j s x => colorRead basis c (DQ (coord s) j x)
  have hA0 (s : Coord) : MemLp (aR s) 2 ν := (hA c (coord s)).2.2
  have hJ0 (j : Fin 4) (s : Coord) : MemLp (jaR j s) 2 ν := (hJ c j (coord s)).2
  have hQ0 (s : Coord) : MemLp (qR s) 2 ν := by
    simpa only [qR, Q, map_neg] using (hQ c (coord s)).2
  have hDQ0 (j : Fin 4) (s : Coord) : MemLp (jqR j s) 2 ν :=
    (colorRead basis c).comp_memLp' (((hForce (coord s)).2 j).1.mono_exponent (by norm_num))
  have hAR (j : Fin 4) (s : Coord) : ScalarRow W (aR s) (jaR j s) j :=
    fun ψ hψ hψc hψW => hRows ψ hψ hψc hψW c j (coord s)
  have hQR (j : Fin 4) (s : Coord) : ScalarRow W (qR s) (jqR j s) j :=
    color_force_scalar_row (hForce (coord s)) (colorRead basis c) j
  have hχd (i : Fin 4) : tsupport (dχ i) ⊆ K₁ := support_D i
  have hχdd (i j : Fin 4) : tsupport (ddχ i j) ⊆ K₁ := (support_D j).trans (hχd i)
  obtain ⟨hv, hv₁⟩ := cutoff_packed hW.measurableSet hχ hχc hχW hA0 hJ0 hAR
  let qχ := fun x => (χ x : ℂ) • q x
  let qχ₁ := fun j x => (dχ j x : ℂ) • q x + (χ x : ℂ) • jq j x
  have hCutQ : MemLp qχ 2 volume ∧ ∀ j, MemLp (qχ₁ j) 2 volume ∧ firstWeakJet qχ (qχ₁ j) j :=
    cutoff_packed hW.measurableSet hχ hχc hχW hQ0 hDQ0 hQR
  let b := fun i x => (dχ i x : ℂ) • a x
  let b₁ := fun i j x => (ddχ i j x : ℂ) • a x + (dχ i x : ℂ) • ja j x
  have hb (i : Fin 4) :
      MemLp (b i) 2 volume ∧ ∀ j, MemLp (b₁ i j) 2 volume ∧ firstWeakJet (b i) (b₁ i j) j :=
    cutoff_packed hW.measurableSet (smooth_D hχ i) (compact_D hχc i)
      ((hχd i).trans hχW) hA0 hJ0 hAR
  let bM := fun i x => M i (b i x)
  let bM₁ := fun i j x => M i (b₁ i j x)
  have hbM (i : Fin 4) : MemLp (bM i) 2 volume := (M i).comp_memLp' (hb i).1
  have hbM₁ (i j : Fin 4) : MemLp (bM₁ i j) 2 volume := (M i).comp_memLp' ((hb i).2 j).1
  have hSum : MemLp (fun x => ∑ i, bM i x) 2 volume :=
    memLp_finsetSum' Finset.univ fun i _ => hbM i
  have hSum₁ (j : Fin 4) : MemLp (fun x => ∑ i, bM₁ i j x) 2 volume :=
    memLp_finsetSum' Finset.univ fun i _ => hbM₁ i j
  have hg : MemLp g 2 volume := hCutQ.1.add hSum
  have hg₁ (j : Fin 4) : MemLp (g₁ j) 2 volume ∧ firstWeakJet g (g₁ j) j :=
    ⟨((hCutQ.2 j).1).add (hSum₁ j),
      add_first_weak hCutQ.1 hSum (hCutQ.2 j).1 (hSum₁ j) (hCutQ.2 j).2
        (sum_first_weak (fun i _ => hbM i) (fun i _ => hbM₁ i j)
          (fun i _ => const_op_first_weak (M i) ((hb i).2 j).2))⟩
  have hz {x : E4} (hx : x ∉ K₁) : χ x = 0 :=
    image_eq_zero_of_notMem_tsupport hx
  have hdz (i : Fin 4) {x : E4} (hx : x ∉ K₁) : dχ i x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hχd i h))
  have hddz (i j : Fin 4) {x : E4} (hx : x ∉ K₁) : ddχ i j x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hχdd i j h))
  have hvZ {x : E4} (hx : x ∉ K₁) : v x = 0 := by simp [v, hz hx]
  have hgZ {x : E4} (hx : x ∉ K₁) : g x = 0 := by simp [g, hz hx, fun i => hdz i hx]
  have hv₁Z (j : Fin 4) {x : E4} (hx : x ∉ K₁) : v₁ j x = 0 := by
    simp [v₁, hz hx, hdz j hx]
  have hg₁Z (j : Fin 4) {x : E4} (hx : x ∉ K₁) : g₁ j x = 0 := by
    simp [g₁, hz hx, fun i => hdz i hx, fun i => hddz i j hx]
  have hSupport {f : E4 → C4} (hZero : ∀ x ∉ K₁, f x = 0) :
      Function.support f ⊆ K₁ :=
    fun x hx => by_contra fun h => hx (hZero x h)
  have hSame : (fun x => ∑ j, M j (v₁ j x)) =ᵐ[volume] g := by
    filter_upwards [(ae_restrict_iff' hW.measurableSet).mp hEq] with x hx
    by_cases hxW : x ∈ W
    · have hPoint : (∑ j, M j (ja j x)) = q x := by
        refine row_sum_coord coord M hM (fun j i => colorRead basis c (J j i x))
          (fun r => colorRead basis c (Q r x)) ?_
        intro r
        simpa only [Q, map_neg] using hx hxW c r
      simp only [v₁, g, map_add, map_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hPoint]
      exact add_comm _ _
    · have hx₁ : x ∉ K₁ := fun h => hxW (hχW h)
      simp only [hv₁Z _ hx₁, hgZ hx₁, map_zero, Finset.sum_const_zero]
  exact ⟨hχc, ⟨hSupport fun _ => hvZ, hv⟩, ⟨hSupport fun _ => hgZ, hg⟩,
    fun j => ⟨hSupport fun _ => hv₁Z j, (hv₁ j).1, (hv₁ j).2⟩,
    fun j => ⟨hSupport fun _ => hg₁Z j, (hg₁ j).1, (hg₁ j).2⟩,
    constant_row_from_first_jets M hv hg hv₁ hSame⟩

end KnotHolonomy.ProofExecution20261113.OriginalStoredFlatCoulombHasItsActualCompactWeakEquation

