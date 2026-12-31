import KnotHolonomy.Dots.Development.SphereIntegration.NativeMeasure
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section
open Set Filter Function MeasureTheory Matrix
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SphereIntegration (E4 sphereSurfaceMeasure)
open scoped ContDiff ENNReal NNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalExactChernSimonsFluxHasItsActualGlobalClosedShell

def ExpectedWholeB2732 : Prop :=
  let e := fun i : Fin 4 => (EuclideanSpace.single i (1 : ℝ) : E4)
  let dc := fun (i : Fin 4) (f : E4 → ℂ) (x : E4) => fderiv ℝ f x (e i)
  let dTrans := fun (T : Fin 4 → Fin 4 → E4 → ℂ) (i j k : Fin 4) (x : E4) =>
    dc i (T j k) x - dc j (T i k) x + dc k (T i j) x
  let flux := fun (T : Fin 4 → Fin 4 → E4 → ℂ) (i : Fin 4) (x : E4) =>
    (![dTrans T 1 2 3 x, -dTrans T 0 2 3 x, dTrans T 0 1 3 x, -dTrans T 0 1 2 x] :
      Fin 4 → ℂ) i
  ∀ (center : E4) (l a r b u : ℝ) (O : Set E4) (trans : Fin 4 → Fin 4 → E4 → ℂ),
    let shell := {x : E4 | ‖x - center‖ ∈ Ioo l u}
    let innerShell := {x : E4 | ‖x - center‖ ∈ Ioo a b}
    let pAt := fun p : S3 => center + r • (p : E4)
    let density := fun (T : Fin 4 → Fin 4 → E4 → ℂ) (p : S3) =>
      r ^ 3 * (∑ i, (p : E4) i * (flux T i (pAt p)).re) / (8 * Real.pi ^ 2)
    0 ≤ l → l < a → a < r → r < b → b < u →
    IsOpen O → shell ⊆ O → (∀ i j, ContDiffOn ℝ ∞ (trans i j) O) →
    ∃ (χ : E4 → ℝ) (T : Fin 4 → Fin 4 → E4 → ℂ),
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ shell ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x ∈ innerShell, χ x = 1) ∧
      (∀ i j x, T i j x = χ x • trans i j x) ∧
      (∀ i j, ContDiff ℝ ∞ (T i j) ∧ HasCompactSupport (T i j)) ∧
      (∀ i, ContDiff ℝ ∞ (flux T i) ∧ HasCompactSupport (flux T i)) ∧
      (∀ x, (∑ i, dc i (flux T i) x) = 0) ∧
      (∀ x ∈ innerShell, ∀ i j k, dTrans T i j k x = dTrans trans i j k x) ∧
      (∀ p, density T p = density trans p) ∧
      Integrable (density T) sphereSurfaceMeasure ∧
      ∫ p : S3, density T p ∂sphereSurfaceMeasure = ∫ p : S3, density trans p ∂sphereSurfaceMeasure


open scoped Topology

private def axis (i : Fin 4) : E4 := EuclideanSpace.single i (1 : ℝ)

private def direction (i : Fin 4) (f : E4 → ℂ) (x : E4) : ℂ :=
  fderiv ℝ f x (axis i)

private def exterior (T : Fin 4 → Fin 4 → E4 → ℂ) (i j k : Fin 4) (x : E4) : ℂ :=
  direction i (T j k) x - direction j (T i k) x + direction k (T i j) x

private def exactFlux (T : Fin 4 → Fin 4 → E4 → ℂ) (i : Fin 4) (x : E4) : ℂ :=
  (![exterior T 1 2 3 x, -exterior T 0 2 3 x, exterior T 0 1 3 x,
      -exterior T 0 1 2 x] : Fin 4 → ℂ) i

private def sphereAt (center : E4) (r : ℝ) (p : S3) : E4 := center + r • (p : E4)

private def normalDensity (center : E4) (r : ℝ) (T : Fin 4 → Fin 4 → E4 → ℂ)
    (p : S3) : ℝ :=
  r ^ 3 * (∑ i, (p : E4) i * (exactFlux T i (sphereAt center r p)).re) /
    (8 * Real.pi ^ 2)

private theorem existsRadialCutoff (center : E4) {l a b u : ℝ}
    (hl : 0 ≤ l) (hla : l < a) (hab : a < b) (hbu : b < u) :
    ∃ χ : E4 → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ {x : E4 | ‖x - center‖ ∈ Ioo l u} ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x : E4, ‖x - center‖ ∈ Ioo a b → χ x = 1) := by
  let m : ℝ := (l + a) / 2
  let n : ℝ := (b + u) / 2
  have hlm : l < m := by dsimp [m]; linarith
  have hma : m < a := by dsimp [m]; linarith
  have hbn : b < n := by dsimp [n]; linarith
  have hnu : n < u := by dsimp [n]; linarith
  have hm : 0 ≤ m := hl.trans hlm.le
  have ha : 0 ≤ a := hm.trans hma.le
  have hb : 0 ≤ b := ha.trans hab.le
  have hn : 0 ≤ n := hb.trans hbn.le
  have hma2 : 0 < a ^ 2 - m ^ 2 := sub_pos.mpr ((sq_lt_sq₀ hm ha).2 hma)
  have hbn2 : 0 < n ^ 2 - b ^ 2 := sub_pos.mpr ((sq_lt_sq₀ hb hn).2 hbn)
  let lower (x : E4) : ℝ := (‖x - center‖ ^ 2 - m ^ 2) / (a ^ 2 - m ^ 2)
  let upper (x : E4) : ℝ := (n ^ 2 - ‖x - center‖ ^ 2) / (n ^ 2 - b ^ 2)
  let χ (x : E4) : ℝ := Real.smoothTransition (lower x) * Real.smoothTransition (upper x)
  have hshift : ContDiff ℝ ∞ (fun x : E4 => x - center) := contDiff_id.sub contDiff_const
  have hd : ContDiff ℝ ∞ (fun x : E4 => ‖x - center‖ ^ 2) :=
    (contDiff_norm_sq ℝ (E := E4)).comp hshift
  have hc : ContDiff ℝ ∞ χ :=
    (Real.smoothTransition.contDiff.comp ((hd.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub hd).div_const _))
  let band : Set E4 := (fun x : E4 => ‖x - center‖) ⁻¹' Icc m n
  have hclosed : IsClosed band := isClosed_Icc.preimage (continuous_id.sub continuous_const).norm
  have hs : tsupport χ ⊆ band := by
    apply closure_minimal _ hclosed
    intro x hx
    change m ≤ ‖x - center‖ ∧ ‖x - center‖ ≤ n
    constructor
    · by_contra! h
      have h0 : lower x ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ((sq_le_sq₀ (norm_nonneg _) hm).2 h.le))
          hma2.le
      exact hx (show χ x = 0 by simp [χ, Real.smoothTransition.zero_of_nonpos h0])
    · by_contra! h
      have h0 : upper x ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ((sq_le_sq₀ hn (norm_nonneg _)).2 h.le))
          hbn2.le
      exact hx (show χ x = 0 by simp [χ, Real.smoothTransition.zero_of_nonpos h0])
  have hcompact : IsCompact band :=
    (isCompact_closedBall center n).of_isClosed_subset hclosed fun x hx =>
      Metric.mem_closedBall.2 (by simpa only [dist_eq_norm] using hx.2)
  refine ⟨χ, hc, hcompact.of_isClosed_subset (isClosed_tsupport χ) hs, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨hlm.trans_le (hs hx).1, lt_of_le_of_lt (hs hx).2 hnu⟩
  · intro x
    exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      calc
        χ x ≤ 1 * Real.smoothTransition (upper x) :=
          mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        _ ≤ 1 := by simpa only [one_mul] using Real.smoothTransition.le_one (upper x)⟩
  · intro x hx
    have h1 : 1 ≤ lower x := (le_div_iff₀ hma2).2 (by
      have hsq := (sq_le_sq₀ ha (norm_nonneg (x - center))).2 hx.1.le
      linarith)
    have h2 : 1 ≤ upper x := (le_div_iff₀ hbn2).2 (by
      have hsq := (sq_le_sq₀ (norm_nonneg (x - center)) hb).2 hx.2.le
      linarith)
    simp [χ, Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2]

private theorem extendByCutoff {χ : E4 → ℝ} {O : Set E4} {f : E4 → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ O)
    (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) :
    ContDiff ℝ ∞ (fun x => χ x • f x) ∧ HasCompactSupport (fun x => χ x • f x) := by
  refine ⟨contDiff_iff_contDiffAt.2 fun x => ?_, hc.smul_right (f' := f)⟩
  by_cases hx : x ∈ O
  · exact hχ.contDiffAt.smul ((hf x hx).contDiffAt (hO.mem_nhds hx))
  · have hn : (tsupport χ)ᶜ ∈ 𝓝 x :=
      (isClosed_tsupport χ).isOpen_compl.mem_nhds (fun hx' => hx (hs hx'))
    have he : (fun x => χ x • f x) =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) := by
      filter_upwards [hn] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq he

private theorem smoothDirection {f : E4 → ℂ} (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
    ContDiff ℝ ∞ (direction i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem compactDirection {f : E4 → ℂ} (hf : HasCompactSupport f) (i : Fin 4) :
    HasCompactSupport (direction i f) :=
  hf.fderiv_apply ℝ (axis i)

private theorem exteriorRegular {T : Fin 4 → Fin 4 → E4 → ℂ}
    (hT : ∀ i j, ContDiff ℝ ∞ (T i j) ∧ HasCompactSupport (T i j)) (i j k : Fin 4) :
    ContDiff ℝ ∞ (exterior T i j k) ∧ HasCompactSupport (exterior T i j k) :=
  ⟨((smoothDirection (hT j k).1 i).sub (smoothDirection (hT i k).1 j)).add
      (smoothDirection (hT i j).1 k),
    ((compactDirection (hT j k).2 i).sub (compactDirection (hT i k).2 j)).add
      (compactDirection (hT i j).2 k)⟩

private theorem directionCommute {f : E4 → ℂ} (hf : ContDiff ℝ ∞ f)
    (i j : Fin 4) (x : E4) :
    direction i (direction j f) x = direction j (direction i f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have evalDirection (v w : Fin 4) :
      direction v (direction w f) x = fderiv ℝ (fderiv ℝ f) x (axis v) (axis w) := by
    unfold direction
    rw [fderiv_clm_apply hd (differentiableAt_const (axis w))]
    simp
  rw [evalDirection, evalDirection]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq (axis i) (axis j)

private theorem directionExterior {T : Fin 4 → Fin 4 → E4 → ℂ}
    (hT : ∀ i j, ContDiff ℝ ∞ (T i j)) (i j k q : Fin 4) (x : E4) :
    direction q (exterior T i j k) x =
      direction q (direction i (T j k)) x - direction q (direction j (T i k)) x +
        direction q (direction k (T i j)) x := by
  have h1 := (smoothDirection (hT j k) i).differentiable (by simp) x
  have h2 := (smoothDirection (hT i k) j).differentiable (by simp) x
  have h3 := (smoothDirection (hT i j) k).differentiable (by simp) x
  change fderiv ℝ
      (direction i (T j k) - direction j (T i k) + direction k (T i j)) x (axis q) = _
  rw [fderiv_add (h1.sub h2) h3, fderiv_sub h1 h2]
  rfl

private theorem exactFluxClosed {T : Fin 4 → Fin 4 → E4 → ℂ}
    (hT : ∀ i j, ContDiff ℝ ∞ (T i j)) (x : E4) :
    (∑ i, direction i (exactFlux T i) x) = 0 := by
  have hneg (q : Fin 4) (f : E4 → ℂ) : direction q (-f) x = -direction q f x := by
    unfold direction
    rw [fderiv_neg]
    rfl
  rw [Fin.sum_univ_four]
  change direction 0 (exterior T 1 2 3) x + direction 1 (-exterior T 0 2 3) x +
    direction 2 (exterior T 0 1 3) x + direction 3 (-exterior T 0 1 2) x = 0
  rw [hneg, hneg]
  simp only [directionExterior hT]
  rw [directionCommute (hT 2 3) 1 0 x, directionCommute (hT 1 3) 2 0 x,
    directionCommute (hT 1 2) 3 0 x, directionCommute (hT 0 3) 2 1 x,
    directionCommute (hT 0 2) 3 1 x, directionCommute (hT 0 1) 3 2 x]
  abel

private theorem sphereAt_mem {center : E4} {a r b : ℝ}
    (hr : 0 < r) (har : a < r) (hrb : r < b) (p : S3) :
    ‖sphereAt center r p - center‖ ∈ Ioo a b := by
  have hp : ‖(p : E4)‖ = 1 :=
    by simpa only [Metric.mem_sphere, dist_zero_right] using p.property
  unfold sphereAt
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hp, mul_one]
  exact ⟨har, hrb⟩

private theorem densityContinuous {T : Fin 4 → Fin 4 → E4 → ℂ} (center : E4) (r : ℝ)
    (hf : ∀ i, ContDiff ℝ ∞ (exactFlux T i)) :
    Continuous (normalDensity center r T) := by
  have hp : Continuous (sphereAt center r) :=
    continuous_const.add ((continuous_subtype_val : Continuous (fun p : S3 => (p : E4))).const_smul r)
  have hsum : Continuous (fun p : S3 =>
      ∑ i, (p : E4) i * (exactFlux T i (sphereAt center r p)).re) := by
    apply continuous_finsetSum
    intro i _
    have hcoord : Continuous (fun x : E4 => x i) :=
      PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i
    exact (hcoord.comp continuous_subtype_val).mul
      (Complex.continuous_re.comp ((hf i).continuous.comp hp))
  exact (continuous_const.mul hsum).div_const _

theorem the_same_exact_chern_simons_flux_has_its_actual_global_closed_shell :
    ExpectedWholeB2732 := by
  intro center l a r b u O trans
  dsimp only
  intro hl hla har hrb hbu hO hshell htrans
  obtain ⟨χ, hχ, hc, hs, hbound, hone⟩ :=
    existsRadialCutoff center hl hla (har.trans hrb) hbu
  let T (i j : Fin 4) (x : E4) : ℂ := χ x • trans i j x
  have hT (i j : Fin 4) : ContDiff ℝ ∞ (T i j) ∧ HasCompactSupport (T i j) :=
    extendByCutoff hχ hc (hs.trans hshell) hO (htrans i j)
  have hflux (i : Fin 4) : ContDiff ℝ ∞ (exactFlux T i) ∧
      HasCompactSupport (exactFlux T i) := by
    fin_cases i
    · exact exteriorRegular hT 1 2 3
    · exact ⟨(exteriorRegular hT 0 2 3).1.neg, (exteriorRegular hT 0 2 3).2.neg⟩
    · exact exteriorRegular hT 0 1 3
    · exact ⟨(exteriorRegular hT 0 1 2).1.neg, (exteriorRegular hT 0 1 2).2.neg⟩
  have hinner : IsOpen {x : E4 | ‖x - center‖ ∈ Ioo a b} :=
    isOpen_Ioo.preimage (continuous_id.sub continuous_const).norm
  have hdir (x : E4) (hx : ‖x - center‖ ∈ Ioo a b) (i j k : Fin 4) :
      direction k (T i j) x = direction k (trans i j) x := by
    have he : T i j =ᶠ[𝓝 x] trans i j := by
      filter_upwards [hinner.mem_nhds hx] with y hy
      simp [T, hone y hy]
    unfold direction
    rw [he.fderiv_eq]
  have hext (x : E4) (hx : ‖x - center‖ ∈ Ioo a b) (i j k : Fin 4) :
      exterior T i j k x = exterior trans i j k x := by
    simp only [exterior, hdir x hx]
  have hden (p : S3) : normalDensity center r T p = normalDensity center r trans p := by
    have hr : 0 < r := hl.trans_lt (hla.trans har)
    have hp := sphereAt_mem (center := center) hr har hrb p
    have hpflux (i : Fin 4) :
        exactFlux T i (sphereAt center r p) = exactFlux trans i (sphereAt center r p) := by
      unfold exactFlux
      rw [hext _ hp 1 2 3, hext _ hp 0 2 3, hext _ hp 0 1 3, hext _ hp 0 1 2]
    simp only [normalDensity, hpflux]
  have hint : Integrable (normalDensity center r T) sphereSurfaceMeasure :=
    (densityContinuous center r (fun i => (hflux i).1)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact ⟨χ, T, hχ, hc, hs, hbound, hone, fun _ _ _ => rfl, hT, hflux,
    exactFluxClosed (fun i j => (hT i j).1), hext, hden, hint,
    integral_congr_ae (Filter.Eventually.of_forall hden)⟩

end KnotHolonomy.ProofExecution20261113.OriginalExactChernSimonsFluxHasItsActualGlobalClosedShell
