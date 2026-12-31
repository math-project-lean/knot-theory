import KnotHolonomy.ProofExecution20261113.OriginalExhaustedSeparatorTransitionsGlueTheirSamePhysicalConnection

noncomputable section
namespace KnotHolonomy.ProofExecution20261113.OriginalExhaustedSeparatorCurvatureGivesItsSamePhysicalChernDensity
section D205Density
open Set Matrix
open scoped _root_.Topology ContDiff Matrix Matrix.Norms.Elementwise

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open private transition_mul_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalWeakTransitionsRecoverTheirActualSmoothNativeRows

local instance d205DerivativeNorm : NormedAddCommGroup (E4 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup (E := E4) (F := Matrix2) (σ₁₂ := RingHom.id ℝ)

local instance d205DerivativeNormedSpace : NormedSpace ℝ (E4 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedSpace (E := E4) (F := Matrix2) (σ₁₂ := RingHom.id ℝ)

private abbrev d205_curvature (A : Fin 4 → E4 → Matrix2) (i j : Fin 4) (x : E4) : Matrix2 :=
  fderiv ℝ (A j) x (S4StereographicMetric.basis i) -
    fderiv ℝ (A i) x (S4StereographicMetric.basis j) + A i x * A j x - A j x * A i x

private abbrev d205_chern_density (F : Fin 4 → Fin 4 → Matrix2) : ℝ :=
  2 * ((Matrix.trace (F 0 1 * F 2 3)) - (Matrix.trace (F 0 2 * F 1 3)) +
    (Matrix.trace (F 0 3 * F 1 2))).re

private theorem d205_inverse_mul (G : SU2) (H : Matrix2) (hH : (G : Matrix2) = H) :
    (↑(G⁻¹ : SU2) : Matrix2) * H = 1 := by
  rw [← hH]
  exact congrArg (fun g : SU2 => (g : Matrix2)) (inv_mul_cancel G)

private theorem d205_trace_scaled_conjugate (t : ℝ) (H G A B : Matrix2)
    (hGH : G * H = 1) :
    Matrix.trace ((t^2 • (H * A * G)) * (t^2 • (H * B * G))) =
      t^4 • Matrix.trace (A * B) := by
  have hMat : (H * A * G) * (H * B * G) = H * (A * B) * G := by
    calc
      _ = (H * A) * ((G * H) * B) * G := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hGH, Matrix.one_mul, Matrix.mul_assoc H A B]
  have hTr : Matrix.trace (H * (A * B) * G) = Matrix.trace (A * B) := by
    calc
      _ = Matrix.trace (G * (H * (A * B))) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((G * H) * (A * B)) := by rw [Matrix.mul_assoc]
      _ = _ := by rw [hGH, Matrix.one_mul]
  have hPow : t^2 * t^2 = t^4 := by ring
  calc
    _ = Matrix.trace ((t^2 * t^2) • ((H * A * G) * (H * B * G))) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = _ := by rw [hMat, hPow, Matrix.trace_smul, hTr]

private theorem d205_density_transfer (t : ℝ) (H G : Matrix2) (F P : Fin 4 → Fin 4 → Matrix2)
    (hGH : G * H = 1) (hF : ∀ i j, F i j = t^2 • (H * P i j * G)) :
    d205_chern_density F = t^4 * d205_chern_density P := by
  unfold d205_chern_density
  rw [hF 0 1, hF 2 3, hF 0 2, hF 1 3, hF 0 3, hF 1 2,
    d205_trace_scaled_conjugate t H G (P 0 1) (P 2 3) hGH,
    d205_trace_scaled_conjugate t H G (P 0 2) (P 1 3) hGH,
    d205_trace_scaled_conjugate t H G (P 0 3) (P 1 2) hGH]
  simp only [← smul_sub, ← smul_add]
  have hRe (z : ℂ) : (t^4 • z).re = t^4 * z.re := by
    change Complex.reCLM (t^4 • z) = t^4 • Complex.reCLM z
    exact map_smul Complex.reCLM (t^4) z
  rw [hRe]
  exact mul_left_comm _ _ _

private theorem d205_curvature_smooth (U : Set E4) (hU : IsOpen U)
    (A : Fin 4 → E4 → Matrix2) (hA : ∀ i, ContDiffOn ℝ ∞ (A i) U) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (d205_curvature A i j) U := by
  have hRow (k l : Fin 4) :
      ContDiffOn ℝ ∞ (fun x => fderiv ℝ (A l) x (S4StereographicMetric.basis k)) U :=
    ((hA l).fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply
      (contDiffOn_const (c := S4StereographicMetric.basis k))
  exact (((hRow i j).sub (hRow j i)).add (transition_mul_smooth (hA i) (hA j))).sub
    (transition_mul_smooth (hA j) (hA i))

private theorem d205_density_smooth (U : Set E4) (hU : IsOpen U)
    (A : Fin 4 → E4 → Matrix2) (hA : ∀ i, ContDiffOn ℝ ∞ (A i) U) :
    ContDiffOn ℝ ∞ (fun x => d205_chern_density (fun i j => d205_curvature A i j x)) U := by
  let T : Matrix2 →L[ℝ] ℂ := (Matrix.traceLinearMap (Fin 2) ℝ ℂ).toContinuousLinearMap
  let C := d205_curvature A
  have hC (i j : Fin 4) : ContDiffOn ℝ ∞ (C i j) U := d205_curvature_smooth U hU A hA i j
  have hTrace (i j k l : Fin 4) :
      ContDiffOn ℝ ∞ (fun x => Matrix.trace (C i j x * C k l x)) U := by
    change ContDiffOn ℝ ∞ (fun x => T (C i j x * C k l x)) U
    exact T.contDiff.comp_contDiffOn (transition_mul_smooth (hC i j) (hC k l))
  have hSigned :
      ContDiffOn ℝ ∞ (fun x => Matrix.trace (C 0 1 x * C 2 3 x) -
        Matrix.trace (C 0 2 x * C 1 3 x) + Matrix.trace (C 0 3 x * C 1 2 x)) U :=
    ((hTrace 0 1 2 3).sub (hTrace 0 2 1 3)).add (hTrace 0 3 1 2)
  have hReal :
      ContDiffOn ℝ ∞ (fun x => (Matrix.trace (C 0 1 x * C 2 3 x) -
        Matrix.trace (C 0 2 x * C 1 3 x) + Matrix.trace (C 0 3 x * C 1 2 x)).re) U :=
    Complex.reCLM.contDiff.comp_contDiffOn hSigned
  exact (contDiffOn_const (c := (2 : ℝ))).mul hReal

end D205Density

open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)

private def d205_affine_homeo (z : E4) (r : ℝ) (hr : 0 < r) : E4 ≃ₜ E4 where
  toFun := fun x => z + r • x
  invFun := fun p => r⁻¹ • (p - z)
  left_inv := by
    intro x
    change r⁻¹ • (z + r • x - z) = x
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  right_inv := by
    intro p
    change z + r • (r⁻¹ • (p - z)) = p
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    abel
  continuous_toFun := by
    change Continuous (fun x : E4 => z + r • x)
    fun_prop
  continuous_invFun := by
    change Continuous (fun p : E4 => r⁻¹ • (p - z))
    fun_prop

private theorem d205_cells {I : Type*} [Fintype I] (domain : I → Set E4)
    (hMeas : ∀ c, MeasurableSet (domain c)) :
    ∃ cell : I → Set E4,
      (∀ c, MeasurableSet (cell c) ∧ cell c ⊆ domain c) ∧
      Pairwise (fun c d : I => Disjoint (cell c) (cell d)) ∧
      (⋃ c, cell c) = ⋃ c, domain c := by
  classical
  let e := Fintype.equivFin I
  let idx (c : I) : ℕ := (e c).val
  let prev (c : I) : Set E4 := ⋃ d : I, if idx d < idx c then domain d else ∅
  let cell (c : I) : Set E4 := domain c \ prev c
  have hPrev (c : I) : MeasurableSet (prev c) := by
    apply MeasurableSet.iUnion
    intro d
    by_cases h : idx d < idx c
    · simpa only [if_pos h] using (hMeas d : MeasurableSet (domain d))
    · simpa only [if_neg h] using (MeasurableSet.empty : MeasurableSet (∅ : Set E4))
  refine ⟨cell, fun c => ⟨(hMeas c).diff (hPrev c), Set.diff_subset⟩, ?_, ?_⟩
  · intro c d hcd
    apply Set.disjoint_left.mpr
    intro p hp hq
    have hi : idx c ≠ idx d := fun h => hcd (e.injective (Fin.ext h))
    rcases lt_or_gt_of_ne hi with h | h
    · apply hq.2
      exact Set.mem_iUnion.mpr ⟨c, by simpa only [if_pos h] using hp.1⟩
    · apply hp.2
      exact Set.mem_iUnion.mpr ⟨d, by simpa only [if_pos h] using hq.1⟩
  · ext p
    constructor
    · intro hp
      obtain ⟨c,hc⟩ := Set.mem_iUnion.mp hp
      exact Set.mem_iUnion.mpr ⟨c,hc.1⟩
    · intro hp
      obtain ⟨c,hc⟩ := Set.mem_iUnion.mp hp
      let P (n : ℕ) : Prop := ∃ d : I, p ∈ domain d ∧ idx d = n
      have hEx : ∃ n, P n := ⟨idx c,c,hc,rfl⟩
      obtain ⟨d,hd,hdmin⟩ := Nat.find_spec hEx
      refine Set.mem_iUnion.mpr ⟨d,⟨hd,?_⟩⟩
      intro hp'
      have hp'' : p ∈ ⋃ k : I, if idx k < idx d then domain k else ∅ := hp'
      obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hp''
      by_cases hkd : idx k < idx d
      · have hk' : p ∈ domain k := by simpa only [if_pos hkd] using hk
        have hm : Nat.find hEx ≤ idx k := Nat.find_min' hEx (show P (idx k) from ⟨k,hk',rfl⟩)
        rw [← hdmin] at hm
        exact (not_lt_of_ge hm) hkd
      · rw [if_neg hkd] at hk
        exact hk.elim

private theorem d205_glue_on {I : Type*} [Fintype I] (domain : I → Set E4)
    (read : I → E4 → ℝ) (hOpen : ∀ c, IsOpen (domain c))
    (hSmooth : ∀ c, ContDiffOn ℝ ∞ (read c) (domain c))
    (hAgree : ∀ c d p, p ∈ domain c → p ∈ domain d → read c p = read d p) :
    let Ω : Set E4 := ⋃ c, domain c
    ∃ (Dphys : E4 → ℝ) (cell : I → Set E4),
      ContDiffOn ℝ ∞ Dphys Ω ∧ (∀ p ∉ Ω, Dphys p = 0) ∧
      (∀ c p, p ∈ domain c → Dphys p = read c p) ∧
      (∀ c, MeasurableSet (cell c) ∧ cell c ⊆ domain c) ∧
      Pairwise (fun c d : I => Disjoint (cell c) (cell d)) ∧ (⋃ c, cell c) = Ω := by
  classical
  intro Ω
  let owner (p : E4) (hp : p ∈ Ω) : I :=
    Classical.choose (show ∃ c : I, p ∈ domain c from Set.mem_iUnion.mp hp)
  have hOwn (p : E4) (hp : p ∈ Ω) : p ∈ domain (owner p hp) :=
    Classical.choose_spec (show ∃ c : I, p ∈ domain c from Set.mem_iUnion.mp hp)
  let Dphys (p : E4) : ℝ := if hp : p ∈ Ω then read (owner p hp) p else 0
  have hRead (c : I) (p : E4) (hp : p ∈ domain c) : Dphys p = read c p := by
    have hpΩ : p ∈ Ω := Set.mem_iUnion.mpr ⟨c,hp⟩
    rw [show Dphys p = read (owner p hpΩ) p from dif_pos hpΩ]
    exact hAgree _ _ _ (hOwn p hpΩ) hp
  have hΩOpen : IsOpen Ω := isOpen_iUnion hOpen
  have hΩSmooth : ContDiffOn ℝ ∞ Dphys Ω := by
    intro p hp
    obtain ⟨c,hc⟩ := Set.mem_iUnion.mp hp
    have he : Dphys =ᶠ[𝓝 p] read c := by
      filter_upwards [(hOpen c).mem_nhds hc] with y hy
      exact hRead c y hy
    exact (((hSmooth c).contDiffAt ((hOpen c).mem_nhds hc)).congr_of_eventuallyEq he).contDiffWithinAt
  obtain ⟨cell,hCells,hDisj,hUnion⟩ := d205_cells domain fun c => (hOpen c).measurableSet
  exact ⟨Dphys,cell,hΩSmooth,fun p hp => dif_neg hp,hRead,hCells,hDisj,hUnion⟩

private theorem d205_scaled_glue {I : Type*} [Fintype I] (U : Set E4) (z : I → E4)
    (r : I → ℝ) (dens : I → E4 → ℝ) (hr : ∀ c, 0 < r c) (hU : IsOpen U)
    (hSmooth : ∀ c, ContDiffOn ℝ ∞ (dens c) U)
    (hOverlap : ∀ c d x, x ∈ U → (r d)⁻¹ • (z c + r c • x - z d) ∈ U →
      dens c x = (r c / r d)^4 * dens d ((r d)⁻¹ • (z c + r c • x - z d))) :
    let chart := fun c (x : E4) => z c + r c • x
    let dom := fun c => chart c '' U
    let Ω := ⋃ c, dom c
    ∃ (Dphys : E4 → ℝ) (cell : I → Set E4),
      ContDiffOn ℝ ∞ Dphys Ω ∧ (∀ p ∉ Ω, Dphys p = 0) ∧
      (∀ c x, x ∈ U → Dphys (chart c x) = (r c)⁻¹ ^ 4 * dens c x) ∧
      (∀ c, MeasurableSet (cell c) ∧ cell c ⊆ dom c) ∧
      Pairwise (fun c d : I => Disjoint (cell c) (cell d)) ∧ (⋃ c, cell c) = Ω := by
  intro chart dom Ω
  let e (c : I) := d205_affine_homeo (z c) (r c) (hr c)
  let read (c : I) (p : E4) := (r c)⁻¹ ^ 4 * dens c ((e c).symm p)
  have hDom (c : I) : IsOpen (dom c) := (e c).isOpenMap U hU
  have hInvSmooth (c : I) : ContDiff ℝ ∞ ((e c).symm : E4 → E4) := by
    change ContDiff ℝ ∞ (fun p : E4 => (r c)⁻¹ • (p - z c))
    fun_prop
  have hMaps (c : I) : MapsTo (e c).symm (dom c) U := by
    intro p hp
    obtain ⟨x,hx,heq⟩ := hp
    have heq' : e c x = p := heq
    rw [← heq', (e c).symm_apply_apply]
    exact hx
  have hReadSmooth (c : I) : ContDiffOn ℝ ∞ (read c) (dom c) :=
    (show ContDiffOn ℝ ∞ (fun _ : E4 => (r c)⁻¹ ^ 4) (dom c) from contDiffOn_const).mul
      ((hSmooth c).comp (hInvSmooth c).contDiffOn (hMaps c))
  have hAgree (c d : I) (p : E4) (hc : p ∈ dom c) (hd : p ∈ dom d) :
      read c p = read d p := by
    obtain ⟨x,hx,hxp⟩ := hc
    have he : e c x = p := hxp
    have hdx : (e d).symm (e c x) ∈ U := hMaps d (he.symm ▸ hd)
    have hρ : dens c x = (r c / r d)^4 * dens d ((e d).symm (e c x)) :=
      hOverlap c d x hx hdx
    have hs : (r c)⁻¹ * (r c / r d) = (r d)⁻¹ := by
      rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ (hr c).ne', one_mul]
    rw [← he]
    change (r c)⁻¹ ^ 4 * dens c ((e c).symm (e c x)) =
      (r d)⁻¹ ^ 4 * dens d ((e d).symm (e c x))
    rw [(e c).symm_apply_apply, hρ, ← mul_assoc, ← mul_pow, hs]
  obtain ⟨Dphys,cell,hD,hOff,hRead,hCell,hDisj,hUnion⟩ :=
    d205_glue_on dom read hDom hReadSmooth hAgree
  refine ⟨Dphys,cell,hD,hOff,?_,hCell,hDisj,hUnion⟩
  intro c x hx
  have hx' : e c x ∈ dom c := ⟨x,hx,rfl⟩
  have hEq : Dphys (e c x) = read c (e c x) := hRead c (e c x) hx'
  change Dphys (e c x) = (r c)⁻¹ ^ 4 * dens c x
  rw [hEq]
  change (r c)⁻¹ ^ 4 * dens c ((e c).symm (e c x)) = _
  rw [(e c).symm_apply_apply]

open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal BigOperators
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open private affineHomeomorph from
  KnotHolonomy.ProofExecution20261113.OriginalWeakAffineRescalingPreservesItsActualCurvatureMass
open private affine_map_restrict affine_pull_integral from
  KnotHolonomy.ProofExecution20261113.OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap

private theorem d205_compact_density_integrable {Dphys : E4 → ℝ} {Ω K : Set E4}
    (hD : ContinuousOn Dphys Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    IntegrableOn Dphys K volume := by
  exact (hD.mono hKΩ).integrableOn_compact hK

private theorem d205_affine_integrable_pull (z : E4) (r : ℝ) (hr : 0 < r) (S : Set E4)
    (f : E4 → ℝ) :
    let T := fun x : E4 => z + r • x
    Integrable (fun x => f (T x)) ((volume : Measure E4).restrict S) ↔
      Integrable f ((volume : Measure E4).restrict (T '' S)) := by
  intro T
  have hEmb : MeasurableEmbedding T := (affineHomeomorph z r hr.ne').measurableEmbedding
  have hMap : Measure.map T ((volume : Measure E4).restrict S) =
      ENNReal.ofReal ((r ^ 4)⁻¹) • (volume : Measure E4).restrict (T '' S) :=
    affine_map_restrict z r hr S
  have hn : ENNReal.ofReal ((r ^ 4)⁻¹) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hr 4)))
  calc
    Integrable (fun x => f (T x)) ((volume : Measure E4).restrict S) ↔
        Integrable f (Measure.map T ((volume : Measure E4).restrict S)) :=
      hEmb.integrable_map_iff.symm
    _ ↔ Integrable f ((volume : Measure E4).restrict (T '' S)) := by
      rw [hMap]
      exact integrable_smul_measure hn ENNReal.ofReal_ne_top

private theorem d205_weighted_cells {I : Type*} [Fintype I]
    (z : I → E4) (r : I → ℝ) (U Ω K : Set E4)
    (Dphys : E4 → ℝ) (density : I → E4 → ℝ) (cell : I → Set E4)
    (hr : ∀ c, 0 < r c) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hD : ContinuousOn Dphys Ω)
    (hRead : ∀ c x, x ∈ U → Dphys (z c + r c • x) = (r c)⁻¹ ^ 4 * density c x)
    (hCell : ∀ c, MeasurableSet (cell c) ∧ cell c ⊆ (fun x : E4 => z c + r c • x) '' U)
    (hDisj : Pairwise (fun c d => Disjoint (cell c) (cell d)))
    (hUnion : (⋃ c, cell c) = Ω)
    (w : E4 → ℝ) (M₀ : ℝ) (hw : Measurable w) (hwB : ∀ p, |w p| ≤ M₀) :
    let chart := fun c (x : E4) => z c + r c • x
    let chartInv := fun c (p : E4) => (r c)⁻¹ • (p - z c)
    (∀ c : I,
      IntegrableOn (fun x => w (chart c x) * density c x) (chartInv c '' (K ∩ cell c)) ∧
      (∫ x in chartInv c '' (K ∩ cell c), w (chart c x) * density c x) =
        ∫ p in K ∩ cell c, w p * Dphys p) ∧
    (∫ p in K, w p * Dphys p) =
      ∑ c : I, ∫ x in chartInv c '' (K ∩ cell c), w (chart c x) * density c x := by
  classical
  intro chart chartInv
  let P c := K ∩ cell c
  let S c := chartInv c '' P c
  let f (p : E4) := w p * Dphys p
  have hDint : Integrable Dphys ((volume : Measure E4).restrict K) :=
    d205_compact_density_integrable hD hK hKΩ
  have hf : IntegrableOn f K volume := by
    have hwB' : ∀ᵐ p ∂((volume : Measure E4).restrict K), ‖w p‖ ≤ M₀ :=
      Eventually.of_forall fun p => by simpa only [Real.norm_eq_abs] using hwB p
    exact hDint.bdd_mul hw.aestronglyMeasurable hwB'
  have hPmem (c : I) : MeasurableSet (P c) := hK.measurableSet.inter (hCell c).1
  have hPint (c : I) : IntegrableOn f (P c) volume := hf.mono_set Set.inter_subset_left
  have hEmb (c : I) : MeasurableEmbedding (chart c) :=
    (affineHomeomorph (z c) (r c) (hr c).ne').measurableEmbedding
  have hLeft (c : I) : Function.LeftInverse (chartInv c) (chart c) := by
    intro x
    change (r c)⁻¹ • (z c + r c • x - z c) = x
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (hr c).ne', one_smul]
  have hRight (c : I) : Function.RightInverse (chartInv c) (chart c) := by
    intro p
    change z c + r c • ((r c)⁻¹ • (p - z c)) = p
    rw [smul_smul, mul_inv_cancel₀ (hr c).ne', one_smul]
    abel
  have hSpre (c : I) : S c = chart c ⁻¹' P c := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      change chart c (chartInv c p) ∈ P c
      rw [hRight c p]
      exact hp
    · intro hx
      exact ⟨chart c x, hx, hLeft c x⟩
  have hSmeas (c : I) : MeasurableSet (S c) := by
    rw [hSpre c]
    exact (hPmem c).preimage (hEmb c).measurable
  have hSsub (c : I) : S c ⊆ U := by
    rw [hSpre c]
    intro x hx
    have hp : chart c x ∈ P c := hx
    obtain ⟨y, hy, hEq⟩ := (hCell c).2 hp.2
    have hxy : y = x := (hEmb c).injective hEq
    exact hxy ▸ hy
  have hImage (c : I) : chart c '' S c = P c := by
    rw [hSpre c]
    exact Set.image_preimage_eq _ (hRight c).surjective
  have hPdisj : Pairwise (fun c d => Disjoint (P c) (P d)) :=
    fun _ _ hcd => (hDisj hcd).mono Set.inter_subset_right Set.inter_subset_right
  have hPunion : (⋃ c, P c) = K := by
    ext x
    constructor
    · intro hx
      obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hx
      exact hc.1
    · intro hx
      have hxΩ := hKΩ hx
      rw [← hUnion] at hxΩ
      obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hxΩ
      exact Set.mem_iUnion.mpr ⟨c, hx, hc⟩
  have hCoord (c : I) : (fun x => w (chart c x) * density c x) =ᵐ[
      (volume : Measure E4).restrict (S c)] (fun x => (r c)^4 * f (chart c x)) := by
    filter_upwards [ae_restrict_mem (hSmeas c)] with x hx
    have hRead' : Dphys (chart c x) = (r c)⁻¹ ^ 4 * density c x :=
      hRead c x (hSsub c hx)
    have hScale : (r c)^4 * Dphys (chart c x) = density c x := by
      rw [hRead', inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (hr c).ne'), one_mul]
    change w (chart c x) * density c x = (r c)^4 * (w (chart c x) * Dphys (chart c x))
    calc
      _ = w (chart c x) * ((r c)^4 * Dphys (chart c x)) :=
        congrArg (fun y : ℝ => w (chart c x) * y) hScale.symm
      _ = _ := mul_left_comm _ _ _
  have hPullF (c : I) : Integrable (fun x => f (chart c x))
      ((volume : Measure E4).restrict (S c)) := by
    have he : Integrable (fun x => f (chart c x)) ((volume : Measure E4).restrict (S c)) ↔
        Integrable f ((volume : Measure E4).restrict (chart c '' S c)) :=
      d205_affine_integrable_pull (z c) (r c) (hr c) (S c) f
    exact he.mpr ((hImage c).symm ▸ hPint c)
  have hCoordInt (c : I) : IntegrableOn (fun x => w (chart c x) * density c x) (S c) volume :=
    ((hPullF c).const_mul ((r c)^4)).congr (hCoord c).symm
  have hCoordEq (c : I) : (∫ x in S c, w (chart c x) * density c x) = ∫ p in P c, f p := by
    have hAffine : (∫ x in S c, f (chart c x)) =
        ((r c)^4)⁻¹ • (∫ p in chart c '' S c, f p) :=
      affine_pull_integral (z c) (r c) (hr c) (S c) f
    calc
      _ = ∫ x in S c, (r c)^4 * f (chart c x) := integral_congr_ae (hCoord c)
      _ = _ := by
        rw [integral_const_mul, hAffine, hImage c, smul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero _ (hr c).ne'), one_mul]
  refine ⟨fun c => ⟨hCoordInt c, hCoordEq c⟩, ?_⟩
  change (∫ p in K, f p) = ∑ c : I, ∫ x in S c, w (chart c x) * density c x
  calc
    _ = ∫ p in (⋃ c, P c), f p := by rw [hPunion]
    _ = ∑ c : I, ∫ p in P c, f p := integral_iUnion_fintype hPmem hPdisj hPint
    _ = _ := Finset.sum_congr rfl fun c _ => (hCoordEq c).symm

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)



open scoped _root_.Topology ENNReal ContDiff InnerProductSpace BoundedContinuousFunction Matrix Matrix.Norms.Elementwise BigOperators

theorem the_same_exhausted_separator_curvature_gives_its_same_physical_chern_density :
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (centers : Finset KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (radius : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ) (Y : ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (s : ℕ → ℝ)
    (ι tail τ : ℕ → ℕ)
    (A : ℕ → Fin 4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V) (J : ℕ → Fin 4 → Fin 4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V)
    (e : ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ) (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V)
    (X : Submodule ℝ (KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace.Jet 2)) (δ E Q C₃ C₆ C_sec M : ℝ),
    let I := ↥(centers : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
    let U := Metric.ball (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (1 / 8)
    let Kchart := Metric.closedBall (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (5 / 32)
    let μK : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 := volume.restrict Kchart
    let k := ι ∘ tail ∘ τ
    let center := fun n (c : I) => Y (tail (τ n)) + s (tail (τ n)) • c.val
    let scale := fun n (c : I) => s (tail (τ n)) * radius c.val
    let ψ := fun n c (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) => center n c + scale n c • x
    let T := fun (c d : I) (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) => (radius d.val)⁻¹ • (c.val + radius c.val • x - d.val)
    let W := fun c d => U ∩ T c d ⁻¹' U
    let F₀ := fun n x => KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.curvatureRow (fun i => A n i x) (fun j i => J n j i x)
    let eChart := fun n c x => (scale n c)^4 * e (k n) (ψ n c x)
    (∀ c : I, 0 < radius c.val) → (∀ n, 0 < s n) →
    StrictMono tail → StrictMono τ →
    0 ≤ δ → 0 ≤ Q → 0 ≤ C₃ → 0 ≤ C₆ →
    ∀ (d : I → ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ) (aGauge : I → ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.Analysis.SU2BoundaryPlane.SU2)
      (g : I → ℕ → KnotHolonomy.ProofExecution20261113.OriginalH1GaugeHasItsActualWeakSecondJet.GaugeSecondJet)
      (a : I → ℕ → Fin 4 → X) (a₄ : I → ℕ → Fin 4 → Lp KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V 4 KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ)
      (f : I → ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ)
      (v : I → ℕ → Fin m → Fin 4 → (Kchart →ᵇ ℝ))
      (vLim : I → Fin m → Fin 4 → (Kchart →ᵇ ℝ)),
    let aRead := fun c n i x => ((a c (τ n) i).val.1 x)
    let jRead := fun c n j i x => ((a c (τ n) i).val.2 j x)
    let Fg := fun c n x => KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.curvatureRow (fun i => aRead c n i x) (fun j i => jRead c n j i x)
    (∀ c n, ‖a₄ c (τ n)‖ ≤ δ ∧
      KnotHolonomy.ProofExecution20261113.OriginalDeckCoulombGaugeGivesItsActualPhysicalW16.SamePhysicalLocalW16 b (a c (τ n)) (a₄ c (τ n)) (d c (τ n)) E 8 Q C₃ C₆ C_sec M) →
    (∀ c n, KnotHolonomy.ProofExecution20261113.OriginalH1GaugeHasItsActualWeakSecondJet.weakMatrixSecond (g c (τ n)) ∧
      (fun x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => (g c (τ n)).1 x) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] fun x => (aGauge c (τ n) x : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)) →
    (∀ c n, ∀ᵐ x ∂KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ, ∀ i,
      (g c (τ n)).2.1 i x =
        (aGauge c (τ n) x : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) * KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (scale n c • A (k n) i (ψ n c x)) -
          KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (aRead c n i x) * (aGauge c (τ n) x : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)) →
    (∀ c n z i, ∀ᵐ x ∂μK, ∀ hx : x ∈ Kchart,
      v c n z i ⟨x,hx⟩ = KnotHolonomy.ProofExecution20261113.OriginalCoulombGraphKeepsItsActualPhysicalColorJets.colorRead b z (aRead c n i x)) →
    (∀ c z i, Tendsto (fun n => v c n z i) atTop (𝓝 (vLim c z i))) →
    (∀ c n, ∀ᵐ x ∂KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ, ∀ i j,
      Fg c n x i j =
        KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.actualAd (aGauge c (τ n) x) ((scale n c)^2 • F₀ (k n) (ψ n c x) i j)) →
    (∀ c n, f c (τ n) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] eChart n c) →
    (∀ c n, Integrable (eChart n c) (volume : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)) →
    let rel := fun n c d x => aGauge c (τ n) x * (aGauge d (τ n) (T c d x))⁻¹
    let h := fun n c d => KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge.overlapGaugeValue (aGauge c (τ n)) (aGauge d (τ n) ∘ T c d)
    let aR := fun c d n i x => (radius c.val / radius d.val) • aRead d n i (T c d x)
    let jR := fun c d n j i x => (radius c.val / radius d.val)^2 • jRead d n j i (T c d x)
    (StrictMono ι → StrictMono k) ∧
    (∀ n c d x, ψ n d (T c d x) = ψ n c x ∧ scale n c / scale n d = radius c.val / radius d.val) ∧
    (∀ c d, IsOpen (W c d) ∧ T c d '' W c d = W d c) ∧
    (∀ n c x, T c c x = x ∧ h n c c x = 1) ∧
    (∀ n c d l x, T d l (T c d x) = T c l x ∧ h n c d x * h n d l (T c d x) = h n c l x) ∧
    (∀ n c d, ∀ᵐ x ∂((volume : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4).restrict (W c d)), ∀ i j,
      Fg c n x i j = (radius c.val / radius d.val)^2 • KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.actualAd (rel n c d x) (Fg d n (T c d x) i j)) ∧
    (∀ n c d, ∀ᵐ x ∂((volume : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4).restrict (W c d)),
      f c (τ n) x = (radius c.val / radius d.val)^4 * f d (τ n) (T c d x)) ∧
    (∀ n c d B, MeasurableSet B → B ⊆ W c d →
      (∫ x in B, f c (τ n) x) = ∫ x in T c d '' B, f d (τ n) x) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ n c d,
      let ν : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 := volume.restrict (W c d)
      KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge.overlapRelativeW26 (W c d) (h n c d) (aRead c n) (aR c d n) (jRead c n) (jR c d n) ∧
      (eLpNorm (h n c d) 6 ν).toReal ≤ C ∧
      (∀ i, (eLpNorm (KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge.overlapRelativeRow (h n c d) (aRead c n) (aR c d n) i) 6 ν).toReal ≤ C) ∧
      ∀ j i, (eLpNorm (KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge.overlapRelativeSecondRow (h n c d) (aRead c n) (aR c d n)
        (jRead c n) (jR c d n) j i) 6 ν).toReal ≤ C) ∧
    ∀ (σ₀ : ℕ → ℕ), StrictMono σ₀ →
      let Wp := fun cd : I × I => W cd.1 cd.2
      let hp := fun (cd : I × I) n => h n cd.1 cd.2
      let Dp := fun (cd : I × I) n => KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge.overlapRelativeRow
        (hp cd n) (aRead cd.1 n) (aR cd.1 cd.2 n)
      ∃ (r : ℕ → ℕ) (Kex : (I × I) → ℕ → Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
        (L : (cd : I × I) → (n : ℕ) → KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapWindowsShareTheirActualSubsequence.OverlapWindowLimit (Kex cd n))
        (H : (I × I) → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)
        (D : (I × I) → Fin 4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)
        (G : (I × I) → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.Analysis.SU2BoundaryPlane.SU2),
        let q := σ₀ ∘ r
        StrictMono r ∧ StrictMono q ∧ StrictMono (τ ∘ q) ∧
        (StrictMono ι → StrictMono (k ∘ q)) ∧
        (∀ cd, KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits.IsActualOverlapCompactExhaustion (Wp cd) (Kex cd)) ∧
        KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits.ExhaustedOverlapRowsOf Wp Kex
          (fun cd => hp cd ∘ q) (fun cd => Dp cd ∘ q) L H D ∧
        (∀ cd (K : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4), IsCompact K → K ⊆ Wp cd → ∃ j, K ⊆ interior (Kex cd j)) ∧
        (∀ cd (K : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4), IsCompact K → K ⊆ Wp cd →
          let νK : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 := volume.restrict K
          Tendsto (fun n => eLpNorm (fun x => hp cd (q n) x - H cd x) 6 νK) atTop (𝓝 0) ∧
          ∀ i, Tendsto (fun n => eLpNorm (fun x => Dp cd (q n) i x - D cd i x) 6 νK) atTop (𝓝 0)) ∧
        (∀ cd x, x ∈ Wp cd → ((G cd x : KnotHolonomy.Analysis.SU2BoundaryPlane.SU2) : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) = H cd x) ∧
        (∀ cd, ContinuousOn (G cd) (Wp cd)) ∧
        (∀ c x, x ∈ W c c → G (c,c) x = 1) ∧
        (∀ c d l x, x ∈ W c d → T c d x ∈ W d l → x ∈ W c l →
          G (c,d) x * G (d,l) (T c d x) = G (c,l) x) ∧
        (∀ c d x, x ∈ W c d → G (d,c) (T c d x) = (G (c,d) x)⁻¹) ∧
        (∀ n c d B, MeasurableSet B → B ⊆ W c d →
          (∫ x in B, f c (τ (q n)) x) = ∫ x in T c d '' B, f d (τ (q n)) x) ∧
        (∀ c d i, KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge.overlapWeakDerivative (W c d) (H (c,d)) (D (c,d) i) i) ∧
        (∀ c d, ContDiffOn ℝ 1 (H (c,d)) (W c d)) ∧
        (∀ c d x, x ∈ W c d →
          HasFDerivAt (H (c,d)) (KnotHolonomy.ProofExecution20261113.OriginalWeakTransitionsRecoverTheirActualSmoothNativeRows.actualTransitionDerivative (fun i => D (c,d) i x)) x) ∧
        (∀ c d i x, x ∈ W c d → fderiv ℝ (H (c,d)) x (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.basis i) = D (c,d) i x) ∧
        (∀ c i x, x ∈ W c c → D (c,c) i x = 0) ∧
        (∀ c d l i x, x ∈ W c d → T c d x ∈ W d l → x ∈ W c l →
          D (c,d) i x * H (d,l) (T c d x) +
            (radius c.val / radius d.val) • (H (c,d) x * D (d,l) i (T c d x)) =
              D (c,l) i x) ∧
        let aL := fun c i (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) =>
          ∑ z : Fin m, (@dite ℝ (x ∈ Kchart) (Classical.propDecidable _) (fun hx => vLim c z i ⟨x,hx⟩) (fun _ => 0)) • b z
        let M := KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead
        let Lc := fun c i x => M (aL c i x)
        let Rc := fun c d i x => M ((radius c.val / radius d.val) • aL d i (T c d x))
        let eᵢ := KnotHolonomy.ProofExecution20261113.S4StereographicMetric.basis
        let derivative := fun (F : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 →
            KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) i x => fderiv ℝ F x (eᵢ i)
        let curv := fun P i j x => derivative (P j) i x - derivative (P i) j x + P i x * P j x - P j x * P i x
        (∀ c i, ContinuousOn (aL c i) U) ∧
        (∀ c i (K : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4),
          IsCompact K → K ⊆ U →
          Tendsto (fun n => eLpNorm (fun x => aRead c (q n) i x - aL c i x) 6 (volume.restrict K)) atTop (𝓝 0)) ∧
        (∀ c d i x, x ∈ W c d →
          D (c,d) i x = H (c,d) x * Rc c d i x - Lc c i x * H (c,d) x) ∧
        ((∀ c i, ContDiffOn ℝ ∞ (Lc c i) U) →
          (∀ c d, ContDiffOn ℝ ∞ (H (c,d)) (W c d)) ∧
          (∀ c d i, ContDiffOn ℝ ∞ (D (c,d) i) (W c d)) ∧
          (∀ c d i x, x ∈ W c d →
            let inv := fun y => (↑((G (c,d) y)⁻¹) : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)
            derivative inv i x = inv x * Lc c i x - Rc c d i x * inv x) ∧
          (∀ c d i j x, x ∈ W c d →
            let inv := (↑((G (c,d) x)⁻¹) : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)
            curv (Lc c) i j x = (radius c.val / radius d.val)^2 •
              (H (c,d) x * curv (Lc d) i j (T c d x) * inv)) ∧
          let chart := fun (c : I) (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) => c.val + radius c.val • x
          let chartInv := fun (c : I) (p : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) => (radius c.val)⁻¹ • (p - c.val)
          let domain := fun c : I => chart c '' U
          let Ω := ⋃ c : I, domain c
          let density := fun (c : I) (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) =>
            2 * ((Matrix.trace (curv (Lc c) 0 1 x * curv (Lc c) 2 3 x)) -
              (Matrix.trace (curv (Lc c) 0 2 x * curv (Lc c) 1 3 x)) +
              (Matrix.trace (curv (Lc c) 0 3 x * curv (Lc c) 1 2 x))).re
          (∀ c, ContDiffOn ℝ ∞ (density c) U ∧ IsOpen (domain c) ∧
            Function.LeftInverse (chartInv c) (chart c) ∧
            Function.RightInverse (chartInv c) (chart c)) ∧
          (∀ c d x, x ∈ W c d →
            density c x = (radius c.val / radius d.val)^4 * density d (T c d x)) ∧
          ∃ (Dphys : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ) (cell : I → Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4),
            ContDiffOn ℝ ∞ Dphys Ω ∧ (∀ p ∉ Ω, Dphys p = 0) ∧
            (∀ c x, x ∈ U → Dphys (chart c x) = (radius c.val)⁻¹ ^ 4 * density c x) ∧
            (∀ c, MeasurableSet (cell c) ∧ cell c ⊆ domain c) ∧
            Pairwise (fun c d : I => Disjoint (cell c) (cell d)) ∧ (⋃ c, cell c) = Ω ∧
            (∀ (K : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4), IsCompact K → K ⊆ Ω → IntegrableOn Dphys K) ∧
            (∀ (K : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4), IsCompact K → K ⊆ Ω →
              letI : Fintype I := centers.finite_toSet.fintype
              ∀ (w : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ) (M₀ : ℝ), Measurable w → (∀ p, |w p| ≤ M₀) →
              (∀ c : I,
                IntegrableOn (fun x => w (chart c x) * density c x)
                  (chartInv c '' (K ∩ cell c)) ∧
                (∫ x in chartInv c '' (K ∩ cell c), w (chart c x) * density c x) =
                  ∫ p in K ∩ cell c, w p * Dphys p) ∧
              (∫ p in K, w p * Dphys p) =
                ∑ c : I, ∫ x in chartInv c '' (K ∩ cell c), w (chart c x) * density c x)) := by
  classical
  intro centers radius Y s ι tail τ A J e m b X δ E Q C₃ C₆ C_sec M
    I U Kchart μK k center scale ψ T W F₀ eChart
    hRadius hs hTail hτ hδ hQ hC₃ hC₆
    dm aGauge g a a₄ f v vLim aRead jRead Fg
    hW16 hGauge hSource hReps hLimit hConjugate hDensity hIntegrable rel h aR jR
  obtain ⟨hk, hPhysical, hGeom, hSelf, hCompose, hCurvature, hEnergy, hMass, hBound, hLater⟩ :=
    OriginalExhaustedSeparatorTransitionsGlueTheirSamePhysicalConnection.the_same_exhausted_separator_transitions_glue_their_physical_connection
      centers radius Y s ι tail τ A J e m b X δ E Q C₃ C₆ C_sec M
      hRadius hs hTail hτ hδ hQ hC₃ hC₆ dm aGauge g a a₄ f v vLim
      hW16 hGauge hSource hReps hLimit hConjugate hDensity hIntegrable
  refine ⟨hk, hPhysical, hGeom, hSelf, hCompose, hCurvature, hEnergy, hMass, hBound, ?_⟩
  intro σ₀ hσ₀ Wp hp Dp
  obtain ⟨r, Kex, L, H, D₀, G, hr, hq, hτq, hkq, hKex, hRows, hCompact, hStrong,
    hG, hGCont, hGOne, hGTriple, hGInv, hMassQ, hWeak, hDiff, hDeriv, hRead, hZero, hTriple,
    hColorC, hColor6, hLaw, hLaterSmooth⟩ :=
    hLater σ₀ hσ₀
  refine ⟨r, Kex, L, H, D₀, G, hr, hq, hτq, hkq, hKex, hRows, hCompact, hStrong,
    hG, hGCont, hGOne, hGTriple, hGInv, hMassQ, hWeak, hDiff, hDeriv, hRead, hZero, hTriple, ?_⟩
  intro aL readM Lc Rc eᵢ derivative curv
  refine ⟨hColorC, hColor6, hLaw, ?_⟩
  intro hSmooth
  obtain ⟨hHSmooth, hDSmooth, hInvDerivative, hGaugeCurvature⟩ := hLaterSmooth hSmooth
  refine ⟨hHSmooth, hDSmooth, hInvDerivative, hGaugeCurvature, ?_⟩
  intro chart chartInv domain Ω density
  have hU : IsOpen U := Metric.isOpen_ball
  have hLocalSmooth (c : I) : ContDiffOn ℝ ∞ (density c) U := by
    change ContDiffOn ℝ ∞ (fun x => d205_chern_density
      (fun i j => d205_curvature (Lc c) i j x)) U
    exact d205_density_smooth U hU (Lc c) (hSmooth c)
  have hLocalGeometry (c : I) : IsOpen (domain c) ∧
      Function.LeftInverse (chartInv c) (chart c) ∧
      Function.RightInverse (chartInv c) (chart c) := by
    let aff := d205_affine_homeo c.val (radius c.val) (hRadius c)
    change IsOpen ((aff : E4 → E4) '' U) ∧
      Function.LeftInverse (aff.symm : E4 → E4) (aff : E4 → E4) ∧
      Function.RightInverse (aff.symm : E4 → E4) (aff : E4 → E4)
    exact ⟨aff.isOpenMap U hU, aff.symm_apply_apply, aff.apply_symm_apply⟩
  have hOverlap (c d : I) (x : E4) (hx : x ∈ W c d) :
      density c x = (radius c.val / radius d.val)^4 * density d (T c d x) := by
    let hcd : Matrix2 := H (c,d) x
    let ginv : Matrix2 := ↑((G (c,d) x)⁻¹)
    have hInv : ginv * hcd = 1 := d205_inverse_mul (G (c,d) x) hcd (hG (c,d) x hx)
    change d205_chern_density (fun i j => curv (Lc c) i j x) =
      (radius c.val / radius d.val)^4 *
        d205_chern_density (fun i j => curv (Lc d) i j (T c d x))
    exact d205_density_transfer (radius c.val / radius d.val) hcd ginv
      (fun i j => curv (Lc c) i j x) (fun i j => curv (Lc d) i j (T c d x)) hInv
      (fun i j => hGaugeCurvature c d i j x hx)
  refine ⟨fun c => ⟨hLocalSmooth c, hLocalGeometry c⟩, hOverlap, ?_⟩
  letI : Fintype I := centers.finite_toSet.fintype
  let z : I → E4 := fun c => c.val
  let rad : I → ℝ := fun c => radius c.val
  obtain ⟨Dphys, cell, hDS, hDZero, hDRead, hCell, hDisj, hUnion⟩ :=
    d205_scaled_glue U z rad density hRadius hU hLocalSmooth
      (fun c d x hx hy => hOverlap c d x ⟨hx, hy⟩)
  refine ⟨Dphys, cell, hDS, hDZero, hDRead, hCell, hDisj, hUnion, ?_, ?_⟩
  · intro K hK hKΩ
    exact d205_compact_density_integrable hDS.continuousOn hK hKΩ
  · intro K hK hKΩ w M₀ hw hwB
    exact d205_weighted_cells z rad U Ω K Dphys density cell hRadius hK hKΩ
      hDS.continuousOn hDRead hCell hDisj hUnion w M₀ hw hwB

end KnotHolonomy.ProofExecution20261113.OriginalExhaustedSeparatorCurvatureGivesItsSamePhysicalChernDensity
