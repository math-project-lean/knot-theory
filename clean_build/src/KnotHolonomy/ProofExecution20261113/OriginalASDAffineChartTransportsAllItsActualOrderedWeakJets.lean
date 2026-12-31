import KnotHolonomy.ProofExecution20261113.OriginalASDAffineNormalizationTransportsItsActualPhysicalWeakTests
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarPhysicalChartNormalizesItsActualGramAndDeck
import KnotHolonomy.ProofExecution20261113.OriginalASDLocalInhomogeneousEquationReturnsTheSameUnweightedScalarJet

noncomputable section
open Set Filter MeasureTheory Function
open scoped ContDiff BigOperators ENNReal InnerProductSpace _root_.Topology Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 22000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDAffineChartTransportsAllItsActualOrderedWeakJets

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1424:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_7133a619fc1a_B1424_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev Direction := Fin 4
private abbrev Row := Direction → Direction → ℝ
private abbrev dir (i : Direction) : E4 := EuclideanSpace.single i 1

private theorem sum_basis (x : E4) : (∑ i, x.ofLp i • dir i) = x := by
  simpa only [dir, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
    (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr x

private def affine (x₀ : E4) (L : E4 ≃L[ℝ] E4) : E4 ≃ₜ E4 where
  toFun := fun x => x₀ + L x
  invFun := fun x => L.symm (x - x₀)
  left_inv := fun x => by simp
  right_inv := fun x => by simp only [ContinuousLinearEquiv.apply_symm_apply]; abel
  continuous_toFun := continuous_const.add L.continuous
  continuous_invFun := L.symm.continuous.comp (continuous_id.sub continuous_const)

private theorem affine_symm (x₀ : E4) (L : E4 ≃L[ℝ] E4) :
    (affine (-L.symm x₀) L.symm : E4 → E4) = (affine x₀ L).symm := by
  funext x
  change -L.symm x₀ + L.symm x = L.symm (x-x₀)
  rw [map_sub]
  abel

private theorem scaled_inverse_map (e : E4 ≃ₜ E4) (m n : Measure E4)
    {s : ℝ} (hs : 0 < s) (h : Measure.map e m = ENNReal.ofReal s • n) :
    Measure.map e.symm n = ENNReal.ofReal s⁻¹ • m := by
  let c := ENNReal.ofReal s
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
  have hh : Measure.map e.symm (Measure.map e m) = m := by
    rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable]
    simp
  calc
    _ = c⁻¹ • (c • Measure.map e.symm n) := by
      rw [smul_smul, ENNReal.inv_mul_cancel hc ENNReal.ofReal_ne_top, one_smul]
    _ = c⁻¹ • Measure.map e.symm (Measure.map e m) := by rw [h, Measure.map_smul _ e.symm.continuous.measurable.aemeasurable]
    _ = _ := by rw [hh, ENNReal.ofReal_inv_of_pos hs]

private theorem scaled_lp_pull {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E4 ≃ₜ E4) (m n : Measure E4) {s : ℝ} (hs : 0 < s)
    (h : Measure.map e m = ENNReal.ofReal s • n) :
    ∃ P : Lp F 2 n →L[ℝ] Lp F 2 m,
      ∀ f, (fun x => P f x) =ᵐ[m] (fun x => f (e x)) := by
  let c := ENNReal.ofReal s
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
  let mp : MeasurePreserving e m (c • n) := ⟨e.continuous.measurable,h⟩
  have hAE {p : E4 → Prop} (hp : ∀ᵐ x ∂n, p x) : ∀ᵐ x ∂m, p (e x) := by
    apply mp.quasiMeasurePreserving.ae
    rwa [Measure.ae_ennreal_smul_measure_eq hc]
  let good (f : Lp F 2 n) : MemLp (fun x => f x) 2 (c • n) :=
    (Lp.memLp f).smul_measure ENNReal.ofReal_ne_top
  let pulled (f : Lp F 2 n) : MemLp (fun x => f (e x)) 2 m :=
    (good f).comp_measurePreserving mp
  let P₀ (f : Lp F 2 n) := (pulled f).toLp _
  have hP (f : Lp F 2 n) : (fun x => P₀ f x) =ᵐ[m] fun x => f (e x) :=
    (pulled f).coeFn_toLp
  let P : Lp F 2 n →ₗ[ℝ] Lp F 2 m :=
    { toFun := P₀
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [hP (f+g), hP f, hP g, hAE (Lp.coeFn_add f g), Lp.coeFn_add (P₀ f) (P₀ g)] with x hfg hf hg hAdd hOut
        change P₀ (f+g) x = (P₀ f + P₀ g) x
        exact hfg.trans (hAdd.trans ((congrArg₂ (· + ·) hf hg).symm.trans hOut.symm))
      map_smul' := by
        intro a f
        apply Lp.ext
        filter_upwards [hP (a • f), hP f, hAE (Lp.coeFn_smul a f), Lp.coeFn_smul a (P₀ f)] with x haf hf hMul hOut
        change P₀ (a • f) x = (a • P₀ f) x
        exact haf.trans (hMul.trans ((congrArg (a • ·) hf).symm.trans hOut.symm)) }
  let B : ℝ := (c ^ (1 / (2 : ENNReal)).toReal).toReal
  have hBound (f : Lp F 2 n) : ‖P f‖ ≤ B * ‖f‖ := by
    apply le_of_eq
    change ‖P₀ f‖ = B * ‖f‖
    simp only [Lp.norm_def]
    have hComp : eLpNorm (fun x => f (e x)) 2 m = eLpNorm (fun x => f x) 2 (c • n) :=
      eLpNorm_comp_measurePreserving (good f).aestronglyMeasurable mp
    have hScale : eLpNorm (fun x => f x) 2 (c • n) = c ^ (1 / (2 : ENNReal)).toReal * eLpNorm f 2 n :=
      eLpNorm_smul_measure_of_ne_top (by norm_num) _ c (Lp.aestronglyMeasurable f)
    rw [eLpNorm_congr_ae (hP f), hComp, hScale, ENNReal.toReal_mul]
  exact ⟨P.mkContinuous B hBound, hP⟩

private theorem affine_l2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E4 ≃ₜ E4) (m n : Measure E4) {s : ℝ} (hs : 0 < s)
    (hp : Measure.map e m = ENNReal.ofReal s • n) :
    ∃ P : Lp F 2 n ≃L[ℝ] Lp F 2 m,
      (∀ f, (fun x => P f x) =ᵐ[m] (fun x => f (e x))) ∧
      (∀ f, (fun x => P.symm f x) =ᵐ[n] (fun x => f (e.symm x))) := by
  have hb := scaled_inverse_map e m n hs hp
  obtain ⟨P,hP⟩ := scaled_lp_pull (F := F) e m n hs hp
  obtain ⟨Q,hQ⟩ := scaled_lp_pull (F := F) e.symm n m (inv_pos.mpr hs) hb
  have hAeF {p : E4 → Prop} (h : ∀ᵐ x ∂n, p x) : ∀ᵐ x ∂m, p (e x) := by
    have mp : MeasurePreserving e m (ENNReal.ofReal s • n) := ⟨e.continuous.measurable,hp⟩
    apply mp.quasiMeasurePreserving.ae
    rwa [Measure.ae_ennreal_smul_measure_eq (ENNReal.ofReal_pos.mpr hs).ne']
  have hAeB {p : E4 → Prop} (h : ∀ᵐ x ∂m, p x) : ∀ᵐ x ∂n, p (e.symm x) := by
    have mp : MeasurePreserving e.symm n (ENNReal.ofReal s⁻¹ • m) := ⟨e.symm.continuous.measurable,hb⟩
    apply mp.quasiMeasurePreserving.ae
    rwa [Measure.ae_ennreal_smul_measure_eq (ENNReal.ofReal_pos.mpr (inv_pos.mpr hs)).ne']
  have hLeft : LeftInverse Q P := by
    intro f
    apply Lp.ext
    filter_upwards [hQ (P f), hAeB (hP f)] with x hx hy
    change Q (P f) x = f x
    exact hx.trans (hy.trans (congrArg (fun y => f y) (e.apply_symm_apply x)))
  have hRight : RightInverse Q P := by
    intro f
    apply Lp.ext
    filter_upwards [hP (Q f), hAeF (hQ f)] with x hx hy
    change P (Q f) x = f x
    exact hx.trans (hy.trans (congrArg (fun y => f y) (e.symm_apply_apply x)))
  exact ⟨ContinuousLinearEquiv.equivOfInverse P Q hLeft hRight,hP,hQ⟩

run_cmd recordBoundary "ACTUAL_AFFINE_L2_PULLBACK_AND_INVERSE"

private theorem sum_cons_words {F : Type*} [AddCommMonoid F] (n : ℕ)
    (f : (Fin (n+1) → Direction) → F) :
    (∑ w, f w) = ∑ a : Direction, ∑ w : Fin n → Direction, f (Fin.cons a w) := by
  let e : (Fin (n+1) → Direction) ≃ (Direction × (Fin n → Direction)) :=
    { toFun := fun w => (w 0, Fin.tail w)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := Fin.cons_self_tail
      right_inv := by rintro ⟨a,w⟩; simp }
  calc
    (∑ w, f w) = ∑ p : Direction × (Fin n → Direction), f (Fin.cons p.1 p.2) :=
      Fintype.sum_equiv e _ _ fun w => congrArg f (Fin.cons_self_tail w).symm
    _ = _ := Fintype.sum_prod_type _

private def coeff (a : Row) (w : List Direction) (b : Fin w.length → Direction) : ℝ :=
  ∏ j : Fin w.length, a (w.get j) (b j)

private theorem coeff_cons (a : Row) (w : List Direction) (i j : Direction)
    (b : Fin w.length → Direction) :
    coeff a (i :: w) (Fin.cons j b) = a i j * coeff a w b := by
  let withHead : Fin (w.length+1) → Direction := Fin.cons j b
  let f (p : Fin (w.length+1)) := a ((i::w).get p) (withHead p)
  change (∏ p, f p) = _
  calc
    _ = f 0 * ∏ p : Fin w.length, f p.succ := Fin.prod_univ_succ f
    _ = _ := by
      simp only [f, withHead, coeff, List.get_cons_zero, List.get_cons_succ', Fin.cons_zero, Fin.cons_succ]

private def transform {F G : Type*} [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]
    (a : Row) (P : F →ₗ[ℝ] G) (w : List Direction) : (List Direction → F) →ₗ[ℝ] G :=
  ∑ b : Fin w.length → Direction, coeff a w b • (P.comp (LinearMap.proj (List.ofFn b)))

private theorem transform_apply {F G : Type*} [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G] (a : Row) (P : F →ₗ[ℝ] G)
    (w : List Direction) (jets : List Direction → F) :
    transform a P w jets = ∑ b : Fin w.length → Direction, coeff a w b • P (jets (List.ofFn b)) := by
  simp only [transform, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply]

private theorem transform_nil {F G : Type*} [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G] (a : Row) (P : F →ₗ[ℝ] G) (jets : List Direction → F) :
    transform a P [] jets = P (jets []) := by
  rw [transform_apply]
  have hEmpty : (Finset.univ : Finset (Fin 0 → Direction)) = {Fin.elim0} := by
    ext b
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subsingleton.elim _ _
  rw [hEmpty, Finset.sum_singleton]
  simp [coeff]

private theorem transform_cons {F G : Type*} [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G] (a : Row) (P : F →ₗ[ℝ] G)
    (w : List Direction) (i : Direction) (jets : List Direction → F) :
    transform a P (i::w) jets = ∑ j : Direction, a i j • transform a P w (fun v => jets (j::v)) := by
  rw [transform_apply]
  let term (b : Fin (w.length+1) → Direction) : G :=
    coeff a (i::w) b • P (jets (List.ofFn b))
  change (∑ b, term b) = _
  rw [sum_cons_words w.length term]
  simp only [term, coeff_cons, List.ofFn_cons, transform_apply, mul_smul, Finset.smul_sum]

private theorem coefficient_inverse (L : E4 ≃L[ℝ] E4) (i k : Direction) :
    (∑ j : Direction, (L.symm (dir i)).ofLp j * (L (dir j)).ofLp k) =
      if i = k then 1 else 0 := by
  let coord : E4 →ₗ[ℝ] ℝ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.coord k
  have h := congrArg (coord ∘ L) (sum_basis (L.symm (dir i)))
  change coord (L (∑ j, (L.symm (dir i)).ofLp j • dir j)) = coord (L (L.symm (dir i))) at h
  simp only [map_sum, map_smul, L.apply_symm_apply] at h
  change (∑ j : Direction, (L.symm (dir i)).ofLp j * (L (dir j)).ofLp k) = (dir i).ofLp k at h
  simpa [dir, PiLp.single_apply, eq_comm] using h

private theorem transform_inverse {F G : Type*} [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G] (a b : Row) (P : F →ₗ[ℝ] G) (Q : G →ₗ[ℝ] F)
    (hInv : LeftInverse Q P)
    (hMat : ∀ i k, (∑ j, b i j * a j k) = if i = k then 1 else 0)
    (jets : List Direction → F) :
    (fun w => transform b Q w (fun v => transform a P v jets)) = jets := by
  funext w
  induction w generalizing jets with
  | nil =>
    simp only [transform_nil]
    exact hInv _
  | cons i w ih =>
    rw [transform_cons]
    have hRow (j : Direction) : (fun v => transform a P (j::v) jets) =
        ∑ k : Direction, a j k • (fun v => transform a P v (fun t => jets (k::t))) := by
      funext v
      simp only [transform_cons, Finset.sum_apply, Pi.smul_apply]
    simp only [hRow, map_sum, map_smul, Finset.smul_sum, smul_smul, ih]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, hMat]
    simp

run_cmd recordBoundary "ORDERED_WORD_TRANSFORM_AND_EXACT_INVERSE_MATRICES"
private abbrev CellTest {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    (U : Set E4) (v : E4 → C) : Prop :=
  ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ U

private abbrev weakFirst {C : Type*} [NormedAddCommGroup C] [InnerProductSpace ℝ C]
    (μ : Measure E4) (U : Set E4) (u : E4 → C) (du : Direction → E4 → C) : Prop :=
  ∀ i v, CellTest U v →
    (∫ x, inner ℝ (du i x) (v x) ∂μ) = -(∫ x, inner ℝ (u x) (fderiv ℝ v x (dir i)) ∂μ)

private abbrev orderedWeak {C : Type*} [NormedAddCommGroup C] [InnerProductSpace ℝ C]
    (μ : Measure E4) (U : Set E4) (k : ℕ) (jets : List Direction → Lp C 2 μ) : Prop :=
  ∀ (word : List Direction) (i : Direction), word.length < k → ∀ v, CellTest U v →
    (∫ x, inner ℝ (jets (i::word) x) (v x) ∂μ) =
      -(∫ x, inner ℝ (jets word x) (fderiv ℝ v x (dir i)) ∂μ)

private abbrev matrixRow (L : E4 ≃L[ℝ] E4) : Row := fun i j => (L (dir i)).ofLp j

private theorem affine_data {C : Type*} [NormedAddCommGroup C] [InnerProductSpace ℝ C]
    [CompleteSpace C] (x₀ : E4) (L : E4 ≃L[ℝ] E4)
    (hPos : 0 < |LinearMap.det L.toLinearEquiv.toLinearMap|)
    (hVol : Measure.map (affine x₀ L) (volume : Measure E4) =
      ENNReal.ofReal (|LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹) • volume)
    (U : Set E4) (hU : IsOpen U) :
    let e := affine x₀ L
    let Uhat := e ⁻¹' U
    let m := (volume : Measure E4).restrict U
    let n := (volume : Measure E4).restrict Uhat
    Measure.map e n = ENNReal.ofReal (|LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹) • m ∧
    ∀ (u : E4 → C) (du : Direction → E4 → C), MemLp u 2 m → (∀ j, MemLp (du j) 2 m) →
      weakFirst m U u du →
        weakFirst n Uhat (u ∘ e) (fun i x => ∑ j : Direction, matrixRow L i j • du j (e x)) := by
  intro e Uhat m n
  obtain ⟨_,_,_,hPush,_,_,_,_,_,_,_,_,_,hJet⟩ :=
    OriginalASDAffineNormalizationTransportsItsActualPhysicalWeakTests.same_affine_normalization_preserves_the_actual_Green_and_first_weak_jet
      C x₀ L hPos hVol U hU (fun _ => 1) contDiffOn_const (fun _ _ => zero_lt_one)
  exact ⟨hPush,fun u du hf hd hh => (hJet u du hf hd).2.mp hh⟩

private def pairing {C : Type*} [NormedAddCommGroup C] [InnerProductSpace ℝ C]
    {μ : Measure E4} (v : E4 → C) (hv : MemLp v 2 μ) : Lp C 2 μ →ₗ[ℝ] ℝ :=
  (innerSLFlip ℝ (hv.toLp v)).toLinearMap

private theorem pairing_integral {C : Type*} [NormedAddCommGroup C] [InnerProductSpace ℝ C]
    {μ : Measure E4} (v : E4 → C) (hv : MemLp v 2 μ) (f : Lp C 2 μ) :
    pairing v hv f = ∫ x, inner ℝ (f x) (v x) ∂μ := by
  change inner ℝ f (hv.toLp v) = _
  rw [L2.inner_def]
  exact integral_congr_ae (hv.coeFn_toLp.mono fun x hx =>
    congrArg (fun a : C => inner ℝ (f x) a) hx)

private theorem transform_factor {F G : Type*} [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G] (a : Row) (P : F →ₗ[ℝ] G)
    (w : List Direction) (jets : List Direction → F) :
    transform a P w jets = P (transform a (LinearMap.id : F →ₗ[ℝ] F) w jets) := by
  simp only [transform_apply, LinearMap.id_apply, map_sum, map_smul]

private theorem row_ae {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    (μ : Measure E4) (c : Direction → ℝ) (du : Direction → Lp C 2 μ) :
    (fun x => (∑ j, c j • du j : Lp C 2 μ) x) =ᵐ[μ] fun x => ∑ j, c j • du j x := by
  have hSmul : ∀ᵐ x ∂μ, ∀ j : Direction, (c j • du j : Lp C 2 μ) x = c j • du j x :=
    eventually_all.2 (fun j => Lp.coeFn_smul (c j) (du j))
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j => c j • du j),hSmul] with x hSum hMul
  apply hSum.trans
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl (fun j _ => hMul j)

private theorem ordered_transport {C : Type*} [NormedAddCommGroup C] [InnerProductSpace ℝ C]
    {μ μhat : Measure E4} [IsFiniteMeasureOnCompacts μ] {U Uhat : Set E4}
    (e : E4 → E4) (a : Row) (P : Lp C 2 μ →L[ℝ] Lp C 2 μhat)
    (hP : ∀ f, (fun x => P f x) =ᵐ[μhat] (fun x => f (e x)))
    (hFirst : ∀ (u : E4 → C) (du : Direction → E4 → C), MemLp u 2 μ →
      (∀ j, MemLp (du j) 2 μ) → weakFirst μ U u du →
        weakFirst μhat Uhat (u ∘ e) (fun i x => ∑ j : Direction, a i j • du j (e x)))
    (k : ℕ) (jets : List Direction → Lp C 2 μ) (hj : orderedWeak μ U k jets) :
    orderedWeak μhat Uhat k (fun w => transform a P.toLinearMap w jets) := by
  intro w i hw v hv
  let idL : Lp C 2 μ →ₗ[ℝ] Lp C 2 μ := LinearMap.id
  let f := transform a idL w jets
  let g (j : Direction) := transform a idL w (fun t => jets (j::t))
  have hWeak : weakFirst μ U (fun x => f x) (fun j x => g j x) := by
    intro j q hq
    have hV : MemLp q 2 μ := hq.1.continuous.memLp_of_hasCompactSupport hq.2.1
    have hD : MemLp (fun x => fderiv ℝ q x (dir j)) 2 μ :=
      ((hq.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hq.2.1.fderiv_apply ℝ (dir j))
    rw [← pairing_integral q hV, ← pairing_integral _ hD]
    simp only [f,g,transform_apply,idL,LinearMap.id_apply,map_sum,map_smul]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro b _
    have ht := hj (List.ofFn b) j (by simpa using hw) q hq
    rw [← pairing_integral q hV, ← pairing_integral _ hD] at ht
    rw [ht,smul_neg]
  have hGiven := hFirst _ _ (Lp.memLp f) (fun j => Lp.memLp (g j)) hWeak i v hv
  have hF : (fun x => transform a P.toLinearMap w jets x) =ᵐ[μhat] fun x => f (e x) := by
    rw [transform_factor]
    exact hP f
  have hRow : transform a P.toLinearMap (i::w) jets = ∑ j, a i j • P (g j) := by
    rw [transform_cons]
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun y => a i j • y) (transform_factor a P.toLinearMap w (fun t => jets (j::t)))
  have hG : (fun x => transform a P.toLinearMap (i::w) jets x) =ᵐ[μhat]
      fun x => ∑ j, a i j • g j (e x) := by
    rw [hRow]
    refine (row_ae _ _ _).trans ?_
    filter_upwards [eventually_all.2 (fun j : Direction => hP (g j))] with x hx
    exact Finset.sum_congr rfl (fun j _ => congrArg (a i j • ·) (hx j))
  change (∫ x, inner ℝ (transform a P.toLinearMap (i::w) jets x) (v x) ∂μhat) =
    -(∫ x, inner ℝ (transform a P.toLinearMap w jets x) (fderiv ℝ v x (dir i)) ∂μhat)
  calc
    _ = ∫ x, inner ℝ (∑ j, a i j • g j (e x)) (v x) ∂μhat :=
      integral_congr_ae (hG.mono fun x hx => congrArg (fun z : C => inner ℝ z (v x)) hx)
    _ = -(∫ x, inner ℝ (f (e x)) (fderiv ℝ v x (dir i)) ∂μhat) := hGiven
    _ = _ := congrArg Neg.neg (integral_congr_ae
      (hF.mono fun x hx => congrArg (fun z : C => inner ℝ z (fderiv ℝ v x (dir i))) hx)).symm

run_cmd recordBoundary "SAME_B1182_ONE_STEP_ON_EACH_ORDERED_TAIL"

private def rowSize (a : Row) : ℝ := ∑ i : Direction, ∑ j : Direction, |a i j|

private theorem rowSize_nonneg (a : Row) : 0 ≤ rowSize a :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))

private theorem entry_le_rowSize (a : Row) (i j : Direction) : |a i j| ≤ rowSize a :=
  (Finset.single_le_sum (f := fun l : Direction => |a i l|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun l : Direction => ∑ t : Direction, |a l t|)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ i))

private theorem coeff_bound (a : Row) {R : ℝ} (hA : ∀ i j, |a i j| ≤ R)
    (w : List Direction) (b : Fin w.length → Direction) :
    |coeff a w b| ≤ R ^ w.length := by
  rw [coeff, Finset.abs_prod]
  calc
    _ ≤ ∏ _ : Fin w.length, R :=
      Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => hA _ _)
    _ = _ := by simp

private theorem transform_bound {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (a : Row) (P : F →L[ℝ] G)
    (w : List Direction) (jets : List Direction → F) {b : ℝ}
    (hb : 0 ≤ b) (hC : ∀ p : Fin w.length → Direction, |coeff a w p| ≤ b) :
    ‖transform a P.toLinearMap w jets‖ ≤ (b * ‖P‖) * ∑ p : Fin w.length → Direction, ‖jets (List.ofFn p)‖ := by
  rw [transform_apply, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul (hC p) (P.le_opNorm _) (norm_nonneg _) hb

run_cmd recordBoundary "FINITE_ORDER_OPERATOR_NORM_BOUNDS"
theorem the_same_affine_pullback_transports_the_whole_finite_ordered_weak_jet_in_both_directions :
∀ r : ℕ,
  let E := EuclideanSpace ℝ (Fin 4);
  let A := EuclideanSpace ℝ (Fin r);
  let vol := (volume : Measure E);
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let δ := fun (v : E → A) (i : Fin 4) x => fderiv ℝ v x (d i);
  let Test := fun (O : Set E) (v : E → A) =>
    ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O;
  ∀ (x₀ : E) (L : E ≃L[ℝ] E),
    let coord := fun x : E => x₀ + L x;
    let back := fun x : E => L.symm (x-x₀);
    let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|;
    0 < jac → Measure.map coord vol = ENNReal.ofReal (jac⁻¹) • vol →
    ∀ U : Set E, IsOpen U →
    let Uhat := coord ⁻¹' U;
    let μ := vol.restrict U;
    let μhat := vol.restrict Uhat;
    let coef := fun (word : List (Fin 4)) (a : Fin word.length → Fin 4) =>
      ∏ j : Fin word.length, (L (d (word.get j))).ofLp (a j);
    let icoef := fun (word : List (Fin 4)) (a : Fin word.length → Fin 4) =>
      ∏ j : Fin word.length, (L.symm (d (word.get j))).ofLp (a j);
    let Weak := fun (m : Measure E) (O : Set E) (k : ℕ) (jets : List (Fin 4) → Lp A 2 m) =>
      ∀ (word : List (Fin 4)) (i : Fin 4), word.length < k → ∀ v, Test O v →
        (∫ x : E, inner ℝ (jets (i :: word) x) (v x) ∂m) =
          -(∫ x : E, inner ℝ (jets word x) (δ v i x) ∂m);
    ∃ pull : Lp A 2 μ ≃L[ℝ] Lp A 2 μhat,
      (∀ f : Lp A 2 μ, (fun x : E => pull f x) =ᵐ[μhat] fun x => f (coord x)) ∧
      (∀ f : Lp A 2 μhat, (fun x : E => pull.symm f x) =ᵐ[μ] fun x => f (back x)) ∧
      let J := fun (jets : List (Fin 4) → Lp A 2 μ) (word : List (Fin 4)) =>
        ∑ a : Fin word.length → Fin 4, coef word a • pull (jets (List.ofFn a));
      let Jback := fun (jets : List (Fin 4) → Lp A 2 μhat) (word : List (Fin 4)) =>
        ∑ a : Fin word.length → Fin 4, icoef word a • pull.symm (jets (List.ofFn a));
      (∀ jets, J jets [] = pull (jets [])) ∧ (∀ jets, Jback jets [] = pull.symm (jets [])) ∧
      (∀ jets, Jback (J jets) = jets) ∧ (∀ jets, J (Jback jets) = jets) ∧
      ∀ m : ℕ, ∃ C > (0 : ℝ),
        (∀ jets, Weak μ U m jets ↔ Weak μhat Uhat m (J jets)) ∧
        (∀ jets, Weak μhat Uhat m jets ↔ Weak μ U m (Jback jets)) ∧
        (∀ jets (k : ℕ) (i : Fin k → Fin 4), k ≤ m →
          ‖J jets (List.ofFn i)‖ ≤ C *
            ∑ a : Fin k → Fin 4, ‖jets (List.ofFn a)‖) ∧
        (∀ jets (k : ℕ) (i : Fin k → Fin 4), k ≤ m →
          ‖Jback jets (List.ofFn i)‖ ≤ C *
            ∑ a : Fin k → Fin 4, ‖jets (List.ofFn a)‖) := by
  classical
  intro r E A vol d δ Test x₀ L coord back jac hJac hVol U hU Uhat μ μhat coef icoef Weak
  let e := affine x₀ L
  have hUhat : IsOpen Uhat := hU.preimage e.continuous
  obtain ⟨hPush,hOne⟩ := affine_data (C := A) x₀ L hJac hVol U hU
  have hPush' : Measure.map e μhat = ENNReal.ofReal jac⁻¹ • μ := hPush
  obtain ⟨P,hP,hQ⟩ := affine_l2 (F := A) e μhat μ (inv_pos.mpr hJac) hPush'
  have hJac' : |LinearMap.det L.symm.toLinearEquiv.toLinearMap| = jac⁻¹ := by
    change |LinearMap.det (L.toLinearEquiv.symm : E →ₗ[ℝ] E)| = _
    rw [LinearEquiv.det_coe_symm, abs_inv]
  have hMapBack : Measure.map (affine (-L.symm x₀) L.symm) vol =
      ENNReal.ofReal (|LinearMap.det L.symm.toLinearEquiv.toLinearMap|⁻¹) • vol := by
    rw [affine_symm,hJac',inv_inv]
    have hBack := scaled_inverse_map e vol vol (inv_pos.mpr hJac) hVol
    simpa only [inv_inv] using hBack
  have hPre : (affine (-L.symm x₀) L.symm) ⁻¹' Uhat = U := by
    rw [affine_symm]
    change (e.symm : E → E) ⁻¹' ((e : E → E) ⁻¹' U) = U
    ext x
    simp only [Set.mem_preimage,e.apply_symm_apply]
  obtain ⟨_,hBack⟩ := affine_data (C := A) (-L.symm x₀) L.symm
    (hJac'.symm ▸ inv_pos.mpr hJac) hMapBack Uhat hUhat
  rw [hPre,affine_symm] at hBack
  let p := P.toContinuousLinearMap
  let q := P.symm.toContinuousLinearMap
  let a := matrixRow L
  let b := matrixRow L.symm
  have hF (k : ℕ) (jets : List Direction → Lp A 2 μ) (hj : Weak μ U k jets) :
      Weak μhat Uhat k (fun w => transform a p.toLinearMap w jets) :=
    ordered_transport e a p hP hOne k jets hj
  have hB (k : ℕ) (jets : List Direction → Lp A 2 μhat) (hj : Weak μhat Uhat k jets) :
      Weak μ U k (fun w => transform b q.toLinearMap w jets) :=
    ordered_transport e.symm b q hQ hBack k jets hj
  refine ⟨P,hP,hQ,?_⟩
  intro J Jback
  have hJ (jets : List Direction → Lp A 2 μ) (w : List Direction) :
      J jets w = transform a p.toLinearMap w jets := (transform_apply a p.toLinearMap w jets).symm
  have hJB (jets : List Direction → Lp A 2 μhat) (w : List Direction) :
      Jback jets w = transform b q.toLinearMap w jets := (transform_apply b q.toLinearMap w jets).symm
  have hJF (jets : List Direction → Lp A 2 μ) : J jets = fun w => transform a p.toLinearMap w jets :=
    funext (hJ jets)
  have hJBF (jets : List Direction → Lp A 2 μhat) : Jback jets = fun w => transform b q.toLinearMap w jets :=
    funext (hJB jets)
  have hI (jets : List Direction → Lp A 2 μ) : Jback (J jets) = jets := by
    rw [hJBF (J jets), hJF jets]
    exact transform_inverse a b p.toLinearMap q.toLinearMap P.symm_apply_apply (coefficient_inverse L) jets
  have hIB (jets : List Direction → Lp A 2 μhat) : J (Jback jets) = jets := by
    rw [hJF (Jback jets), hJBF jets]
    exact transform_inverse b a q.toLinearMap p.toLinearMap P.apply_symm_apply (coefficient_inverse L.symm) jets
  refine ⟨fun jets => (hJ jets []).trans (transform_nil a p.toLinearMap jets),
    fun jets => (hJB jets []).trans (transform_nil b q.toLinearMap jets),hI,hIB,?_⟩
  intro m
  let R := 1 + rowSize a + rowSize b
  have hR : 1 ≤ R := by dsimp [R]; linarith [rowSize_nonneg a,rowSize_nonneg b]
  have hRa (i j : Direction) : |a i j| ≤ R :=
    (entry_le_rowSize a i j).trans (by dsimp [R]; linarith [rowSize_nonneg b])
  have hRb (i j : Direction) : |b i j| ≤ R :=
    (entry_le_rowSize b i j).trans (by dsimp [R]; linarith [rowSize_nonneg a])
  let M := R ^ m
  have hM : 0 < M := pow_pos (zero_lt_one.trans_le hR) _
  let C := M * (‖p‖ + ‖q‖ + 1)
  have hC : 0 < C := mul_pos hM (by positivity)
  refine ⟨C,hC,?_,?_,?_,?_⟩
  · intro jets
    constructor
    · intro hj
      rw [hJF]
      exact hF m jets hj
    · intro hj
      have hh := hB m (J jets) hj
      rw [← funext (hJB (J jets)),hI] at hh
      exact hh
  · intro jets
    constructor
    · intro hj
      rw [hJBF]
      exact hB m jets hj
    · intro hj
      have hh := hF m (Jback jets) hj
      rw [← funext (hJ (Jback jets)),hIB] at hh
      exact hh
  · intro jets k i hk
    rw [hJ]
    have hPow : R ^ (List.ofFn i).length ≤ M := by
      simp only [List.length_ofFn]
      exact pow_le_pow_right₀ hR hk
    have hNorm := transform_bound a p (List.ofFn i) jets hM.le
      (fun j => (coeff_bound a hRa (List.ofFn i) j).trans hPow)
    have hSum : (∑ t : Fin (List.ofFn i).length → Direction, ‖jets (List.ofFn t)‖) =
        ∑ t : Fin k → Direction, ‖jets (List.ofFn t)‖ :=
      congrArg (fun n : ℕ => ∑ t : Fin n → Direction, ‖jets (List.ofFn t)‖) List.length_ofFn
    rw [hSum] at hNorm
    apply hNorm.trans
    apply mul_le_mul_of_nonneg_right _
      (show 0 ≤ ∑ t : Fin k → Direction, ‖jets (List.ofFn t)‖ from
        Finset.sum_nonneg fun _ _ => norm_nonneg _)
    exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg q]) hM.le
  · intro jets k i hk
    rw [hJB]
    have hPow : R ^ (List.ofFn i).length ≤ M := by
      simp only [List.length_ofFn]
      exact pow_le_pow_right₀ hR hk
    have hNorm := transform_bound b q (List.ofFn i) jets hM.le
      (fun j => (coeff_bound b hRb (List.ofFn i) j).trans hPow)
    have hSum : (∑ t : Fin (List.ofFn i).length → Direction, ‖jets (List.ofFn t)‖) =
        ∑ t : Fin k → Direction, ‖jets (List.ofFn t)‖ :=
      congrArg (fun n : ℕ => ∑ t : Fin n → Direction, ‖jets (List.ofFn t)‖) List.length_ofFn
    rw [hSum] at hNorm
    apply hNorm.trans
    apply mul_le_mul_of_nonneg_right _
      (show 0 ≤ ∑ t : Fin k → Direction, ‖jets (List.ofFn t)‖ from
        Finset.sum_nonneg fun _ _ => norm_nonneg _)
    exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg p]) hM.le

run_cmd recordBoundary "LITERAL_BIDIRECTIONAL_AFFINE_WEAK_JETS"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDAffineChartTransportsAllItsActualOrderedWeakJets
