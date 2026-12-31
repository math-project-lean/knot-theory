import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndShiftPreservesEveryCompletedNativeScalarJetNorm
import KnotHolonomy.ProofExecution20261113.OriginalASDAffineChartTransportsAllItsActualOrderedWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSmoothCompactFunctionHasItsAllOrderNativeCore
import KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryChartL2HasItsActualReadAndZeroExtension
import KnotHolonomy.ProofExecution20261113.OriginalASDTransportedEndReferenceWeakPairHasItsActualOrdinaryHighChart
import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndShiftReadsHigherForcingAndConnectionOnItsAxisCover

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2600000

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

open KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis

open scoped Matrix.Norms.Elementwise
namespace KnotHolonomy.ProofExecution20261113.OriginalASDTransportedNativeForcingHasItsSameOrdinaryAnchorWeakJets

universe u


open scoped InnerProductSpace
set_option linter.style.haveILetI false
private def recordBoundary (label : String) : IO Unit := do
  let path ← IO.Process.getCurrentDir
  let dest := if path.fileName == some "s" then ".lake/build/log_76ed836e20e9_AGY71_BOUNDARIES.log" else "AGY71_BOUNDARIES.log"
  IO.FS.withFile dest .append fun out => do
    out.putStrLn label
    out.flush

run_cmd recordBoundary "IMPORTS_READY"


private abbrev E4 := Model 4
private abbrev Dir := Fin 4
private abbrev direction (i : Dir) : E4 := EuclideanSpace.single i 1

private abbrev d1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Dir) (f : E4 → F) (x : E4) : F := fderiv ℝ f x (direction i)

private def jet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (word : List Dir) (f : E4 → F) : E4 → F := word.foldr d1 f

private theorem d1_on {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E4} (hU : IsOpen U) {f : E4 → F} (hf : ContDiffOn ℝ ∞ f U) (i : Dir) :
    ContDiffOn ℝ ∞ (d1 i f) U :=
  (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

private theorem d1_eqOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E4} (hU : IsOpen U) {f g : E4 → F} (hfg : EqOn f g U) (i : Dir) :
    EqOn (d1 i f) (d1 i g) U := by
  intro x hx
  have hm : ∀ᶠ y in 𝓝 x, y ∈ U := hU.mem_nhds hx
  have he : f =ᶠ[𝓝 x] g := hm.mono hfg
  exact congrArg (fun p : E4 →L[ℝ] F => p (direction i)) he.fderiv_eq

private theorem jet_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E4} (hU : IsOpen U) {f : E4 → F} (hf : ContDiffOn ℝ ∞ f U) (w : List Dir) :
    ContDiffOn ℝ ∞ (jet w f) U := by
  induction w with
  | nil => exact hf
  | cons i w ih => exact d1_on hU ih i

private theorem jet_eqOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E4} (hU : IsOpen U) {f g : E4 → F} (hfg : EqOn f g U) (w : List Dir) :
    EqOn (jet w f) (jet w g) U := by
  induction w with
  | nil => exact hfg
  | cons i w ih => exact d1_eqOn hU ih i

private theorem jet_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E4} (hU : IsOpen U) {f g : E4 → F}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (w : List Dir) :
    EqOn (jet w (f+g)) (jet w f + jet w g) U := by
  induction w with
  | nil => exact fun _ _ => rfl
  | cons i w ih =>
    apply (d1_eqOn hU ih i).trans
    intro x hx
    have hf' := ((jet_smooth hU hf w).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have hg' := ((jet_smooth hU hg w).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    change fderiv ℝ (jet w f + jet w g) x (direction i) = _
    rw [fderiv_add hf' hg']
    rfl

private theorem jet_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E4} (hU : IsOpen U) {f : E4 → F} (hf : ContDiffOn ℝ ∞ f U)
    (c : ℝ) (w : List Dir) :
    EqOn (jet w (c • f)) (c • jet w f) U := by
  induction w with
  | nil => exact fun _ _ => rfl
  | cons i w ih =>
    apply (d1_eqOn hU ih i).trans
    intro x hx
    have hf' := ((jet_smooth hU hf w).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    change fderiv ℝ (c • jet w f) x (direction i) = _
    rw [fderiv_const_smul hf' c]
    rfl

private def wordDerivative {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : V → F) : List V → V → F
  | [] => f
  | d :: ds => fun x => fderiv ℝ (wordDerivative f ds) x d

private theorem fixedDirections_congr {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (W : ℕ → Type*) [∀ n, NormedAddCommGroup (W n)] [∀ n, NormedSpace ℝ (W n)]
    (d d' : ℕ → V) (f : V → W 0) (n : ℕ) (h : ∀ j < n, d j = d' j) :
    originalFixedDirectionalIterate W V d f n = originalFixedDirectionalIterate W V d' f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [originalFixedDirectionalIterate, h n (Nat.lt_succ_self _),
      ih (fun j hj => h j (hj.trans (Nat.lt_succ_self _)))]

private theorem exists_fixedDirections {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (W : ℕ → Type*) [∀ n, NormedAddCommGroup (W n)] [∀ n, NormedSpace ℝ (W n)]
    (word : List V) : ∃ dirs : ℕ → V, ∀ f : V → W 0,
      originalFixedDirectionalIterate W V dirs f word.length = wordDerivative f word := by
  induction word with
  | nil => exact ⟨fun _ => 0, fun _ => rfl⟩
  | cons d s ih =>
    obtain ⟨dirs, hDirs⟩ := ih
    let d' (n : ℕ) := if n = s.length then d else dirs n
    refine ⟨d', ?_⟩
    intro f
    have hBefore := fixedDirections_congr W d' dirs f s.length (fun j hj => by
      simp only [d', ite_eq_right (Nat.ne_of_lt hj)])
    have hLast : d' s.length = d := by simp [d']
    simp only [List.length_cons, originalFixedDirectionalIterate, hBefore, hDirs,
      hLast, wordDerivative]

private theorem finite_word_upper (k : ℕ) (b : List Dir → ℝ) :
    ∃ D > (0 : ℝ), ∀ w, w.length ≤ k → b w ≤ D := by
  let A := Σ n : Fin (k+1), Fin n.val → Dir
  let measure (a : A) := |b (List.ofFn a.2)|
  let D := (∑ a : A, measure a) + 1
  have hSum : 0 ≤ ∑ a : A, measure a := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨D,by dsimp [D]; linarith,?_⟩
  intro w hw
  let v : A := ⟨⟨w.length, Nat.lt_succ_of_le hw⟩, w.get⟩
  have hv : measure v = |b w| := by simp [measure,v]
  calc
    b w ≤ measure v := hv ▸ le_abs_self _
    _ ≤ ∑ a : A, measure a :=
      Finset.single_le_sum (f := measure) (fun _ _ => abs_nonneg _) (Finset.mem_univ v)
    _ ≤ D := le_add_of_nonneg_right zero_le_one

private theorem local_product_integrable {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {U : Set E4} (hU : IsOpen U) {f v : E4 → F}
    (hf : ContinuousOn f U) (hv : Continuous v) (hK : HasCompactSupport v)
    (hs : tsupport v ⊆ U) :
    Integrable (fun x => inner ℝ (f x) (v x)) (volume : Measure E4) := by
  let b (x : E4) := inner ℝ (f x) (v x)
  have hb : ContinuousOn b U := hf.inner hv.continuousOn
  have hSupp : tsupport b ⊆ tsupport v := by
    apply closure_minimal _ (isClosed_tsupport v)
    intro x hx
    by_contra hn
    apply hx
    simp [b,image_eq_zero_of_notMem_tsupport hn]
  have hbC : Continuous b := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact (hb x hx).continuousAt (hU.mem_nhds hx)
    · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds (fun h => hx (hs h))] with y hy
      simp [b,image_eq_zero_of_notMem_tsupport hy]
  exact hbC.integrable_of_hasCompactSupport (hK.of_isClosed_subset (isClosed_tsupport b) hSupp)

private theorem local_weak {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {U W : Set E4} (hU : IsOpen U) {f v : E4 → F}
    (hf : ContDiffOn ℝ ∞ f U) (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v)
    (hs : tsupport v ⊆ W) (hsU : tsupport v ⊆ U) (i : Dir) :
    (∫ x in W, inner ℝ (d1 i f x) (v x)) = -(∫ x in W, inner ℝ (f x) (d1 i v x)) := by
  have hδ := tsupport_fderiv_apply_subset (f := v) ℝ (direction i)
  have hInt := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (μ := (volume : Measure E4)) (v := direction i) (B := innerSL ℝ)
    (local_product_integrable hU (d1_on hU hf i).continuousOn hv.continuous hc hsU)
    (local_product_integrable hU hf.continuousOn
      ((hv.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ (direction i))
      (hδ.trans hsU))
    (local_product_integrable hU hf.continuousOn hv.continuous hc hsU)
    (fun x hx => (hf.contDiffAt (hU.mem_nhds (hsU hx))).differentiableAt (by simp))
    (fun x _ => hv.differentiable (by simp) x)
  have hL : (∫ x in W, inner ℝ (d1 i f x) (v x)) = ∫ x, inner ℝ (d1 i f x) (v x) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)),inner_zero_right]
  have hR : (∫ x in W, inner ℝ (f x) (d1 i v x)) = ∫ x, inner ℝ (f x) (d1 i v x) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    change inner ℝ (f x) (fderiv ℝ v x (direction i)) = 0
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs (hδ h))),inner_zero_right]
  rw [hL,hR, ← neg_neg (∫ x, inner ℝ (d1 i f x) (v x))]
  exact congrArg Neg.neg hInt.symm

private theorem pair_continuous {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {μ : Measure E4} {v : E4 → F} (hv : MemLp v 2 μ) :
    Continuous (fun a : Lp F 2 μ => ∫ x, inner ℝ (a x) (v x) ∂μ) := by
  have hE (a : Lp F 2 μ) : (∫ x, inner ℝ (a x) (v x) ∂μ) = inner ℝ a (hv.toLp v) := by
    rw [L2.inner_def]
    exact integral_congr_ae (hv.coeFn_toLp.symm.mono fun x hx => congrArg (fun p => inner ℝ (a x) p) hx)
  simpa only [hE,id_eq] using (continuous_id.inner continuous_const :
    Continuous (fun a : Lp F 2 μ => inner ℝ a (hv.toLp v)))


private theorem shorter_norm_sum {m k : ℕ} (h : m ≤ k) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    (∑ j : Fin (m+1), f j.val) ≤ ∑ j : Fin (k+1), f j.val := by
  rw [Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ h)) (fun j _ _ => hf j)

section LinearRead

variable {A Y : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

private theorem bounded_read_on_native_closure (W : Submodule ℝ (A × Y))
    (X : Submodule ℝ A) (hX : (X : Set A) = closure {a | ∃ y, (a,y) ∈ W})
    (C : ℝ) (hC : ∀ w : W, ‖w.val.2‖ ≤ C * ‖w.val.1‖) :
    ∃ R : X →L[ℝ] Y, (∀ x : X, ‖R x‖ ≤ C * ‖x.val‖) ∧
      ∀ (x : X) (y : Y), (x.val,y) ∈ W → R x = y := by
  let pr : W →ₗ[ℝ] A := (LinearMap.fst ℝ A Y).comp W.subtype
  let out : W →ₗ[ℝ] Y := (LinearMap.snd ℝ A Y).comp W.subtype
  let incl : W →ₗ[ℝ] X := pr.codRestrict X fun w => by
    rw [← SetLike.mem_coe, hX]
    exact subset_closure ⟨w.val.2,w.property⟩
  have hd : DenseRange incl := by
    intro x
    rw [closure_subtype]
    have hx : x.val ∈ closure {a | ∃ y, (a,y) ∈ W} := by
      rw [← hX]
      exact x.property
    apply closure_mono _ hx
    intro a ha
    obtain ⟨y,hy⟩ := ha
    let w : W := ⟨(a,y),hy⟩
    exact ⟨incl w,⟨w,rfl⟩,rfl⟩
  have hN (w : W) : ‖out w‖ ≤ C * ‖incl w‖ := hC w
  let R := out.extendOfNorm incl
  refine ⟨R, fun x => LinearMap.norm_extendOfNorm_apply_le hd C hN x, ?_⟩
  intro x y hxy
  let w : W := ⟨(x.val,y),hxy⟩
  have hx : incl w = x := Subtype.ext rfl
  rw [← hx]
  exact LinearMap.extendOfNorm_eq hd ⟨C,hN⟩ w

end LinearRead

private def nativeCoreName (leaf : String) : Lean.Name :=
  (Lean.Name.mkNum `_private.KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace 0).append
    (Lean.Name.str `KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace leaf)

-- Exact algebraic operations and their jet-map laws in the frozen native parent closure.
local macro "nativeCoreAdd" : term => pure (Lean.mkIdent (nativeCoreName "core_add"))
local macro "nativeCoreSmul" : term => pure (Lean.mkIdent (nativeCoreName "core_smul"))
local macro "nativeJetAdd" : term => pure (Lean.mkIdent (nativeCoreName "jetMap_add"))
local macro "nativeJetSmul" : term => pure (Lean.mkIdent (nativeCoreName "jetMap_smul"))

private theorem ae_eq_from_two_lp_limits {P Q Z A B H : Type*}
    [MeasurableSpace P] [MeasurableSpace Q] [MeasurableSpace Z]
    [NormedAddCommGroup A] [NormedAddCommGroup B] [TopologicalSpace H] [T2Space H]
    {μ : Measure P} {ν : Measure Q} {ξ : Measure Z}
    {p : Z → P} {q : Z → Q} (hp : Measure.QuasiMeasurePreserving p ξ μ)
    (hq : Measure.QuasiMeasurePreserving q ξ ν)
    (E : A → H) (C : Z → B → H) (hE : Continuous E) (hC : ∀ z, Continuous (C z))
    {a : ℕ → Lp A 2 μ} {b : ℕ → Lp B 2 ν}
    {a₀ : Lp A 2 μ} {b₀ : Lp B 2 ν}
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (hSame : ∀ n : ℕ, (fun z => E (a n (p z))) =ᵐ[ξ] fun z => C z (b n (q z))) :
    (fun z => E (a₀ (p z))) =ᵐ[ξ] fun z => C z (b₀ (q z)) := by
  obtain ⟨r,hr,hb'⟩ := (tendstoInMeasure_of_tendsto_Lp hb).exists_seq_tendsto_ae
  obtain ⟨s,hs,ha'⟩ := (tendstoInMeasure_of_tendsto_Lp
    (ha.comp hr.tendsto_atTop)).exists_seq_tendsto_ae
  have hbZ := hq.ae hb'
  have haZ := hp.ae ha'
  have hAll := ae_all_iff.mpr hSame
  filter_upwards [haZ,hbZ,hAll] with z hzA hzB hz
  have hLeft : Tendsto (fun i : ℕ => E (a (r (s i)) (p z))) atTop (𝓝 (E (a₀ (p z)))) :=
    (hE.tendsto _).comp hzA
  have hRight : Tendsto (fun i : ℕ => C z (b (r (s i)) (q z))) atTop (𝓝 (C z (b₀ (q z)))) :=
    ((hC z).tendsto _).comp (hzB.comp hs.tendsto_atTop)
  exact tendsto_nhds_unique hLeft (hRight.congr fun i => (hz (r (s i))).symm)


private theorem compact_density_comparison {W : Set (Model 4)} (hW : MeasurableSet W)
    (ρ : Model 4 → ℝ) (hm : Measurable ρ) (c : ℝ) (hc : 0 < c)
    (hLower : ∀ x ∈ W, c ≤ ρ x) :
    let μ := (volume : Measure (Model 4)).restrict W
    μ ≤ (ENNReal.ofReal c)⁻¹ • μ.withDensity (fun x => ENNReal.ofReal (ρ x)) := by
  intro μ
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hct : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmeas : Measurable (fun x => ENNReal.ofReal (ρ x)) := hm.ennreal_ofReal
  rw [← MeasureTheory.withDensity_smul _ hmeas]
  convert MeasureTheory.withDensity_mono (μ := μ)
    (f := fun _ => (1 : ENNReal)) (g := fun x => (ENNReal.ofReal c)⁻¹ * ENNReal.ofReal (ρ x)) ?_ using 1
  · simp
  · filter_upwards [ae_restrict_mem hW] with x hx
    calc
      1 = (ENNReal.ofReal c)⁻¹ * ENNReal.ofReal c := (ENNReal.inv_mul_cancel hc0 hct).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hLower x hx)) bot_le

private theorem l2_energy {P F : Type*} [MeasurableSpace P] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {μ : Measure P} (f : Lp F 2 μ) :
    ‖f‖ ^ 2 = ∫ q : P, ‖f q‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq f,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]


private theorem transported_energy {A P V ι : Type*} [Fintype ι]
    [MeasurableSpace A] [MeasurableSpace P] [MeasurableSpace V]
    {Z : ι → Type*} [∀ j, NormedAddCommGroup (Z j)]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {m₀ m₁ : Measure A} {flat : Measure V} {μ : Measure P}
    {inc : A → V} (hinc : MeasurePreserving inc m₀ flat)
    {r : A → P} (hr : Measurable r) (hmap : Measure.map r m₁ ≤ μ)
    (c : ℝ≥0∞) (hc : c ≠ ⊤) (hmeasure : m₀ ≤ c • m₁)
    (B : ℝ) (hB : 0 ≤ B) (v : ∀ j, P → Z j) (hv : ∀ j, MemLp (v j) 2 μ)
    (f : V → F) (hf : AEStronglyMeasurable f flat)
    (hbound : ∀ᵐ z ∂m₀, ‖f (inc z)‖ ≤ B * ∑ j, ‖v j (r z)‖) :
    ∃ hm : MemLp f 2 flat, ‖hm.toLp f‖ ^ 2 ≤
      (B ^ 2 * (Fintype.card ι : ℝ) * c.toReal) * ∑ j, ∫ q, ‖v j q‖ ^ 2 ∂μ := by
  classical
  let a (j : ι) (q : P) := ‖v j q‖ ^ 2
  have ha (j : ι) : Integrable (a j) μ :=
    (memLp_two_iff_integrable_sq_norm (hv j).aestronglyMeasurable).mp (hv j)
  have har (j : ι) : Integrable (a j ∘ r) m₁ :=
    ((ha j).mono_measure hmap).comp_measurable hr
  have har₀ (j : ι) : Integrable (a j ∘ r) m₀ :=
    ((har j).smul_measure hc).mono_measure hmeasure
  let C := B ^ 2 * (Fintype.card ι : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let H (z : A) := C * ∑ j, a j (r z)
  have hH : Integrable H m₀ := (integrable_finsetSum _ (fun j _ => har₀ j)).const_mul C
  have hpoint : ∀ᵐ z ∂m₀, ‖f (inc z)‖ ^ 2 ≤ H z := by
    filter_upwards [hbound] with z hz
    have hN : 0 ≤ B * ∑ j, ‖v j (r z)‖ :=
      mul_nonneg hB (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
    have hsq := (sq_le_sq₀ (norm_nonneg _) hN).mpr hz
    have hcs : (∑ j, ‖v j (r z)‖) ^ 2 ≤
        (Fintype.card ι : ℝ) * ∑ j, ‖v j (r z)‖ ^ 2 := by
      simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ)) (fun j => ‖v j (r z)‖)
    rw [mul_pow] at hsq
    exact hsq.trans ((mul_le_mul_of_nonneg_left hcs (sq_nonneg B)).trans_eq (by simp only [H, C, a, mul_assoc]))
  let sq (y : V) := ‖f y‖ ^ 2
  have hsqMeas : AEStronglyMeasurable sq flat := hf.norm.pow 2
  have hsqComp : Integrable (sq ∘ inc) m₀ := by
    refine hH.mono' (hsqMeas.comp_quasiMeasurePreserving hinc.quasiMeasurePreserving) ?_
    exact hpoint.mono (fun z hz => (Real.norm_of_nonneg (sq_nonneg ‖f (inc z)‖)).symm ▸ hz)
  have hsq : Integrable sq flat := by
    rw [← hinc.map_eq] at hsqMeas ⊢
    exact (integrable_map_measure hsqMeas hinc.measurable.aemeasurable).mpr hsqComp
  have hm : MemLp f 2 flat := (memLp_two_iff_integrable_sq_norm hf).mpr hsq
  refine ⟨hm, ?_⟩
  have hLp : ‖hm.toLp f‖ ^ 2 = ∫ y, sq y ∂flat := by
    rw [l2_energy]
    exact integral_congr_ae (hm.coeFn_toLp.mono fun y hy => congrArg (fun a : F => ‖a‖ ^ 2) hy)
  have hslot (j : ι) : (∫ z, a j (r z) ∂m₀) ≤ c.toReal * ∫ q, a j q ∂μ := by
    calc
      _ ≤ ∫ z, a j (r z) ∂(c • m₁) :=
        integral_mono_measure hmeasure (Eventually.of_forall fun _ => sq_nonneg _) ((har j).smul_measure hc)
      _ = c.toReal * ∫ z, a j (r z) ∂m₁ := by rw [integral_smul_measure]; rfl
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
        rw [← integral_map hr.aemeasurable ((ha j).mono_measure hmap).aestronglyMeasurable]
        exact integral_mono_measure hmap (Eventually.of_forall fun _ => sq_nonneg _) (ha j)
  calc
    ‖hm.toLp f‖ ^ 2 = ∫ y, sq y ∂flat := hLp
    _ = ∫ z, sq (inc z) ∂m₀ := by
      rw [← integral_map hinc.measurable.aemeasurable (hinc.map_eq.symm ▸ hsqMeas), hinc.map_eq]
    _ ≤ ∫ z, H z ∂m₀ := integral_mono_ae hsqComp hH hpoint
    _ = C * ∑ j, ∫ z, a j (r z) ∂m₀ := by
      change (∫ z, C * ∑ j, a j (r z) ∂m₀) = _
      rw [integral_const_mul]
      apply congrArg (C * ·)
      exact integral_finsetSum Finset.univ (fun j _ => har₀ j)
    _ ≤ C * (c.toReal * ∑ j, ∫ q, a j q ∂μ) := by
      apply mul_le_mul_of_nonneg_left _ hC
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => hslot j
    _ = _ := by dsimp [C, a]; ring

private def restrictLp {M V : Type*} [MeasurableSpace M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (μ : Measure M) (D : Set M) :
    Lp V 2 μ →L[ℝ] Lp V 2 (μ.restrict D) :=
  Lp.LpToLpOfMeasureLeSMul (p := (2 : ℝ≥0∞)) (μ := μ.restrict D) (ν := μ) (c := 1)
    (by simp) (by simpa only [one_smul] using (Measure.restrict_le_self : μ.restrict D ≤ μ))

private theorem restrictLp_read {M V : Type*} [MeasurableSpace M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {μ : Measure M} (D : Set M) (x : Lp V 2 μ) :
    (fun q => restrictLp μ D x q) =ᵐ[μ.restrict D] fun q => x q :=
  Lp.coeFn_LpToLpOfMeasureLeSMul (p := (2 : ℝ≥0∞)) (μ := μ.restrict D) (ν := μ) (c := 1)
    (by simp) (by simpa only [one_smul] using (Measure.restrict_le_self : μ.restrict D ≤ μ)) x

private theorem jet_germ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (w : List Dir) {f g : E4 → F} {z : E4} (h : f =ᶠ[𝓝 z] g) :
    jet w f =ᶠ[𝓝 z] jet w g := by
  induction w with
  | nil => exact h
  | cons i w ih =>
    filter_upwards [ih.eventually_nhds] with y hy
    have hn : jet w f =ᶠ[𝓝 y] jet w g := hy
    exact congrArg (fun d : E4 →L[ℝ] F => d (direction i)) hn.fderiv_eq

set_option linter.unusedTactic false in
set_option linter.unusedVariables false in

private theorem wordDerivative_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E4} (hU : IsOpen U) {f : E4 → F} (hf : ContDiffOn ℝ ∞ f U)
    (word : List E4) : ContDiffOn ℝ ∞ (wordDerivative f word) U := by
  induction word with
  | nil => exact hf
  | cons d w ih => exact (ih.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

private theorem affine_word {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (L : E4 →L[ℝ] E4) (a : E4) (A : F →L[ℝ] H)
    {U : Set E4} (hU : IsOpen U) {f : E4 → F} (hf : ContDiffOn ℝ ∞ f U)
    (w : List Dir) :
    EqOn (jet w (fun x => A (f (a + L x))))
      (fun x => A (wordDerivative f (w.map fun i => L (direction i)) (a + L x)))
      ((fun x => a + L x) ⁻¹' U) := by
  induction w with
  | nil => exact fun _ _ => rfl
  | cons i w ih =>
    have hCoord : ContDiff ℝ ∞ (fun x : E4 => a + L x) := contDiff_const.add L.contDiff
    apply (d1_eqOn (hU.preimage hCoord.continuous) ih i).trans
    intro x hx
    let g := wordDerivative f (w.map fun i => L (direction i))
    have hg : DifferentiableAt ℝ g (a + L x) :=
      ((wordDerivative_smooth hU hf _).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have hAffine : HasFDerivAt (fun y : E4 => a + L y) L x := L.hasFDerivAt.const_add a
    have hComp := A.hasFDerivAt.comp x (hg.hasFDerivAt.comp x hAffine)
    change fderiv ℝ (fun y => A (g (a + L y))) x (direction i) = _
    exact congrArg (fun D : E4 →L[ℝ] H => D (direction i)) hComp.fderiv

run_cmd recordBoundary "HELPERS_READY"

private theorem measurable_chart_piecewise
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {s : Set X} [DecidablePred (· ∈ s)] (hs : IsOpen s) {f : X → Y} (hf : ContinuousOn f s) (y₀ : Y) :
    Measurable (s.piecewise f (fun _ => y₀)) := by
  classical
  apply measurable_of_isOpen
  intro B hB
  by_cases hy : y₀ ∈ B
  · have hEq : (s.piecewise f (fun _ => y₀)) ⁻¹' B = (s ∩ f ⁻¹' B) ∪ sᶜ := by
      ext x
      by_cases hx : x ∈ s <;> simp [Set.piecewise, hx, hy]
    rw [hEq]
    exact (hf.isOpen_inter_preimage hs hB).measurableSet.union hs.measurableSet.compl
  · have hEq : (s.piecewise f (fun _ => y₀)) ⁻¹' B = s ∩ f ⁻¹' B := by
      ext x
      by_cases hx : x ∈ s <;> simp [Set.piecewise, hx, hy]
    rw [hEq]
    exact (hf.isOpen_inter_preimage hs hB).measurableSet

set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_actual_transported_native_forcing_has_the_same_high_weak_jets_in_the_normalized_ordinary_anchor :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  S.GeometryConditions →
  ∀ reducible : Bool → Prop,
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible →
  let Adj := ASDAdjoint.AdjointModel;
  let AdjV := ASDAdjoint.Fiber S.bundle;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := Adj →L[ℝ] Adj;
  let TanMap := Model 4 →L[ℝ] Model 4;
  let preferredAdj := fun a q : P =>
    ((trivializationAt Adj AdjV q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Adj AdjV a).symmL ℝ q);
  let fixedAdj := fun a q : P =>
    ((trivializationAt Adj AdjV a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Adj AdjV q).symmL ℝ q);
  let preferredTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan a).symmL ℝ q);
  let fixedTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q);
    (∀ a : P,
      @Measurable P AdjMap (borel P) (borel AdjMap) (preferredAdj a) ∧
      @Measurable P AdjMap (borel P) (borel AdjMap) (fixedAdj a) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (preferredTan a) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e z (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
        readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      let Z := CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 0 0;
      let H := SU2HilbertTrace.HilbertSU2;
      let I := AdjointModelIdentification.modelIdentification.val;
      let Tensor := ASDAdjoint.CovariantTensor E 0;
      let val := fun (v : Tensor) (q : P) =>
        (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 0)
          ad g q ASDDomains.coefficientBasis (v q) : Z);
      ∀ (e : Bool) (a₀ : P) (Uend : Set P), IsOpen Uend → a₀ ∈ Uend → Uend ⊆ region e →
          let V := Model 4;
          let W0 := EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDDomains.coefficientDimension 0);
          let c := extChartAt (𝓡 4) a₀;
          let U := AdjointTensorChartReadout.chartDomain E J a₀;
          let read0 := AdjointTensorChartReadout.localReadout E J (p := 0) g a₀ (stdOrthonormalBasis ℝ ad);
          let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
          let vol := (volume : Measure V);
          let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ ad));
          let lith := (stdOrthonormalBasis ℝ ad).repr;
          let δ := fun (v : V → F) (i : Fin 4) (x : V) => fderiv ℝ v x (d i);
          let W := fun (O : Set V) (k : ℕ) (jets : List (Fin 4) → Lp F 2 (vol.restrict O)) =>
            ∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
              ∀ v : V → F, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O →
                (∫ x : V, inner ℝ (jets (i :: word) x) (v x) ∂(vol.restrict O)) =
                  -(∫ x : V, inner ℝ (jets word x) (δ v i x) ∂(vol.restrict O));
          ∀ (L : V ≃L[ℝ] V) (R : W0 ≃ₗᵢ[ℝ] ad) (Uhat O : Set V),
            let coord := fun x : V => c a₀ + L x;
            let qMap := fun x : V => c.symm (coord x);
            let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|;
            let ρ := fun x : V => jac * AdjointCoordinateDensity.density G g a₀ (coord x);
            let Ω := c.source ∩ c ⁻¹' (coord '' Uhat);
            let ΩO := c.source ∩ c ⁻¹' (coord '' O);
            let flat := vol.restrict O;
            let phys := flat.withDensity (fun x => ENNReal.ofReal (ρ x));
            IsOpen Uhat → IsOpen O → IsCompact (closure O) → closure O ⊆ Uhat →
            Uhat ⊆ coord ⁻¹' U → IsOpen Ω → Ω ⊆ Uend →
            ContDiffOn ℝ ∞ ρ Uhat → (∀ x ∈ Uhat, 0 < ρ x) →
            Measure.map qMap phys = μ.restrict ΩO →
            ∀ (k : ℕ),
              let Core := ASDDomains.OrbifoldCore E J S.atlas g μ S.reference.val.val Dref 0 k;
              let Jet := ASDDomains.JetSpace μ 0 k;
              let Native := ASDDomains.SobolevJetSet E J S.atlas g μ S.reference.val.val Dref 0 k;
              let iter := fun (word : List (Fin 4)) (v : V → F) =>
                word.foldr (fun i g x => δ g i x) v;
              ∃ D > (0 : ℝ),
                ∀ (a : ℝ) (ha : 0 ≤ a) (f : OpenPartialHomeomorph P P)
                  (Read : P → Z →L[ℝ] H) (Dread : V → H →L[ℝ] ad),
                  let tail := {q : P | q ∈ region e ∧ 1 + a < readTime e q};
                  f.source = region e → f.target = tail →
                  ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
                  ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target →
                  (∀ q ∈ region e, ∀ v v' : TangentSpace (𝓡 4) q,
                    g.tensor q v v' = g.tensor (f q)
                      (mfderiv (𝓡 4) (𝓡 4) f q v) (mfderiv (𝓡 4) (𝓡 4) f q v')) →
                  (∀ (z : UnitS3 × Completion.PositiveTime) (ht : 1 < z.2.val)
                    (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
                    f (ASDGeometry.endPoint G e z hz) =
                      ASDGeometry.endPoint G e (originalCylinderTimeShift a ha z)
                        (original_actual_end_time_shift_preserves_complement G e z hz a ha)) →
                  (∀ q ∈ region e, Isometry (Read q)) →
                  (∀ q ∈ region e, ∀ T : Tensor,
                    Read q (val T q) = I (originalActualAdjointEndCoefficient E e q (T q 0))) →
                  (∀ x ∈ Uhat, Isometry (Dread x)) →
                  (∀ b : H, @Measurable V ad (borel V) (borel ad)
                    (Uhat.indicator (fun x => Dread x b))) →
                  (∀ x ∈ Uhat, ∀ T : Tensor,
                    Dread x (Read (qMap x) (val T (qMap x))) = R (read0 T (coord x))) →
                  let push : P → P := by classical exact (region e).piecewise f id;
                  let target := {q : P | q ∈ tail ∧ f.symm q ∈ ΩO};
                  MeasurePreserving push (μ.restrict ΩO) (μ.restrict target) →
                  ∀ (X : Submodule ℝ Jet), (X : Set Jet) = Native →
                    ∃ read : List (Fin 4) → X →L[ℝ] Lp F 2 flat,
                      (∀ x : X, (fun z : V => read [] x z) =ᵐ[phys]
                        fun z => lith (Dread z (Read (f (qMap z)) (x.val.ofLp 0 (f (qMap z)))))) ∧
                      (∀ word, word.length ≤ k → ∀ x : X, ‖read word x‖ ^ 2 ≤
                        D * ∑ j : Fin (k+1), (∫ q in target, ‖x.val.ofLp j q‖ ^ 2 ∂μ)) ∧
                      (∀ (T : Core) (x : X),
                        x.val = ASDDomains.jetMap E J S.atlas g μ S.reference.val.val Dref 0 k T →
                        let θ : V → F := fun z => lith (R (read0
                          (originalActualAdjointTensorPullback E J e f T.val.val) (coord z)));
                        ContDiffOn ℝ ∞ θ O ∧ ∀ word, word.length ≤ k →
                          (fun z : V => read word x z) =ᵐ[flat] fun z => iter word θ z) ∧
                      ∀ x : X, W O k (fun word => read word x) := by

  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g Dref μ ad endMap hGeom reducible _hEnd Adj AdjV Tan AdjMap TanMap
    preferredAdj fixedAdj preferredTan fixedTan _hFrames region readTime hRegionOpen hRegion _hTime
    Z H I TensorP nativeCoeff e a₀ Uend _hUend _ha₀ hEndSub
    V W0 c U read0 d vol F lith _δ _W L R Uhat O coord qMap jac ρ Ω ΩO flat phys
    hUhat hO hCompact hClosure hCoordU _hΩ hΩEnd hρ hρpos hMap k Core Jet Native _iter
  run_tac liftM (recordBoundary "CONTRACT_INTRODUCED")
  have hOU : O ⊆ Uhat := subset_closure.trans hClosure
  have hU : IsOpen U := AdjointTensorLocalOperator.chartDomain_isOpen E J a₀
  have hCoord : ContDiff ℝ ∞ coord := contDiff_const.add L.contDiff
  have hTargetChart : U ⊆ c.target := fun _ hx => hx.1
  have hqCont : ContinuousOn qMap Uhat :=
    (continuousOn_extChartAt_symm (I := 𝓡 4) a₀).comp hCoord.continuous.continuousOn
      (fun x hx => hTargetChart (hCoordU hx))
  have hqRegion (x : V) (hx : x ∈ Uhat) : qMap x ∈ region e := by
    have ht := hTargetChart (hCoordU hx)
    apply hEndSub
    apply hΩEnd
    exact ⟨c.map_target ht, x, hx, (c.right_inv ht).symm⟩
  have hmin : ∃ b : ℝ, 0 < b ∧ ∀ x ∈ closure O, b ≤ ρ x := by
    by_cases hNonempty : (closure O).Nonempty
    · obtain ⟨x,hx,hxmin⟩ := hCompact.exists_isMinOn hNonempty (hρ.continuousOn.mono hClosure)
      exact ⟨ρ x,hρpos x (hClosure hx),hxmin⟩
    · exact ⟨1,zero_lt_one,fun x hx => False.elim (hNonempty ⟨x,hx⟩)⟩
  obtain ⟨b,hb,hLower⟩ := hmin
  let mRat : ENNReal := (ENNReal.ofReal b)⁻¹
  have hRat : mRat ≠ ⊤ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hb).ne'
  have hAEFlat : ∀ᵐ x ∂flat, x ∈ O := ae_restrict_mem hO.measurableSet
  have hPhysAC : phys ≪ flat := withDensity_absolutelyContinuous _ _
  have hAEPhys : ∀ᵐ x ∂phys, x ∈ O := hPhysAC.ae_le hAEFlat
  let ρ₀ := O.piecewise ρ (fun _ => 0)
  have hρ₀ : Measurable ρ₀ := measurable_chart_piecewise hO (hρ.continuousOn.mono hOU) 0
  have hρEq : (fun x => ENNReal.ofReal (ρ₀ x)) =ᵐ[flat] (fun x => ENNReal.ofReal (ρ x)) :=
    hAEFlat.mono fun x hx => congrArg ENNReal.ofReal (Set.piecewise_eq_of_mem _ _ _ hx)
  have hFlatLe : flat ≤ mRat • phys := by
    have hp := compact_density_comparison hO.measurableSet ρ₀ hρ₀ b hb (fun x hx => by
      simpa only [ρ₀, Set.piecewise_eq_of_mem _ _ _ hx] using hLower x (subset_closure hx))
    change flat ≤ mRat • flat.withDensity (fun x => ENNReal.ofReal (ρ₀ x)) at hp
    rw [withDensity_congr_ae hρEq] at hp
    exact hp
  let qLocal := O.piecewise qMap (fun _ => a₀)
  have hqLocal : Measurable qLocal := measurable_chart_piecewise hO (hqCont.mono hOU) a₀
  have hqEq : qLocal =ᵐ[phys] qMap := hAEPhys.mono fun x hx => Set.piecewise_eq_of_mem _ _ _ hx
  have hqMP : MeasurePreserving qLocal phys (μ.restrict ΩO) :=
    ⟨hqLocal, (Measure.map_congr hqEq).trans hMap⟩
  let Q := coord '' closure O
  have hQ : IsCompact Q := hCompact.image hCoord.continuous
  have hQU : Q ⊆ U := by
    rintro _ ⟨x,hx,rfl⟩
    exact hCoordU (hClosure hx)
  let bF := stdOrthonormalBasis ℝ ad
  let A : W0 →L[ℝ] F :=
    lith.toLinearIsometry.toContinuousLinearMap.comp R.toLinearIsometry.toContinuousLinearMap
  have hA (y : W0) : A y = lith (R y) := rfl
  have hANorm (y : W0) : ‖A y‖ = ‖y‖ := by rw [hA, lith.norm_map, R.norm_map]
  let actual (T : TensorP) (j : ℕ) :=
    CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis (fun _ => 1) T j
  have hActual (T : TensorP) (hT : CovariantSobolev.SmoothTensor ad T) (j : ℕ) (q : P) :
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
        ad g q ASDDomains.coefficientBasis
        (AdjointHigherCovariantJets.smoothJetTensor E J g S.reference.val.val Dref T hT j q) =
        actual T j q :=
    congrFun (original_smooth_native_jet_readout_is_actual_weighted_jet E J g
      S.reference.val.val Dref T hT j) q
  have hReadSmooth (T : TensorP) (hT : CovariantSobolev.SmoothTensor ad T) :
      ContDiffOn ℝ ∞ (read0 T) U :=
    AdjointTensorChartReadout.localReadout_smooth E J g a₀ bF T hT
  have hWord (w : List Dir) : ∃ B > (0 : ℝ), ∀ (T : TensorP)
      (hT : CovariantSobolev.SmoothTensor ad T), w.length ≤ k → ∀ x ∈ O,
      ‖jet w (fun y => A (read0 T (coord y))) x‖ ≤
        B * ∑ j : Fin (k+1), ‖actual T j.val (qMap x)‖ := by
    let Ws := OriginalTensorJetReadoutSpace (Module.finrank ℝ ad) 0
    let ws := w.map fun i => L (direction i)
    obtain ⟨dirs,hDirs⟩ := exists_fixedDirections Ws ws
    obtain ⟨B,hB,hEst⟩ := original_actual_compact_chart_uniform_mixed_derivative_estimate
      E J g S.reference.val.val Dref a₀ bF 0 dirs (fun _ => 1) contDiffOn_const
      w.length Q hQ hQU
    refine ⟨B,hB,?_⟩
    intro T hT hw x hx
    have hxQ : coord x ∈ Q := ⟨x,subset_closure hx,rfl⟩
    have hxU : coord x ∈ U := hQU hxQ
    have he := hEst T hT (coord x) hxQ
    have h1 : (fun y : V => (1 : ℝ) • AdjointTensorChartReadout.localReadout E J (p := 0)
        g a₀ bF T y) = read0 T := funext fun y => one_smul ℝ _
    have hws : w.length = ws.length := by simp [ws]
    have hFixed : originalFixedDirectionalIterate Ws V dirs (read0 T) w.length =
        wordDerivative (read0 T) ws := by
      rw [hws]
      exact hDirs (read0 T)
    rw [h1, hFixed] at he
    have hAffine := affine_word L.toContinuousLinearMap (c a₀) A hU (hReadSmooth T hT) w
    have hAffineValue : jet w (fun y => A (read0 T (coord y))) x =
        A (wordDerivative (read0 T) ws (coord x)) := hAffine (show x ∈ coord ⁻¹' U from hxU)
    rw [hAffineValue, hANorm]
    change ‖wordDerivative (read0 T) ws (coord x)‖ ≤ _
    have hNorm (j : ℕ) :
        ‖originalActualTensorJetChartFamily E J g S.reference.val.val Dref a₀ bF 0 T hT j (coord x)‖ =
          ‖actual T j (qMap x)‖ := by
      change ‖AdjointTensorChartReadout.localReadout E J g a₀ bF
        (AdjointHigherCovariantJets.smoothJetTensor E J g S.reference.val.val Dref T hT j)
        (coord x)‖ = _
      exact (AdjointTensorChartReadout.localReadout_norm_oldCFC E J g a₀ bF
        ASDDomains.coefficientBasis _ (coord x) hxU).trans
          (congrArg norm (hActual T hT j (qMap x)))
    have he' : ‖wordDerivative (read0 T) ws (coord x)‖ ≤
        B * ∑ j : Fin (w.length+1), ‖actual T j.val (qMap x)‖ := by
      exact he.trans_eq (congrArg (B * ·) (Finset.sum_congr rfl fun j _ => hNorm j.val))
    exact he'.trans (mul_le_mul_of_nonneg_left
      (shorter_norm_sum hw (fun j => ‖actual T j (qMap x)‖) (fun _ => norm_nonneg _)) hB.le)
  choose bounds hBounds hWords using hWord
  obtain ⟨B₀,hB₀,hUniform⟩ := finite_word_upper k bounds
  have hLocalBound (w : List Dir) (hw : w.length ≤ k) (T : TensorP)
      (hT : CovariantSobolev.SmoothTensor ad T) (x : V) (hx : x ∈ O) :
      ‖jet w (fun y => A (read0 T (coord y))) x‖ ≤
        B₀ * ∑ j : Fin (k+1), ‖actual T j.val (qMap x)‖ :=
    (hWords w T hT hw x hx).trans (mul_le_mul_of_nonneg_right (hUniform w hw)
      (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  let Cbound := 1 + (B₀ ^ 2 * (Fintype.card (Fin (k+1)) : ℝ) * mRat.toReal)
  have hCbound : 0 < Cbound := by dsimp only [Cbound]; positivity
  refine ⟨Cbound,hCbound,?_⟩
  run_tac liftM (recordBoundary "UNIFORM_CHART_BOUND")
  intro a ha f Read Dread tail hSource hTarget hf hfi hMetric hForward _hReadIso hReadVal
    _hDreadIso _hDreadMeas hDreadVal push target hPush
  have hFReg : MapsTo f (region e) (region e) :=
    fun q hq => (show f q ∈ tail from hTarget ▸ f.map_source (hSource.symm ▸ hq)).1
  have hMetric' : ∀ q ∈ f.source, ∀ v w : TangentSpace (𝓡 4) q, _ :=
    fun q hq v w => hMetric q (hSource ▸ hq) v w
  let r : V → P := push ∘ qLocal
  have hMP : MeasurePreserving r phys (μ.restrict target) := hPush.comp hqMP
  have hQMP : Measure.QuasiMeasurePreserving r phys μ :=
    ⟨hMP.measurable, (hMP.map_eq.le.trans Measure.restrict_le_self).absolutelyContinuous⟩
  have hr (x : V) (hx : x ∈ O) : r x = f (qMap x) := by
    change push (qLocal x) = _
    rw [show qLocal x = qMap x from Set.piecewise_eq_of_mem _ _ _ hx]
    exact Set.piecewise_eq_of_mem _ _ _ (hqRegion x (hOU hx))
  let shifted (T : TensorP) := originalActualAdjointTensorPullback E J e f T
  let θ (T : TensorP) : V → F := fun x => A (read0 (shifted T) (coord x))
  let Change (x : V) : Z →L[ℝ] F :=
    lith.toLinearIsometry.toContinuousLinearMap.comp ((Dread x).comp (Read (f (qMap x))))
  have hθ (T : TensorP) (x : V) (hx : x ∈ O) :
      θ T x = Change x (nativeCoeff T (f (qMap x))) := by
    have hq := hqRegion x (hOU hx)
    have hiq : (originalActualAdjointEndCoefficientLinear E e (qMap x)).IsInvertible := by
      obtain ⟨z,hz,_,he⟩ := (hRegion e (qMap x)).mp hq
      exact he ▸ original_actual_adjoint_end_coefficient_linear_isInvertible E e z hz
    have hCoeff := original_actual_tensor_pullback_coefficient_at_vectors E J e f
      (shifted T) T (qMap x) hiq rfl (0 : Fin 0 → TangentSpace (𝓡 4) (qMap x))
      (0 : Fin 0 → TangentSpace (𝓡 4) (f (qMap x))) (fun i => Fin.elim0 i)
    change lith (R (read0 (shifted T) (coord x))) =
      lith (Dread x (Read (f (qMap x)) (nativeCoeff T (f (qMap x)))))
    rw [← hDreadVal x (hOU hx) (shifted T), hReadVal (qMap x) hq (shifted T),
      hReadVal (f (qMap x)) (hFReg hq) T, hCoeff]
  run_tac liftM (recordBoundary "ZERO_CORE_VALUE")
  have hLocalize (T : TensorP) (hT : CovariantSobolev.SmoothTensor ad T)
      (x : V) (hx : x ∈ O) :
      ∃ (T₀ : TensorP) (hT₀ : CovariantSobolev.SmoothTensor ad T₀),
        (fun y => A (read0 T₀ (coord y))) =ᶠ[𝓝 x] θ T ∧
        ∀ j : ℕ, ‖actual T₀ j (qMap x)‖ = ‖actual T j (f (qMap x))‖ := by
    have hq := hqRegion x (hOU hx)
    obtain ⟨χ,_,hχsupport⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) (qMap x)).mem_iff.mp
      ((hRegionOpen e).mem_nhds hq)
    let T₀ : TensorP := fun q => χ q • shifted T q
    have hT₀ : CovariantSobolev.SmoothTensor ad T₀ :=
      original_actual_cutoff_tensor_pullback_is_globally_smooth E J e (region e) (hRegionOpen e)
        (hRegion e) f hSource hFReg hf hfi χ χ.contMDiff hχsupport T hT
    have hnear : ∀ᶠ q in 𝓝 (qMap x), T₀ q = shifted T q := by
      filter_upwards [χ.eventuallyEq_one] with q hq'
      change χ q = (1 : ℝ) at hq'
      change χ q • shifted T q = _
      rw [hq',one_smul]
    have hComp : ∀ᶠ y in 𝓝 x, T₀ (qMap y) = shifted T (qMap y) :=
      ((hqCont x (hOU hx)).continuousAt (hUhat.mem_nhds (hOU hx))).eventually hnear
    have hReadGerm : (fun y => A (read0 T₀ (coord y))) =ᶠ[𝓝 x] θ T := by
      filter_upwards [hComp] with y hy
      change A (read0 T₀ (coord y)) = A (read0 (shifted T) (coord y))
      congr 1
      have hRead := AdjointTensorChartReadout.localReadout_full_value E J (p := 0) g a₀ bF
      change AdjointTensorChartReadout.localReadout E J g a₀ bF T₀ (coord y) =
        AdjointTensorChartReadout.localReadout E J g a₀ bF (shifted T) (coord y)
      apply PiLp.ext
      intro i
      have hPoint : T₀ ((extChartAt (𝓡 4) a₀).symm (coord y)) =
          shifted T ((extChartAt (𝓡 4) a₀).symm (coord y)) := hy
      simp only [hRead, PiLp.toLp_apply, hPoint]
    refine ⟨T₀,hT₀,hReadGerm,?_⟩
    have hgerms := original_actual_end_time_map_preserves_all_native_tensor_jet_germs
      E J S.boundary S.reference hGeom.ends Dref g e (region e) (hRegionOpen e) (hRegion e)
      a ha f hSource hf hfi hMetric' hForward T₀ T hT₀ hT (qMap x) hq hnear
    have hiq : (originalActualAdjointEndCoefficientLinear E e (qMap x)).IsInvertible := by
      obtain ⟨z,hz,_,he⟩ := (hRegion e (qMap x)).mp hq
      exact he ▸ original_actual_adjoint_end_coefficient_linear_isInvertible E e z hz
    intro j
    apply (same_original_raw_native_jet_value_transport_preserves_actual_CFC_jet_norm
      S e (region e) (hRegion e) f hFReg hMetric T₀ T hT₀ hT (qMap x) hq j ?_).symm
    intro v
    have hvalue := original_actual_tensor_pullback_coefficient_at_vectors E J e f
      (AdjointHigherCovariantJets.smoothJetTensor E J g S.reference.val.val Dref T₀ hT₀ j)
      (AdjointHigherCovariantJets.smoothJetTensor E J g S.reference.val.val Dref T hT j)
      (qMap x) hiq (hgerms j).self_of_nhds v
      (fun i => mfderiv (𝓡 4) (𝓡 4) f (qMap x) (v i)) (fun _ => rfl)
    rw [congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g
          S.reference.val.val Dref T₀ hT₀ j (qMap x)) v,
      congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g
          S.reference.val.val Dref T hT j (f (qMap x))) _] at hvalue
    exact hvalue
  have hθSmooth (T : TensorP) (hT : CovariantSobolev.SmoothTensor ad T) :
      ContDiffOn ℝ ∞ (θ T) O := by
    intro x hx
    obtain ⟨T₀,hT₀,hg,_⟩ := hLocalize T hT x hx
    have h := A.contDiff.comp_contDiffOn ((hReadSmooth T₀ hT₀).comp hCoord.contDiffOn
      (fun y hy => hCoordU (hOU hy)))
    exact ((h.contDiffAt (hO.mem_nhds hx)).congr_of_eventuallyEq hg.symm).contDiffWithinAt
  have hShiftWord (w : List Dir) (hw : w.length ≤ k)
      (T : TensorP) (hT : CovariantSobolev.SmoothTensor ad T) (x : V) (hx : x ∈ O) :
      ‖jet w (θ T) x‖ ≤ B₀ * ∑ j : Fin (k+1), ‖actual T j.val (r x)‖ := by
    obtain ⟨T₀,hT₀,hg,he⟩ := hLocalize T hT x hx
    have h := hLocalBound w hw T₀ hT₀ x hx
    rw [(jet_germ w hg).eq_of_nhds] at h
    rw [hr x hx]
    exact h.trans_eq (congrArg (B₀ * ·) (Finset.sum_congr rfl fun j _ => he j.val))
  run_tac liftM (recordBoundary "ACTUAL_SHIFTED_CORE_POINTWISE_BOUND")
  intro X hX
  let embed : Core → Jet := ASDDomains.jetMap E J S.atlas g μ S.reference.val.val Dref 0 k
  let T (a : Core) : TensorP := a.val.val
  let Zslot (j : Fin (k+1)) :=
    CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 j.val
  let restrictJet (j : Fin (k+1)) : Jet →L[ℝ] Lp (Zslot j) 2 (μ.restrict target) :=
    (restrictLp μ target).comp (PiLp.proj 2 (fun j => Lp (Zslot j) 2 μ) j)
  let energy (x : Jet) := ∑ j : Fin (k+1), ∫ q in target, ‖x.ofLp j q‖ ^ 2 ∂μ
  have hEnergy (x : Jet) : energy x = ∑ j : Fin (k+1), ‖restrictJet j x‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro j _
    rw [l2_energy]
    exact integral_congr_ae ((restrictLp_read target (x.ofLp j)).symm.mono fun q hq =>
      congrArg (fun y : Zslot j => ‖y‖ ^ 2) hq)
  have hEnergyCont : Continuous energy := by
    rw [show energy = (fun x => ∑ j : Fin (k+1), ‖restrictJet j x‖ ^ 2) from funext hEnergy]
    apply continuous_finsetSum
    intro j _
    exact (restrictJet j).continuous.norm.pow 2
  have hEnergyNonneg (x : Jet) : 0 ≤ energy x := by
    rw [hEnergy]
    exact Finset.sum_nonneg fun j _ => sq_nonneg _
  run_tac liftM (recordBoundary "hEnergyGlobal")
  have hEnergyGlobal (x : Jet) :
      energy x ≤ (Fintype.card (Fin (k+1)) : ℝ) * ‖x‖ ^ 2 := by
    calc
      energy x ≤ ∑ _j : Fin (k+1), ‖x‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        let y : Lp (Zslot j) 2 μ := x.ofLp j
        have hmem : MemLp (fun q : P => y q) 2 μ := Lp.memLp y
        have hi : Integrable (fun q : P => ‖y q‖ ^ 2) μ :=
          (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
        have hmono :
            (∫ q in target, ‖y q‖ ^ 2 ∂μ) ≤ ∫ q, ‖y q‖ ^ 2 ∂μ :=
          integral_mono_measure (Measure.restrict_le_self : μ.restrict target ≤ μ)
            (Eventually.of_forall fun _ => sq_nonneg _) hi
        rw [← l2_energy y] at hmono
        exact hmono.trans ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (PiLp.norm_apply_le x j))
      _ = _ := by simp [nsmul_eq_mul]
  have hCoreSlot (c : Core) (j : Fin (k+1)) :
      (fun q : P => (embed c).ofLp j q) =ᵐ[μ] actual (T c) j.val :=
    (c.val.property.2 j).coeFn_toLp
  have hCoreEnergy (c : Core) :
      (∑ j : Fin (k+1), ∫ q in target, ‖actual (T c) j.val q‖ ^ 2 ∂μ) = energy (embed c) := by
    apply Finset.sum_congr rfl
    intro j _
    have hSlot : (fun q : P => (embed c).ofLp j q) =ᵐ[μ.restrict target] actual (T c) j.val :=
      ae_restrict_of_ae (s := target) (hCoreSlot c j)
    exact integral_congr_ae (hSlot.symm.mono fun q hq =>
      congrArg (fun y : Zslot j => ‖y‖ ^ 2) hq)
  run_tac liftM (recordBoundary "hCoreMemEnergy")

  have hCoreMemEnergy (w : List Dir) (hw : w.length ≤ k) (c : Core) :
      ∃ hm : MemLp (jet w (θ (T c))) 2 flat,
        ‖hm.toLp (jet w (θ (T c)))‖ ^ 2 ≤ Cbound * energy (embed c) := by
    have hS := jet_smooth hO (hθSmooth (T c) c.val.property.1) w
    have hm := hS.continuousOn.aestronglyMeasurable (μ := vol) hO.measurableSet
    have hBnd : ∀ᵐ z ∂flat, ‖jet w (θ (T c)) z‖ ≤
        B₀ * ∑ j : Fin (k+1), ‖actual (T c) j.val (r z)‖ :=
      hAEFlat.mono fun z hz => hShiftWord w hw (T c) c.val.property.1 z hz
    have hId : MeasurePreserving (id : V → V) flat flat := ⟨measurable_id, Measure.map_id⟩
    obtain ⟨hm,hb⟩ := transported_energy hId hMP.measurable hMP.map_eq.le mRat hRat hFlatLe
      B₀ hB₀.le (fun j : Fin (k+1) => actual (T c) j.val)
      (fun j => (c.val.property.2 j).mono_measure Measure.restrict_le_self) _ hm hBnd
    rw [hCoreEnergy] at hb
    exact ⟨hm, hb.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (hEnergyNonneg (embed c)))⟩
  have hCoreBound (w : List Dir) (hw : w.length ≤ k) (c : Core) (y : Lp F 2 flat)
      (hy : (fun z => y z) =ᵐ[flat] jet w (θ (T c))) :
      ‖y‖ ^ 2 ≤ Cbound * energy (embed c) := by
    obtain ⟨hm,hb⟩ := hCoreMemEnergy w hw c
    have hEq : y = hm.toLp _ := Lp.ext (hy.trans hm.coeFn_toLp.symm)
    rwa [hEq]
  let D := Real.sqrt (Cbound * (Fintype.card (Fin (k+1)) : ℝ))
  have hDsq : D ^ 2 = Cbound * (Fintype.card (Fin (k+1)) : ℝ) :=
    Real.sq_sqrt (mul_nonneg hCbound.le (Nat.cast_nonneg _))
  have hWideBound (w : List Dir) (hw : w.length ≤ k) (c : Core) (y : Lp F 2 flat)
      (hy : (fun z => y z) =ᵐ[flat] jet w (θ (T c))) :
      ‖y‖ ≤ D * ‖embed c‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow,hDsq,mul_assoc]
    exact (hCoreBound w hw c y hy).trans
      (mul_le_mul_of_nonneg_left (hEnergyGlobal (embed c)) hCbound.le)
  let addCore : Core → Core → Core := nativeCoreAdd E J S.atlas g μ S.reference.val.val Dref 0 k
  let smulCore : ℝ → Core → Core := nativeCoreSmul E J S.atlas g μ S.reference.val.val Dref 0 k
  have addJet (a b : Core) : embed (addCore a b) = embed a + embed b :=
    nativeJetAdd E J S.atlas g μ S.reference.val.val Dref 0 k a b
  have smulJet (c : ℝ) (a : Core) : embed (smulCore c a) = c • embed a :=
    nativeJetSmul E J S.atlas g μ S.reference.val.val Dref 0 k c a

  have hAddθ (a b : Core) :
      EqOn (θ (T (addCore a b))) (θ (T a) + θ (T b)) O := by
    intro x hx
    change θ (T (addCore a b)) x = θ (T a) x + θ (T b) x
    rw [hθ _ x hx,hθ _ x hx,hθ _ x hx,← map_add]
    congr 1
    exact (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 0)
      ad g (f (qMap x)) ASDDomains.coefficientBasis).map_add _ _
  have hSmulθ (b : ℝ) (a : Core) :
      EqOn (θ (T (smulCore b a))) (b • θ (T a)) O := by
    intro x hx
    change θ (T (smulCore b a)) x = b • θ (T a) x
    rw [hθ _ x hx,hθ _ x hx,← map_smul]
    congr 1
    exact (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 0)
      ad g (f (qMap x)) ASDDomains.coefficientBasis).map_smul b _
  have aeO {v w : V → F} (h : EqOn v w O) : v =ᵐ[flat] w := hAEFlat.mono h
  run_tac liftM (recordBoundary "hReadExist")
  have hReadExist (w : List Dir) (hw : w.length ≤ k) :
      ∃ read : X →L[ℝ] Lp F 2 flat,
        ∀ (a : Core) (x : X), x.val = embed a →
          (fun z => read x z) =ᵐ[flat] jet w (θ (T a)) := by
    let Rep (pair : Jet × Lp F 2 flat) := ∃ a : Core, embed a = pair.1 ∧
      (fun z => pair.2 z) =ᵐ[flat] jet w (θ (T a))
    have fullRep (a : Core) : ∃ y : Lp F 2 flat, Rep (embed a,y) := by
      obtain ⟨hm,_⟩ := hCoreMemEnergy w hw a
      exact ⟨hm.toLp _,a,rfl,hm.coeFn_toLp⟩
    have repBound {pair : Jet × Lp F 2 flat} (hp : Rep pair) :
        ‖pair.2‖ ≤ D * ‖pair.1‖ := by
      obtain ⟨a,ha,hy⟩ := hp
      rw [← ha]
      exact hWideBound w hw a pair.2 hy
    have repZero : Rep (0,0) := by
      obtain ⟨a,ha⟩ : (0 : Jet) ∈ Set.range embed :=
        AdjointCoreSubspace.jetRange_zero E J S.atlas g μ S.reference.val.val Dref 0 k
      obtain ⟨y,hy⟩ := fullRep a
      have hnorm : ‖y‖ ≤ 0 := by simpa only [ha,norm_zero,mul_zero] using repBound hy
      have h0 : y = 0 := norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _))
      rwa [ha,h0] at hy
    let Wgraph : Submodule ℝ (Jet × Lp F 2 flat) :=
      { carrier := {pair | Rep pair}
        zero_mem' := repZero
        add_mem' := by
          intro uv uv' huv huv'
          obtain ⟨a,ha,hx⟩ := huv
          obtain ⟨b,hb,hy⟩ := huv'
          have hJet := (jet_eqOn hO (hAddθ a b) w).trans
            (jet_add hO (hθSmooth (T a) a.val.property.1) (hθSmooth (T b) b.val.property.1) w)
          refine ⟨addCore a b,(addJet a b).trans (congrArg₂ (·+·) ha hb),?_⟩
          exact ((Lp.coeFn_add ..).trans (hx.add hy)).trans (aeO hJet).symm
        smul_mem' := by
          intro c uv huv
          obtain ⟨a,ha,hv⟩ := huv
          have hJet := (jet_eqOn hO (hSmulθ c a) w).trans
            (jet_smul hO (hθSmooth (T a) a.val.property.1) c w)
          refine ⟨smulCore c a,(smulJet c a).trans (congrArg (c • ·) ha),?_⟩
          exact ((Lp.coeFn_smul c _).trans (hv.const_smul c)).trans (aeO hJet).symm }
    have hRange : {x : Jet | ∃ y : Lp F 2 flat, (x,y) ∈ Wgraph} = range embed := by
      ext x
      constructor
      · rintro ⟨y,a,ha,_⟩
        exact ⟨a,ha⟩
      · rintro ⟨a,rfl⟩
        exact fullRep a
    have hXclosure : (X : Set Jet) =
        closure {x : Jet | ∃ y : Lp F 2 flat, (x,y) ∈ Wgraph} := by rw [hRange]; exact hX
    obtain ⟨read,_,hRel⟩ := bounded_read_on_native_closure Wgraph X hXclosure D (fun x => repBound x.property)
    refine ⟨read,?_⟩
    intro a x hx
    obtain ⟨hm,_⟩ := hCoreMemEnergy w hw a
    let y₀ := hm.toLp (jet w (θ (T a)))
    have hG : (x.val,y₀) ∈ Wgraph := ⟨a,hx.symm,hm.coeFn_toLp⟩
    rw [hRel x y₀ hG]
    exact hm.coeFn_toLp
  choose R hRead using hReadExist
  let read (w : List Dir) : X →L[ℝ] Lp F 2 flat := if h : w.length ≤ k then R w h else 0
  have hCoreRead (a : Core) (x : X) (hx : x.val = embed a) (w : List Dir) (hw : w.length ≤ k) :
      (fun z => read w x z) =ᵐ[flat] jet w (θ (T a)) := by
    simpa only [read,dite_eq_left hw] using hRead w hw a x hx
  have hDense (x : X) :
      ∃ (a : ℕ → Core) (xs : ℕ → X), (∀ n, (xs n).val = embed (a n)) ∧ Tendsto xs atTop (𝓝 x) := by
    have hx : x.val ∈ closure (range embed) := by
      change x.val ∈ Native
      rw [← hX]
      exact x.property
    obtain ⟨seq,hseq,hl⟩ := mem_closure_iff_seq_limit.mp hx
    choose a ha using hseq
    let xs (n : ℕ) : X := ⟨seq n,by
      change seq n ∈ (X : Set Jet)
      rw [hX]
      exact subset_closure ⟨a n,ha n⟩⟩
    exact ⟨a,xs,fun n => (ha n).symm,tendsto_subtype_rng.mpr hl⟩
  have hEnergyFinal (word : List Dir) (hw : word.length ≤ k) (x : X) :
      ‖read word x‖ ^ 2 ≤ Cbound * energy x.val := by
    obtain ⟨a,xs,he,hxs⟩ := hDense x
    have hLeft : Continuous (fun v : X => ‖read word v‖ ^ 2) :=
      (read word).continuous.norm.pow 2
    have hRight : Continuous (fun v : X => Cbound * energy v.val) :=
      continuous_const.mul (hEnergyCont.comp continuous_subtype_val)
    apply le_of_tendsto_of_tendsto ((hLeft.tendsto x).comp hxs) ((hRight.tendsto x).comp hxs)
    refine Eventually.of_forall fun n => ?_
    change ‖read word (xs n)‖ ^ 2 ≤ Cbound * energy (xs n).val
    rw [he n]
    exact hCoreBound word hw (a n) (read word (xs n)) (hCoreRead (a n) (xs n) (he n) word hw)
  run_tac liftM (recordBoundary "hAway")
  have hAway (x : X) (word : List Dir) (i : Dir) (hw : word.length < k)
      (v : V → F) (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) (hs : tsupport v ⊆ O) :
      (∫ y : V, inner ℝ (read (i::word) x y) (v y) ∂flat) =
        -(∫ y : V, inner ℝ (read word x y) (d1 i v y) ∂flat) := by
    let left (x : X) := ∫ y : V, inner ℝ (read (i::word) x y) (v y) ∂flat
    let right (x : X) := -(∫ y : V, inner ℝ (read word x y) (d1 i v y) ∂flat)
    have hL : Continuous left := (pair_continuous (hv.continuous.memLp_of_hasCompactSupport hc)).comp
      (read (i::word)).continuous
    have hDGlobal : Continuous (d1 i v) := (hv.continuous_fderiv (by simp)).clm_apply continuous_const
    have hDComp : HasCompactSupport (d1 i v) := hc.fderiv_apply ℝ (direction i)
    have hR : Continuous right := ((pair_continuous (hDGlobal.memLp_of_hasCompactSupport hDComp)).comp
      (read word).continuous).neg
    obtain ⟨a,xs,he,hxs⟩ := hDense x
    have hh (n : ℕ) : left (xs n) = right (xs n) := by
      have h₀ := hCoreRead (a n) (xs n) (he n) word (Nat.le_of_lt hw)
      have h₁ := hCoreRead (a n) (xs n) (he n) (i::word) (Nat.succ_le_of_lt hw)
      have hVL : left (xs n) = ∫ y : V, inner ℝ (jet (i::word) (θ (T (a n))) y) (v y) ∂flat :=
        integral_congr_ae (h₁.mono fun y he => congrArg (fun t : F => inner ℝ t (v y)) he)
      have hVR : right (xs n) = -(∫ y : V, inner ℝ (jet word (θ (T (a n))) y) (d1 i v y) ∂flat) :=
        congrArg Neg.neg (integral_congr_ae (h₀.mono fun y he => congrArg (fun t : F => inner ℝ t (d1 i v y)) he))
      rw [hVL,hVR]
      exact local_weak hO (jet_smooth hO (hθSmooth (T (a n)) (a n).val.property.1) word)
        hv hc hs hs i
    exact tendsto_nhds_unique ((hL.tendsto x).comp hxs)
      (((hR.tendsto x).comp hxs).congr (fun n => (hh n).symm))
  let nativeZero (x : X) : Lp Z 2 μ := x.val.ofLp 0
  have hCoreZero (a : Core) : (fun q : P => (embed a).ofLp 0 q) =ᵐ[μ] nativeCoeff (T a) := by
    refine (hCoreSlot a 0).trans (Eventually.of_forall fun q => ?_)
    change actual (T a) 0 q = nativeCoeff (T a) q
    rw [← hActual (T a) a.val.property.1 0 q, AdjointHigherCovariantJets.smoothJetTensor_zero]
    rfl

  have hCoreSame (a : Core) (x : X) (hx : x.val = embed a) :
      (fun z : V => read [] x z) =ᵐ[phys] fun z => Change z (nativeZero x (r z)) := by
    have hl := hPhysAC.ae_le (hCoreRead a x hx [] (Nat.zero_le _))
    have hn : (fun q : P => nativeZero x q) =ᵐ[μ] nativeCoeff (T a) := by
      change (fun q : P => x.val.ofLp 0 q) =ᵐ[μ] nativeCoeff (T a)
      rw [hx]
      exact hCoreZero a
    filter_upwards [hl,hQMP.ae hn,hAEPhys] with z hl hn hz
    change read [] x z = θ (T a) z at hl
    rw [hl,hn,hr z hz,hθ _ z hz]
  have hNativeContinuous : Continuous nativeZero :=
    (PiLp.continuous_apply 2 (fun j : Fin (k+1) => Lp (Zslot j) 2 μ) 0).comp continuous_subtype_val

  run_tac liftM (recordBoundary "ZERO_LIMIT")
  have hZero (x : X) : (fun z : V => read [] x z) =ᵐ[phys]
      fun z => Change z (nativeZero x (f (qMap z))) := by
    obtain ⟨a,xs,he,hxs⟩ := hDense x
    have hId : Measure.QuasiMeasurePreserving (id : V → V) phys flat := by
      refine ⟨measurable_id,?_⟩
      rw [Measure.map_id]
      exact hPhysAC
    have hz := ae_eq_from_two_lp_limits hId hQMP (fun v : F => v) (fun z v => Change z v)
      continuous_id (fun z => (Change z).continuous)
      (((read []).continuous.tendsto x).comp hxs) ((hNativeContinuous.tendsto x).comp hxs)
      (fun n => hCoreSame (a n) (xs n) (he n))
    filter_upwards [hz,hAEPhys] with z he hz
    simpa only [id_eq,hr z hz] using he
  refine ⟨read,hZero,hEnergyFinal,?_,hAway⟩
  intro a x hx
  exact ⟨hθSmooth (T a) a.val.property.1,hCoreRead a x hx⟩

run_cmd recordBoundary "THEOREM_COMPLETE"

end KnotHolonomy.ProofExecution20261113.OriginalASDTransportedNativeForcingHasItsSameOrdinaryAnchorWeakJets
