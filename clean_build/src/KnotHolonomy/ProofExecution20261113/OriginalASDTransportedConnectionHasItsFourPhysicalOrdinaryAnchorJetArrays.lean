import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndShiftPreservesEveryCompletedNativeScalarJetNorm
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSmoothCompactFunctionHasItsAllOrderNativeCore
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularFrameRecoversEveryOrderedCoordinateJet
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredOrderedJetsMultiplyByTheActualSmoothScalar
import KnotHolonomy.ProofExecution20261113.OriginalASDFixedTensorCoordinateSlicesPreserveTheSameOrderedWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDSameActualEndTimeShiftRescalesTheNativeConnection
import KnotHolonomy.ProofExecution20261113.OriginalASDTransportedEndReferenceWeakPairHasItsActualOrdinaryHighChart
import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndShiftReadsHigherForcingAndConnectionOnItsAxisCover
import KnotHolonomy.ProofExecution20261113.OriginalASDTransportedNativeForcingHasItsSameOrdinaryAnchorWeakJets

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8000000

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

open KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis

open scoped Matrix.Norms.Elementwise
namespace KnotHolonomy.ProofExecution20261113.OriginalASDTransportedConnectionHasItsFourPhysicalOrdinaryAnchorJetArrays

universe u

open scoped InnerProductSpace
set_option linter.style.haveILetI false
private def recordBoundary (label : String) : IO Unit := do
  let path ← IO.Process.getCurrentDir
  let dest := if path.fileName == some "s" then ".lake/build/log_e44f21f7d209_AGY72_BOUNDARIES.log" else "AGY72_BOUNDARIES.log"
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


/-- A dense native core gives a single sequence that converges in the original jet norm. -/
private theorem denseCore {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {Core : Type*} (embed : Core → A) (X : Submodule ℝ A)
    (hX : (X : Set A) = closure (range embed)) (x : X) :
    ∃ (a : ℕ → Core) (xs : ℕ → X),
      (∀ n, (xs n).val = embed (a n)) ∧ Tendsto xs atTop (𝓝 x) := by
  have hx : x.val ∈ closure (range embed) := hX ▸ x.property
  obtain ⟨seq,hseq,hl⟩ := mem_closure_iff_seq_limit.mp hx
  choose a ha using hseq
  let xs (n : ℕ) : X := ⟨seq n, by
    change seq n ∈ (X : Set A)
    rw [hX]
    exact subset_closure ⟨a n,ha n⟩⟩
  exact ⟨a,xs,fun n => (ha n).symm,tendsto_subtype_rng.mpr hl⟩

/-- Extend ordered derivatives on the original native core using its jet norm.
The sharper bound by energy on the measured target survives this extension. -/
private theorem extendJets {A H Core : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {O : Set E4} (hO : IsOpen O) (k : ℕ) (X : Submodule ℝ A)
    (embed : Core → A) (hX : (X : Set A) = closure (range embed))
    (θ : Core → E4 → H) (hθ : ∀ a, ContDiffOn ℝ ∞ (θ a) O)
    (zeroCore : (0 : A) ∈ range embed)
    (addCore : Core → Core → Core) (smulCore : ℝ → Core → Core)
    (addJet : ∀ a b, embed (addCore a b) = embed a + embed b)
    (smulJet : ∀ c a, embed (smulCore c a) = c • embed a)
    (hAddθ : ∀ a b, EqOn (θ (addCore a b)) (θ a + θ b) O)
    (hSmulθ : ∀ c a, EqOn (θ (smulCore c a)) (c • θ a) O)
    (energy : A → ℝ) (hEnergyCont : Continuous energy)
    (C Cglobal : ℝ) (hC : 0 ≤ C) (hCglobal : 0 ≤ Cglobal)
    (hEnergyGlobal : ∀ x, energy x ≤ Cglobal * ‖x‖ ^ 2)
    (hCoreMemEnergy : ∀ w : List Dir, w.length ≤ k → ∀ a : Core,
      ∃ hm : MemLp (jet w (θ a)) 2 (volume.restrict O),
        ‖hm.toLp (jet w (θ a))‖ ^ 2 ≤ C * energy (embed a)) :
    let flat := (volume : Measure E4).restrict O
    ∃ read : List Dir → X →L[ℝ] Lp H 2 flat,
      (∀ (a : Core) (x : X), x.val = embed a → ∀ (w : List Dir), w.length ≤ k →
        (fun z => read w x z) =ᵐ[flat] jet w (θ a)) ∧
      (∀ (w : List Dir), w.length ≤ k → ∀ x : X, ‖read w x‖ ^ 2 ≤ C * energy x.val) ∧
      (∀ (x : X) (w : List Dir) (i : Dir), w.length < k →
        ∀ (v : E4 → H), ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O →
          (∫ z : E4, inner ℝ (read (i :: w) x z) (v z) ∂flat) =
            -(∫ z : E4, inner ℝ (read w x z) (d1 i v z) ∂flat)) := by
  classical
  let flat := (volume : Measure E4).restrict O
  have hAEFlat : ∀ᵐ x ∂flat, x ∈ O := ae_restrict_mem hO.measurableSet
  have hCoreBound (w : List Dir) (hw : w.length ≤ k) (c : Core) (y : Lp H 2 flat)
      (hy : (fun z => y z) =ᵐ[flat] jet w (θ c)) :
      ‖y‖ ^ 2 ≤ C * energy (embed c) := by
    obtain ⟨hm,hb⟩ := hCoreMemEnergy w hw c
    have hEq : y = hm.toLp _ := Lp.ext (hy.trans hm.coeFn_toLp.symm)
    rwa [hEq]
  let D := Real.sqrt (C * Cglobal)
  have hDsq : D ^ 2 = C * Cglobal := Real.sq_sqrt (mul_nonneg hC hCglobal)
  have hWideBound (w : List Dir) (hw : w.length ≤ k) (c : Core) (y : Lp H 2 flat)
      (hy : (fun z => y z) =ᵐ[flat] jet w (θ c)) :
      ‖y‖ ≤ D * ‖embed c‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow,hDsq,mul_assoc]
    exact (hCoreBound w hw c y hy).trans (mul_le_mul_of_nonneg_left (hEnergyGlobal (embed c)) hC)
  have aeO {v w : E4 → H} (h : EqOn v w O) : v =ᵐ[flat] w := hAEFlat.mono h
  have hReadExist (w : List Dir) (hw : w.length ≤ k) :
      ∃ read : X →L[ℝ] Lp H 2 flat,
        ∀ (a : Core) (x : X), x.val = embed a →
          (fun z => read x z) =ᵐ[flat] jet w (θ a) := by
    let Rep (pair : A × Lp H 2 flat) := ∃ a : Core, embed a = pair.1 ∧
      (fun z => pair.2 z) =ᵐ[flat] jet w (θ a)
    have fullRep (a : Core) : ∃ y : Lp H 2 flat, Rep (embed a,y) := by
      obtain ⟨hm,_⟩ := hCoreMemEnergy w hw a
      exact ⟨hm.toLp _,a,rfl,hm.coeFn_toLp⟩
    have repBound {pair : A × Lp H 2 flat} (hp : Rep pair) :
        ‖pair.2‖ ≤ D * ‖pair.1‖ := by
      obtain ⟨a,ha,hy⟩ := hp
      rw [← ha]
      exact hWideBound w hw a pair.2 hy
    have repZero : Rep (0,0) := by
      obtain ⟨a,ha⟩ : (0 : A) ∈ Set.range embed :=
        zeroCore
      obtain ⟨y,hy⟩ := fullRep a
      have hnorm : ‖y‖ ≤ 0 := by simpa only [ha,norm_zero,mul_zero] using repBound hy
      have h0 : y = 0 := norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _))
      rwa [ha,h0] at hy
    let Wgraph : Submodule ℝ (A × Lp H 2 flat) :=
      { carrier := {pair | Rep pair}
        zero_mem' := repZero
        add_mem' := by
          intro uv uv' huv huv'
          obtain ⟨a,ha,hx⟩ := huv
          obtain ⟨b,hb,hy⟩ := huv'
          have hA := (jet_eqOn hO (hAddθ a b) w).trans
            (jet_add hO (hθ a) (hθ b) w)
          refine ⟨addCore a b,(addJet a b).trans (congrArg₂ (·+·) ha hb),?_⟩
          exact ((Lp.coeFn_add ..).trans (hx.add hy)).trans (aeO hA).symm
        smul_mem' := by
          intro c uv huv
          obtain ⟨a,ha,hv⟩ := huv
          have hA := (jet_eqOn hO (hSmulθ c a) w).trans
            (jet_smul hO (hθ a) c w)
          refine ⟨smulCore c a,(smulJet c a).trans (congrArg (c • ·) ha),?_⟩
          exact ((Lp.coeFn_smul c _).trans (hv.const_smul c)).trans (aeO hA).symm }
    have hRange : {x : A | ∃ y : Lp H 2 flat, (x,y) ∈ Wgraph} = range embed := by
      ext x
      constructor
      · rintro ⟨y,a,ha,_⟩
        exact ⟨a,ha⟩
      · rintro ⟨a,rfl⟩
        exact fullRep a
    have hXclosure : (X : Set A) =
        closure {x : A | ∃ y : Lp H 2 flat, (x,y) ∈ Wgraph} := by rw [hRange]; exact hX
    obtain ⟨read,_,hRel⟩ := bounded_read_on_native_closure Wgraph X hXclosure D (fun x => repBound x.property)
    refine ⟨read,?_⟩
    intro a x hx
    obtain ⟨hm,_⟩ := hCoreMemEnergy w hw a
    let y₀ := hm.toLp (jet w (θ a))
    have hG : (x.val,y₀) ∈ Wgraph := ⟨a,hx.symm,hm.coeFn_toLp⟩
    rw [hRel x y₀ hG]
    exact hm.coeFn_toLp
  choose R hRead using hReadExist
  let read (w : List Dir) : X →L[ℝ] Lp H 2 flat := if h : w.length ≤ k then R w h else 0
  have hCoreRead (a : Core) (x : X) (hx : x.val = embed a) (w : List Dir) (hw : w.length ≤ k) :
      (fun z => read w x z) =ᵐ[flat] jet w (θ a) := by
    simpa only [read,dite_eq_left hw] using hRead w hw a x hx
  have hDense (x : X) := denseCore embed X hX x
  have hEnergyFinal (word : List Dir) (hw : word.length ≤ k) (x : X) :
      ‖read word x‖ ^ 2 ≤ C * energy x.val := by
    obtain ⟨a,xs,he,hxs⟩ := hDense x
    have hLeft : Continuous (fun v : X => ‖read word v‖ ^ 2) :=
      (read word).continuous.norm.pow 2
    have hRight : Continuous (fun v : X => C * energy v.val) :=
      continuous_const.mul (hEnergyCont.comp continuous_subtype_val)
    apply le_of_tendsto_of_tendsto ((hLeft.tendsto x).comp hxs) ((hRight.tendsto x).comp hxs)
    refine Eventually.of_forall fun n => ?_
    change ‖read word (xs n)‖ ^ 2 ≤ C * energy (xs n).val
    rw [he n]
    exact hCoreBound word hw (a n) (read word (xs n)) (hCoreRead (a n) (xs n) (he n) word hw)
  have hAway (x : X) (word : List Dir) (i : Dir) (hw : word.length < k)
      (v : E4 → H) (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) (hs : tsupport v ⊆ O) :
      (∫ y : E4, inner ℝ (read (i::word) x y) (v y) ∂flat) =
        -(∫ y : E4, inner ℝ (read word x y) (d1 i v y) ∂flat) := by
    let left (x : X) := ∫ y : E4, inner ℝ (read (i::word) x y) (v y) ∂flat
    let right (x : X) := -(∫ y : E4, inner ℝ (read word x y) (d1 i v y) ∂flat)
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
      have hVL : left (xs n) = ∫ y : E4, inner ℝ (jet (i::word) (θ (a n)) y) (v y) ∂flat :=
        integral_congr_ae (h₁.mono fun y he => congrArg (fun t : H => inner ℝ t (v y)) he)
      have hVR : right (xs n) = -(∫ y : E4, inner ℝ (jet word (θ (a n)) y) (d1 i v y) ∂flat) :=
        congrArg Neg.neg (integral_congr_ae (h₀.mono fun y he => congrArg (fun t : H => inner ℝ t (d1 i v y)) he))
      rw [hVL,hVR]
      exact local_weak hO (jet_smooth hO (hθ (a n)) word)
        hv hc hs hs i
    exact tendsto_nhds_unique ((hL.tendsto x).comp hxs)
      (((hR.tendsto x).comp hxs).congr (fun n => (hh n).symm))

  exact ⟨read, hCoreRead, hEnergyFinal, hAway⟩

private theorem jet_clm {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {O : Set E4} (hO : IsOpen O)
    (L : F →L[ℝ] H) {v : E4 → F} (hv : ContDiffOn ℝ ∞ v O) (w : List Dir) :
    EqOn (jet w (L ∘ v)) (L ∘ jet w v) O := by
  induction w with
  | nil => intro x hx; rfl
  | cons i w ih =>
    intro x hx
    have he := d1_eqOn hO ih i hx
    change d1 i (jet w (L ∘ v)) x = L (d1 i (jet w v) x)
    rw [he]
    change fderiv ℝ (L ∘ jet w v) x (direction i) = _
    have hd : DifferentiableAt ℝ (jet w v) x :=
      ((jet_smooth hO hv w).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
    rw [fderiv_comp x L.differentiableAt hd, L.fderiv]
    rfl

private theorem jet_sum {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ι : Type*} {O : Set E4} (hO : IsOpen O) (s : Finset ι) (v : ι → E4 → H)
    (hv : ∀ i ∈ s, ContDiffOn ℝ ∞ (v i) O) (w : List Dir) :
    EqOn (jet w (∑ i ∈ s, v i)) (∑ i ∈ s, jet w (v i)) O := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    induction w with
    | nil => intro x hx; rfl
    | cons i w ih =>
      intro x hx
      have h := d1_eqOn hO ih i hx
      simpa [jet, d1] using h
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hv₁ := hv i (Finset.mem_insert_self i s)
    have hv₂ (j : ι) (hj : j ∈ s) := hv j (Finset.mem_insert_of_mem hj)
    have hs : ContDiffOn ℝ ∞ (∑ j ∈ s, v j) O := by
      change ContDiffOn ℝ ∞ (fun x => (∑ j ∈ s, v j) x) O
      simp_rw [Finset.sum_apply]
      exact ContDiffOn.sum (fun j hj => hv₂ j hj)
    intro x hx
    exact (jet_add hO hv₁ hs w hx).trans (congrArg (jet w (v i) x + ·) (ih hv₂ hx))

private theorem compact_smooth_extension {O : Set E4} {Q : Set E4}
    (hO : IsOpen O) (hQ : IsCompact Q) (hQO : Q ⊆ O)
    {v : E4 → ℝ} (hv : ContDiffOn ℝ ∞ v O) :
    ∃ u : E4 → ℝ, ContDiff ℝ ∞ u ∧ EqOn u v Q := by
  classical
  obtain ⟨W,hW,hQW,hWO,_⟩ := exists_open_between_and_isCompact_closure hQ hO hQO
  obtain ⟨χ,hχ,_,hSupport,hOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hW hQ.isClosed hQW
  let u : E4 → ℝ := fun x => χ x * v x
  refine ⟨u, contDiff_iff_contDiffAt.mpr (fun x => ?_), fun x hx => ?_⟩
  · by_cases hx : x ∈ O
    · exact hχ.contDiffAt.mul (hv.contDiffAt (hO.mem_nhds hx))
    · have hn : x ∉ tsupport χ := by
        intro ht
        exact hx (hWO (by simpa only [tsupport,hSupport] using ht))
      have hg : u =ᶠ[𝓝 x] (0 : E4 → ℝ) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with y hy
        change χ y * v y = 0
        rw [show χ y = 0 from hy, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hg
  · change χ x * v x = v x
    rw [(hOne x).mp hx, one_mul]


open ChartSmoothMetricFrame PhysicalTangentMetric

private abbrev SlotIndex (r : ℕ) := TensorHSReadout.Index 4 r 1
private abbrev SlotCoeff (r : ℕ) := EuclideanSpace ℝ (SlotIndex r)

private def moveSlot (r : ℕ) (i j : Fin 4) : SlotCoeff r →L[ℝ] SlotCoeff r := by
  classical
  exact ({
    toFun := fun v => WithLp.toLp 2 (fun l : SlotIndex r =>
      if l.1 0 = i then v.ofLp ((fun _ => j),l.2) else 0)
    map_add' := by
      intro v w
      apply PiLp.ext
      intro l
      by_cases h : l.1 0 = i <;> simp [h]
    map_smul' := by
      intro t v
      apply PiLp.ext
      intro l
      by_cases h : l.1 0 = i <;> simp [h]
  } : SlotCoeff r →ₗ[ℝ] SlotCoeff r).toContinuousLinearMap

private theorem moveSlot_apply (r : ℕ) (i j : Fin 4) (v : SlotCoeff r) (l : SlotIndex r) :
    (moveSlot r i j v).ofLp l =
      if l.1 0 = i then v.ofLp ((fun _ => j),l.2) else 0 := by
  classical
  rfl

private def oneSlotEval {V H : Type*} [AddCommMonoid V] [Module ℝ V] [TopologicalSpace V]
    [AddCommMonoid H] [Module ℝ H] [TopologicalSpace H]
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => V) H) : V →ₗ[ℝ] H where
  toFun v := T (fun _ => v)
  map_add' v w := by
    have upd (x : V) : Function.update (0 : Fin 1 → V) 0 x = fun _ => x := by
      funext i
      rw [Subsingleton.elim i 0, Function.update_self]
    simpa only [upd] using T.map_update_add (0 : Fin 1 → V) 0 v w
  map_smul' c v := by
    have upd (x : V) : Function.update (0 : Fin 1 → V) 0 x = fun _ => x := by
      funext i
      rw [Subsingleton.elim i 0, Function.update_self]
    simpa only [upd, RingHom.id_apply] using T.map_update_smul (0 : Fin 1 → V) 0 c v

section Chart
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M]
  [IsManifold (𝓡 4) ∞ M]

private def chartAffine (a : M) (L : E4 →L[ℝ] E4) (x : E4) : E4 :=
  extChartAt (𝓡 4) a a + L x

private def chartToNative (g : SmoothMetric (n := 4) M) (a : M)
    (L : E4 →L[ℝ] E4) (i j : Dir) (z : E4) : ℝ :=
  ∑ l, ∑ m, CovariantSobolev.chartMetric g a z l m *
    (L (direction i)).ofLp l * frameCoeff g a z j m

private theorem chartToNative_smooth (g : SmoothMetric (n := 4) M) (a : M)
    (L : E4 →L[ℝ] E4) (i j : Dir) :
    ContDiffOn ℝ ∞ (chartToNative g a L i j) (extChartAt (𝓡 4) a).target := by
  unfold chartToNative
  exact ContDiffOn.sum fun l _ => ContDiffOn.sum fun m _ =>
    ((ChartMetricCoefficients.chartMetric_smooth g a l m).mul contDiffOn_const).mul
      (frameCoeff_entry_smooth g a j m)

private theorem affineChart_direction (g : SmoothMetric (n := 4) M) (a : M)
    (L : E4 →L[ℝ] E4) (x : E4) (i : Dir)
    (hx : chartAffine a L x ∈ (extChartAt (𝓡 4) a).target) :
    let z := chartAffine a L x
    mfderiv 𝓘(ℝ, E4) (𝓡 4) (fun y => (extChartAt (𝓡 4) a).symm (chartAffine a L y))
      x (direction i) = ∑ j, chartToNative g a L i j z • nativeFrame g a z j := by
  intro z
  let c := extChartAt (𝓡 4) a
  have hAffine : HasFDerivAt (chartAffine a L) L x := L.hasFDerivAt.const_add (c a)
  have hc : MDifferentiableAt (𝓘(ℝ, E4)) (𝓡 4) c.symm z :=
    ((contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) a z hx).contMDiffAt
      (isOpen_extChartAt_target a |>.mem_nhds hx)).mdifferentiableAt (by simp)
  have hDeriv : mfderiv 𝓘(ℝ,E4) (𝓡 4) (c.symm ∘ chartAffine a L) x =
      (mfderiv 𝓘(ℝ,E4) (𝓡 4) c.symm z).comp L :=
    (mfderiv_comp x hc hAffine.hasMFDerivAt.mdifferentiableAt).trans
      (congrArg ((mfderiv 𝓘(ℝ,E4) (𝓡 4) c.symm z).comp ·) hAffine.hasMFDerivAt.mfderiv)
  have hVec (v : E4) : (∑ l, v.ofLp l • direction l) = v := by
    simpa only [direction, EuclideanSpace.basisFun_apply,
      EuclideanSpace.basisFun_repr] using (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v
  have hFrame (v : E4) :
      mfderiv 𝓘(ℝ,E4) (𝓡 4) c.symm z v =
        ∑ l, v.ofLp l • chartFrame a z l := by
    let A := mfderiv 𝓘(ℝ,E4) (𝓡 4) c.symm z
    have he := congrArg A (hVec v)
    rw [map_sum] at he
    change A v = _
    rw [← he]
    apply Finset.sum_congr rfl
    intro l _
    rw [map_smul]
    congr 1
    symm
    simp only [chartFrame, EuclideanSpace.basisFun_apply]
    rfl
  let v := mfderiv 𝓘(ℝ,E4) (𝓡 4) c.symm z (L (direction i))
  let R := PhysicalTangent.toNative g (c.symm z)
  let B := physicalONB g a z hx
  have hCoeff (j : Fin 4) : (B.repr (R.symm v)).ofLp j = chartToNative g a L i j z := by
    rw [OrthonormalBasis.repr_apply_apply, congrFun (physicalONB_full_value g a z hx) j]
    rw [real_inner_comm]
    simp only [physicalFrame, PhysicalTangent.inner_eq_g, PhysicalTangent.toNative_symm_apply]
    change g.tensor (c.symm z) v (nativeFrame g a z j) = _
    rw [show v = ∑ l, (L (direction i)).ofLp l • chartFrame a z l from hFrame _]
    exact (ChartMetricCoefficients.chartMetric_bilinear g a z
      (fun l => (L (direction i)).ofLp l) (frameCoeff g a z j)).symm
  have hExpansion := congrArg R (B.sum_repr (R.symm v))
  rw [map_sum] at hExpansion
  change (mfderiv 𝓘(ℝ,E4) (𝓡 4) (c.symm ∘ chartAffine a L) x) (direction i) = _
  rw [hDeriv]
  change v = _
  rw [← R.apply_symm_apply v, ← hExpansion]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, hCoeff, congrFun (physicalONB_full_value g a z hx) j]
  exact congrArg (chartToNative g a L i j z • ·) (R.apply_symm_apply _)

end Chart

run_cmd recordBoundary "AGY72_HELPERS_READY"


private theorem slotSum (r : ℕ) {ι : Type*} (s : Finset ι) (f : ι → SlotCoeff r)
    (l : SlotIndex r) :
    (∑ i ∈ s, f i).ofLp l = ∑ i ∈ s, (f i).ofLp l :=
  map_sum (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : SlotIndex r => ℝ) l : SlotCoeff r →ₗ[ℝ] ℝ) f s

private theorem euclideanSum {ι J : Type*} [Fintype J] (s : Finset ι)
    (f : ι → EuclideanSpace ℝ J) (l : J) :
    (∑ i ∈ s, f i).ofLp l = ∑ i ∈ s, (f i).ofLp l :=
  map_sum (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : J => ℝ) l : EuclideanSpace ℝ J →ₗ[ℝ] ℝ) f s

theorem the_same_transported_native_connection_has_its_four_actual_weighted_physical_chart_slot_jets :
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
      ∀ (e : Bool) (a₀ : P) (Uend : Set P), IsOpen Uend → a₀ ∈ Uend → Uend ⊆ region e →
          let V := Model 4;
          let c := extChartAt (𝓡 4) a₀;
          let U := AdjointTensorChartReadout.chartDomain E J a₀;
          let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
          let vol := (volume : Measure V);
          let r := Module.finrank ℝ ad;
          let Tensor := ASDAdjoint.CovariantTensor E 1;
          let F := EuclideanSpace ℝ (Fin r);
          let I := TensorHSReadout.Index 4 r 1;
          let Coeff := EuclideanSpace ℝ I;
          let b := stdOrthonormalBasis ℝ ad;
          let slot := fun i : Fin 4 => fun _ : Fin 1 => i;
          let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 0;
          let val := fun (T : Tensor) (q : P) =>
            (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1)
              ad g q ASDDomains.coefficientBasis (T q) : Z);
          let W := fun (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
              (O : Set V) (k : ℕ) (jets : List (Fin 4) → Lp H 2 (vol.restrict O)) =>
            ∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
              ∀ v : V → H, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O →
                (∫ z : V, inner ℝ (jets (i :: word) z) (v z) ∂(vol.restrict O)) =
                  -(∫ z : V, inner ℝ (jets word z) (fderiv ℝ v z (d i)) ∂(vol.restrict O));
          let iter := fun (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H]
              (word : List (Fin 4)) (v : V → H) =>
            word.foldr (fun i h z => fderiv ℝ h z (d i)) v;
          ∀ (L : V ≃L[ℝ] V) (Uhat O : Set V),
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
            ContDiffOn ℝ ∞ (fun z => readTime e (qMap z)) Uhat →
            let w := fun z => S.weight (qMap z);
            let k := S.order;
            let Core := ASDDomains.OrbifoldCore E J S.atlas g μ S.reference.val.val Dref 1 k;
            let Jet := ASDDomains.JetSpace μ 1 k;
            let Native := ASDDomains.SobolevJetSet E J S.atlas g μ S.reference.val.val Dref 1 k;
            let κ := @ite ℝ (reducible e) (Classical.propDecidable _) (-(S.delta e)) 0;
            ∃ D > (0 : ℝ),
              ∀ (a : ℝ) (ha : 0 ≤ a) (f : OpenPartialHomeomorph P P),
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
                  let push : P → P := by classical exact (region e).piecewise f id;
                  let target := {q : P | q ∈ tail ∧ f.symm q ∈ ΩO};
                  MeasurePreserving push (μ.restrict ΩO) (μ.restrict target) →
                  let changeWeight := Real.exp (κ * a);
                  let pullSlot := fun (T : Tensor) (i : Fin 4) (z : V) =>
                    b.repr ((trivializationAt ad (ASDAdjoint.Fiber E) a₀).continuousLinearMapAt ℝ
                      (qMap z) (originalActualAdjointTensorPullback E J e f T (qMap z)
                        (fun _ : Fin 1 => mfderiv (𝓘(ℝ, V)) (𝓡 4) qMap z (d i))));
                  let pullCoeff := fun (T : Tensor) (z : V) =>
                    (WithLp.toLp 2 (fun l : I => (pullSlot T (l.1 0) z).ofLp l.2) : Coeff);
                  0 < changeWeight ∧ changeWeight ≤ 1 ∧
                  (∀ z ∈ Uhat, S.weight (f (qMap z)) = changeWeight * w z) ∧
                  ∃ Change : V → Z →L[ℝ] Coeff,
                    (∀ z ∈ Uhat, ∀ T : Tensor,
                      Change z (val T (f (qMap z))) = pullCoeff T z) ∧
                    ∀ (X : Submodule ℝ Jet), (X : Set Jet) = Native →
                      ∃ (read : List (Fin 4) → X →L[ℝ] Lp Coeff 2 flat)
                        (physical : Fin 4 → List (Fin 4) → X →L[ℝ] Lp F 2 flat)
                        (take : Fin 4 → Coeff →L[ℝ] F),
                        (∀ i v j, (take i v).ofLp j = v.ofLp (slot i,j)) ∧
                        (∀ x : X, (fun z : V => read [] x z) =ᵐ[phys]
                          fun z => Change z (x.val.ofLp 0 (f (qMap z)))) ∧
                        (∀ i word, word.length ≤ k → ∀ x : X,
                          ‖read word x‖ ^ 2 + ‖physical i word x‖ ^ 2 ≤
                            D * ∑ j : Fin (k+1), (∫ q in target, ‖x.val.ofLp j q‖ ^ 2 ∂μ)) ∧
                        (∀ x : X, W Coeff O k (fun word => read word x) ∧
                          ∀ i, W F O k (fun word => physical i word x)) ∧
                        (∀ x : X, ∀ i, (fun z : V => physical i [] x z) =ᵐ[phys]
                          fun z => (changeWeight * w z) • take i (read [] x z)) ∧
                        (∀ (T : Core) (x : X),
                          x.val = ASDDomains.jetMap E J S.atlas g μ S.reference.val.val Dref 1 k T →
                          let θ := pullCoeff T.val.val;
                          let θPhys := fun i z => (changeWeight * w z) • pullSlot T.val.val i z;
                          ContDiffOn ℝ ∞ θ O ∧
                          (∀ i, ContDiffOn ℝ ∞ (θPhys i) O) ∧
                          ∀ word, word.length ≤ k →
                            ((fun z : V => read word x z) =ᵐ[flat] iter Coeff word θ) ∧
                            ∀ i, (fun z : V => physical i word x z) =ᵐ[flat] iter F word (θPhys i)) ∧
                        ∀ (x : X) (A : Tensor),
                          (∀ᵐ q ∂μ, val A q = S.weight q • x.val.ofLp 0 q) →
                          ∀ i, (fun z : V => physical i [] x z) =ᵐ[phys] pullSlot A i

:= by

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
  intro E J g Dref μ ad endMap hGeom reducible hRegular Adj AdjV Tan AdjMap TanMap
    preferredAdj fixedAdj preferredTan fixedTan _hFrames region readTime hRegionOpen hRegion hTime
    e a₀ Uend _hUend _ha₀ hEndSub V c U d vol r Tensor F I Coeff b slot Z val W iter
    L Uhat O coord qMap jac ρ Ω ΩO flat phys
    hUhat hO hCompact hClosure hCoordU _hΩ hΩEnd hρ hρpos hMap hReadTime w k Core Jet Native κ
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
  obtain ⟨lower,hb,hLower⟩ := hmin
  let mRat : ENNReal := (ENNReal.ofReal lower)⁻¹
  have hRat : mRat ≠ ⊤ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hb).ne'
  have hAEFlat : ∀ᵐ x ∂flat, x ∈ O := ae_restrict_mem hO.measurableSet
  have hPhysAC : phys ≪ flat := withDensity_absolutelyContinuous _ _
  have hAEPhys : ∀ᵐ x ∂phys, x ∈ O := hPhysAC.ae_le hAEFlat
  let ρ₀ := O.piecewise ρ (fun _ => 0)
  have hρ₀ : Measurable ρ₀ := measurable_chart_piecewise hO (hρ.continuousOn.mono hOU) 0
  have hρEq : (fun x => ENNReal.ofReal (ρ₀ x)) =ᵐ[flat] (fun x => ENNReal.ofReal (ρ x)) :=
    hAEFlat.mono fun x hx => congrArg ENNReal.ofReal (Set.piecewise_eq_of_mem _ _ _ hx)
  have hFlatLe : flat ≤ mRat • phys := by
    have hp := compact_density_comparison hO.measurableSet ρ₀ hρ₀ lower hb (fun x hx => by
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
  let read0 := AdjointTensorChartReadout.localReadout E J (p := 1) g a₀ b
  let actual (T : Tensor) (j : ℕ) :=
    CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis (fun _ => 1) T j
  have hActual (T : Tensor) (hT : CovariantSobolev.SmoothTensor ad T) (j : ℕ) (q : P) :
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
        ad g q ASDDomains.coefficientBasis
        (AdjointHigherCovariantJets.smoothJetTensor E J g S.reference.val.val Dref T hT j q) =
        actual T j q :=
    congrFun (original_smooth_native_jet_readout_is_actual_weighted_jet E J g
      S.reference.val.val Dref T hT j) q
  have hReadSmooth (T : Tensor) (hT : CovariantSobolev.SmoothTensor ad T) :
      ContDiffOn ℝ ∞ (read0 T) U :=
    AdjointTensorChartReadout.localReadout_smooth E J g a₀ b T hT
  have hReg : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      E S.atlas reducible S.delta S.weight := hRegular
  have hEnd : KnotHolonomy.FullContracts20261013.ASDDomains.EndRescalingCondition
      (G := G) reducible S.delta S.weight := hReg.1
  have hWFormula (x : V) (hx : x ∈ Uhat) : w x = Real.exp (κ * readTime e (qMap x)) := by
    obtain ⟨z,hz,ht,he⟩ := (hRegion e (qMap x)).mp (hqRegion x hx)
    change S.weight (qMap x) = _
    rw [← he, hEnd.2.2.2 e z ht hz, hTime e z hz ht]
    by_cases h : reducible e <;> simp [κ,h]
  let invCoord : V → V := fun z => L.symm (z - c a₀)
  have hInvCoord (x : V) : invCoord (coord x) = x := by
    change L.symm (c a₀ + L x - c a₀) = x
    rw [add_sub_cancel_left, L.symm_apply_apply]
  have hInvSmooth : ContDiff ℝ ∞ invCoord :=
    L.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  let Upre := invCoord ⁻¹' Uhat
  have hUpre : IsOpen Upre := hUhat.preimage hInvSmooth.continuous
  have hQUpre : Q ⊆ Upre := by
    rintro _ ⟨x,hx,rfl⟩
    change invCoord (coord x) ∈ Uhat
    rw [hInvCoord]
    exact hClosure hx
  let ψ₀ := fun z : V => Real.exp (κ * readTime e (qMap (invCoord z)))
  have hψ₀ : ContDiffOn ℝ ∞ ψ₀ Upre :=
    (contDiffOn_const.mul (hReadTime.comp hInvSmooth.contDiffOn fun _ h => h)).exp
  obtain ⟨ψ,hψ,hψEq⟩ := compact_smooth_extension hUpre hQ hQUpre hψ₀
  have hψActual (x : V) (hx : x ∈ O) : ψ (coord x) = w x := by
    rw [hψEq (show coord x ∈ Q from ⟨x,subset_closure hx,rfl⟩), hWFormula x (hOU hx)]
    change Real.exp (κ * readTime e (qMap (invCoord (coord x)))) = _
    rw [hInvCoord]
  let β := chartToNative g a₀ L.toContinuousLinearMap
  let η (weighted : Bool) (i j : Dir) (z : V) :=
    if weighted then ψ z * β i j z else β i j z
  have hη (weighted : Bool) (i j : Dir) : ContDiffOn ℝ ∞ (η weighted i j) U := by
    have hβ : ContDiffOn ℝ ∞ (β i j) U :=
      (chartToNative_smooth g a₀ L.toContinuousLinearMap i j).mono hTargetChart
    cases weighted
    · exact hβ
    · exact hψ.contDiffOn.mul hβ
  let component (weighted : Bool) (i j : Dir) (T : Tensor) (x : V) : Coeff :=
    moveSlot r i j (η weighted i j (coord x) • read0 T (coord x))
  let chartRead (weighted : Bool) (T : Tensor) : V → Coeff :=
    ∑ i : Dir, ∑ j : Dir, component weighted i j T
  have hComponentSmooth (weighted : Bool) (i j : Dir) (T : Tensor)
      (hT : CovariantSobolev.SmoothTensor ad T) : ContDiffOn ℝ ∞ (component weighted i j T) O := by
    exact ((moveSlot r i j).contDiff.comp_contDiffOn ((hη weighted i j).smul
      (hReadSmooth T hT))).comp hCoord.contDiffOn (fun x hx => hCoordU (hOU hx))
  have hChartSmooth (weighted : Bool) (T : Tensor) (hT : CovariantSobolev.SmoothTensor ad T) :
      ContDiffOn ℝ ∞ (chartRead weighted T) O := by
    change ContDiffOn ℝ ∞ (fun z => (chartRead weighted T) z) O
    simp_rw [chartRead, Finset.sum_apply]
    exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => hComponentSmooth weighted i j T hT
  have hChartJet (weighted : Bool) (T : Tensor) (hT : CovariantSobolev.SmoothTensor ad T)
      (word : List Dir) (x : V) (hx : x ∈ O) :
      jet word (chartRead weighted T) x = ∑ i : Dir, ∑ j : Dir, jet word (component weighted i j T) x := by
    have hEach (i : Dir) : ContDiffOn ℝ ∞ (∑ j : Dir, component weighted i j T) O := by
      change ContDiffOn ℝ ∞ (fun z => (∑ j : Dir, component weighted i j T) z) O
      simp_rw [Finset.sum_apply]
      exact ContDiffOn.sum fun j _ => hComponentSmooth weighted i j T hT
    rw [show jet word (chartRead weighted T) x =
      (∑ i : Dir, jet word (∑ j : Dir, component weighted i j T)) x from
        jet_sum hO Finset.univ _ (fun i _ => hEach i) word hx, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [Finset.sum_apply] using
      jet_sum hO Finset.univ _ (fun j _ => hComponentSmooth weighted i j T hT) word hx
  have hWordComponent (weighted : Bool) (i j : Dir) (word : List Dir) :
      ∃ B > (0 : ℝ), ∀ (T : Tensor) (hT : CovariantSobolev.SmoothTensor ad T),
        word.length ≤ k → ∀ x ∈ O, ‖jet word (component weighted i j T) x‖ ≤
          (‖moveSlot r i j‖ * B) * ∑ n : Fin (k+1), ‖actual T n.val (qMap x)‖ := by
    let ws := word.map fun i => L (direction i)
    let Ws := OriginalTensorJetReadoutSpace r 1
    obtain ⟨dirs,hDirs⟩ := exists_fixedDirections Ws ws
    obtain ⟨B,hB,hEst⟩ := original_actual_compact_chart_uniform_mixed_derivative_estimate
      E J g S.reference.val.val Dref a₀ b 1 dirs (η weighted i j) (hη weighted i j)
      word.length Q hQ hQU
    refine ⟨B,hB,?_⟩
    intro T hT hw x hx
    have hxQ : coord x ∈ Q := ⟨x,subset_closure hx,rfl⟩
    have hxU : coord x ∈ U := hQU hxQ
    let ψT : V → Coeff := fun z => η weighted i j z • read0 T z
    have hψT : ContDiffOn ℝ ∞ ψT U := (hη weighted i j).smul (hReadSmooth T hT)
    have he := hEst T hT (coord x) hxQ
    have hws : word.length = ws.length := by simp [ws]
    have hFixed : originalFixedDirectionalIterate Ws V dirs ψT word.length =
        wordDerivative ψT ws := by
      rw [hws]
      exact hDirs ψT
    change ‖originalFixedDirectionalIterate Ws V dirs ψT word.length (coord x)‖ ≤ _ at he
    rw [hFixed] at he
    have hNorm (n : ℕ) :
        ‖originalActualTensorJetChartFamily E J g S.reference.val.val Dref a₀ b 1 T hT n (coord x)‖ =
          ‖actual T n (qMap x)‖ := by
      change ‖AdjointTensorChartReadout.localReadout E J g a₀ b
        (AdjointHigherCovariantJets.smoothJetTensor E J g S.reference.val.val Dref T hT n)
        (coord x)‖ = _
      exact (AdjointTensorChartReadout.localReadout_norm_oldCFC E J g a₀ b
        ASDDomains.coefficientBasis _ (coord x) hxU).trans
          (congrArg norm (hActual T hT n (qMap x)))
    have hShort : ‖wordDerivative ψT ws (coord x)‖ ≤
        B * ∑ n : Fin (word.length+1), ‖actual T n.val (qMap x)‖ :=
      he.trans_eq (congrArg (B * ·) (Finset.sum_congr rfl fun n _ => hNorm n.val))
    have hLong := hShort.trans (mul_le_mul_of_nonneg_left
      (shorter_norm_sum hw (fun n => ‖actual T n (qMap x)‖) (fun _ => norm_nonneg _)) hB.le)
    have hAffine := affine_word L.toContinuousLinearMap (c a₀) (moveSlot r i j) hU hψT word
    change ‖jet word (fun y => moveSlot r i j (ψT (coord y))) x‖ ≤ _
    have hAffineValue : jet word (fun y => moveSlot r i j (ψT (coord y))) x =
        moveSlot r i j (wordDerivative ψT ws (coord x)) :=
      hAffine (show x ∈ coord ⁻¹' U from hxU)
    rw [hAffineValue]
    exact ((moveSlot r i j).le_opNorm _).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hLong (norm_nonneg _))
  choose bounds hBounds hWords using hWordComponent
  let accum (t : Bool) (word : List Dir) :=
    ∑ i : Dir, ∑ j : Dir, ‖moveSlot r i j‖ * bounds t i j word
  have hAccum (t : Bool) (word : List Dir) : 0 ≤ accum t word :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (norm_nonneg _) (hBounds t i j word).le
  obtain ⟨B₀,hB₀,hUniform⟩ := finite_word_upper k (fun word => accum false word + accum true word)
  have hLocalBound (t : Bool) (word : List Dir) (hw : word.length ≤ k) (T : Tensor)
      (hT : CovariantSobolev.SmoothTensor ad T) (x : V) (hx : x ∈ O) :
      ‖jet word (chartRead t T) x‖ ≤ B₀ * ∑ n : Fin (k+1), ‖actual T n.val (qMap x)‖ := by
    let total := ∑ n : Fin (k+1), ‖actual T n.val (qMap x)‖
    have htotal : 0 ≤ total := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hAcc : accum t word ≤ accum false word + accum true word := by
      cases t
      · exact le_add_of_nonneg_right (hAccum true word)
      · exact le_add_of_nonneg_left (hAccum false word)
    rw [hChartJet t T hT word x hx]
    calc
      _ ≤ ∑ i : Dir, ∑ j : Dir, ‖jet word (component t i j T) x‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ i : Dir, ∑ j : Dir, (‖moveSlot r i j‖ * bounds t i j word) * total :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          hWords t i j word T hT hw x hx
      _ = accum t word * total := by simp only [accum, Finset.sum_mul]
      _ ≤ B₀ * total := mul_le_mul_of_nonneg_right (hAcc.trans (hUniform word hw)) htotal
  let Cbound := 1 + (B₀ ^ 2 * (Fintype.card (Fin (k+1)) : ℝ) * mRat.toReal)
  have hCbound : 0 < Cbound := by dsimp only [Cbound]; positivity
  refine ⟨2 * Cbound, mul_pos (by norm_num) hCbound, ?_⟩
  run_tac liftM (recordBoundary "UNIFORM_CHART_BOUND")
  intro a ha f tail hSource hTarget hf hfi hMetric hForward push target hPush
    changeWeight pullSlot pullCoeff
  have hwMove :=
    OriginalASDSameActualEndTimeShiftRescalesTheNativeConnection.the_same_original_end_shift_rescales_the_actual_pulled_back_normalized_connection
      S hGeom reducible hRegular region readTime hRegion hTime e a ha f hForward
  have hcPos : 0 < changeWeight := hwMove.1
  have hcLe : changeWeight ≤ 1 := hwMove.2.1
  have hWShift (x : V) (hx : x ∈ Uhat) : S.weight (f (qMap x)) = changeWeight * w x :=
    (hwMove.2.2.1 (qMap x) (hqRegion x hx)).2.2.1
  refine ⟨hcPos,hcLe,hWShift,?_⟩
  have hFReg : MapsTo f (region e) (region e) :=
    fun q hq => (show f q ∈ tail from hTarget ▸ f.map_source (hSource.symm ▸ hq)).1
  have hMetric' : ∀ q ∈ f.source, ∀ v w : TangentSpace (𝓡 4) q, _ :=
    fun q hq v w => hMetric q (hSource ▸ hq) v w
  let route : V → P := push ∘ qLocal
  have hMP : MeasurePreserving route phys (μ.restrict target) := hPush.comp hqMP
  have hQMP : Measure.QuasiMeasurePreserving route phys μ :=
    ⟨hMP.measurable, (hMP.map_eq.le.trans Measure.restrict_le_self).absolutelyContinuous⟩
  have hr (x : V) (hx : x ∈ O) : route x = f (qMap x) := by
    change push (qLocal x) = _
    rw [show qLocal x = qMap x from Set.piecewise_eq_of_mem _ _ _ hx]
    exact Set.piecewise_eq_of_mem _ _ _ (hqRegion x (hOU hx))
  let shifted (T : Tensor) := originalActualAdjointTensorPullback E J e f T
  let θ (t : Bool) (T : Tensor) := chartRead t (shifted T)
  have hChartValue (T : Tensor) (x : V) (hx : x ∈ Uhat) :
      θ false T x = pullCoeff T x := by
    let z := coord x
    have hz := hTargetChart (hCoordU hx)
    have hvec (i : Dir) : mfderiv 𝓘(ℝ,V) (𝓡 4) qMap x (d i) =
        ∑ j, β i j z • nativeFrame g a₀ z j :=
      affineChart_direction g a₀ L.toContinuousLinearMap x i hz
    apply PiLp.ext
    intro l
    let i := l.1 0
    let v := oneSlotEval (shifted T (qMap x))
    let R := (trivializationAt ad (ASDAdjoint.Fiber E) a₀).continuousLinearMapAt ℝ (qMap x)
    have hc (j : Dir) :
        (read0 (shifted T) z).ofLp (slot j,l.2) =
          (b.repr (R (v (nativeFrame g a₀ z j)))).ofLp l.2 := by
      change (AdjointTensorChartReadout.localReadout E J g a₀ b (shifted T) z).ofLp
        (slot j,l.2) = _
      rw [AdjointTensorChartReadout.localReadout_full_value, PiLp.toLp_apply,
        OrthonormalBasis.repr_apply_apply, real_inner_comm]
      rfl
    have hsum (i' : Dir) :
        (∑ j : Dir, component false i' j (shifted T) x).ofLp l =
          if i = i' then ∑ j : Dir, β i' j z * (read0 (shifted T) z).ofLp (slot j,l.2) else 0 := by
      classical
      rw [slotSum]
      by_cases h : i = i'
      · simp only [component, moveSlot_apply, show l.1 0 = i' from h, ite_true,
          η, Bool.false_eq_true, ite_false, PiLp.smul_apply, smul_eq_mul, h] <;> rfl
      · simp only [component, moveSlot_apply, show l.1 0 ≠ i' from h, ite_false, Finset.sum_const_zero, h]
    change (∑ i' : Dir, ∑ j : Dir, component false i' j (shifted T) x).ofLp l = _
    rw [slotSum]
    have hSingle : (∑ i' : Dir, (∑ j : Dir, component false i' j (shifted T) x).ofLp l) =
        ∑ j : Dir, β i j z * (read0 (shifted T) z).ofLp (slot j,l.2) := by
      simp_rw [hsum]
      rw [Finset.sum_eq_single i]
      · rw [if_pos rfl]
      · intro j _ h
        exact if_neg (Ne.symm h)
      · simp
    rw [hSingle]
    change _ = (b.repr (R (v (mfderiv 𝓘(ℝ,V) (𝓡 4) qMap x (d i))))).ofLp l.2
    rw [hvec, map_sum, map_sum, map_sum, euclideanSum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, map_smul, map_smul, PiLp.smul_apply, smul_eq_mul, hc]
  have hWeightedValue (T : Tensor) (x : V) (hx : x ∈ O) :
      θ true T x = w x • θ false T x := by
    change (∑ i : Dir, ∑ j : Dir, component true i j (shifted T) x) =
      w x • (∑ i : Dir, ∑ j : Dir, component false i j (shifted T) x)
    simp only [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change moveSlot r i j ((ψ (coord x) * β i j (coord x)) • read0 (shifted T) (coord x)) =
      w x • moveSlot r i j (β i j (coord x) • read0 (shifted T) (coord x))
    rw [hψActual x hx, mul_smul, map_smul]
  let At (q : P) :=
    ContinuousMultilinearMap ℝ (fun _ : Fin 1 => TangentSpace (𝓡 4) q) (ASDAdjoint.Fiber E q)
  let nativeRead (q : P) : At q →ₗ[ℝ] Z :=
    CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1)
      ad g q ASDDomains.coefficientBasis
  have hInject (q : P) : Function.Injective (nativeRead q) := by
    intro T₁ T₂ he
    let bt : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q) :=
      (CFCMetricReadout.originalMetricONB g q).toBasis.map (PhysicalTangentMetric.PhysicalTangent.toNative g q)
    have hFrame (i : Fin 4) : bt i = CovariantSobolev.metricFrame g q i := by
      change PhysicalTangentMetric.PhysicalTangent.toNative g q (CFCMetricReadout.originalMetricONB g q i) = _
      rw [congrFun (CFCMetricReadout.originalMetricONB_full_value g q) i]
      exact (PhysicalTangentMetric.PhysicalTangent.toNative g q).apply_symm_apply _
    apply ContinuousMultilinearMap.toMultilinearMap_injective
    apply Module.Basis.ext_multilinear (fun _ : Fin 1 => bt)
    intro a
    apply (CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad q ASDDomains.coefficientBasis).injective
    apply PiLp.ext
    intro i
    have hi := congrArg (fun v : Z => v (a,i)) he
    change CovariantSobolev.metricFiberCoefficient ad ASDDomains.coefficientBasis q
        (T₁ (fun j => bt (a j))) i =
      CovariantSobolev.metricFiberCoefficient ad ASDDomains.coefficientBasis q
        (T₂ (fun j => bt (a j))) i
    simp only [hFrame]
    exact hi
  have hInv (q : P) : ∃ inv : Z →ₗ[ℝ] At q, inv.comp (nativeRead q) = LinearMap.id :=
    (nativeRead q).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (hInject q))
  choose inv hinv using hInv

  let col (z : V) : ASDAdjoint.Fiber E (f (qMap z)) →L[ℝ] ad :=
      ((trivializationAt ad (ASDAdjoint.Fiber E) a₀).continuousLinearMapAt ℝ (qMap z)).comp
        (((originalActualAdjointEndCoefficientLinear E e (qMap z)).inverse).comp
          (originalActualAdjointEndCoefficientLinear E e (f (qMap z))))
  let arg (z : V) (l : I) (_ : Fin 1) :=
    mfderiv (𝓡 4) (𝓡 4) f (qMap z) (mfderiv 𝓘(ℝ,V) (𝓡 4) qMap z (d (l.1 0)))
  let pullAt (z : V) : At (f (qMap z)) →ₗ[ℝ] Coeff :=
    { toFun := fun T => WithLp.toLp 2 (fun l : I => (b.repr (col z (T (arg z l)))).ofLp l.2)
      map_add' := by
        intro x y
        apply PiLp.ext
        intro l
        change (b.repr (col z ((x + y) (arg z l)))).ofLp l.2 = _
        simp only [_root_.add_apply, map_add]
        rfl
      map_smul' := by
        intro c x
        apply PiLp.ext
        intro l
        change (b.repr (col z ((c • x) (arg z l)))).ofLp l.2 = _
        simp only [_root_.smul_apply, map_smul]
        rfl }
  have hpull (z : V) (T : Tensor) : pullAt z (T (f (qMap z))) = pullCoeff T z := by
    apply PiLp.ext
    intro l
    change (b.repr (col z (T (f (qMap z)) (arg z l)))).ofLp l.2 =
      (b.repr ((trivializationAt ad (ASDAdjoint.Fiber E) a₀).continuousLinearMapAt ℝ
        (qMap z) (shifted T (qMap z) (fun _ : Fin 1 =>
          mfderiv 𝓘(ℝ,V) (𝓡 4) qMap z (d (l.1 0)))))).ofLp l.2
    rw [show shifted T = originalActualAdjointTensorPullback E J e f T from rfl,
      original_actual_adjoint_tensor_pullback_full_value]
    rfl
  let Change (z : V) : Z →L[ℝ] Coeff :=
    ((pullAt z).comp (inv (f (qMap z)))).toContinuousLinearMap
  have hChange (z : V) (_hz : z ∈ Uhat) (T : Tensor) :
      Change z (val T (f (qMap z))) = pullCoeff T z := by
    have he : inv (f (qMap z)) (nativeRead (f (qMap z)) (T (f (qMap z)))) = T (f (qMap z)) :=
      LinearMap.congr_fun (hinv (f (qMap z))) (T (f (qMap z)))
    change pullAt z (inv (f (qMap z)) (nativeRead (f (qMap z)) (T (f (qMap z))))) = _
    rw [he,hpull]
  refine ⟨Change, hChange, ?_⟩
  run_tac liftM (recordBoundary "CORE_COORDINATE_VALUE")
  have hLocalize (t : Bool) (T : Tensor) (hT : CovariantSobolev.SmoothTensor ad T)
      (x : V) (hx : x ∈ O) :
      ∃ (T₀ : Tensor) (hT₀ : CovariantSobolev.SmoothTensor ad T₀),
        chartRead t T₀ =ᶠ[𝓝 x] θ t T ∧
        ∀ j : ℕ, ‖actual T₀ j (qMap x)‖ = ‖actual T j (f (qMap x))‖ := by
    have hq := hqRegion x (hOU hx)
    obtain ⟨χ,_,hχsupport⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) (qMap x)).mem_iff.mp
      ((hRegionOpen e).mem_nhds hq)
    let T₀ : Tensor := fun q => χ q • shifted T q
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
    have hReadGerm : chartRead t T₀ =ᶠ[𝓝 x] θ t T := by
      filter_upwards [hComp] with y hy
      suffices ha : read0 T₀ (coord y) = read0 (shifted T) (coord y) by
        simp only [chartRead, Finset.sum_apply, component, θ, ha]
      have hRead := AdjointTensorChartReadout.localReadout_full_value E J (p := 1) g a₀ b
      change AdjointTensorChartReadout.localReadout E J g a₀ b T₀ (coord y) =
        AdjointTensorChartReadout.localReadout E J g a₀ b (shifted T) (coord y)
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
  have hθSmooth (t : Bool) (T : Tensor) (hT : CovariantSobolev.SmoothTensor ad T) :
      ContDiffOn ℝ ∞ (θ t T) O := by
    intro x hx
    obtain ⟨T₀,hT₀,hg,_⟩ := hLocalize t T hT x hx
    have h := hChartSmooth t T₀ hT₀
    exact ((h.contDiffAt (hO.mem_nhds hx)).congr_of_eventuallyEq hg.symm).contDiffWithinAt
  have hShiftWord (t : Bool) (w : List Dir) (hw : w.length ≤ k)
      (T : Tensor) (hT : CovariantSobolev.SmoothTensor ad T) (x : V) (hx : x ∈ O) :
      ‖jet w (θ t T) x‖ ≤ B₀ * ∑ j : Fin (k+1), ‖actual T j.val (route x)‖ := by
    obtain ⟨T₀,hT₀,hg,he⟩ := hLocalize t T hT x hx
    have h := hLocalBound t w hw T₀ hT₀ x hx
    rw [(jet_germ w hg).eq_of_nhds] at h
    rw [hr x hx]
    exact h.trans_eq (congrArg (B₀ * ·) (Finset.sum_congr rfl fun j _ => he j.val))
  run_tac liftM (recordBoundary "TRANSPORTED_CORE_ESTIMATE")
  intro X hX
  let embed : Core → Jet := ASDDomains.jetMap E J S.atlas g μ S.reference.val.val Dref 1 k
  let T (a : Core) : Tensor := a.val.val
  let Zslot (j : Fin (k+1)) :=
    CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 j.val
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

  have hCoreMemEnergy (t : Bool) (w : List Dir) (hw : w.length ≤ k) (c : Core) :
      ∃ hm : MemLp (jet w (θ t (T c))) 2 flat,
        ‖hm.toLp (jet w (θ t (T c)))‖ ^ 2 ≤ Cbound * energy (embed c) := by
    have hS := jet_smooth hO (hθSmooth t (T c) c.val.property.1) w
    have hm := hS.continuousOn.aestronglyMeasurable (μ := vol) hO.measurableSet
    have hBnd : ∀ᵐ z ∂flat, ‖jet w (θ t (T c)) z‖ ≤
        B₀ * ∑ j : Fin (k+1), ‖actual (T c) j.val (route z)‖ :=
      hAEFlat.mono fun z hz => hShiftWord t w hw (T c) c.val.property.1 z hz
    have hId : MeasurePreserving (id : V → V) flat flat := ⟨measurable_id, Measure.map_id⟩
    obtain ⟨hm,hb⟩ := transported_energy hId hMP.measurable hMP.map_eq.le mRat hRat hFlatLe
      B₀ hB₀.le (fun j : Fin (k+1) => actual (T c) j.val)
      (fun j => (c.val.property.2 j).mono_measure Measure.restrict_le_self) _ hm hBnd
    rw [hCoreEnergy] at hb
    exact ⟨hm, hb.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (hEnergyNonneg (embed c)))⟩
  let addCore : Core → Core → Core := nativeCoreAdd E J S.atlas g μ S.reference.val.val Dref 1 k
  let smulCore : ℝ → Core → Core := nativeCoreSmul E J S.atlas g μ S.reference.val.val Dref 1 k
  have addJet (a b : Core) : embed (addCore a b) = embed a + embed b :=
    nativeJetAdd E J S.atlas g μ S.reference.val.val Dref 1 k a b
  have smulJet (c : ℝ) (a : Core) : embed (smulCore c a) = c • embed a :=
    nativeJetSmul E J S.atlas g μ S.reference.val.val Dref 1 k c a

  have hAddθ (a b : Core) : EqOn (θ false (T (addCore a b))) (θ false (T a) + θ false (T b)) O := by
    intro x hx
    change θ false (T (addCore a b)) x = θ false (T a) x + θ false (T b) x
    rw [hChartValue _ x (hOU hx),hChartValue _ x (hOU hx),hChartValue _ x (hOU hx)]
    rw [← hChange x (hOU hx), ← hChange x (hOU hx), ← hChange x (hOU hx), ← map_add]
    congr 1
    exact (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1)
      ad g (f (qMap x)) ASDDomains.coefficientBasis).map_add _ _
  have hSmulθ (b : ℝ) (a : Core) : EqOn (θ false (T (smulCore b a))) (b • θ false (T a)) O := by
    intro x hx
    change θ false (T (smulCore b a)) x = b • θ false (T a) x
    rw [hChartValue _ x (hOU hx),hChartValue _ x (hOU hx)]
    rw [← hChange x (hOU hx), ← hChange x (hOU hx), ← map_smul]
    congr 1
    exact (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1)
      ad g (f (qMap x)) ASDDomains.coefficientBasis).map_smul b _
  have hAddAll (t : Bool) (a b : Core) :
      EqOn (θ t (T (addCore a b))) (θ t (T a) + θ t (T b)) O := by
    cases t
    · exact hAddθ a b
    · intro z hz
      change θ true (T (addCore a b)) z = θ true (T a) z + θ true (T b) z
      rw [hWeightedValue _ z hz, hWeightedValue _ z hz, hWeightedValue _ z hz,
        show θ false (T (addCore a b)) z = θ false (T a) z + θ false (T b) z from hAddθ a b hz,
        smul_add]
  have hSmulAll (t : Bool) (b : ℝ) (a : Core) :
      EqOn (θ t (T (smulCore b a))) (b • θ t (T a)) O := by
    cases t
    · exact hSmulθ b a
    · intro z hz
      change θ true (T (smulCore b a)) z = b • θ true (T a) z
      rw [hWeightedValue _ z hz, hWeightedValue _ z hz,
        show θ false (T (smulCore b a)) z = b • θ false (T a) z from hSmulθ b a hz, smul_comm]
  have hX' : (X : Set Jet) = closure (range embed) := hX
  have hZeroCore : (0 : Jet) ∈ range embed :=
    AdjointCoreSubspace.jetRange_zero E J S.atlas g μ S.reference.val.val Dref 1 k
  have hExtend (t : Bool) := extendJets hO k X embed hX' (θ t ∘ T)
    (fun a => hθSmooth t (T a) a.val.property.1) hZeroCore
    addCore smulCore addJet smulJet (hAddAll t) (hSmulAll t)
    energy hEnergyCont Cbound (Fintype.card (Fin (k+1)) : ℝ) hCbound.le (Nat.cast_nonneg _) hEnergyGlobal
    (hCoreMemEnergy t)
  obtain ⟨read,hCoreRead,hReadEst,hReadWeak⟩ := hExtend false
  obtain ⟨weighted,hCoreWeighted,hWeightedEst,hWeightedWeak⟩ := hExtend true
  clear hExtend
  run_tac liftM (recordBoundary "NATIVE_CLOSURE_EXTENDED")
  let nativeZero (x : X) : Lp Z 2 μ := x.val.ofLp 0
  have hCoreZero (a : Core) : (fun q : P => (embed a).ofLp 0 q) =ᵐ[μ] val (T a) := by
    refine (hCoreSlot a 0).trans (Eventually.of_forall fun q => ?_)
    change actual (T a) 0 q = val (T a) q
    rw [← hActual (T a) a.val.property.1 0 q, AdjointHigherCovariantJets.smoothJetTensor_zero]
    rfl
  have hCoreSame (a : Core) (x : X) (hx : x.val = embed a) :
      (fun z : V => read [] x z) =ᵐ[phys] fun z => Change z (nativeZero x (route z)) := by
    have hl := hPhysAC.ae_le (hCoreRead a x hx [] (Nat.zero_le _))
    have hn : (fun q : P => nativeZero x q) =ᵐ[μ] val (T a) := by
      change (fun q : P => x.val.ofLp 0 q) =ᵐ[μ] val (T a)
      rw [hx]
      exact hCoreZero a
    filter_upwards [hl,hQMP.ae hn,hAEPhys] with z hl hn hz
    change read [] x z = θ false (T a) z at hl
    rw [hl,hn,hr z hz,hChartValue _ z (hOU hz),hChange z (hOU hz)]
  have hNativeContinuous : Continuous nativeZero :=
    (PiLp.continuous_apply 2 (fun j : Fin (k+1) => Lp (Zslot j) 2 μ) 0).comp continuous_subtype_val
  have hIdQMP : Measure.QuasiMeasurePreserving (id : V → V) phys flat := by
    refine ⟨measurable_id,?_⟩
    rw [Measure.map_id]
    exact hPhysAC
  have hReadZero (x : X) : (fun z : V => read [] x z) =ᵐ[phys]
      fun z => Change z (nativeZero x (f (qMap z))) := by
    obtain ⟨a,xs,he,hxs⟩ := denseCore embed X hX' x
    have hz := ae_eq_from_two_lp_limits hIdQMP hQMP (fun v : Coeff => v) (fun z v => Change z v)
      continuous_id (fun z => (Change z).continuous)
      (((read []).continuous.tendsto x).comp hxs) ((hNativeContinuous.tendsto x).comp hxs)
      (fun n => hCoreSame (a n) (xs n) (he n))
    filter_upwards [hz,hAEPhys] with z he hz
    simpa only [id_eq,hr z hz] using he
  have hWeightedZero (x : X) : (fun z : V => weighted [] x z) =ᵐ[phys]
      fun z => w z • read [] x z := by
    obtain ⟨a,xs,he,hxs⟩ := denseCore embed X hX' x
    apply ae_eq_from_two_lp_limits hIdQMP hIdQMP (fun v : Coeff => v)
      (fun z v => w z • v) continuous_id (fun z => continuous_const_smul (w z)) 
      (((weighted []).continuous.tendsto x).comp hxs) (((read []).continuous.tendsto x).comp hxs)
    intro n
    filter_upwards [hAEPhys, hPhysAC.ae_le (hCoreRead (a n) (xs n) (he n) [] (Nat.zero_le _)),
      hPhysAC.ae_le (hCoreWeighted (a n) (xs n) (he n) [] (Nat.zero_le _))]
      with z hz hr hw
    exact hw.trans ((hWeightedValue _ z hz).trans (congrArg (w z • ·) hr.symm))
  have hSlices :=
    OriginalASDFixedTensorCoordinateSlicesPreserveTheSameOrderedWeakJets.the_actual_tensor_coordinate_slices_preserve_ordered_weak_jets_and_local_l2_energy r
  let takeAll := Classical.choose hSlices
  have hTakeAll := Classical.choose_spec hSlices
  let take (i : Dir) : Coeff →L[ℝ] F := takeAll 1 (slot i)
  have hTake (i : Dir) (v : Coeff) (j : Fin r) :
      (take i v).ofLp j = v.ofLp (slot i,j) := hTakeAll.1 1 (slot i) v j
  have hSlice (i : Dir) (x : X) := hTakeAll.2.2 1 (slot i) O k
    (fun word => weighted word x)
    (fun word j hw v hv => hWeightedWeak x word j hw v hv.1 hv.2.1 hv.2.2)
  let slice (i : Dir) (word : List Dir) : X →L[ℝ] Lp F 2 flat :=
    (take i).compLpL 2 flat |>.comp (weighted word)
  let physical (i : Dir) (word : List Dir) : X →L[ℝ] Lp F 2 flat :=
    changeWeight • slice i word
  have hSliceFn (i : Dir) (word : List Dir) (x : X) :
      (fun z : V => slice i word x z) =ᵐ[flat] fun z => take i (weighted word x z) :=
    (hSlice i x).2.1 word
  have hPhysicalFn (i : Dir) (word : List Dir) (x : X) :
      (fun z : V => physical i word x z) =ᵐ[flat]
        fun z => changeWeight • take i (weighted word x z) := by
    exact (Lp.coeFn_smul _ (slice i word x)).trans ((hSliceFn i word x).const_smul _)
  have hEstimate (i : Dir) (word : List Dir) (hw : word.length ≤ k) (x : X) :
      ‖read word x‖ ^ 2 + ‖physical i word x‖ ^ 2 ≤ (2 * Cbound) * energy x.val := by
    have hn : ‖physical i word x‖ ≤ ‖weighted word x‖ := by
      change ‖changeWeight • slice i word x‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcPos]
      exact (mul_le_mul_of_nonneg_right hcLe (norm_nonneg _)).trans
        (by rw [one_mul]; exact (hSlice i x).2.2.1 word)
    have hn₂ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hn
    calc
      _ ≤ Cbound * energy x.val + Cbound * energy x.val :=
        add_le_add (hReadEst word hw x) (hn₂.trans (hWeightedEst word hw x))
      _ = _ := by ring
  have hPhysicalWeak (i : Dir) (x : X) : W F O k (fun word => physical i word x) := by
    intro word j hw v hv hc hs
    have pair (word : List Dir) (ψ : V → F) :
        (∫ z, inner ℝ (physical i word x z) (ψ z) ∂flat) =
          changeWeight * (∫ z, inner ℝ (slice i word x z) (ψ z) ∂flat) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul changeWeight (slice i word x)] with z hz
      rw [show physical i word x z = changeWeight • slice i word x z from hz,
        real_inner_smul_left]
    have hWeakSlice :
        (∫ z : V, inner ℝ (slice i (j :: word) x z) (v z) ∂flat) =
          -(∫ z : V, inner ℝ (slice i word x z) (fderiv ℝ v z (d j)) ∂flat) :=
      (hSlice i x).1 word j hw v ⟨hv,hc,hs⟩
    rw [pair,pair,hWeakSlice,mul_neg]
  have hPhysicalZero (x : X) (i : Dir) :
      (fun z : V => physical i [] x z) =ᵐ[phys]
        fun z => (changeWeight * w z) • take i (read [] x z) := by
    filter_upwards [hPhysAC.ae_le (hPhysicalFn i [] x),hWeightedZero x] with z hz hwz
    rw [hz,hwz,map_smul,smul_smul]
  have hTakePull (i : Dir) (T : Tensor) (z : V) :
      take i (pullCoeff T z) = pullSlot T i z := by
    apply PiLp.ext
    intro j
    rw [hTake]
  have hSmoothPhysical (i : Dir) (T : Tensor) (hT : CovariantSobolev.SmoothTensor ad T) :
      ContDiffOn ℝ ∞ (fun z => (changeWeight * w z) • pullSlot T i z) O := by
    have hS : ContDiffOn ℝ ∞ (fun z => changeWeight • take i (θ true T z)) O :=
      ContDiffOn.const_smul changeWeight
        ((take i).contDiff.comp_contDiffOn (hθSmooth true T hT))
    exact hS.congr (fun z hz => by
      change (changeWeight * w z) • pullSlot T i z = changeWeight • take i (θ true T z)
      rw [hWeightedValue _ z hz,hChartValue _ z (hOU hz),map_smul,hTakePull,smul_smul])
  have hPhysicalCore (a : Core) (x : X) (hx : x.val = embed a) (i : Dir)
      (word : List Dir) (hw : word.length ≤ k) :
      (fun z : V => physical i word x z) =ᵐ[flat]
        jet word (fun z => (changeWeight * w z) • pullSlot (T a) i z) := by
    have hS := hθSmooth true (T a) a.val.property.1
    have hS' := (take i).contDiff.comp_contDiffOn hS
    have he : EqOn (changeWeight • (take i ∘ θ true (T a)))
        (fun z => (changeWeight * w z) • pullSlot (T a) i z) O := by
      intro z hz
      change changeWeight • take i (θ true (T a) z) = _
      rw [hWeightedValue _ z hz,hChartValue _ z (hOU hz),map_smul,hTakePull,smul_smul]
    filter_upwards [hPhysicalFn i word x, hCoreWeighted a x hx word hw, hAEFlat] with z hz hs ho
    change weighted word x z = jet word (θ true (T a)) z at hs
    have hClm : jet word (take i ∘ θ true (T a)) z =
        take i (jet word (θ true (T a)) z) :=
      jet_clm hO (take i) hS word ho
    have hScale : jet word (changeWeight • (take i ∘ θ true (T a))) z =
        changeWeight • jet word (take i ∘ θ true (T a)) z :=
      jet_smul hO hS' changeWeight word ho
    rw [hz,hs,← hClm,← hScale,jet_eqOn hO he word ho]
  run_tac liftM (recordBoundary "PHYSICAL_SLICES")
  refine ⟨read,physical,take,hTake,hReadZero,hEstimate,fun x => ⟨hReadWeak x,fun i => hPhysicalWeak i x⟩,
    hPhysicalZero,?_,?_⟩
  · intro a x hx
    have hCoreEq : EqOn (θ false (T a)) (pullCoeff (T a)) O :=
      fun z hz => hChartValue _ z (hOU hz)
    refine ⟨(hθSmooth false (T a) a.val.property.1).congr
      (fun z hz => (hCoreEq hz).symm), fun i => hSmoothPhysical i _ a.val.property.1, ?_⟩
    intro word hw
    exact ⟨(hCoreRead a x hx word hw).trans (hAEFlat.mono (jet_eqOn hO hCoreEq word)),
      fun i => hPhysicalCore a x hx i word hw⟩
  · intro x A hA i
    filter_upwards [hPhysicalZero x i,hReadZero x,hQMP.ae (p := fun q => val A q =
      S.weight q • nativeZero x q) hA,hAEPhys] with z hz hrz hAz hzo
    rw [hr z hzo] at hAz
    rw [hz,hrz,← hWShift z (hOU hzo),← map_smul,← map_smul,← hAz,
      hChange z (hOU hzo),hTakePull]

run_cmd recordBoundary "THEOREM_COMPLETE"


end KnotHolonomy.ProofExecution20261113.OriginalASDTransportedConnectionHasItsFourPhysicalOrdinaryAnchorJetArrays
