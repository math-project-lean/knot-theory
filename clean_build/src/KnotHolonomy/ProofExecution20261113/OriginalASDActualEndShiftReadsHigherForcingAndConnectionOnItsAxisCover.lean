import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndShiftPreservesEveryCompletedNativeScalarJetNorm
import KnotHolonomy.ProofExecution20261113.OriginalASDCompletedNativeTensorsHaveTheirActualFiniteFullCoverWeakCoordinateJets
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredWeakFirstJetsExtendAcrossTheActualDeletedAxis
import KnotHolonomy.ProofExecution20261113.OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure
import KnotHolonomy.ProofExecution20261113.OriginalASDOffAxisCoverReadsTheSameNativeVolumeAndAllCompactL2Values
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceWeakPairMovesToTheSameEndChart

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualEndShiftReadsHigherForcingAndConnectionOnItsAxisCover

universe u


open scoped InnerProductSpace
set_option linter.style.haveILetI false
private def recordBoundary (label : String) : IO Unit := do
  let path ← IO.Process.getCurrentDir
  let dest := if path.fileName == some "s" then ".lake/build/log_79568a33eb0c_AGY69_BOUNDARIES.log" else "AGY69_BOUNDARIES.log"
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

private theorem jet_comp {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (L : F →L[ℝ] H)
    {U : Set E4} (hU : IsOpen U) {f : E4 → F} (hf : ContDiffOn ℝ ∞ f U) (w : List Dir) :
    EqOn (jet w (L ∘ f)) (L ∘ jet w f) U := by
  induction w with
  | nil => exact fun _ _ => rfl
  | cons i w ih =>
    apply (d1_eqOn hU ih i).trans
    intro x hx
    have hd := ((jet_smooth hU hf w).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    change fderiv ℝ (L ∘ jet w f) x (direction i) = _
    rw [fderiv_comp x L.differentiableAt hd, L.fderiv]
    rfl


private def wordDirs (w : List Dir) (j : ℕ) : E4 :=
  direction ((w.reverse[j]?).getD 0)

private theorem fixed_iterate_prefix (p : ℕ) (f : E4 → OriginalCoverTensorSpace p)
    (a b : ℕ → E4) (n : ℕ) (h : ∀ j < n, a j = b j) :
    originalFixedDirectionalIterate (OriginalCoverJetSpace p) E4 a f n =
      originalFixedDirectionalIterate (OriginalCoverJetSpace p) E4 b f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [originalFixedDirectionalIterate]
    rw [ih (fun j hj => h j (hj.trans (Nat.lt_succ_self _))), h n (Nat.lt_succ_self n)]

private theorem fixed_iterate_word (p : ℕ) (f : E4 → OriginalCoverTensorSpace p) (w : List Dir) :
    originalFixedDirectionalIterate (OriginalCoverJetSpace p) E4 (wordDirs w) f w.length = jet w f := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change (fun x => fderiv ℝ
      (originalFixedDirectionalIterate (OriginalCoverJetSpace p) E4 (wordDirs (i::w)) f w.length)
      x (wordDirs (i::w) w.length)) = _
    have hA : ∀ j < w.length, wordDirs (i::w) j = wordDirs w j := by
      intro j hj
      unfold wordDirs
      rw [List.reverse_cons, List.getElem?_append_left (by simpa using hj)]
    have hB : wordDirs (i::w) w.length = direction i := by
      unfold wordDirs
      rw [List.reverse_cons, List.getElem?_append_right (by simp)]
      simp
    rw [fixed_iterate_prefix p f _ _ w.length hA, ih, hB]
    rfl


private abbrev ChartValue (p : ℕ) :=
  EuclideanSpace ℝ (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) p)

private def coverRead (p : ℕ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ ASDAdjoint.AdjointModel)) ℝ ASDAdjoint.AdjointModel) :
    OriginalCoverTensorSpace p →L[ℝ] ChartValue p := by
  let I := TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) p
  let coordinate : OriginalCoverTensorSpace p →L[ℝ] (I → ℝ) :=
    ContinuousLinearMap.pi fun a : I =>
      (PiLp.proj 2 (fun _ : Fin (Module.finrank ℝ ASDAdjoint.AdjointModel) => ℝ) a.2).comp
        (b.repr.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin p => E4) ASDAdjoint.AdjointModel
            (fun j => direction (a.1 j))))
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).symm.toContinuousLinearMap.comp coordinate

private theorem coverRead_value (p : ℕ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ ASDAdjoint.AdjointModel)) ℝ ASDAdjoint.AdjointModel)
    (f : OriginalCoverTensorSpace p) :
    coverRead p b f = (WithLp.toLp 2 (fun a => b.repr (f (fun j => direction (a.1 j))) a.2)
      : ChartValue p) :=
  rfl

private theorem coverRead_bound (p : ℕ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ ASDAdjoint.AdjointModel)) ℝ ASDAdjoint.AdjointModel) :
    ∃ C > (0 : ℝ), ∀ f : OriginalCoverTensorSpace p, ‖coverRead p b f‖ ≤ C * ‖f‖ := by
  let I := TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) p
  refine ⟨(Fintype.card I : ℝ) + 1,by positivity,?_⟩
  intro f
  let a : EuclideanSpace ℝ I := coverRead p b f
  have hSlot (i : I) : ‖a i‖ ≤ ‖f‖ := by
    let v : Fin p → E4 := fun j => direction (i.1 j)
    change ‖b.repr (f v) i.2‖ ≤ ‖f‖
    have hv (j : Fin p) : ‖v j‖ = 1 := by
      change ‖(PiLp.single 2 (β := fun _ : Dir => ℝ) (i.1 j) 1 : E4)‖ = 1
      simp only [PiLp.norm_single,norm_one]
    calc
      _ ≤ ‖b.repr (f v)‖ := PiLp.norm_apply_le _ _
      _ = ‖f v‖ := b.repr.norm_map _
      _ ≤ ‖f‖ := by simpa only [hv,Finset.prod_const_one,mul_one] using f.le_opNorm v
  have ha : (∑ i : I, a i • EuclideanSpace.single i (1 : ℝ)) = a := by
    simpa only [EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun I ℝ).sum_repr a
  calc
    ‖coverRead p b f‖ = ‖∑ i : I, a i • EuclideanSpace.single i (1 : ℝ)‖ :=
      congrArg norm ha.symm
    _ ≤ ∑ i : I, ‖a i • EuclideanSpace.single i (1 : ℝ)‖ := norm_sum_le _ _
    _ = ∑ i : I, ‖a i‖ := by
      simp only [norm_smul,EuclideanSpace.single,PiLp.norm_single,norm_one,mul_one]
    _ ≤ ∑ _ : I, ‖f‖ := Finset.sum_le_sum (fun i _ => hSlot i)
    _ = (Fintype.card I : ℝ) * ‖f‖ := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (ContinuousMultilinearMap.opNorm_nonneg f)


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


private theorem density_upper {W : Set E4} (hW : IsOpen W) (hCompact : IsCompact (closure W))
    (ρ : E4 → ℝ) (hρ : Continuous ρ) :
    ∃ M : ENNReal, M ≠ ⊤ ∧
      ((volume : Measure E4).restrict W).withDensity (fun x => ENNReal.ofReal (ρ x)) ≤
        M • (volume : Measure E4).restrict W := by
  obtain ⟨B,hB⟩ := hCompact.exists_bound_of_continuousOn hρ.continuousOn
  let M := ENNReal.ofReal B
  have hD : (fun x => ENNReal.ofReal (ρ x)) ≤ᵐ[(volume : Measure E4).restrict W] (fun _ => M) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E4)) hW.measurableSet] with x hx
    exact ENNReal.ofReal_le_ofReal ((le_abs_self (ρ x)).trans (hB x (subset_closure hx)))
  exact ⟨M,ENNReal.ofReal_ne_top,(withDensity_mono hD).trans (withDensity_const M).le⟩

private theorem shorter_norm_sum {m k : ℕ} (h : m ≤ k) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    (∑ j : Fin (m+1), f j.val) ≤ ∑ j : Fin (k+1), f j.val := by
  rw [Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ h)) (fun j _ _ => hf j)

private theorem domOff_map {A W : Set E4} (hA : MeasurableSet A) (hW : MeasurableSet W)
    (hWoff : ∀ᵐ x ∂((volume : Measure E4).restrict W), x ∈ A)
    (ρ : E4 → ℝ) :
    let inc : A → E4 := Subtype.val
    let flat := (volume : Measure E4).restrict W
    let flatOff := flat.comap inc
    let physOff := (((volume : Measure E4).comap inc).withDensity
      (fun z => ENNReal.ofReal (ρ z.val))).restrict (inc ⁻¹' W)
    MeasurePreserving inc flatOff flat ∧ Measure.QuasiMeasurePreserving inc physOff flat := by
  intro inc flat flatOff physOff
  have hI := MeasurableEmbedding.subtype_coe hA
  have hm : MeasurePreserving inc flatOff flat := by
    refine ⟨hI.measurable,?_⟩
    change Measure.map inc (Measure.comap inc flat) = flat
    rw [map_comap_subtype_coe hA, Measure.restrict_eq_self_of_ae_mem hWoff]
  have hAC : physOff ≪ flatOff := by
    change (((volume : Measure E4).comap inc).withDensity
      (fun z => ENNReal.ofReal (ρ z.val))).restrict (inc ⁻¹' W) ≪ flatOff
    rw [restrict_withDensity (hW.preimage hI.measurable), ← hI.comap_restrict]
    exact withDensity_absolutelyContinuous _ _
  exact ⟨hm,hm.quasiMeasurePreserving.mono_left hAC⟩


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

private theorem aeOnQ {F : Type*} {Q U : Set E4} (hQ : MeasurableSet Q) (hQU : Q ⊆ U)
    {f g : E4 → F} (hfg : EqOn f g U) :
    f =ᵐ[(volume : Measure E4).restrict Q] g :=
  (ae_restrict_mem (μ := (volume : Measure E4)) hQ).mono (fun _ hz => hfg (hQU hz))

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


private theorem map_restrict_le_of_mapsTo
    {A P : Type*} [MeasurableSpace A] [MeasurableSpace P]
    {m : Measure A} {μ : Measure P} {f : A → P}
    (hf : MeasurePreserving f m μ) {U : Set A} {V : Set P}
    (hV : MeasurableSet V) (hUV : MapsTo f U V) :
    Measure.map f (m.restrict U) ≤ μ.restrict V := by
  have h := hf.restrict_preimage hV
  rw [← h.map_eq]
  exact Measure.map_mono (Measure.restrict_mono_set _ hUV) hf.measurable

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

private theorem extend_axis_word {F : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {W : Set E4} (hW : IsOpen W)
    (f : Lp F 2 ((volume : Measure E4).restrict W))
    (d : Dir → Lp F 2 ((volume : Measure E4).restrict W))
    (haway : ∀ (i : Dir) (v : E4 → F), ContDiff ℝ ∞ v → HasCompactSupport v →
      tsupport v ⊆ W \ {x | ASDGeometry.normalProjection x = 0} →
      (∫ y in W, inner ℝ (d i y) (v y)) = -(∫ y in W, inner ℝ (f y) (d1 i v y)))
    (i : Dir) (v : E4 → F) (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) (hs : tsupport v ⊆ W) :
    (∫ y in W, inner ℝ (d i y) (v y)) = -(∫ y in W, inner ℝ (f y) (d1 i v y)) := by
  have hAxis :=
    OriginalASDMeasuredWeakFirstJetsExtendAcrossTheActualDeletedAxis.the_actual_deleted_axis_does_not_change_the_measured_weak_first_chart_jets.{0}
  exact ((hAxis.2 F W hW).2 f (fun j => d j) (Lp.memLp f) (fun j => Lp.memLp (d j))
    (fun j ψ hψ => haway j ψ hψ.1 hψ.2.1 hψ.2.2) i v ⟨hv,hc,hs⟩).2.2


run_cmd Lean.logInfo "AGY69:ANALYTIC_HELPERS_DONE"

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
theorem the_actual_end_shift_reads_the_same_higher_forcing_and_connection_in_the_fixed_axis_chart :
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
      0 < ν →
      let V := Model 4;
      let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
      let vol := (volume : Measure V);
      let AX : Set V := {x | ASDGeometry.normalProjection x = 0};
      ∀ (e : Bool) (s : Completion.Surface disk) (q₀ : P),
        let C := S.atlas.charts s;
        let U := ASDGeometry.uniformizingSource G ν C.chart;
        let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
        let pc := fun z : Off => ASDAdjoint.coverPoint ν C.chart z;
        let ec := originalComplementAdaptedChart G C.chart q₀;
        let ρ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s);
        ∀ (O : Set P) (W : Set V), IsOpen O → O ⊆ region e ∩ ec.target →
          IsOpen W → IsCompact (closure W) → closure W ⊆ U →
          (∀ z : Off, z.val ∈ closure W → pc z ∈ O) →
          ∀ (p k : ℕ), (p = 0 ∧ k = S.order - 1) ∨ (p = 1 ∧ k = S.order) →
          let TensorP := ASDAdjoint.CovariantTensor E p;
          let Core := ASDDomains.OrbifoldCore E J S.atlas g μ S.reference.val.val Dref p k;
          let Jet := ASDDomains.JetSpace μ p k;
          let Native := ASDDomains.SobolevJetSet E J S.atlas g μ S.reference.val.val Dref p k;
          let Zp0 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p 0;
          let Idx := TensorHSReadout.Index 4 (Module.finrank ℝ ad) p;
          let F := EuclideanSpace ℝ Idx;
          let b := stdOrthonormalBasis ℝ ad;
          let flat := vol.restrict W;
          let phys := flat.withDensity (fun z => ENNReal.ofReal (ρ z));
          let mZ := ((vol.comap (Subtype.val : Off → V)).withDensity
            (fun z => ENNReal.ofReal (ρ z.val))).restrict (Subtype.val ⁻¹' W);
          let δ := fun (i : Fin 4) (v : V → F) (x : V) => fderiv ℝ v x (dir i);
          let iter := fun (word : List (Fin 4)) (v : V → F) => word.foldr δ v;
          let Test := fun (B : Set V) (v : V → F) =>
            ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ B;
          let nativeCoeff := fun (T : TensorP) (q : P) =>
            (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := p)
              ad g q ASDDomains.coefficientBasis (T q) : Zp0);
          ∃ D > (0 : ℝ),
            ∀ (a : ℝ) (ha : 0 ≤ a) (f : OpenPartialHomeomorph P P),
              let tail := {q : P | q ∈ region e ∧ 1 + a < readTime e q};
              f.source = region e → f.target = tail →
              ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
              ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target →
              (∀ q ∈ region e, ∀ v v' : TangentSpace (𝓡 4) q,
                g.tensor q v v' = g.tensor (f q)
                  (mfderiv (𝓡 4) (𝓡 4) f q v) (mfderiv (𝓡 4) (𝓡 4) f q v')) →
              (∀ (y : UnitS3 × Completion.PositiveTime) (ht : 1 < y.2.val)
                (hy : endMap e y ∉ Set.range (Completion.surfaceMap disk)),
                f (ASDGeometry.endPoint G e y hy) =
                  ASDGeometry.endPoint G e (originalCylinderTimeShift a ha y)
                    (original_actual_end_time_shift_preserves_complement G e y hy a ha)) →
              let push : P → P := by classical exact (region e).piecewise f id;
              let target := {q : P | q ∈ tail ∧ f.symm q ∈ O};
              MeasurePreserving push (μ.restrict O) (μ.restrict target) →
              let pullCoeff := fun (T : TensorP) (z : Off) =>
                (WithLp.toLp 2 (fun i : Idx => b.repr (C.fiberIsometry z
                  (originalActualAdjointTensorPullback E J e f T (pc z)
                    (fun j => ASDAdjoint.coverTangent ν C.chart z (dir (i.1 j))))) i.2) : F);
              ∃ Change : Off → Zp0 →L[ℝ] F,
                (∀ z : Off, z.val ∈ W → ∀ T : TensorP,
                  Change z (nativeCoeff T (f (pc z))) = pullCoeff T z) ∧
                ∀ (X : Submodule ℝ Jet), (X : Set Jet) = Native →
                  ∃ read : List (Fin 4) → X →L[ℝ] Lp F 2 flat,
                    (∀ x : X, (fun z : Off => read [] x z.val) =ᵐ[mZ]
                      fun z => Change z (x.val.ofLp 0 (f (pc z)))) ∧
                    (∀ word, word.length ≤ k → ∀ x : X, ‖read word x‖ ^ 2 ≤
                      D * ∑ j : Fin (k+1), (∫ q in target, ‖x.val.ofLp j q‖ ^ 2 ∂μ)) ∧
                    (∀ (T : Core) (x : X),
                      x.val = ASDDomains.jetMap E J S.atlas g μ S.reference.val.val Dref p k T →
                      ∃ θ : V → F, ContDiffOn ℝ ∞ θ (W \ AX) ∧
                        (∀ z : Off, z.val ∈ W → θ z.val = pullCoeff T.val.val z) ∧
                        ∀ word, word.length ≤ k →
                          (fun z : V => read word x z) =ᵐ[flat] iter word θ) ∧
                    (∀ (x : X) (word : List (Fin 4)) (i : Fin 4), word.length < k →
                      ∀ v : V → F, Test W v →
                        (∫ z : V, inner ℝ (read (i :: word) x z) (v z) ∂flat) =
                          -(∫ z : V, inner ℝ (read word x z) (δ i v z) ∂flat)) ∧
                    ∀ x : X, ∀ word, word.length ≤ k →
                      ∃ v : Lp F 2 phys, (fun z : V => v z) =ᵐ[phys] fun z => read word x z
:= by

  classical
  intro K disk ν omega S G P
  letI := G.ambientT2
  letI := G.ambientSecondCountable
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
  intro E J g Dref μ ad endMap hGeom reducible hWeight
    Adj AdjV Tan AdjMap TanMap preferredAdj fixedAdj preferredTan fixedTan hFrames
    region readTime hRegionOpen hRegion hTime Z H I Tensor val hν V dir vol AX
    e s q₀ C U Off pc ec ρ O W hO hOsub hW hCompact hWU hpc
    p k hpk TensorP Core Jet Native Zp0 Idx F b flat phys mZ δ iter Test nativeCoeff
  let Q := closure W
  have hWS : W ⊆ U := subset_closure.trans hWU
  have hU : IsOpen U := C.uniformizing_open
  have hOff : IsOpen Off := C.offAxis_open
  have hA : (Off : Set V) = U \ AX := original_off_axis_source_eq ν C.chart
  let Woff := W \ AX
  have hWo : Woff = W ∩ Off := by
    rw [hA]
    ext y
    constructor
    · exact fun h => ⟨h.1, hWS h.1, h.2⟩
    · exact fun h => ⟨h.1, h.2.2⟩
  have hWoff : IsOpen Woff := hWo ▸ hW.inter hOff
  have hWmem (z : Off) (hz : z.val ∈ W) : z.val ∈ Woff := hWo.symm ▸ ⟨hz,z.property⟩
  let inc : Off → V := Subtype.val
  let flatOff := flat.comap inc
  have hEmb : MeasurableEmbedding inc := MeasurableEmbedding.subtype_coe hOff.measurableSet
  have hFlatOff : ∀ᵐ x ∂flat, x ∈ Off := by
    filter_upwards [ae_restrict_mem (μ := vol) hW.measurableSet,
      ae_restrict_of_ae (μ := vol) (s := W) original_normal_axis_ae_nonzero] with x hx hnx
    rw [hA]
    exact ⟨hWS hx,hnx⟩
  obtain ⟨hIncFlat,hIncQMP⟩ := domOff_map hOff.measurableSet hW.measurableSet hFlatOff ρ
  have hρ : Continuous ρ :=
    (OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure.the_same_original_cone_density_controls_full_cover_and_punctured_tests
      ν hν (S.metricData.surfaceMetrics s)).1.continuous
  obtain ⟨bρ,hbρ,hPhysLe⟩ := density_upper hW hCompact ρ hρ
  have hρPos (x : V) : 0 < ρ x := original_cone_volume_density_pos hν _ x
  have hmin : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Q, c ≤ ρ x := by
    by_cases hQ : Q.Nonempty
    · obtain ⟨q,hq,hqmin⟩ := hCompact.exists_isMinOn hQ hρ.continuousOn
      exact ⟨ρ q,hρPos q,hqmin⟩
    · exact ⟨1,zero_lt_one,fun x hx => False.elim (hQ ⟨x,hx⟩)⟩
  obtain ⟨c,hc,hLower⟩ := hmin
  let mRat : ENNReal := (ENNReal.ofReal c)⁻¹
  have hRat : mRat ≠ ⊤ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hc).ne'
  have hFlatLe : flat ≤ mRat • phys :=
    compact_density_comparison hW.measurableSet ρ hρ.measurable c hc
      (fun x hx => hLower x (subset_closure hx))
  have hZeq : mZ = flatOff.withDensity (fun z => ENNReal.ofReal (ρ z.val)) := by
    change ((vol.comap inc).withDensity _).restrict (inc ⁻¹' W) = _
    rw [restrict_withDensity (hW.measurableSet.preimage hEmb.measurable),← hEmb.comap_restrict]
  have hPhysMP : MeasurePreserving inc mZ phys := by
    refine ⟨hEmb.measurable,?_⟩
    ext t ht
    rw [hEmb.map_apply mZ t, hZeq, withDensity_apply _ (ht.preimage hEmb.measurable),
      show phys = flat.withDensity (fun x => ENNReal.ofReal (ρ x)) from rfl, withDensity_apply _ ht]
    exact hIncFlat.setLIntegral_comp_preimage ht hρ.measurable.ennreal_ofReal
  have hFlatOffLe : flatOff ≤ mRat • mZ := by
    have hs : phys.comap inc = mZ := by rw [← hPhysMP.map_eq, hEmb.comap_map]
    rw [← hs, ← Measure.comap_smul]
    apply Measure.le_iff.mpr
    intro t ht
    rw [show flatOff = flat.comap inc from rfl, hEmb.comap_apply flat t, hEmb.comap_apply (mRat • phys) t]
    exact hFlatLe _
  have hWz : ∀ᵐ z ∂mZ, z.val ∈ W := ae_restrict_mem (hW.measurableSet.preimage hEmb.measurable)
  have hWzFlat : ∀ᵐ z ∂flatOff, z.val ∈ W :=
    hIncFlat.quasiMeasurePreserving.ae (ae_restrict_mem hW.measurableSet)
  let cone (CC : ASDGeometry.AdaptedNormalChart G) : Prop :=
    let ZCC := ASDAdjoint.OffAxisSource (G := G) ν CC
    let ι : ZCC → V := Subtype.val
    MeasurePreserving (ASDAdjoint.coverPoint ν CC)
      ((vol.comap ι).withDensity (fun z => ENNReal.ofReal (ρ z.val)))
      (μ.restrict (originalComplementAdaptedChart G CC q₀).target)
  have hConeN : cone (S.metricData.normalCharts s) :=
    (OriginalASDOffAxisCoverReadsTheSameNativeVolumeAndAllCompactL2Values.actual_singular_chart_preserves_physical_volume_and_reads_compact_ordinary_L2.{u,0}
      S hGeom s q₀).2.1
  have hCone : cone C.chart := (hGeom.atlasReduction.1 s).symm ▸ hConeN
  have hPC : Measure.map pc mZ ≤ μ.restrict O := by
    have hh := map_restrict_le_of_mapsTo hCone hO.measurableSet (fun z hz => hpc z (subset_closure hz))
    refine hh.trans ?_
    rw [Measure.restrict_restrict_of_subset (hOsub.trans inter_subset_right)]

  -- Choose every coefficient bound on the fixed chart before choosing a translation.
  obtain ⟨B,gc,hB,hMetricCover,hFamily⟩ :=
    same_original_raw_supplies_all_native_cover_tensor_jet_families_off_axis S hGeom s
  let Γ := originalCoverChristoffelLinear gc
  have hΓ : ContDiffOn ℝ ∞ Γ U := (original_cover_christoffel_linear_smooth gc).contDiffOn
  let L := coverRead p b
  obtain ⟨Lbound,hLb,hL⟩ := coverRead_bound p b
  let Lift (T : TensorP) := originalActualOffAxisCoverTensor E J C p T
  let actual (T : TensorP) (j : ℕ) :=
    CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis (fun _ => 1) T j
  have hActual (T : TensorP) (hT : CovariantSobolev.SmoothTensor ad T) (j : ℕ) (q : P) :
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
        ad g q ASDDomains.coefficientBasis
          (AdjointHigherCovariantJets.smoothJetTensor E J g S.reference.val.val Dref T hT j q) =
        actual T j q :=
    congrFun (original_smooth_native_jet_readout_is_actual_weighted_jet E J g
      S.reference.val.val Dref T hT j) q
  have hLiftSmooth (T : TensorP) (hT : CovariantSobolev.SmoothTensor ad T) :
      ContDiffOn ℝ ∞ (Lift T) Off :=
    original_actual_off_axis_cover_tensor_is_smooth E J (ne_of_gt hν) C p T hT
  have hLift (T : TensorP) (z : Off) (v : Fin p → V) :
      Lift T z.val v = C.fiberIsometry z
        (T (pc z) (fun i => ASDAdjoint.coverTangent ν C.chart z (v i))) :=
    original_actual_off_axis_cover_tensor_full_value E J C p T z v
  run_tac liftM (recordBoundary "hWord")
  have hWord (w : List Dir) : ∃ M > (0 : ℝ), ∀ (T : TensorP)
      (hT : CovariantSobolev.SmoothTensor ad T), w.length ≤ k →
      ∀ z : Off, z.val ∈ Q →
        ‖jet w (L ∘ Lift T) z.val‖ ≤ M * ∑ j : Fin (k+1), ‖actual T j.val (pc z)‖ := by
    obtain ⟨M,hM,hEst⟩ := original_cover_compact_uniform_mixed_derivative_estimate_off_axis
      p U hU B Γ hB.1 hΓ (wordDirs w) (fun _ => 1) contDiffOn_const w.length Q hCompact hWU
    have hcfc (j : Fin (w.length+1)) :=
      original_cover_tensor_norm_le_original_CFC_on_compact E J C g gc hMetricCover
        (CovariantSobolev.tensorRank p j.val) (Module.finrank ℝ ad)
        ASDDomains.coefficientBasis Q hCompact
    choose Kb hKb hKest using hcfc
    let Ksum : ℝ := 1 + ∑ j, Kb j
    have hKsum : 0 < Ksum := by
      dsimp only [Ksum]
      have hh : 0 ≤ ∑ j, Kb j := Finset.sum_nonneg fun j _ => (hKb j).le
      linarith
    have hKle (j : Fin (w.length+1)) : Kb j ≤ Ksum :=
      (Finset.single_le_sum (fun m _ => (hKb m).le) (Finset.mem_univ j)).trans
        (le_add_of_nonneg_left zero_le_one)
    refine ⟨Lbound * M * Ksum, mul_pos (mul_pos hLb hM) hKsum,?_⟩
    intro T hT hw z hz
    have hOff' : (Off : Set V) = U ∩ originalModelFourOffAxis :=
      original_cover_off_axis_is_intersection ν C.chart
    have hzo : z.val ∈ U ∩ originalModelFourOffAxis := hOff' ▸ z.property
    have hF := hLiftSmooth T hT
    have hF' : ContDiffOn ℝ ∞ (Lift T) (U ∩ originalModelFourOffAxis) := hOff' ▸ hF
    have he := hEst (Lift T) hF' z.val ⟨hz,hzo.2⟩
    have hOne : (fun y : E4 => (1 : ℝ) • Lift T y) = Lift T :=
      funext fun y => one_smul ℝ (Lift T y)
    rw [hOne,fixed_iterate_word] at he
    have hj := (hFamily p T hT (Lift T) hF (hLift T)).2
    have hsum :
        (∑ j : Fin (w.length+1), ‖originalCoverCovariantTensorJetFamily p (Lift T) B Γ j.val z.val‖) ≤
        Ksum * ∑ j : Fin (k+1), ‖actual T j.val (pc z)‖ := by
      calc
        _ ≤ ∑ j : Fin (w.length+1), Ksum * ‖actual T j.val (pc z)‖ := by
          apply Finset.sum_le_sum
          intro j _
          have h := hKest j
            (AdjointHigherCovariantJets.smoothJetTensor E J g S.reference.val.val Dref T hT j.val)
            (originalCoverCovariantTensorJetFamily p (Lift T) B Γ j.val) (hj j.val) z hz
          rw [hActual T hT j.val (pc z)] at h
          exact h.trans (mul_le_mul_of_nonneg_right (hKle j) (norm_nonneg _))
        _ = Ksum * ∑ j : Fin (w.length+1), ‖actual T j.val (pc z)‖ := (Finset.mul_sum ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (shorter_norm_sum hw (fun j => ‖actual T j (pc z)‖) (fun _ => norm_nonneg _)) hKsum.le
    let Jsum := ∑ j : Fin (k+1), ‖actual T j.val (pc z)‖
    have hD : ‖jet w (Lift T) z.val‖ ≤ M * (Ksum * Jsum) := by
      refine he.trans ?_
      exact mul_le_mul_of_nonneg_left hsum hM.le
    rw [jet_comp L hOff hF w z.property]
    change ‖L (jet w (Lift T) z.val)‖ ≤ (Lbound * M * Ksum) * Jsum
    calc
      _ ≤ Lbound * ‖jet w (Lift T) z.val‖ := hL _
      _ ≤ Lbound * (M * (Ksum * Jsum)) := mul_le_mul_of_nonneg_left hD hLb.le
      _ = _ := by simp only [mul_assoc]
  choose bounds hBounds hWords using hWord
  obtain ⟨B₀,hB₀,hUniform⟩ := finite_word_upper k bounds
  have hLocalBound (w : List Dir) (hw : w.length ≤ k) (T : TensorP)
      (hT : CovariantSobolev.SmoothTensor ad T) (z : Off) (hz : z.val ∈ Q) :
      ‖jet w (L ∘ Lift T) z.val‖ ≤ B₀ * ∑ j : Fin (k+1), ‖actual T j.val (pc z)‖ :=
    (hWords w T hT hw z hz).trans
      (mul_le_mul_of_nonneg_right (hUniform w hw) (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  let Cbound := 1 + (B₀ ^ 2 * (Fintype.card (Fin (k+1)) : ℝ) * mRat.toReal)
  have hCbound : 0 < Cbound := by dsimp only [Cbound]; positivity
  refine ⟨Cbound,hCbound,?_⟩
  intro a ha f tail hSource hTarget hf hfi hMetric hForward push target hPushO pullCoeff
  have hOreg : O ⊆ region e := hOsub.trans inter_subset_left
  have hFReg : MapsTo f (region e) (region e) :=
    fun q hq => (show f q ∈ tail from hTarget ▸ f.map_source (hSource.symm ▸ hq)).1
  have hMetric' : ∀ q ∈ f.source, ∀ v w : TangentSpace (𝓡 4) q, _ :=
    fun q hq v w => hMetric q (hSource ▸ hq) v w
  let r : Off → P := push ∘ pc
  have hRmeas : Measurable r := hPushO.measurable.comp hCone.measurable
  have hDom : Measure.map r mZ ≤ μ.restrict target := by
    rw [← Measure.map_map hPushO.measurable hCone.measurable,← hPushO.map_eq]
    exact Measure.map_mono hPC hPushO.measurable
  have hQMP : Measure.QuasiMeasurePreserving r mZ μ :=
    ⟨hRmeas,(hDom.trans Measure.restrict_le_self).absolutelyContinuous⟩
  have hr (z : Off) (hz : z.val ∈ W) : r z = f (pc z) :=
    Set.piecewise_eq_of_mem _ _ _ (hOreg (hpc z (subset_closure hz)))
  have hPcC : Continuous pc := (original_actual_off_axis_cover_point_is_smooth G ν C.chart).continuous
  let shifted (T : TensorP) := originalActualAdjointTensorPullback E J e f T
  let θ (T : TensorP) : V → F := L ∘ Lift (shifted T)
  have hθ (T : TensorP) (z : Off) : θ T z.val = pullCoeff T z := by
    change coverRead p b (Lift (shifted T) z.val) = _
    rw [coverRead_value]
    apply PiLp.ext
    intro j
    exact congrArg (fun v : ad => b.repr v j.2) (hLift (shifted T) z (fun i => dir (j.1 i)))
  run_tac liftM (recordBoundary "hLocalize")
  have hLocalize (T : TensorP) (hT : CovariantSobolev.SmoothTensor ad T)
      (z : Off) (hz : z.val ∈ W) :
      ∃ (T₀ : TensorP) (hT₀ : CovariantSobolev.SmoothTensor ad T₀),
        (L ∘ Lift T₀) =ᶠ[𝓝 z.val] θ T ∧
        ∀ j : ℕ, ‖actual T₀ j (pc z)‖ = ‖actual T j (f (pc z))‖ := by
    have hq : pc z ∈ region e := hOreg (hpc z (subset_closure hz))
    obtain ⟨χ,_,hχsupport⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) (pc z)).mem_iff.mp
      ((hRegionOpen e).mem_nhds hq)
    let T₀ : TensorP := fun q => χ q • shifted T q
    have hT₀ : CovariantSobolev.SmoothTensor ad T₀ :=
      original_actual_cutoff_tensor_pullback_is_globally_smooth E J e (region e) (hRegionOpen e)
        (hRegion e) f hSource hFReg hf hfi χ χ.contMDiff hχsupport T hT
    have hnear : ∀ᶠ q in 𝓝 (pc z), T₀ q = shifted T q := by
      filter_upwards [χ.eventuallyEq_one] with q hq'
      change χ q = (1 : ℝ) at hq'
      change χ q • shifted T q = _
      rw [hq',one_smul]
    have hLiftGerm : (L ∘ Lift T₀) =ᶠ[𝓝 z.val] θ T := by
      rw [← hOff.isOpenEmbedding_subtypeVal.map_nhds_eq z]
      change ∀ᶠ y : Off in 𝓝 z, L (Lift T₀ y.val) = L (Lift (shifted T) y.val)
      filter_upwards [hPcC.continuousAt.eventually hnear] with y hy
      congr 1
      ext v
      rw [hLift,hLift,hy]
    refine ⟨T₀,hT₀,hLiftGerm,?_⟩
    have hgerms := original_actual_end_time_map_preserves_all_native_tensor_jet_germs
      E J S.boundary S.reference hGeom.ends Dref g e (region e) (hRegionOpen e) (hRegion e)
      a ha f hSource hf hfi hMetric' hForward T₀ T hT₀ hT (pc z) hq hnear
    have hiq : (originalActualAdjointEndCoefficientLinear E e (pc z)).IsInvertible := by
      obtain ⟨w,hw,_,he⟩ := (hRegion e (pc z)).mp hq
      exact he ▸ original_actual_adjoint_end_coefficient_linear_isInvertible E e w hw
    intro j
    apply (same_original_raw_native_jet_value_transport_preserves_actual_CFC_jet_norm
      S e (region e) (hRegion e) f hFReg hMetric T₀ T hT₀ hT (pc z) hq j ?_).symm
    intro v
    have hvalue := original_actual_tensor_pullback_coefficient_at_vectors E J e f
      (AdjointHigherCovariantJets.smoothJetTensor E J g S.reference.val.val Dref T₀ hT₀ j)
      (AdjointHigherCovariantJets.smoothJetTensor E J g S.reference.val.val Dref T hT j)
      (pc z) hiq (hgerms j).self_of_nhds v
      (fun i => mfderiv (𝓡 4) (𝓡 4) f (pc z) (v i)) (fun _ => rfl)
    rw [congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g
          S.reference.val.val Dref T₀ hT₀ j (pc z)) v,
      congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g
          S.reference.val.val Dref T hT j (f (pc z))) _] at hvalue
    exact hvalue
  have hθSmooth (T : TensorP) (hT : CovariantSobolev.SmoothTensor ad T) :
      ContDiffOn ℝ ∞ (θ T) Woff := by
    intro x hx
    have hw := hWo ▸ hx
    let z : Off := ⟨x,hw.2⟩
    obtain ⟨T₀,hT₀,hg,_⟩ := hLocalize T hT z hw.1
    have hh := L.contDiff.comp_contDiffOn (hLiftSmooth T₀ hT₀)
    exact ((hh.contDiffAt (hOff.mem_nhds z.property)).congr_of_eventuallyEq hg.symm).contDiffWithinAt
  have hShiftWord (w : List Dir) (hw : w.length ≤ k)
      (T : TensorP) (hT : CovariantSobolev.SmoothTensor ad T) (z : Off) (hz : z.val ∈ W) :
      ‖jet w (θ T) z.val‖ ≤ B₀ * ∑ j : Fin (k+1), ‖actual T j.val (r z)‖ := by
    obtain ⟨T₀,hT₀,hg,he⟩ := hLocalize T hT z hz
    have h := hLocalBound w hw T₀ hT₀ z (subset_closure hz)
    have hg' := jet_germ w hg
    rw [hg'.eq_of_nhds] at h
    rw [hr z hz]
    exact h.trans_eq (congrArg (B₀ * ·) (Finset.sum_congr rfl fun j _ => he j.val))


  run_tac liftM (recordBoundary "ACTUAL_SHIFTED_CORE_POINTWISE_BOUND")
  let At (q : P) :=
    ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 4) q) (ASDAdjoint.Fiber E q)
  let nativeRead (q : P) : At q →ₗ[ℝ] Zp0 :=
    CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := p)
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
    apply Module.Basis.ext_multilinear (fun _ : Fin p => bt)
    intro a
    apply (CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad q ASDDomains.coefficientBasis).injective
    apply PiLp.ext
    intro i
    have hi := congrArg (fun v : Zp0 => v (a,i)) he
    change CovariantSobolev.metricFiberCoefficient ad ASDDomains.coefficientBasis q
        (T₁ (fun j => bt (a j))) i =
      CovariantSobolev.metricFiberCoefficient ad ASDDomains.coefficientBasis q
        (T₂ (fun j => bt (a j))) i
    simp only [hFrame]
    exact hi
  have hInv (q : P) : ∃ inv : Zp0 →ₗ[ℝ] At q, inv.comp (nativeRead q) = LinearMap.id :=
    (nativeRead q).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (hInject q))
  choose inv hinv using hInv
  let col (z : Off) : ASDAdjoint.Fiber E (f (pc z)) →L[ℝ] ad :=
    (C.fiberIsometry z).toLinearIsometry.toContinuousLinearMap.comp
      (((originalActualAdjointEndCoefficientLinear E e (pc z)).inverse).comp
        (originalActualAdjointEndCoefficientLinear E e (f (pc z))))
  let arg (z : Off) (i : Idx) (j : Fin p) :=
    mfderiv (𝓡 4) (𝓡 4) f (pc z) (ASDAdjoint.coverTangent ν C.chart z (dir (i.1 j)))
  let pullAt (z : Off) : At (f (pc z)) →ₗ[ℝ] F :=
    { toFun := fun T => WithLp.toLp 2 (fun i : Idx => b.repr (col z (T (arg z i))) i.2)
      map_add' := by
        intro x y
        apply PiLp.ext
        intro i
        change b.repr (col z ((x + y) (arg z i))) i.2 = _
        simp only [_root_.add_apply, map_add]
        rfl
      map_smul' := by
        intro c x
        apply PiLp.ext
        intro i
        change b.repr (col z ((c • x) (arg z i))) i.2 = _
        simp only [_root_.smul_apply, map_smul]
        rfl }
  have hpull (z : Off) (T : TensorP) : pullAt z (T (f (pc z))) = pullCoeff T z := by
    apply PiLp.ext
    intro i
    change b.repr (col z (T (f (pc z)) (arg z i))) i.2 =
      b.repr (C.fiberIsometry z (shifted T (pc z) (fun j =>
        ASDAdjoint.coverTangent ν C.chart z (dir (i.1 j))))) i.2
    rw [show shifted T = originalActualAdjointTensorPullback E J e f T from rfl,
      original_actual_adjoint_tensor_pullback_full_value]
    rfl
  let Change (z : Off) : Zp0 →L[ℝ] F :=
    ((pullAt z).comp (inv (f (pc z)))).toContinuousLinearMap
  have hChange (z : Off) (T : TensorP) :
      Change z (nativeCoeff T (f (pc z))) = pullCoeff T z := by
    have he : inv (f (pc z)) (nativeRead (f (pc z)) (T (f (pc z)))) = T (f (pc z)) :=
      LinearMap.congr_fun (hinv (f (pc z))) (T (f (pc z)))
    change pullAt z (inv (f (pc z)) (nativeRead (f (pc z)) (T (f (pc z))))) = _
    rw [he,hpull]
  refine ⟨Change,fun z _ T => hChange z T,?_⟩
  intro X hX
  let embed : Core → Jet := ASDDomains.jetMap E J S.atlas g μ S.reference.val.val Dref p k
  let T (a : Core) : TensorP := a.val.val
  let Zslot (j : Fin (k+1)) :=
    CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p j.val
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
    have hS := jet_smooth hWoff (hθSmooth (T c) c.val.property.1) w
    have hWa : ∀ᵐ x ∂flat, x ∈ Woff := by
      filter_upwards [ae_restrict_mem (μ := vol) hW.measurableSet,hFlatOff] with x hx ho
      exact hWo.symm ▸ ⟨hx,ho⟩
    have hm : AEStronglyMeasurable (jet w (θ (T c))) flat := by
      have h := hS.continuousOn.aestronglyMeasurable (μ := flat) hWoff.measurableSet
      rw [Measure.restrict_eq_self_of_ae_mem hWa] at h
      exact h
    have hBnd : ∀ᵐ z ∂flatOff, ‖jet w (θ (T c)) z.val‖ ≤
        B₀ * ∑ j : Fin (k+1), ‖actual (T c) j.val (r z)‖ :=
      hWzFlat.mono fun z hz => hShiftWord w hw (T c) c.val.property.1 z hz
    obtain ⟨hm,hb⟩ := transported_energy hIncFlat hRmeas hDom mRat hRat hFlatOffLe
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
  let addCore : Core → Core → Core := nativeCoreAdd E J S.atlas g μ S.reference.val.val Dref p k
  let smulCore : ℝ → Core → Core := nativeCoreSmul E J S.atlas g μ S.reference.val.val Dref p k
  have addJet (a b : Core) : embed (addCore a b) = embed a + embed b :=
    nativeJetAdd E J S.atlas g μ S.reference.val.val Dref p k a b
  have smulJet (c : ℝ) (a : Core) : embed (smulCore c a) = c • embed a :=
    nativeJetSmul E J S.atlas g μ S.reference.val.val Dref p k c a
  have hAddθ (a b : Core) :
      EqOn (θ (T (addCore a b))) (θ (T a) + θ (T b)) Woff := by
    intro x hx
    let z : Off := ⟨x,(hWo ▸ hx).2⟩
    change θ (T (addCore a b)) z.val = θ (T a) z.val + θ (T b) z.val
    rw [hθ,hθ,hθ,← hpull,← hpull,← hpull]
    exact (pullAt z).map_add _ _
  have hSmulθ (c : ℝ) (a : Core) :
      EqOn (θ (T (smulCore c a))) (c • θ (T a)) Woff := by
    intro x hx
    let z : Off := ⟨x,(hWo ▸ hx).2⟩
    change θ (T (smulCore c a)) z.val = c • θ (T a) z.val
    rw [hθ,hθ,← hpull,← hpull]
    exact (pullAt z).map_smul c _
  have aeWoff {a b : V → F} (h : EqOn a b Woff) : a =ᵐ[flat] b := by
    filter_upwards [ae_restrict_mem (μ := vol) hW.measurableSet,hFlatOff] with x hx ho
    exact h (hWo.symm ▸ ⟨hx,ho⟩)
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
        AdjointCoreSubspace.jetRange_zero E J S.atlas g μ S.reference.val.val Dref p k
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
          have hJet := (jet_eqOn hWoff (hAddθ a b) w).trans
            (jet_add hWoff (hθSmooth (T a) a.val.property.1) (hθSmooth (T b) b.val.property.1) w)
          refine ⟨addCore a b,(addJet a b).trans (congrArg₂ (·+·) ha hb),?_⟩
          exact ((Lp.coeFn_add ..).trans (hx.add hy)).trans (aeWoff hJet).symm
        smul_mem' := by
          intro c uv huv
          obtain ⟨a,ha,hv⟩ := huv
          have hJet := (jet_eqOn hWoff (hSmulθ c a) w).trans
            (jet_smul hWoff (hθSmooth (T a) a.val.property.1) c w)
          refine ⟨smulCore c a,(smulJet c a).trans (congrArg (c • ·) ha),?_⟩
          exact ((Lp.coeFn_smul c _).trans (hv.const_smul c)).trans (aeWoff hJet).symm }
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
      (v : V → F) (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) (hs : tsupport v ⊆ Woff) :
      (∫ y : V, inner ℝ (read (i::word) x y) (v y) ∂flat) =
        -(∫ y : V, inner ℝ (read word x y) (δ i v y) ∂flat) := by
    let left (x : X) := ∫ y : V, inner ℝ (read (i::word) x y) (v y) ∂flat
    let right (x : X) := -(∫ y : V, inner ℝ (read word x y) (δ i v y) ∂flat)
    have hL : Continuous left := (pair_continuous (hv.continuous.memLp_of_hasCompactSupport hc)).comp
      (read (i::word)).continuous
    have hDGlobal : Continuous (δ i v) := (hv.continuous_fderiv (by simp)).clm_apply continuous_const
    have hDComp : HasCompactSupport (δ i v) := hc.fderiv_apply ℝ (dir i)
    have hR : Continuous right := ((pair_continuous (hDGlobal.memLp_of_hasCompactSupport hDComp)).comp
      (read word).continuous).neg
    obtain ⟨a,xs,he,hxs⟩ := hDense x
    have hh (n : ℕ) : left (xs n) = right (xs n) := by
      have h₀ := hCoreRead (a n) (xs n) (he n) word (Nat.le_of_lt hw)
      have h₁ := hCoreRead (a n) (xs n) (he n) (i::word) (Nat.succ_le_of_lt hw)
      have hVL : left (xs n) = ∫ y : V, inner ℝ (jet (i::word) (θ (T (a n))) y) (v y) ∂flat :=
        integral_congr_ae (h₁.mono fun y he => congrArg (fun t : F => inner ℝ t (v y)) he)
      have hVR : right (xs n) = -(∫ y : V, inner ℝ (jet word (θ (T (a n))) y) (δ i v y) ∂flat) :=
        congrArg Neg.neg (integral_congr_ae (h₀.mono fun y he => congrArg (fun t : F => inner ℝ t (δ i v y)) he))
      rw [hVL,hVR]
      -- Both smooth integrands are supported inside the punctured open set.
      exact local_weak hWoff (jet_smooth hWoff (hθSmooth (T (a n)) (a n).val.property.1) word)
        hv hc (hs.trans sdiff_subset) hs i
    exact tendsto_nhds_unique ((hL.tendsto x).comp hxs)
      (((hR.tendsto x).comp hxs).congr (fun n => (hh n).symm))
  let nativeZero (x : X) : Lp Zp0 2 μ := x.val.ofLp 0
  have hCoreZero (a : Core) : (fun q : P => (embed a).ofLp 0 q) =ᵐ[μ] nativeCoeff (T a) := by
    refine (hCoreSlot a 0).trans (Eventually.of_forall fun q => ?_)
    change actual (T a) 0 q = nativeCoeff (T a) q
    rw [← hActual (T a) a.val.property.1 0 q, AdjointHigherCovariantJets.smoothJetTensor_zero]
    rfl
  have hCoreSame (a : Core) (x : X) (hx : x.val = embed a) :
      (fun z : Off => read [] x z.val) =ᵐ[mZ] fun z => Change z (nativeZero x (r z)) := by
    have hl := hIncQMP.ae (hCoreRead a x hx [] (Nat.zero_le _))
    have hn : (fun q : P => nativeZero x q) =ᵐ[μ] nativeCoeff (T a) := by
      change (fun q : P => x.val.ofLp 0 q) =ᵐ[μ] nativeCoeff (T a)
      rw [hx]
      exact hCoreZero a
    filter_upwards [hl,hQMP.ae hn,hWz] with z hl hn hz
    change read [] x z.val = θ (T a) z.val at hl
    rw [hl,hn,hr z hz,hChange,hθ]
  have hNativeContinuous : Continuous nativeZero :=
    (PiLp.continuous_apply 2 (fun j : Fin (k+1) => Lp (Zslot j) 2 μ) 0).comp continuous_subtype_val
  run_tac liftM (recordBoundary "hZero")
  have hZero (x : X) : (fun z : Off => read [] x z.val) =ᵐ[mZ]
      fun z => Change z (nativeZero x (f (pc z))) := by
    obtain ⟨a,xs,he,hxs⟩ := hDense x
    have hz := ae_eq_from_two_lp_limits hIncQMP hQMP (fun v : F => v) (fun z v => Change z v)
      continuous_id (fun z => (Change z).continuous)
      (((read []).continuous.tendsto x).comp hxs) ((hNativeContinuous.tendsto x).comp hxs)
      (fun n => hCoreSame (a n) (xs n) (he n))
    filter_upwards [hz,hWz] with z he hz
    simpa only [hr z hz] using he
  refine ⟨read,hZero,hEnergyFinal,?_,?_,?_⟩
  · intro a x hx
    exact ⟨θ (T a),hθSmooth (T a) a.val.property.1,fun z _ => hθ (T a) z,hCoreRead a x hx⟩
  · intro x word i hw v hv
    exact extend_axis_word hW (read word x) (fun j => read (j::word) x)
      (fun j φ hφ hc hs => hAway x word j hw φ hφ hc hs) i v hv.1 hv.2.1 hv.2.2
  · intro x word _
    have hp : MemLp (fun q : V => read word x q) 2 phys :=
      ((Lp.memLp (read word x)).smul_measure hbρ).mono_measure hPhysLe
    exact ⟨hp.toLp _,hp.coeFn_toLp⟩


run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDActualEndShiftReadsHigherForcingAndConnectionOnItsAxisCover
