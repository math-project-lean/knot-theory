import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverTensorJets
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeH2HasItsActualBoundedFullCoverOrdinaryJetRead
import KnotHolonomy.ProofExecution20261113.OriginalASDCompletedFullCoverReadIdentifiesItsActualPhysicalZeroJet
import KnotHolonomy.ProofExecution20261113.OriginalASDOffAxisCoverReadsTheSameNativeVolumeAndAllCompactL2Values
import KnotHolonomy.ProofExecution20261113.OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarHigherJetRestrictsToTheSameLowerPhysicalDomain

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 340000
set_option maxHeartbeats 17000000

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113 Module
namespace KnotHolonomy.ProofExecution20261113.OriginalASDCompletedNativeTensorsHaveTheirActualFiniteFullCoverWeakCoordinateJets

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1426:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_3d78de8b1cb7_B1426_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open scoped InnerProductSpace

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

run_cmd recordBoundary "ORDERED_CALCULUS_MAP_AND_GERM"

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

run_cmd recordBoundary "FIXED_DIRECTIONAL_ITERATE_IS_THE_LITERAL_REVERSED_LIST"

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

run_cmd recordBoundary "SAME_EVALUATION_CFC_COORDINATE_CLM"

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
    {U W : Set E4} (hU : IsOpen U) (hWU : W ⊆ U) {f v : E4 → F}
    (hf : ContDiffOn ℝ ∞ f U) (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v)
    (hs : tsupport v ⊆ W) (i : Dir) :
    (∫ x in W, inner ℝ (d1 i f x) (v x)) = -(∫ x in W, inner ℝ (f x) (d1 i v x)) := by
  have hδ := tsupport_fderiv_apply_subset (f := v) ℝ (direction i)
  have hInt := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (μ := (volume : Measure E4)) (v := direction i) (B := innerSL ℝ)
    (local_product_integrable hU (d1_on hU hf i).continuousOn hv.continuous hc (hs.trans hWU))
    (local_product_integrable hU hf.continuousOn
      ((hv.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ (direction i))
      (hδ.trans (hs.trans hWU)))
    (local_product_integrable hU hf.continuousOn hv.continuous hc (hs.trans hWU))
    (fun x hx => (hf.contDiffAt (hU.mem_nhds (hWU (hs hx)))).differentiableAt (by simp))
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

run_cmd recordBoundary "LITERAL_ORDERED_ITERATE_CFC_READ_AND_LOCAL_TEST_PAIRINGS"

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

run_cmd recordBoundary "FLAT_SUPPORT_SUBTYPE_AND_PHYSICAL_DENSITY_BOUNDS"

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

private theorem compact_slot_mem {F : Type*} [NormedAddCommGroup F]
    {Q U : Set E4} (hQ : IsCompact Q) (hQU : Q ⊆ U) {f : E4 → F} (hf : ContinuousOn f U) :
    MemLp f 2 ((volume : Measure E4).restrict Q) := by
  obtain ⟨M, hM⟩ := hQ.exists_bound_of_continuousOn (hf.mono hQU)
  let : IsFiniteMeasure ((volume : Measure E4).restrict Q) :=
    isFiniteMeasure_restrict.mpr (ne_of_lt (hQ.measure_lt_top (μ := (volume : Measure E4))))
  exact MemLp.of_bound ((hf.mono hQU).aestronglyMeasurable hQ.measurableSet) M
    ((ae_restrict_mem (μ := (volume : Measure E4)) hQ.measurableSet).mono hM)

private theorem native_component_norm_sum {P : Type*} [MeasurableSpace P]
    {k : ℕ} {F : Fin (k+1) → Type*} [∀ j, NormedAddCommGroup (F j)] (μ : Measure P)
    (v : PiLp 2 (fun j => Lp (F j) 2 μ))
    (f : ∀ j, P → F j) (hf : ∀ j, MemLp (f j) 2 μ)
    (hv : ∀ j, (fun p => v j p) =ᵐ[μ] f j) :
    MemLp (fun p => ∑ j, ‖f j p‖) 2 μ ∧
      eLpNorm (fun p => ∑ j, ‖f j p‖) 2 μ ≤ (k+1 : ℝ≥0∞) * ENNReal.ofReal ‖v‖ := by
  have hs : (∑ j : Fin (k+1), fun p => ‖f j p‖) = (fun p => ∑ j : Fin (k+1), ‖f j p‖) :=
    funext fun p => Finset.sum_apply p _ _
  have hmem : MemLp (fun p => ∑ j, ‖f j p‖) 2 μ := by
    rw [← hs]
    exact memLp_finsetSum' Finset.univ (fun j _ => (hf j).norm)
  have hslot (j : Fin (k+1)) : eLpNorm (fun p => ‖f j p‖) 2 μ ≤ ENNReal.ofReal ‖v‖ := by
    rw [eLpNorm_norm _ (hf j).aestronglyMeasurable, ← eLpNorm_congr_ae (hv j),
      ← Lp.enorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le v j)
  refine ⟨hmem, ?_⟩
  calc
    _ ≤ ∑ j : Fin (k+1), eLpNorm (fun p => ‖f j p‖) 2 μ := by
      have hs := eLpNorm_sum_le (μ := μ) (s := (Finset.univ : Finset (Fin (k+1))))
        (f := fun j p => ‖f j p‖) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      have he : (∑ j : Fin (k+1), fun p => ‖f j p‖) = (fun p => ∑ j : Fin (k+1), ‖f j p‖) :=
        funext fun p => Finset.sum_apply p _ _
      exact he ▸ hs
    _ ≤ ∑ _ : Fin (k+1), ENNReal.ofReal ‖v‖ := Finset.sum_le_sum fun j _ => hslot j
    _ = _ := by simp [nsmul_eq_mul, Nat.cast_succ]

private theorem ordinary_bound_from_pullback {F : Type*} [NormedAddCommGroup F]
    {A Q : Set E4} (hA : MeasurableSet A) (QinA : ∀ᵐ z ∂((volume : Measure E4).restrict Q), z ∈ A)
    (a : Lp F 2 ((volume : Measure E4).restrict Q)) (f : E4 → F)
    (ha : (fun z => a z) =ᵐ[(volume : Measure E4).restrict Q] f)
    (g : A → ℝ) {c C n : ℝ} (hC : 0 ≤ C) (hn : 0 ≤ n)
    (hg : eLpNorm g 2 (Measure.comap (Subtype.val : A → E4) ((volume : Measure E4).restrict Q))
      ≤ ENNReal.ofReal C * ENNReal.ofReal n)
    (hb : ∀ᵐ z ∂(Measure.comap (Subtype.val : A → E4) ((volume : Measure E4).restrict Q)),
      ‖f z.val‖ ≤ c * ‖g z‖)
    (hc : 0 ≤ c) : ‖a‖ ≤ c * C * n := by
  let μ := (volume : Measure E4).restrict Q
  let ν := Measure.comap (Subtype.val : A → E4) μ
  let ι : A → E4 := Subtype.val
  have hEmb := MeasurableEmbedding.subtype_coe hA
  have hMap : Measure.map ι ν = μ := by
    rw [map_comap_subtype_coe hA, Measure.restrict_eq_self_of_ae_mem QinA]
  have hm : AEStronglyMeasurable f μ := (Lp.memLp a).aestronglyMeasurable.congr ha
  have hm' : AEStronglyMeasurable (f ∘ ι) ν :=
    hEmb.aestronglyMeasurable_map_iff.mp (hMap.symm ▸ hm)
  have he : eLpNorm f 2 μ = eLpNorm (f ∘ ι) 2 ν := by
    rw [← hMap, hEmb.eLpNorm_map_measure]
  have hp : eLpNorm (f ∘ ι) 2 ν ≤ ENNReal.ofReal c * eLpNorm g 2 ν :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm' hb 2
  have hfin : ENNReal.ofReal c * (ENNReal.ofReal C * ENNReal.ofReal n) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have hen : eLpNorm f 2 μ ≤ ENNReal.ofReal c * (ENNReal.ofReal C * ENNReal.ofReal n) :=
    he.trans_le (hp.trans (mul_le_mul' le_rfl hg))
  have hr := ENNReal.toReal_mono hfin hen
  rw [← eLpNorm_congr_ae ha, ← Lp.norm_def, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hc, ENNReal.toReal_ofReal hC, ENNReal.toReal_ofReal hn] at hr
  rwa [← mul_assoc] at hr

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


set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_completed_native_tensor_has_all_bounded_ordered_full_cover_weak_jets :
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
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  let μ := S.measure;
  0 < ν → S.GeometryConditions →
  ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let V := Model 4;
    let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
    let pc := fun z : Off => ASDAdjoint.coverPoint ν C.chart z;
    let ρ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s);
    let r := Module.finrank ℝ ad;
    let bF := stdOrthonormalBasis ℝ ad;
    ∀ (q₀ : P) (p k : ℕ),
    let ec := originalComplementAdaptedChart G C.chart q₀;
    let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
    let Jnative := ASDDomains.JetSpace μ p k;
    let Xnative := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k;
    let Cf := ContinuousMultilinearMap ℝ (fun _ : Fin p => V) ad;
    let I := TensorHSReadout.Index 4 r p;
    let F := EuclideanSpace ℝ I;
    let chartCoeff := fun (f : Cf) =>
      (WithLp.toLp 2 (fun i : I => bF.repr (f (fun j => dir (i.1 j))) i.2) : F);
    let Tensor := ASDAdjoint.CovariantTensor E p;
    let nativeCoeff := fun (T : Tensor) (q : P) =>
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := p)
        ad g q ASDDomains.coefficientBasis (T q);
    let pulledCoeff := fun (T : Tensor) (z : Off) =>
      (WithLp.toLp 2 (fun i : I => bF.repr (C.fiberIsometry z
        (T (pc z) (fun j => ASDAdjoint.coverTangent ν C.chart z (dir (i.1 j))))) i.2) : F);
    let δ := fun (i : Fin 4) (v : V → F) (x : V) => fderiv ℝ v x (dir i);
    let iter := fun (word : List (Fin 4)) (v : V → F) => word.foldr δ v;
    ∀ W : Set V, IsOpen W → IsCompact (closure W) → closure W ⊆ U →
      (∀ z : Off, z.val ∈ closure W → pc z ∈ ec.target) →
    let flat := (volume : Measure V).restrict W;
    let phys := flat.withDensity (fun x => ENNReal.ofReal (ρ x));
    let mZ := (((volume : Measure V).comap (Subtype.val : Off → V)).withDensity
      (fun z => ENNReal.ofReal (ρ z.val))).restrict (Subtype.val ⁻¹' W);
    ∀ (X : Submodule ℝ Jnative), (X : Set Jnative) = Xnative →
      ∃ D > (0 : ℝ), ∃ read : List (Fin 4) → X →L[ℝ] Lp F 2 flat,
        (∀ word, word.length ≤ k → ∀ x : X, ‖read word x‖ ≤ D * ‖x‖) ∧
        (∀ (a : Core) (x : X), x.val = ASDDomains.jetMap E J S.atlas g μ Aref Dref p k a →
          ∀ (θ : V → Cf), ContDiffOn ℝ ∞ θ U →
            (∀ (z : Off) (v : Fin p → V), θ z.val v = C.fiberIsometry z
              (a.val.val (pc z) (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))) →
            ∀ word, word.length ≤ k →
              (fun y : V => read word x y) =ᵐ[flat] (iter word (fun y => chartCoeff (θ y)))) ∧
        (∀ (x : X) (word : List (Fin 4)) (i : Fin 4), word.length < k →
          ∀ v : V → F, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ W →
            (∫ y : V, inner ℝ (read (i :: word) x y) (v y) ∂flat) =
              -(∫ y : V, inner ℝ (read word x y) (δ i v y) ∂flat)) ∧
        (∀ (x : X) (T : Tensor),
          (fun q : P => nativeCoeff T q) =ᵐ[μ] (fun q => x.val.ofLp 0 q) →
          (fun z : Off => read [] x z.val) =ᵐ[mZ] pulledCoeff T) ∧
        ∀ (x : X) word, word.length ≤ k →
          ∃ f : Lp F 2 phys, (fun y : V => f y) =ᵐ[phys] (fun y => read word x y) := by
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
  intro E J g Aref Dref ad μ hν hGeom s C U dir V Off pc ρ r bF q₀ p k
    ec Core Jnative Xnative Cf I F chartCoeff Tensor nativeCoeff pulledCoeff δ iter
    W hW hWcompact hWU hTarget flat phys mZ X hX
  let Q := closure W
  let inc : Off → V := Subtype.val
  let flatOff := Measure.comap inc flat
  let volQ := (volume : Measure V).restrict Q
  let offQ := Measure.comap inc volQ
  let rρ : V → ENNReal := fun z => ENNReal.ofReal (ρ z)
  have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen G ν C.chart
  have hWS : W ⊆ U := subset_closure.trans hWU
  have hOff : IsOpen Off := original_off_axis_source_isOpen G ν C.chart
  have hInc : MeasurableEmbedding inc := MeasurableEmbedding.subtype_coe hOff.measurableSet
  have hFullAxis {B : Set V} (hB : MeasurableSet B) (hBU : B ⊆ U) :
      ∀ᵐ z ∂((volume : Measure V).restrict B), z ∈ Off := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure V)) hB,
      ae_restrict_of_ae original_normal_axis_ae_nonzero] with z hz hn
    change z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart
    rw [original_off_axis_source_eq]
    exact ⟨hBU hz,hn⟩
  have hFlatOff := hFullAxis hW.measurableSet hWS
  obtain ⟨hIncFlat,hIncQMP⟩ := domOff_map hOff.measurableSet hW.measurableSet hFlatOff ρ
  have hOffLe : flatOff ≤ offQ := by
    change ((volume : Measure V).restrict W).comap inc ≤ ((volume : Measure V).restrict Q).comap inc
    rw [hInc.comap_restrict, hInc.comap_restrict]
    exact Measure.restrict_mono (Set.preimage_mono subset_closure) le_rfl
  have hOW : ∀ᵐ z ∂flatOff, z.val ∈ W :=
    hIncFlat.quasiMeasurePreserving.ae (ae_restrict_mem hW.measurableSet)
  have hρ : ContDiff ℝ ∞ ρ :=
    (OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure.the_same_original_cone_density_controls_full_cover_and_punctured_tests
      ν hν (S.metricData.surfaceMetrics s)).1
  obtain ⟨bρ,hbρ,hPhysLe⟩ := density_upper hW hWcompact ρ hρ.continuous
  let chartTransfer (B : ASDGeometry.AdaptedNormalChart G) : Prop :=
    let O := ASDAdjoint.OffAxisSource (G := G) ν B
    let incl : O → V := Subtype.val
    MeasurePreserving (ASDAdjoint.coverPoint ν B)
      (((volume : Measure V).comap incl).withDensity (rρ ∘ incl))
      (μ.restrict (originalComplementAdaptedChart G B q₀).target) ∧
    ∀ Q' : Set V, IsCompact Q' → Q' ⊆ ASDGeometry.uniformizingSource G ν B →
      let νQ := Measure.comap incl ((volume : Measure V).restrict Q')
      ∃ D : ENNReal, D ≠ ⊤ ∧ ∀ f : P → ℝ, MemLp f 2 μ →
        eLpNorm (f ∘ ASDAdjoint.coverPoint ν B) 2 νQ ≤ D ^ (1/2 : ℝ) * eLpNorm f 2 μ
  have hMetric : chartTransfer (S.metricData.normalCharts s) := by
    obtain ⟨_,hMP,hs⟩ := OriginalASDOffAxisCoverReadsTheSameNativeVolumeAndAllCompactL2Values.actual_singular_chart_preserves_physical_volume_and_reads_compact_ordinary_L2.{u,0}
      S hGeom s q₀
    refine ⟨hMP,?_⟩
    intro B hB hBU
    obtain ⟨D,_,hD,_,h⟩ := hs B hB hBU
    exact ⟨D,hD,fun f hf => ((h ℝ).1 f hf).2⟩
  have hChart : C.chart = S.metricData.normalCharts s := hGeom.atlasReduction.1 s
  have hCT : chartTransfer C.chart := hChart.symm ▸ hMetric
  obtain ⟨hPointMP,hAllQ⟩ := hCT
  obtain ⟨Dm,hDm,hPull⟩ := hAllQ Q hWcompact hWU
  have hNativeQMP : Measure.QuasiMeasurePreserving pc mZ μ :=
    (hPointMP.quasiMeasurePreserving.mono_left Measure.restrict_le_self.absolutelyContinuous).mono_right
      (Measure.restrict_le_self : μ.restrict ec.target ≤ μ).absolutelyContinuous
  run_tac liftM (recordBoundary "ACTUAL_COVER_AND_NATIVE_RESTRICTED_MEASURES")
  let embed : Core → Jnative := ASDDomains.jetMap E J S.atlas g μ Aref Dref p k
  let T (a : Core) : Tensor := a.val.val
  let lifted (a : Core) (θ : V → Cf) : Prop :=
    ContDiffOn ℝ ∞ θ U ∧
    ∀ (z : Off) (v : Fin p → V), θ z.val v = C.fiberIsometry z
      (T a (pc z) (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))
  have liftExists (a : Core) : ∃ θ, lifted a θ := by
    obtain ⟨θ,hθ,hRead,_⟩ := a.property s
    exact ⟨θ,hθ,hRead⟩
  let cfL : Cf →L[ℝ] F := coverRead p bF
  let coeffF (θ : V → Cf) : V → F := cfL ∘ θ
  have hCoeffF (θ : V → Cf) : coeffF θ = (fun y => chartCoeff (θ y)) :=
    funext (fun y => coverRead_value p bF (θ y))
  have hCoeffSmooth {θ : V → Cf} (h : ContDiffOn ℝ ∞ θ U) : ContDiffOn ℝ ∞ (coeffF θ) U :=
    cfL.contDiff.comp_contDiffOn h
  let actual (a : Core) (j : ℕ) :=
    CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis (fun _ => 1) (T a) j
  let nativeSum (a : Core) (q : P) := ∑ j : Fin (k+1), ‖actual a j.val q‖
  have hActual (a : Core) (j : ℕ) (q : P) : actual a j q =
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
        ad g q ASDDomains.coefficientBasis
          (AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref (T a) a.val.property.1 j q) := by
    have he := LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
      ad g Dref.val ASDDomains.coefficientBasis (fun _ => 1) (T a) j q
      (AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref (T a) a.val.property.1 j q)
      (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Aref Dref (T a) a.val.property.1 j q).symm
    simpa only [one_smul] using he
  have hn (a : Core) : MemLp (nativeSum a) 2 μ ∧
      eLpNorm (nativeSum a) 2 μ ≤ (k+1 : ENNReal) * ENNReal.ofReal ‖embed a‖ := by
    refine native_component_norm_sum μ (embed a) (fun j => actual a j.val) (fun j => a.val.property.2 j) ?_
    intro j
    exact (a.val.property.2 j).coeFn_toLp
  let cE : ENNReal := Dm ^ (1/2 : ℝ) * (k+1 : ENNReal)
  have hcE : cE ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hDm) (by simp)
  let M := cE.toReal + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hCM : cE ≤ ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_toReal hcE]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
  have hPullNorm (a : Core) : eLpNorm (nativeSum a ∘ pc) 2 flatOff ≤
      ENNReal.ofReal M * ENNReal.ofReal ‖embed a‖ := by
    calc
      _ ≤ eLpNorm (nativeSum a ∘ pc) 2 offQ := eLpNorm_mono_measure _ hOffLe
      _ ≤ Dm ^ (1/2 : ℝ) * eLpNorm (nativeSum a) 2 μ := hPull (nativeSum a) (hn a).1
      _ ≤ Dm ^ (1/2 : ℝ) * ((k+1 : ENNReal) * ENNReal.ofReal ‖embed a‖) :=
        mul_le_mul' le_rfl (hn a).2
      _ = cE * ENNReal.ofReal ‖embed a‖ := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul' hCM le_rfl
  run_tac liftM (recordBoundary "ACTUAL_NATIVE_CFC_NORMS_OF_ALL_ORIGINAL_JET_SLOTS")
  have hWord (w : List Dir) : ∃ B > (0 : ℝ), ∀ (a : Core) θ, lifted a θ →
      w.length ≤ k → ∀ z : Off, z.val ∈ Q →
        ‖jet w (coeffF θ) z.val‖ ≤ B * nativeSum a (pc z) := by
    obtain ⟨B,hB,hEst⟩ := same_original_raw_cover_mixed_derivative_bound_by_native_CFC_jets
      S hGeom s p (wordDirs w) (fun _ => 1) contDiffOn_const w.length Q hWcompact hWU
    obtain ⟨b,hb,hCoeffBound⟩ := coverRead_bound p bF
    refine ⟨b * B,mul_pos hb hB,?_⟩
    intro a θ hθ hw z hz
    have h := hEst (T a) a.val.property.1 θ hθ.1 hθ.2 z hz
    simp only [fixed_iterate_word] at h
    have hOne : (fun y : E4 => (1 : ℝ) • (θ y : OriginalCoverTensorSpace p)) = θ :=
      funext (fun y => one_smul ℝ (θ y))
    rw [hOne] at h
    have hSelected : ‖jet w θ z.val‖ ≤
        B * ∑ j : Fin (w.length+1), ‖actual a j.val (pc z)‖ := by
      refine h.trans_eq ?_
      apply congrArg (B * ·)
      apply Finset.sum_congr rfl
      intro j _
      exact congrArg (fun x => ‖x‖) (hActual a j.val (pc z)).symm
    have h' : ‖jet w θ z.val‖ ≤ B * nativeSum a (pc z) :=
      hSelected.trans (mul_le_mul_of_nonneg_left
        (shorter_norm_sum hw (fun j => ‖actual a j (pc z)‖) (fun _ => norm_nonneg _)) hB.le)
    have hmem : z.val ∈ U := hWU hz
    rw [jet_comp cfL hU hθ.1 w hmem]
    calc
      ‖cfL (jet w θ z.val)‖ ≤ b * ‖jet w θ z.val‖ := hCoeffBound _
      _ ≤ b * (B * nativeSum a (pc z)) := mul_le_mul_of_nonneg_left h' hb.le
      _ = _ := (mul_assoc _ _ _).symm
  choose b hb hbnd using hWord
  obtain ⟨B,hB,hBnd⟩ := finite_word_upper k b
  let D := B * M
  have hD : 0 < D := mul_pos hB hM
  have hCoreBound (word : List Dir) (hw : word.length ≤ k) (a : Core) (θ : V → Cf)
      (hθ : lifted a θ) (y : Lp F 2 flat)
      (hy : (fun z => y z) =ᵐ[flat] jet word (coeffF θ)) : ‖y‖ ≤ D * ‖embed a‖ := by
    refine ordinary_bound_from_pullback hOff.measurableSet hFlatOff y (jet word (coeffF θ)) hy
      (nativeSum a ∘ pc) hM.le (norm_nonneg _) (hPullNorm a) ?_ hB.le
    filter_upwards [hOW] with z hz
    have hN : 0 ≤ nativeSum a (pc z) := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    rw [Function.comp_apply,Real.norm_of_nonneg hN]
    exact (hbnd word a θ hθ hw z (subset_closure hz)).trans
      (mul_le_mul_of_nonneg_right (hBnd word hw) hN)
  run_tac liftM (recordBoundary "ACTUAL_ALL_FINITE_WORDS_BOUNDED_IN_THE_SAME_FLAT_MEASURE")

  let addCore : Core → Core → Core := nativeCoreAdd E J S.atlas g μ Aref Dref p k
  let smulCore : ℝ → Core → Core := nativeCoreSmul E J S.atlas g μ Aref Dref p k
  have addValue (a b : Core) : T (addCore a b) = T a + T b := rfl
  have smulValue (c : ℝ) (a : Core) : T (smulCore c a) = c • T a := rfl
  have addJet (a b : Core) : embed (addCore a b) = embed a + embed b :=
    nativeJetAdd E J S.atlas g μ Aref Dref p k a b
  have smulJet (c : ℝ) (a : Core) : embed (smulCore c a) = c • embed a :=
    nativeJetSmul E J S.atlas g μ Aref Dref p k c a
  have addLift (a b : Core) (f h : V → Cf) (hf : lifted a f) (hh : lifted b h) :
      lifted (addCore a b) (f+h) := by
    refine ⟨hf.1.add hh.1,?_⟩
    intro z vs
    change f z.val vs + h z.val vs = _
    rw [hf.2 z vs, hh.2 z vs, addValue, Pi.add_apply, _root_.add_apply, map_add]
  have smulLift (c : ℝ) (a : Core) (f : V → Cf) (hf : lifted a f) :
      lifted (smulCore c a) (c • f) := by
    refine ⟨hf.1.const_smul c,?_⟩
    intro z vs
    change c • f z.val vs = _
    rw [hf.2 z vs, smulValue, Pi.smul_apply, _root_.smul_apply, map_smul]
  have hReadExist (w : List Dir) (hw : w.length ≤ k) :
      ∃ read : X →L[ℝ] Lp F 2 flat, (∀ x, ‖read x‖ ≤ D * ‖x‖) ∧
        ∀ (a : Core) (x : X), x.val = embed a → ∀ θ, lifted a θ →
          (fun z => read x z) =ᵐ[flat] jet w (coeffF θ) := by
    let Rep (pair : Jnative × Lp F 2 flat) := ∃ a : Core, embed a = pair.1 ∧
      ∃ θ, lifted a θ ∧ (fun z => pair.2 z) =ᵐ[flat] jet w (coeffF θ)
    have fullRep (a : Core) : ∃ y : Lp F 2 flat, Rep (embed a,y) := by
      obtain ⟨θ,hθ⟩ := liftExists a
      have hf := jet_smooth hU (hCoeffSmooth hθ.1) w
      have hm : MemLp (jet w (coeffF θ)) 2 flat :=
        (compact_slot_mem hWcompact hWU hf.continuousOn).mono_measure
          (Measure.restrict_mono subset_closure le_rfl)
      exact ⟨hm.toLp _,a,rfl,θ,hθ,hm.coeFn_toLp⟩
    have repBound {pair : Jnative × Lp F 2 flat} (hp : Rep pair) :
        ‖pair.2‖ ≤ D * ‖pair.1‖ := by
      obtain ⟨a,ha,θ,hθ,hy⟩ := hp
      rw [← ha]
      exact hCoreBound w hw a θ hθ pair.2 hy
    have repZero : Rep (0,0) := by
      obtain ⟨a,ha⟩ : (0 : Jnative) ∈ Set.range embed :=
        AdjointCoreSubspace.jetRange_zero E J S.atlas g μ Aref Dref p k
      obtain ⟨y,hy⟩ := fullRep a
      have hnorm : ‖y‖ ≤ 0 := by simpa only [ha,norm_zero,mul_zero] using repBound hy
      have h0 : y = 0 := norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _))
      rwa [ha,h0] at hy
    let Wgraph : Submodule ℝ (Jnative × Lp F 2 flat) :=
      { carrier := {pair | Rep pair}
        zero_mem' := repZero
        add_mem' := by
          intro uv uv' huv huv'
          obtain ⟨a,ha,f,hf,hx⟩ := huv
          obtain ⟨b,hb,t,ht,hy⟩ := huv'
          have hAddCoeff : coeffF (f+t) = coeffF f + coeffF t :=
            funext (fun z => cfL.map_add (f z) (t z))
          have he : EqOn (jet w (coeffF (f+t))) (jet w (coeffF f) + jet w (coeffF t)) U := by
            rw [hAddCoeff]
            exact jet_add hU (hCoeffSmooth hf.1) (hCoeffSmooth ht.1) w
          refine ⟨addCore a b,(addJet a b).trans (congrArg₂ (·+·) ha hb),f+t,addLift a b f t hf ht,?_⟩
          exact ((Lp.coeFn_add ..).trans (hx.add hy)).trans
            (aeOnQ hW.measurableSet hWS he).symm
        smul_mem' := by
          intro c uv huv
          obtain ⟨a,ha,f,hf,hv⟩ := huv
          have hSmulCoeff : coeffF (c • f) = c • coeffF f :=
            funext (fun z => cfL.map_smul c (f z))
          have he : EqOn (jet w (coeffF (c • f))) (c • jet w (coeffF f)) U := by
            rw [hSmulCoeff]
            exact jet_smul hU (hCoeffSmooth hf.1) c w
          refine ⟨smulCore c a,(smulJet c a).trans (congrArg (c • ·) ha),c • f,smulLift c a f hf,?_⟩
          exact ((Lp.coeFn_smul c _).trans (hv.const_smul c)).trans
            (aeOnQ hW.measurableSet hWS he).symm }
    have hRange : {x : Jnative | ∃ y : Lp F 2 flat, (x,y) ∈ Wgraph} = range embed := by
      ext x
      constructor
      · rintro ⟨y,a,ha,_,_,_⟩
        exact ⟨a,ha⟩
      · rintro ⟨a,rfl⟩
        exact fullRep a
    have hXclosure : (X : Set Jnative) =
        closure {x : Jnative | ∃ y : Lp F 2 flat, (x,y) ∈ Wgraph} := by
      rw [hRange]
      exact hX
    obtain ⟨read,hr,hRel⟩ := bounded_read_on_native_closure Wgraph X hXclosure D
      (fun x => repBound x.property)
    refine ⟨read,hr,?_⟩
    intro a x hx θ hθ
    have hmem : MemLp (jet w (coeffF θ)) 2 flat :=
      (compact_slot_mem hWcompact hWU (jet_smooth hU (hCoeffSmooth hθ.1) w).continuousOn).mono_measure
        (Measure.restrict_mono subset_closure le_rfl)
    let y₀ := hmem.toLp (jet w (coeffF θ))
    have hG : (x.val,y₀) ∈ Wgraph := ⟨a,hx.symm,θ,hθ,hmem.coeFn_toLp⟩
    rw [hRel x y₀ hG]
    exact hmem.coeFn_toLp
  choose R hR hRead using hReadExist
  let read (w : List Dir) : X →L[ℝ] Lp F 2 flat :=
    if h : w.length ≤ k then R w h else 0
  have hReadBound (w : List Dir) (hw : w.length ≤ k) (x : X) :
      ‖read w x‖ ≤ D * ‖x‖ := by
    simpa only [read,dite_eq_left hw] using hR w hw x
  have hCoreRead (a : Core) (x : X) (hx : x.val = embed a) (θ : V → Cf)
      (hθ : lifted a θ) (w : List Dir) (hw : w.length ≤ k) :
      (fun z => read w x z) =ᵐ[flat] jet w (coeffF θ) := by
    simpa only [read,dite_eq_left hw] using hRead w hw a x hx θ hθ
  run_tac liftM (recordBoundary "ARBITRARY_ORDER_LINEAR_EXTENSIONS_OF_ACTUAL_NATIVE_CORE")
  have hDense (x : X) :
      ∃ (a : ℕ → Core) (xs : ℕ → X), (∀ n, (xs n).val = embed (a n)) ∧ Tendsto xs atTop (𝓝 x) := by
    have hx : x.val ∈ closure (range embed) := by
      change x.val ∈ Xnative
      rw [← hX]
      exact x.property
    obtain ⟨seq,hseq,hl⟩ := mem_closure_iff_seq_limit.mp hx
    choose a ha using hseq
    let xs (n : ℕ) : X := ⟨seq n,by
      change seq n ∈ (X : Set Jnative)
      rw [hX]
      exact subset_closure ⟨a n,ha n⟩⟩
    exact ⟨a,xs,fun n => (ha n).symm,tendsto_subtype_rng.mpr hl⟩
  have hWeak (x : X) (word : List Dir) (i : Dir) (hw : word.length < k)
      (v : V → F) (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) (hs : tsupport v ⊆ W) :
      (∫ y : V, inner ℝ (read (i::word) x y) (v y) ∂flat) =
        -(∫ y : V, inner ℝ (read word x y) (δ i v y) ∂flat) := by
    let left (x : X) := ∫ y : V, inner ℝ (read (i::word) x y) (v y) ∂flat
    let right (x : X) := -(∫ y : V, inner ℝ (read word x y) (δ i v y) ∂flat)
    have hL : Continuous left := (pair_continuous (hv.continuous.memLp_of_hasCompactSupport hc)).comp
      (read (i::word)).continuous
    have hDGlobal : Continuous (δ i v) :=
      (hv.continuous_fderiv (by simp)).clm_apply continuous_const
    have hDComp : HasCompactSupport (δ i v) := hc.fderiv_apply ℝ (dir i)
    have hR : Continuous right := ((pair_continuous (hDGlobal.memLp_of_hasCompactSupport hDComp)).comp
      (read word).continuous).neg
    obtain ⟨a,xs,he,hxs⟩ := hDense x
    have hh (n : ℕ) : left (xs n) = right (xs n) := by
      obtain ⟨θ,hθ⟩ := liftExists (a n)
      have h₀ := hCoreRead (a n) (xs n) (he n) θ hθ word (Nat.le_of_lt hw)
      have h₁ := hCoreRead (a n) (xs n) (he n) θ hθ (i::word) (Nat.succ_le_of_lt hw)
      have hVL : left (xs n) = ∫ y : V, inner ℝ (jet (i::word) (coeffF θ) y) (v y) ∂flat :=
        integral_congr_ae (h₁.mono fun y he => congrArg (fun t : F => inner ℝ t (v y)) he)
      have hVR : right (xs n) = -(∫ y : V, inner ℝ (jet word (coeffF θ) y) (δ i v y) ∂flat) :=
        congrArg Neg.neg (integral_congr_ae (h₀.mono fun y he => congrArg (fun t : F => inner ℝ t (δ i v y)) he))
      rw [hVL,hVR]
      exact local_weak hU hWS (jet_smooth hU (hCoeffSmooth hθ.1) word) hv hc hs i
    exact tendsto_nhds_unique ((hL.tendsto x).comp hxs)
      (((hR.tendsto x).comp hxs).congr (fun n => (hh n).symm))
  run_tac liftM (recordBoundary "ACTUAL_COMPACT_TEST_WEAK_IDENTITIES_ON_THE_CLOSED_GRAPH")

  let Z0 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p 0
  let At (q : P) :=
    ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 4) q) (ASDAdjoint.Fiber E q)
  let nativeRead (q : P) : At q →ₗ[ℝ] Z0 :=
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
    have hi := congrArg (fun v : Z0 => v (a,i)) he
    change CovariantSobolev.metricFiberCoefficient ad ASDDomains.coefficientBasis q
        (T₁ (fun j => bt (a j))) i =
      CovariantSobolev.metricFiberCoefficient ad ASDDomains.coefficientBasis q
        (T₂ (fun j => bt (a j))) i
    simp only [hFrame]
    exact hi
  have hInv (q : P) : ∃ inv : Z0 →ₗ[ℝ] At q, inv.comp (nativeRead q) = LinearMap.id :=
    (nativeRead q).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (hInject q))
  choose inv hinv using hInv
  let pullAt (z : Off) : At (pc z) →ₗ[ℝ] F :=
    { toFun := fun T => WithLp.toLp 2 (fun i : I => bF.repr (C.fiberIsometry z
        (T (fun j => ASDAdjoint.coverTangent ν C.chart z (dir (i.1 j))))) i.2)
      map_add' := by
        intro t t'
        apply PiLp.ext
        intro i
        let v : Fin p → TangentSpace (𝓡 4) (pc z) :=
          fun j => ASDAdjoint.coverTangent ν C.chart z (dir (i.1 j))
        change bF.repr (C.fiberIsometry z ((t+t') v)) i.2 =
          bF.repr (C.fiberIsometry z (t v)) i.2 + bF.repr (C.fiberIsometry z (t' v)) i.2
        simp only [_root_.add_apply, map_add]
        rfl
      map_smul' := by
        intro c t
        apply PiLp.ext
        intro i
        let v : Fin p → TangentSpace (𝓡 4) (pc z) :=
          fun j => ASDAdjoint.coverTangent ν C.chart z (dir (i.1 j))
        change bF.repr (C.fiberIsometry z ((c • t) v)) i.2 =
          c • bF.repr (C.fiberIsometry z (t v)) i.2
        simp only [_root_.smul_apply, map_smul]
        rfl }
  let Change (z : Off) : Z0 →L[ℝ] F :=
    ((pullAt z).comp (inv (pc z))).toContinuousLinearMap
  have hChange (z : Off) (T : Tensor) : Change z (nativeCoeff T (pc z)) = pulledCoeff T z := by
    have he : inv (pc z) (nativeRead (pc z) (T (pc z))) = T (pc z) :=
      LinearMap.congr_fun (hinv (pc z)) (T (pc z))
    change pullAt z (inv (pc z) (nativeRead (pc z) (T (pc z)))) = _
    rw [he]
    rfl
  let nativeZero (x : X) : Lp Z0 2 μ := x.val.ofLp 0
  have hCore0 (a : Core) : (fun q : P => (embed a).ofLp 0 q) =ᵐ[μ] nativeCoeff (T a) := by
    have hh : (fun q : P => (embed a).ofLp 0 q) =ᵐ[μ] actual a 0 :=
      (a.val.property.2 (0 : Fin (k+1))).coeFn_toLp
    refine hh.trans (Eventually.of_forall fun q => ?_)
    rw [hActual a 0 q, AdjointHigherCovariantJets.smoothJetTensor_zero]
    rfl
  have hCoreSame (a : Core) (x : X) (hx : x.val = embed a) :
      (fun z : Off => read [] x z.val) =ᵐ[mZ]
        fun z => Change z (nativeZero x (pc z)) := by
    obtain ⟨θ,hθ⟩ := liftExists a
    have hl := hIncQMP.ae (hCoreRead a x hx θ hθ [] (Nat.zero_le _))
    have hN : (fun q : P => nativeZero x q) =ᵐ[μ] nativeCoeff (T a) := by
      change (fun q : P => x.val.ofLp 0 q) =ᵐ[μ] nativeCoeff (T a)
      rw [hx]
      exact hCore0 a
    filter_upwards [hl,hNativeQMP.ae hN] with z hL hR
    change read [] x z.val = coeffF θ z.val at hL
    rw [hL,hR,hChange,hCoeffF]
    apply PiLp.ext
    intro j
    change bF.repr (θ z.val (fun i => dir (j.1 i))) j.2 = _
    rw [hθ.2]
  have hNativeContinuous : Continuous nativeZero :=
    (PiLp.continuous_apply 2 (fun j : Fin (k+1) =>
      Lp (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p j.val) 2 μ)
      0).comp continuous_subtype_val
  have hZero (x : X) : (fun z : Off => read [] x z.val) =ᵐ[mZ]
      (fun z => Change z (nativeZero x (pc z))) := by
    obtain ⟨a,xs,he,hxs⟩ := hDense x
    exact ae_eq_from_two_lp_limits hIncQMP hNativeQMP (fun v : F => v) (fun z v => Change z v)
      continuous_id (fun z => (Change z).continuous)
      (((read []).continuous.tendsto x).comp hxs) ((hNativeContinuous.tendsto x).comp hxs)
      (fun n => hCoreSame (a n) (xs n) (he n))
  run_tac liftM (recordBoundary "ACTUAL_NATIVE_CFC_ZERO_SLOT_AND_COVER_REPRESENTATIVE_LIMIT")
  refine ⟨D,hD,read,hReadBound,?_,hWeak,?_,?_⟩
  · intro a x hx θ hs hv word hw
    have h := hCoreRead a x hx θ ⟨hs,hv⟩ word hw
    rw [hCoeffF] at h
    exact h
  · intro x T hT
    filter_upwards [hZero x,hNativeQMP.ae hT] with z h₀ h₁
    change nativeCoeff T (pc z) = nativeZero x (pc z) at h₁
    rw [h₀,← h₁,hChange]
  · intro x word hw
    have hp : MemLp (fun q : V => read word x q) 2 phys :=
      ((Lp.memLp (read word x)).smul_measure hbρ).mono_measure hPhysLe
    exact ⟨hp.toLp _,hp.coeFn_toLp⟩

run_cmd recordBoundary "SAME_FLAT_AND_PHYSICAL_ORDERED_L2_VALUES"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDCompletedNativeTensorsHaveTheirActualFiniteFullCoverWeakCoordinateJets
