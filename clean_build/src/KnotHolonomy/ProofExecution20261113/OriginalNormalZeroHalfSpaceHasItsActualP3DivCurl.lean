import KnotHolonomy.FullContracts20261013.ASDAdjoint
import KnotHolonomy.ProofExecution20261113.OriginalCompactFieldsHaveTheirActualP3DivCurlEstimate
import KnotHolonomy.ProofExecution20261113.OriginalNormalZeroHalfSpaceJetsHaveTheirActualReflection
import KnotHolonomy.ProofExecution20261113.OriginalReflectedJetsHaveTheirActualSymmetricMollification
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereCapsHaveTheirActualAreaAndVolume

noncomputable section

open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal ContDiff BigOperators Pointwise

set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalZeroHalfSpaceHasItsActualP3DivCurl

open OriginalNormalZeroHalfSpaceJetsHaveTheirActualReflection (E E3 half atBoundary flatBasis)
open OriginalCompactFieldsHaveTheirActualP3DivCurlEstimate (divergence curl)

abbrev E4 := S4StereographicMetric.E4
abbrev V := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel

def flatRead (x : E4) : E :=
  (x 0, WithLp.toLp 2 (fun j : Fin 3 => x j.succ))

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

open OriginalNormalZeroHalfSpaceJetsHaveTheirActualReflection (reflect reflectionSign reflectedSlot)
open OriginalCompactFieldsHaveTheirActualP3DivCurlEstimate
  (the_same_compact_finite_dimensional_fields_have_their_actual_p3_div_curl_bound)

open private splitCoordinates splitCoordinates_preserves_volume from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereCapsHaveTheirActualAreaAndVolume

open private slot_lp from
  KnotHolonomy.ProofExecution20261113.OriginalNormalZeroHalfSpaceJetsHaveTheirActualReflection

private def splitLinear : E4 ≃ₗ[ℝ] E where
  toEquiv := (splitCoordinates 0).toEquiv
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def coordinateSplit : E4 ≃L[ℝ] E := splitLinear.toContinuousLinearEquiv

private theorem split_read (x : E4) : coordinateSplit x = flatRead x := by
  rfl

private theorem split_volume : MeasurePreserving coordinateSplit volume (volume : Measure E) :=
  splitCoordinates_preserves_volume 0

private theorem split_basis (j : Fin 4) : coordinateSplit (S4StereographicMetric.basis j) = flatBasis j := by
  rw [split_read]
  refine Fin.cases ?_ (fun i => ?_) j
  · apply Prod.ext
    · simp [flatRead, S4StereographicMetric.basis, flatBasis, EuclideanSpace.single]
    · ext i
      simp [flatRead, S4StereographicMetric.basis, flatBasis, EuclideanSpace.single]
  · apply Prod.ext
    · simp [flatRead, S4StereographicMetric.basis, flatBasis, EuclideanSpace.single, PiLp.single_apply]
    · ext k
      simp [flatRead, S4StereographicMetric.basis, flatBasis, EuclideanSpace.single, PiLp.single_apply]

private theorem pi_norm_scale {ι M N : Type*} [Fintype ι] [SeminormedAddCommGroup M]
    [SeminormedAddCommGroup N] {r : ℝ} (hr : 0 < r) (u : ι → M) (v : ι → N)
    (hu : ∀ i, ‖u i‖ = r * ‖v i‖) : ‖u‖ = r * ‖v‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (mul_nonneg hr.le (norm_nonneg _))).2 fun i =>
      (hu i).le.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) hr.le)
  · have h : ‖v‖ ≤ ‖u‖ / r := by
      apply (pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) hr.le)).2
      intro i
      apply (le_div_iff₀ hr).2
      rw [mul_comm, ← hu i]
      exact norm_le_pi_norm u i
    exact (mul_comm r ‖v‖).le.trans ((le_div_iff₀ hr).1 h)

local instance three_fact : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

private abbrev μ : Measure E := volume
private abbrev ν : Measure E := μ.restrict half
private abbrev μ₄ : Measure E4 := volume
private abbrev U := Lp V 3 μ
private abbrev H := Lp V 3 ν
private abbrev U₄ := Lp V 3 μ₄
private abbrev Jets := Fin 4 → Fin 4 → U
private abbrev HalfJets := Fin 4 → Fin 4 → H
private abbrev Jets₄ := Fin 4 → Fin 4 → U₄

private abbrev directional (f : E → V) (j : Fin 4) (x : E) :=
  fderiv ℝ f x (flatBasis j)

private abbrev testDirection (f : E → ℝ) (j : Fin 4) (x : E) :=
  fderiv ℝ f x (flatBasis j)

private abbrev Reads (f : Fin 4 → E → V) (J : Jets) : Prop :=
  ∀ j i, (fun x : E => J j i x) =ᵐ[μ] directional (f i) j

private abbrev CompactSmooth (f : Fin 4 → E → V) : Prop :=
  ∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i)

private abbrev FullBound (C : ℝ) (J : Jets) : Prop :=
  ‖J‖ ≤ C * (‖divergence J‖ + ‖curl J‖)

private abbrev FlatLimit (C : ℝ) : Prop :=
  ∀ (J : Jets) (Jₙ : ℕ → Jets) (fₙ : ℕ → Fin 4 → E → V),
    (∀ n, CompactSmooth (fₙ n)) → (∀ n, Reads (fₙ n) (Jₙ n)) →
    Tendsto Jₙ atTop (𝓝 J) → FullBound C J

private def pull : U →ₗᵢ[ℝ] U₄ := Lp.compMeasurePreservingₗᵢ ℝ coordinateSplit split_volume

private abbrev pullJets (J : Jets) : Jets₄ := fun j i => pull (J j i)

private theorem pullJets_continuous : Continuous pullJets := by
  apply continuous_pi
  intro j
  apply continuous_pi
  intro i
  have hji : Continuous (fun a : Jets => a j i) :=
    (continuous_apply i : Continuous (fun row : Fin 4 → U => row i)).comp (continuous_apply j)
  exact pull.continuous.comp hji

private theorem pullJets_norm (J : Jets) : ‖pullJets J‖ = ‖J‖ := by
  have h : ‖pullJets J‖ = 1 * ‖J‖ := by
    apply pi_norm_scale zero_lt_one
    intro j
    apply pi_norm_scale zero_lt_one
    intro i
    rw [one_mul]
    exact pull.norm_map _
  rwa [one_mul] at h

private theorem pullJets_div_norm (J : Jets) : ‖divergence (pullJets J)‖ = ‖divergence J‖ := by
  have h : divergence (pullJets J) = pull (divergence J) :=
    (map_sum pull.toLinearMap (fun i : Fin 4 => J i i) Finset.univ).symm
  rw [h, pull.norm_map]

private theorem pullJets_curl_norm (J : Jets) : ‖curl (pullJets J)‖ = ‖curl J‖ := by
  have h : curl (pullJets J) = pullJets (curl J) := by
    funext j i
    exact (map_sub pull.toLinearMap (J j i) (J i j)).symm
  rw [h, pullJets_norm]

private theorem pull_directional {f : E → V} (hf : ContDiff ℝ ∞ f) (j : Fin 4) (x : E4) :
    fderiv ℝ (f ∘ coordinateSplit) x (S4StereographicMetric.basis j) =
      directional f j (coordinateSplit x) := by
  have hD : fderiv ℝ (coordinateSplit : E4 → E) x = coordinateSplit.toContinuousLinearMap :=
    coordinateSplit.toContinuousLinearMap.fderiv
  rw [fderiv_comp x (hf.differentiable (by simp) (coordinateSplit x))
    coordinateSplit.toContinuousLinearMap.differentiableAt, hD]
  change fderiv ℝ f (coordinateSplit x) (coordinateSplit (S4StereographicMetric.basis j)) =
    directional f j (coordinateSplit x)
  rw [split_basis]

private theorem pull_read {f : Fin 4 → E → V} {J : Jets}
    (hf : CompactSmooth f) (hJ : Reads f J) (j i : Fin 4) :
    (fun x : E4 => pullJets J j i x) =ᵐ[μ₄]
      fun x => fderiv ℝ (f i ∘ coordinateSplit) x (S4StereographicMetric.basis j) := by
  have ha := (Lp.coeFn_compMeasurePreserving (J j i) split_volume).trans
    (split_volume.quasiMeasurePreserving.ae_eq_comp (hJ j i))
  filter_upwards [ha] with x hx
  exact hx.trans (pull_directional (hf i).1 j x).symm

private theorem flat_limit_exists : ∃ C : ℝ, 0 < C ∧ FlatLimit C := by
  obtain ⟨C, hC, _, hLimit⟩ :=
    the_same_compact_finite_dimensional_fields_have_their_actual_p3_div_curl_bound V
  refine ⟨C,hC,?_⟩
  intro J Jₙ fₙ hSmooth hReads hStrong
  have h := hLimit (pullJets J) (fun n => pullJets (Jₙ n))
    (fun n i => fₙ n i ∘ coordinateSplit)
    (fun n i => ⟨(hSmooth n i).1.comp coordinateSplit.toContinuousLinearMap.contDiff,
      (hSmooth n i).2.comp_homeomorph coordinateSplit.toHomeomorph⟩)
    (fun n => pull_read (hSmooth n) (hReads n))
    ((pullJets_continuous.tendsto J).comp hStrong)
  simpa only [pullJets_norm, pullJets_div_norm, pullJets_curl_norm] using h

private theorem flat_compact (C : ℝ) (hLimit : FlatLimit C) {f : Fin 4 → E → V}
    (hf : CompactSmooth f) : ∃ J : Jets, Reads f J ∧ FullBound C J := by
  have hLp (j i : Fin 4) : MemLp (directional (f i) j) 3 μ := by
    have hDerivative : ContDiff ℝ ∞ (directional (f i) j) :=
      (ContinuousLinearMap.apply ℝ V (flatBasis j)).contDiff.comp
        ((hf i).1.fderiv_right (by simp))
    exact hDerivative.continuous.memLp_of_hasCompactSupport ((hf i).2.fderiv_apply ℝ (flatBasis j))
  let J : Jets := fun j i => (hLp j i).toLp (directional (f i) j)
  have hJ : Reads f J := fun j i => (hLp j i).coeFn_toLp
  exact ⟨J,hJ,hLimit J (fun _ => J) (fun _ => f) (fun _ => hf) (fun _ => hJ) tendsto_const_nhds⟩


private abbrev scale : ℝ := ((2 : ℝ≥0∞) ^ ((3 : ℝ≥0∞).toReal⁻¹)).toReal

private theorem scale_pos : 0 < scale := by
  unfold scale
  rw [← ENNReal.toReal_rpow]
  exact Real.rpow_pos_of_pos (by norm_num) _

private theorem reflection_signs (j i : Fin 4) :
    reflectionSign j * reflectionSign i = 1 ∨ reflectionSign j * reflectionSign i = -1 := by
  by_cases hj : j = 0 <;> by_cases hi : i = 0 <;> simp [reflectionSign, hj, hi]

private theorem reflected_norm (s : ℝ) (hs : s = 1 ∨ s = -1) {f : E → V}
    {a : H} {b : U} (ha : (fun x : E => a x) =ᵐ[ν] f)
    (hb : (fun x : E => b x) =ᵐ[μ] reflectedSlot s f) :
    ‖b‖ = scale * ‖a‖ := by
  have hf : MemLp f 3 ν := MemLp.ae_eq ha (Lp.memLp a)
  have h := (slot_lp (3 : ℝ≥0∞) (Or.inr rfl) s hs f hf).2.2
  change (eLpNorm (fun x => b x) 3 μ).toReal =
    scale * (eLpNorm (fun x => a x) 3 ν).toReal
  rw [eLpNorm_congr_ae hb, eLpNorm_congr_ae ha, h, ENNReal.toReal_mul]

private theorem divergence_read {m : Measure E} (A : Fin 4 → Fin 4 → Lp V 3 m)
    (g : Fin 4 → Fin 4 → E → V)
    (hg : ∀ j i, (fun x => A j i x) =ᵐ[m] g j i) :
    (fun x => divergence A x) =ᵐ[m] fun x => ∑ i : Fin 4, g i i x := by
  have hAll : ∀ᵐ x ∂m, ∀ i : Fin 4, A i i x = g i i x :=
    Filter.eventually_all.2 fun i => hg i i
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i : Fin 4 => A i i),hAll] with x hx h
  unfold divergence
  rw [hx]
  simp only [Finset.sum_apply, h]

private theorem curl_read {m : Measure E} (A : Fin 4 → Fin 4 → Lp V 3 m)
    (g : Fin 4 → Fin 4 → E → V)
    (hg : ∀ j i, (fun x => A j i x) =ᵐ[m] g j i) (j i : Fin 4) :
    (fun x => curl A j i x) =ᵐ[m] fun x => g j i x - g i j x :=
  (Lp.coeFn_sub (A j i) (A i j)).trans ((hg j i).sub (hg i j))

private abbrev WeakHalfRows (a : Fin 4 → E → V) (J : Fin 4 → Fin 4 → E → V)
    (tr : Fin 4 → E3 → V) : Prop :=
  ∀ (ψ : E → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ j i : Fin 4,
    Integrable (fun x : E => ψ x • J j i x) ν ∧
    Integrable (fun x : E => testDirection ψ j x • a i x) ν ∧
    Integrable (fun y : E3 => ψ (atBoundary y) • tr i y) volume ∧
    (∫ x : E, ψ x • J j i x ∂ν) +
      (∫ x : E, testDirection ψ j x • a i x ∂ν) =
        if j = 0 then -(∫ y : E3, ψ (atBoundary y) • tr i y) else 0

private theorem half_bound (C : ℝ) (hLimit : FlatLimit C) :
    ∀ (a : Fin 4 → E → V) (J : Fin 4 → Fin 4 → E → V) (tr : Fin 4 → E3 → V) (Jplus : HalfJets),
      (∀ i, MemLp (a i) 3 ν ∧ MemLp (tr i) 3 volume) →
      (∀ j i, MemLp (J j i) 3 ν ∧ (fun x : E => Jplus j i x) =ᵐ[ν] J j i) →
      WeakHalfRows a J tr → tr 0 =ᵐ[volume] (0 : E3 → V) →
      ∀ K : Set E, IsCompact K →
        (∀ i, Function.support (a i) ∩ half ⊆ K) →
        (∀ j i, Function.support (J j i) ∩ half ⊆ K) →
        ‖Jplus‖ ≤ C * (‖divergence Jplus‖ + ‖curl Jplus‖) := by
  intro a J tr Jplus hData hJ hWeak hNormal K hK hSupA hSupJ
  let F (i : Fin 4) := reflectedSlot (reflectionSign i) (a i)
  let G (j i : Fin 4) := reflectedSlot (reflectionSign j * reflectionSign i) (J j i)
  have hReflection :=
    OriginalNormalZeroHalfSpaceJetsHaveTheirActualReflection.the_same_normal_zero_half_space_field_has_its_actual_reflected_weak_jets
      V (3 : ℝ≥0∞) (Or.inr rfl) a J tr hData (fun j i => (hJ j i).1) hWeak hNormal
  obtain ⟨hF,hG,hWeakFull,hCurl,hDiv,hSupport⟩ := hReflection
  obtain ⟨hSupportF,hSupportG⟩ := hSupport K hK hSupA hSupJ
  let W := K ∪ reflect '' K
  have hW : IsCompact W := hK.union (hK.image
    OriginalNormalZeroHalfSpaceJetsHaveTheirActualReflection.the_original_flat_collar_reflection_preserves_its_volume_and_directions.2.1.continuous)
  have hFLp (i : Fin 4) : MemLp (F i) 3 μ := (hF i).1
  have hGLp (j i : Fin 4) : MemLp (G j i) 3 μ := (hG j i).1
  let extJ : Jets := fun j i => (hGLp j i).toLp (G j i)
  have hRepG (j i : Fin 4) : (fun x => extJ j i x) =ᵐ[μ] G j i := (hGLp j i).coeFn_toLp
  obtain ⟨η,_,hMollify⟩ :=
    OriginalReflectedJetsHaveTheirActualSymmetricMollification.the_same_reflected_weak_jets_have_their_actual_symmetric_mollification
  let smoothF (n : ℕ) (i : Fin 4) (x : E) := ∫ y : E, η n y • F i (x - y) ∂μ
  have hMol := hMollify V (3 : ℝ≥0∞) (Or.inr rfl) W hW F G hFLp hGLp
    (fun i => ⟨(hSupportF i).1,(hF i).2.2.1⟩)
    (fun j i => (hSupportG j i).1) hWeakFull
  obtain ⟨hSmoothF,hSmoothG,_,_,Jₙ,_,hReadsG,_,hStrong⟩ := hMol
  have hApproxRead (n : ℕ) : Reads (smoothF n) (Jₙ n) := by
    intro j i
    have hDeriv := (hSmoothG n j i).2.2.2
    filter_upwards [hReadsG n j i] with x hx
    exact hx.trans (hDeriv x).symm
  have hEstimate := hLimit extJ Jₙ smoothF
    (fun n i => ⟨(hSmoothF n i).1, (hSmoothF n i).2.1⟩) hApproxRead hStrong
  have hReprHalf (j i : Fin 4) : (fun x => Jplus j i x) =ᵐ[ν] J j i := (hJ j i).2
  have hJetNorm : ‖extJ‖ = scale * ‖Jplus‖ := by
    apply pi_norm_scale scale_pos
    intro j
    apply pi_norm_scale scale_pos
    intro i
    exact reflected_norm _ (reflection_signs j i) (hReprHalf j i) (hRepG j i)
  have hDivNorm : ‖divergence extJ‖ = scale * ‖divergence Jplus‖ :=
    reflected_norm (1 : ℝ) (Or.inl rfl)
      (divergence_read Jplus J hReprHalf)
      ((divergence_read extJ G hRepG).trans (Eventually.of_forall (congrFun hDiv)))
  have hCurlNorm : ‖curl extJ‖ = scale * ‖curl Jplus‖ := by
    apply pi_norm_scale scale_pos
    intro j
    apply pi_norm_scale scale_pos
    intro i
    exact reflected_norm _ (reflection_signs j i)
      (curl_read Jplus J hReprHalf j i)
      ((curl_read extJ G hRepG j i).trans (Eventually.of_forall (congrFun (hCurl j i))))
  unfold FullBound at hEstimate
  rw [hJetNorm, hDivNorm, hCurlNorm, ← mul_add, mul_left_comm C scale] at hEstimate
  exact le_of_mul_le_mul_left hEstimate scale_pos



theorem the_actual_flat_read_preserves_its_measure_and_ordered_basis :
  ∃ L : E4 ≃L[ℝ] E,
    (∀ x, L x = flatRead x) ∧ MeasurePreserving L volume (volume : Measure E) ∧
    (∀ j, L (S4StereographicMetric.basis j) = flatBasis j) :=
  ⟨coordinateSplit, split_read, split_volume, split_basis⟩

theorem the_same_flat_and_half_space_jets_have_their_actual_p3_div_curl_bound :
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  let ν := (volume : Measure E).restrict half
  let ν₀ : Measure E3 := volume
  let U := Lp V 3 (volume : Measure E)
  let H := Lp V 3 ν
  let Jet := Fin 4 → Fin 4 → U
  let HJet := Fin 4 → Fin 4 → H
  let D := fun (f : E → V) (j : Fin 4) (x : E) => fderiv ℝ f x (flatBasis j)
  let d := fun (f : E → ℝ) (j : Fin 4) (x : E) => fderiv ℝ f x (flatBasis j)
  let read := fun (f : Fin 4 → E → V) (J : Jet) =>
    ∀ j i, (fun x : E => J j i x) =ᵐ[volume] D (f i) j
  ∃ C : ℝ, 0 < C ∧
    (∀ (f : Fin 4 → E → V), (∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i)) →
      ∃ J : Jet, read f J ∧ ‖J‖ ≤ C * (‖divergence J‖ + ‖curl J‖)) ∧
    (∀ (J : Jet) (Jₙ : ℕ → Jet) (fₙ : ℕ → Fin 4 → E → V),
      (∀ n i, ContDiff ℝ ∞ (fₙ n i) ∧ HasCompactSupport (fₙ n i)) →
      (∀ n, read (fₙ n) (Jₙ n)) → Tendsto Jₙ atTop (𝓝 J) →
      ‖J‖ ≤ C * (‖divergence J‖ + ‖curl J‖)) ∧
    ∀ (a : Fin 4 → E → V) (J : Fin 4 → Fin 4 → E → V) (tr : Fin 4 → E3 → V) (Jplus : HJet),
      (∀ i, MemLp (a i) 3 ν ∧ MemLp (tr i) 3 ν₀) →
      (∀ j i, MemLp (J j i) 3 ν ∧ (fun x : E => Jplus j i x) =ᵐ[ν] J j i) →
      (∀ (ψ : E → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ j i : Fin 4,
        Integrable (fun x : E => ψ x • J j i x) ν ∧
        Integrable (fun x : E => d ψ j x • a i x) ν ∧
        Integrable (fun y : E3 => ψ (atBoundary y) • tr i y) ν₀ ∧
        (∫ x : E, ψ x • J j i x ∂ν) + (∫ x : E, d ψ j x • a i x ∂ν) =
          if j = 0 then -(∫ y : E3, ψ (atBoundary y) • tr i y ∂ν₀) else 0) →
      tr 0 =ᵐ[ν₀] (0 : E3 → V) →
      ∀ K : Set E, IsCompact K →
        (∀ i, Function.support (a i) ∩ half ⊆ K) →
        (∀ j i, Function.support (J j i) ∩ half ⊆ K) →
        ‖Jplus‖ ≤ C * (‖divergence Jplus‖ + ‖curl Jplus‖) := by
  obtain ⟨C,hC,hLimit⟩ := flat_limit_exists
  exact ⟨C,hC,(fun f hf => flat_compact C hLimit hf),hLimit,half_bound C hLimit⟩

#print axioms the_actual_flat_read_preserves_its_measure_and_ordered_basis
#print axioms the_same_flat_and_half_space_jets_have_their_actual_p3_div_curl_bound

end KnotHolonomy.ProofExecution20261113.OriginalNormalZeroHalfSpaceHasItsActualP3DivCurl
