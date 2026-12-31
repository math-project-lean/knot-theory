import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyToriHaveTheirActualSheetJacobians
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeVolumeCoordinates
import KnotHolonomy.Dots.Development.SphereIntegration.ConeDivergenceGeometry
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
open Set Filter Function Manifold MeasureTheory
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open scoped Manifold ContDiff Topology BigOperators ENNReal Classical

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyToriHaveTheirActualConeSheetTranspose

universe u v

private abbrev D := ℝ × ℂ
private abbrev ID := 𝓘(ℝ, D)
private abbrev IY := 𝓡 3
private abbrev IR := 𝓘(ℝ, R3)

private def sourceInCoordinates {K : Representative} (L : D ≃L[ℝ] R3)
    (H : OpenPartialHomeomorph D (Complement K)) : Set R3 :=
  {x | L.symm x ∈ H.source}

private def targetInCoordinates {K : Representative} (z₀ : Circle)
    (H : OpenPartialHomeomorph D (Complement K)) : Set R3 :=
  complementCoordinates K z₀ '' H.target

private def forwardInCoordinates {K : Representative} (z₀ : Circle)
    (L : D ≃L[ℝ] R3) (q : D → Complement K) (x : R3) : R3 :=
  complementCoordinates K z₀ (q (L.symm x))

private def inverseInCoordinates {K : Representative} (z₀ : Circle)
    (L : D ≃L[ℝ] R3) (H : OpenPartialHomeomorph D (Complement K)) (y : R3) : R3 :=
  if h : y ∈ complementCoordinateOpen K z₀ then
    L (H.symm ((complementCoordinateDiffeomorph K z₀).symm ⟨y, h⟩))
  else 0

private def jacobian {K : Representative} (ν : ℝ) (z₀ : Circle) (L : D ≃L[ℝ] R3)
    (H : OpenPartialHomeomorph D (Complement K)) (p : Complement K) : ℝ :=
  |LinearMap.det (fderiv ℝ (inverseInCoordinates z₀ L H) (complementCoordinates K z₀ p)).toLinearMap| /
    nativeConeCoordinateDensity K ν z₀ p

private def trueCoefficient {K : Representative} (ν : ℝ) (z₀ : Circle) (L : D ≃L[ℝ] R3)
    (H : OpenPartialHomeomorph D (Complement K)) (p : Complement K) : ℝ≥0∞ :=
  if p ∈ H.target then ENNReal.ofReal (jacobian ν z₀ L H p) else 0

private theorem inverse_at_native {K : Representative} (z₀ : Circle)
    (L : D ≃L[ℝ] R3) (H : OpenPartialHomeomorph D (Complement K)) (p : Complement K) :
    inverseInCoordinates z₀ L H (complementCoordinates K z₀ p) = L (H.symm p) := by
  rw [inverseInCoordinates, dite_eq_left (complementCoordinates_mem K z₀ p)]
  change L (H.symm ((complementCoordinateDiffeomorph K z₀).symm
    (complementCoordinateDiffeomorph K z₀ p))) = _
  rw [(complementCoordinateDiffeomorph K z₀).symm_apply_apply]

private theorem determinant_smooth :
    ContDiff ℝ ∞ (fun L : R3 →L[ℝ] R3 => LinearMap.det L.toLinearMap) := by
  let b := Pi.basisFun ℝ (Fin 3)
  have he : (fun L : R3 →L[ℝ] R3 => LinearMap.det L.toLinearMap) =
      (fun L : R3 →L[ℝ] R3 => Matrix.det (Matrix.of (fun i j : Fin 3 => L (b j) i))) := by
    funext L
    rw [← LinearMap.det_toMatrix b]
    congr 1
    ext i j
    simp only [LinearMap.toMatrix_apply, Matrix.of_apply, b, Pi.basisFun_repr, ContinuousLinearMap.coe_coe]
  rw [he]
  simp_rw [Matrix.det_apply', Matrix.of_apply]
  apply ContDiff.sum
  intro σ _
  apply contDiff_const.mul
  apply contDiff_prod
  intro i _
  exact (ContinuousLinearMap.proj (σ i) : R3 →L[ℝ] ℝ).contDiff.comp
    (contDiff_id.clm_apply contDiff_const)

private theorem sheet_native_regularity {K : Representative} (ν : ℝ) (hν : ν ≠ 0) (z₀ : Circle)
    (L : D ≃L[ℝ] R3) (H : OpenPartialHomeomorph D (Complement K))
    (hT : IsOpen (targetInCoordinates z₀ H))
    (hG : ContDiffOn ℝ ∞ (inverseInCoordinates z₀ L H) (targetInCoordinates z₀ H))
    (hPos : ∀ y ∈ targetInCoordinates z₀ H,
      0 < |LinearMap.det (fderiv ℝ (inverseInCoordinates z₀ L H) y).toLinearMap|) :
    ContMDiffOn IY ID ∞ H.symm H.target ∧
      ContMDiffOn IY 𝓘(ℝ, ℝ) ∞ (jacobian ν z₀ L H) H.target ∧
      ∀ p ∈ H.target, 0 < jacobian ν z₀ L H p := by
  let e := complementCoordinates K z₀
  let G := inverseInCoordinates z₀ L H
  let T := targetInCoordinates z₀ H
  have hE : ContMDiff IY IR ∞ e := complementCoordinates_contMDiff K z₀
  have hm : MapsTo e H.target T := fun p hp => ⟨p, hp, rfl⟩
  have hGNative : ContMDiffOn IY IR ∞ (G ∘ e) H.target :=
    hG.contMDiffOn.comp hE.contMDiffOn hm
  have hH : ContMDiffOn IY ID ∞ (L.symm ∘ G ∘ e) H.target :=
    L.symm.contDiff.contMDiff.comp_contMDiffOn hGNative
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ G) T :=
    (contDiffOn_infty_iff_fderiv_of_isOpen hT).mp hG |>.2
  have hDet : ContDiffOn ℝ ∞ (fun y : R3 => LinearMap.det (fderiv ℝ G y).toLinearMap) T :=
    determinant_smooth.comp_contDiffOn hD
  have hAbs : ContDiffOn ℝ ∞ (fun y : R3 => |LinearMap.det (fderiv ℝ G y).toLinearMap|) T :=
    hDet.abs (fun y hy => abs_pos.mp (hPos y hy))
  refine ⟨hH.congr ?_, ?_, ?_⟩
  · intro p _
    change H.symm p = L.symm (G (e p))
    rw [show G (e p) = L (H.symm p) from inverse_at_native z₀ L H p, L.symm_apply_apply]
  · have hC := hAbs.contMDiffOn.comp hE.contMDiffOn hm
    have hR := (nativeConeCoordinateDensity_inv_contMDiff K hν z₀).contMDiffOn (s := H.target)
    have hEq : jacobian ν z₀ L H =
        ((fun y : R3 => |LinearMap.det (fderiv ℝ G y).toLinearMap|) ∘ e) *
          (fun p => (nativeConeCoordinateDensity K ν z₀ p)⁻¹) := by
      funext p
      simp only [jacobian, div_eq_mul_inv, Pi.mul_apply, Function.comp_apply]
      rfl
    rw [hEq]
    exact hC.mul hR
  · intro p hp
    exact div_pos (hPos (e p) (hm hp)) (nativeConeCoordinateDensity_pos K hν z₀ p)

private theorem coefficient_measurable {K : Representative} (ν : ℝ) (z₀ : Circle)
    (L : D ≃L[ℝ] R3) (H : OpenPartialHomeomorph D (Complement K))
    (hJ : ContMDiffOn IY 𝓘(ℝ, ℝ) ∞ (jacobian ν z₀ L H) H.target) :
    Measurable (trueCoefficient ν z₀ L H) := by
  have hSub : Measurable (fun p : H.target => ENNReal.ofReal (jacobian ν z₀ L H p)) :=
    hJ.continuousOn.domRestrict.measurable.ennreal_ofReal
  let a : H.target → ℝ≥0∞ := fun p => ENNReal.ofReal (jacobian ν z₀ L H p)
  let b : Complement K → ℝ≥0∞ := Subtype.val.extend a (fun _ => 0)
  have hs := MeasurableEmbedding.subtype_coe H.open_target.measurableSet
  have hB : Measurable b := hs.measurable_extend hSub measurable_const
  have hEq : trueCoefficient ν z₀ L H = b := by
    funext p
    by_cases hp : p ∈ H.target
    · rw [trueCoefficient, ite_eq_left hp]
      exact (hs.injective.extend_apply a (fun _ => 0) ⟨p, hp⟩).symm
    · rw [trueCoefficient, ite_eq_right hp]
      symm
      exact Function.extend_apply' a (fun _ => 0) p (fun ⟨x, hx⟩ => hp (hx ▸ x.property))
  exact hEq.symm ▸ hB

private theorem native_density_at_coordinates (K : Representative) (ν : ℝ) (z₀ : Circle)
    (p : Complement K) :
    patchedConeCoordinateVolumeDensity K ν z₀ (complementCoordinates K z₀ p) =
      ENNReal.ofReal (nativeConeCoordinateDensity K ν z₀ p) := by
  rw [patchedConeCoordinateVolumeDensity, dite_eq_left (complementCoordinates_mem K z₀ p)]
  change ENNReal.ofReal (Real.sqrt (patchedConeCoordinateGram K ν z₀
    ((complementCoordinateDiffeomorph K z₀).symm (complementCoordinateDiffeomorph K z₀ p))).det) = _
  rw [(complementCoordinateDiffeomorph K z₀).symm_apply_apply,
    ← nativeConeCoordinateDensity_eq_sqrt_det]


private theorem map_density_comp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {e : X → Y} (he : Measurable e) {c : Y → ℝ≥0∞} (hc : Measurable c) :
    Measure.map e (μ.withDensity (c ∘ e)) = (Measure.map e μ).withDensity c := by
  apply Measure.ext_of_lintegral
  intro g hg
  calc
    _ = ∫⁻ x, (g ∘ e) x ∂μ.withDensity (c ∘ e) :=
      lintegral_map (f := g) (g := e) (μ := μ.withDensity (c ∘ e)) hg he
    _ = ∫⁻ x, (c ∘ e) x * (g ∘ e) x ∂μ :=
      lintegral_withDensity_eq_lintegral_mul _ (hc.comp he) (hg.comp he)
    _ = ∫⁻ y, c y * g y ∂Measure.map e μ :=
      (lintegral_map (f := c * g) (g := e) (μ := μ) (hc.mul hg) he).symm
    _ = _ := (lintegral_withDensity_eq_lintegral_mul _ hc hg).symm

private theorem native_measure_pushforward {K : Representative} (ν : ℝ) (hν : ν ≠ 0) (z₀ : Circle)
    (L : D ≃L[ℝ] R3) (hL : MeasurePreserving L (volume : Measure D) (volume : Measure R3))
    (q : D → Complement K) (H : OpenPartialHomeomorph D (Complement K))
    (hValue : EqOn H q H.source)
    (hU : IsOpen (sourceInCoordinates L H)) (hT : IsOpen (targetInCoordinates z₀ H))
    (hF : ContDiffOn ℝ ∞ (forwardInCoordinates z₀ L q) (sourceInCoordinates L H))
    (hJ : ContMDiffOn IY 𝓘(ℝ, ℝ) ∞ (jacobian ν z₀ L H) H.target)
    (hCV : Measure.map (forwardInCoordinates z₀ L q)
      ((volume : Measure R3).restrict (sourceInCoordinates L H)) =
      ((volume : Measure R3).restrict (targetInCoordinates z₀ H)).withDensity
        (fun y => ENNReal.ofReal |LinearMap.det (fderiv ℝ (inverseInCoordinates z₀ L H) y).toLinearMap|)) :
    Measure.map q ((volume : Measure D).restrict H.source) =
      (patchedConeMeasure K ν).withDensity (trueCoefficient ν z₀ L H) := by
  let e := complementCoordinates K z₀
  let U := sourceInCoordinates L H
  let T := targetInCoordinates z₀ H
  let f := forwardInCoordinates z₀ L q
  let j : R3 → ℝ≥0∞ := fun y =>
    ENNReal.ofReal |LinearMap.det (fderiv ℝ (inverseInCoordinates z₀ L H) y).toLinearMap|
  let ρ := patchedConeCoordinateVolumeDensity K ν z₀
  let c := trueCoefficient ν z₀ L H
  let c' : R3 → ℝ≥0∞ := e.extend c (fun _ => 0)
  let m := (volume : Measure D).restrict H.source
  have he : MeasurableEmbedding e := complementCoordinates_measurableEmbedding K z₀
  have hLemb : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  have hPre : L ⁻¹' U = H.source := by
    ext x
    change L.symm (L x) ∈ H.source ↔ x ∈ H.source
    rw [L.symm_apply_apply]
  have hLmap : Measure.map L m = (volume : Measure R3).restrict U := by
    have h := (hL.restrict_preimage_emb hLemb U).map_eq
    rwa [hPre] at h
  have hQc : ContinuousOn q H.source := H.continuousOn_toFun.congr hValue.symm
  have hQm : AEMeasurable q m :=
    aemeasurable_restrict_of_measurable_subtype H.open_source.measurableSet hQc.domRestrict.measurable
  have hFm : AEMeasurable f ((volume : Measure R3).restrict U) :=
    aemeasurable_restrict_of_measurable_subtype hU.measurableSet hF.continuousOn.domRestrict.measurable
  have hFm' : AEMeasurable f (Measure.map L m) := by rwa [hLmap]
  have hComp : e ∘ q = f ∘ L := by
    funext x
    change e (q x) = e (q (L.symm (L x)))
    rw [L.symm_apply_apply]
  have hLeft : Measure.map e (Measure.map q m) = ((volume : Measure R3).restrict T).withDensity j := by
    rw [AEMeasurable.map_map_of_aemeasurable he.measurable.aemeasurable hQm, hComp,
      ← AEMeasurable.map_map_of_aemeasurable hFm' hL.measurable.aemeasurable, hLmap]
    exact hCV
  have hCoeff : Measurable c := coefficient_measurable ν z₀ L H hJ
  have hCoeff' : Measurable c' := he.measurable_extend hCoeff measurable_const
  have hAt (p : Complement K) : c' (e p) = c p := he.injective.extend_apply c (fun _ => 0) p
  have hCComp : c = c' ∘ e := funext fun p => (hAt p).symm
  have hWeights : ρ * c' = T.indicator j := by
    funext y
    by_cases hy : y ∈ T
    · obtain ⟨p, hp, rfl⟩ := hy
      change ρ (e p) * c' (e p) = T.indicator j (e p)
      have hTp : e p ∈ T := ⟨p, hp, rfl⟩
      have hρ := nativeConeCoordinateDensity_pos K hν z₀ p
      have hr : ρ (e p) = ENNReal.ofReal (nativeConeCoordinateDensity K ν z₀ p) :=
        native_density_at_coordinates K ν z₀ p
      rw [hAt, show c p = ENNReal.ofReal (jacobian ν z₀ L H p) from ite_eq_left hp,
        Set.indicator_of_mem hTp, hr, ← ENNReal.ofReal_mul hρ.le]
      congr 1
      unfold jacobian e
      field_simp [hρ.ne']
    · rw [Set.indicator_of_notMem hy]
      have h0 : c' y = 0 := by
        by_cases hr : y ∈ range e
        · obtain ⟨p, rfl⟩ := hr
          have hp : p ∉ H.target := fun hp => hy ⟨p, hp, rfl⟩
          rw [hAt]
          exact ite_eq_right hp
        · exact Function.extend_apply' c (fun _ => 0) y hr
      change ρ y * c' y = 0
      rw [h0, mul_zero]
  have hRight : Measure.map e ((patchedConeMeasure K ν).withDensity c) =
      ((volume : Measure R3).restrict T).withDensity j := calc
    _ = (Measure.map e (patchedConeMeasure K ν)).withDensity c' := by
      rw [hCComp]
      exact map_density_comp _ he.measurable hCoeff'
    _ = (volume : Measure R3).withDensity (ρ * c') := by
      rw [patchedConeMeasure_map_coordinates]
      exact (withDensity_mul _ (patchedConeCoordinateVolumeDensity_measurable K ν z₀) hCoeff').symm
    _ = _ := by rw [hWeights, withDensity_indicator hT.measurableSet]
  exact he.map_injective (hLeft.trans hRight.symm)


private def transported {K : Representative} {V : Type u}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (H : OpenPartialHomeomorph D (Complement K)) (a : Complement K → ℝ) (F : D → V)
    (p : Complement K) : V :=
  if p ∈ H.target then a p • F (H.symm p) else 0

private theorem transported_smooth {K : Representative} {V : Type u}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (H : OpenPartialHomeomorph D (Complement K))
    (hInv : ContMDiffOn IY ID ∞ H.symm H.target)
    (a : Complement K → ℝ) (ha : ContMDiffOn IY 𝓘(ℝ, ℝ) ∞ a H.target)
    (F : D → V) (hF : ContDiff ℝ ∞ F) (hK : HasCompactSupport F) (hS : tsupport F ⊆ H.source) :
    ContMDiff IY 𝓘(ℝ, V) ∞ (transported H a F) ∧
      HasCompactSupport (transported H a F) ∧ tsupport (transported H a F) ⊆ H.target := by
  let C := H '' tsupport F
  have hC : IsCompact C := (show IsCompact (tsupport F) from hK).image_of_continuousOn
    (H.continuousOn_toFun.mono hS)
  have hCT : C ⊆ H.target := by
    rintro p ⟨z, hz, rfl⟩
    exact H.map_source (hS hz)
  have hNZ : support (transported H a F) ⊆ C := by
    intro p hp
    have ht : p ∈ H.target := by
      by_contra hn
      exact hp (by simp only [transported, ite_eq_right hn])
    have hF0 : H.symm p ∈ support F := by
      by_contra hn
      have hz : F (H.symm p) = 0 := notMem_support.mp hn
      exact hp (by simp only [transported, ite_eq_left ht, hz, smul_zero])
    exact ⟨H.symm p, subset_closure hF0, H.right_inv ht⟩
  have hC' : tsupport (transported H a F) ⊆ C := closure_minimal hNZ hC.isClosed
  refine ⟨?_, hC.of_isClosed_subset isClosed_closure hC', hC'.trans hCT⟩
  have hOn : ContMDiffOn IY 𝓘(ℝ, V) ∞ (transported H a F) H.target := by
    apply (ha.smul (hF.contMDiff.comp_contMDiffOn hInv)).congr
    intro p hp
    exact ite_eq_left hp
  intro p
  by_cases hp : p ∈ H.target
  · exact (hOn p hp).contMDiffAt (H.open_target.mem_nhds hp)
  · have hEq : transported H a F =ᶠ[𝓝 p] (fun _ : Complement K => (0 : V)) := by
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds (fun h => hp (hCT h))] with x hx
      exact notMem_support.mp (fun h => hx (hNZ h))
    exact contMDiffAt_const.congr_of_eventuallyEq hEq

private theorem tested_integral {K : Representative} (ν : ℝ) (z₀ : Circle) (L : D ≃L[ℝ] R3)
    (q : D → Complement K) (H : OpenPartialHomeomorph D (Complement K))
    (hValue : EqOn H q H.source)
    (hInv : ContMDiffOn IY ID ∞ H.symm H.target)
    (hJ : ContMDiffOn IY 𝓘(ℝ, ℝ) ∞ (jacobian ν z₀ L H) H.target)
    (hJP : ∀ p ∈ H.target, 0 < jacobian ν z₀ L H p)
    (hMap : Measure.map q ((volume : Measure D).restrict H.source) =
      (patchedConeMeasure K ν).withDensity (trueCoefficient ν z₀ L H))
    (V : Type u) (W : Type v) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] (F : D → V)
    (hF : ContDiff ℝ ∞ F) (hK : HasCompactSupport F) (hS : tsupport F ⊆ H.source)
    (T : Complement K → V →L[ℝ] W) (hT : Continuous T) :
    Integrable (fun tz => T (q tz) (F tz)) volume ∧
      Integrable (fun p => T p (transported H (jacobian ν z₀ L H) F p)) (patchedConeMeasure K ν) ∧
      (∫ tz, T (q tz) (F tz)) =
        ∫ p, T p (transported H (jacobian ν z₀ L H) F p) ∂patchedConeMeasure K ν := by
  let μ := patchedConeMeasure K ν
  let c := trueCoefficient ν z₀ L H
  let m := (volume : Measure D).restrict H.source
  let g : Complement K → W := fun y => T y (transported H (fun _ => 1) F y)
  let f : D → W := fun x => T (q x) (F x)
  let uOut : Complement K → W := fun y => T y (transported H (jacobian ν z₀ L H) F y)
  have hQCont : ContinuousOn q H.source := H.continuousOn_toFun.congr hValue.symm
  have hQm : AEMeasurable q m :=
    aemeasurable_restrict_of_measurable_subtype H.open_source.measurableSet hQCont.domRestrict.measurable
  have hGC : Continuous g := by
    exact hT.clm_apply (transported_smooth H hInv (fun _ => 1) contMDiffOn_const F hF hK hS).1.continuous
  have hfZero : ∀ x, F x = 0 → f x = 0 := fun x hx => by
    simp only [f, hx, map_zero]
  have hfSupp : support f ⊆ support F := fun x hx hz => hx (hfZero _ hz)
  have hfC : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ H.source
    · exact (hT.continuousAt.comp (hQCont.continuousAt (H.open_source.mem_nhds hx))).clm_apply
        hF.continuous.continuousAt
    · have hOutside : x ∉ tsupport F := fun h => hx (hS h)
      have hEq : f =ᶠ[𝓝 x] (fun _ : D => (0 : W)) := by
        filter_upwards [(isClosed_tsupport F).isOpen_compl.mem_nhds hOutside] with y hy
        exact hfZero _ (notMem_support.mp (fun h => hy (subset_closure h)))
      exact continuousAt_const.congr hEq.symm
  have hfK : HasCompactSupport f :=
    (show IsCompact (tsupport F) from hK).of_isClosed_subset isClosed_closure (closure_mono hfSupp)
  have hfI : Integrable f volume := hfC.integrable_of_hasCompactSupport hfK
  have hElt : EqOn f (g ∘ q) H.source := by
    intro x hx
    have ht : q x ∈ H.target := (hValue hx) ▸ H.map_source hx
    have hs : H.symm (q x) = x := (congrArg H.symm (hValue hx).symm).trans (H.left_inv hx)
    simp only [f, g, Function.comp_apply, transported, ite_eq_left ht, hs, one_smul]
  have hAe : f =ᵐ[m] g ∘ q := (ae_restrict_iff' H.open_source.measurableSet).2 (ae_of_all _ hElt)
  have hgM : AEStronglyMeasurable g (Measure.map q m) := hGC.aestronglyMeasurable
  have hgI : Integrable g (μ.withDensity c) := by
    rw [← hMap]
    exact (integrable_map_measure hgM hQm).2 ((hfI.integrableOn (s := H.source)).congr hAe)
  have hc : Measurable c := coefficient_measurable ν z₀ L H hJ
  have hcFin : ∀ᵐ y ∂μ, c y < (⊤ : ℝ≥0∞) := ae_of_all _ fun y => by
    unfold c trueCoefficient
    split
    · exact ENNReal.ofReal_lt_top
    · exact ENNReal.zero_lt_top
  have hMult : (fun p => (c p).toReal • g p) = uOut := by
    funext p
    by_cases hp : p ∈ H.target
    · simp only [c, g, uOut, trueCoefficient, transported, ite_eq_left hp, one_smul,
        ENNReal.toReal_ofReal (hJP p hp).le, map_smul]
    · simp only [c, g, uOut, trueCoefficient, transported, ite_eq_right hp,
        ENNReal.toReal_zero, zero_smul, map_zero]
  have hOutI : Integrable uOut μ :=
    hMult ▸ (integrable_withDensity_iff_integrable_smul' hc hcFin).1 hgI
  refine ⟨hfI, hOutI, ?_⟩
  have hInd : H.source.indicator f = f :=
    indicator_eq_self.2 (hfSupp.trans ((subset_tsupport F).trans hS))
  calc
    (∫ x, f x) = ∫ x, f x ∂m := by
      rw [← integral_indicator H.open_source.measurableSet, hInd]
    _ = ∫ x, g (q x) ∂m := integral_congr_ae hAe
    _ = ∫ p, g p ∂Measure.map q m := (integral_map hQm hgM).symm
    _ = ∫ p, g p ∂μ.withDensity c := by rw [hMap]
    _ = ∫ p, (c p).toReal • g p ∂μ := integral_withDensity_eq_integral_toReal_smul hc hcFin g
    _ = ∫ p, uOut p ∂μ := congrArg (integral μ) hMult


theorem the_same_original_boundary_holonomy_tori_have_their_actual_cone_sheet_transpose :
  ∀ (K : Representative) (P : IntrinsicGenerator K) (r ν : ℝ), 0 ≤ r → r < 1 → 0 < ν →
    ∀ (z₀ : Circle) (i : Fin P.arity),
      let D := ℝ × ℂ
      let R3 := KnotHolonomy.Dots.Development.SphereIntegration.R3
      let q := P.tori.q i
      let E := complementCoordinateDiffeomorph K z₀
      let e := complementCoordinates K z₀
      let μ := patchedConeMeasure K ν
      let ρ := nativeConeCoordinateDensity K ν z₀
      ∃ (L : D ≃L[ℝ] R3) (n : ℕ)
        (H : Fin n → OpenPartialHomeomorph D (Complement K)) (w : Fin n → D → ℝ),
        (∀ tz : D, L tz = ![tz.1, tz.2.re, tz.2.im]) ∧
        IsCompact (q '' (Set.Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) r)) ∧
        (∀ tz ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) r, ∑ j : Fin n, w j tz = 1) ∧
        ∀ j : Fin n,
          let inv := fun y : R3 => if h : y ∈ complementCoordinateOpen K z₀ then
            L ((H j).symm (E.symm ⟨y,h⟩)) else 0
          let jac := fun p : Complement K =>
            |LinearMap.det (fderiv ℝ inv (e p)).toLinearMap| / ρ p
          let coeff := fun p : Complement K =>
            if p ∈ (H j).target then ENNReal.ofReal (jac p) else 0
          Set.EqOn (H j) q (H j).source ∧
          ContDiff ℝ ∞ (w j) ∧ HasCompactSupport (w j) ∧ tsupport (w j) ⊆ (H j).source ∧
          ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ jac (H j).target ∧
          (∀ p ∈ (H j).target, 0 < jac p) ∧
          Measure.map q ((volume : Measure D).restrict (H j).source) = μ.withDensity coeff ∧
          ∀ (V : Type u) (W : Type v) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
            [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] (F : D → V),
            ContDiff ℝ ∞ F → HasCompactSupport F → tsupport F ⊆ (H j).source →
            let out := fun p : Complement K =>
              if p ∈ (H j).target then jac p • F ((H j).symm p) else 0
            ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ out ∧ HasCompactSupport out ∧
            tsupport out ⊆ (H j).target ∧
            ∀ T : Complement K → V →L[ℝ] W, Continuous T →
              Integrable (fun tz => T (q tz) (F tz)) volume ∧
              Integrable (fun p => T p (out p)) μ ∧
              (∫ tz, T (q tz) (F tz)) = ∫ p, T p (out p) ∂μ := by
  have hJac :=
    KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyToriHaveTheirActualSheetJacobians.the_same_original_boundary_holonomy_tori_have_their_actual_sheet_jacobians
  intro K P r ν hr hr1 hν z₀ i
  dsimp only
  let A : Set D := Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) r
  let q := P.tori.q i
  have hComp : IsCompact (q '' A) := by
    apply (isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) r)).image_of_continuousOn
    intro x hx
    have hx' : ‖x.2‖ ≤ r := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hx.2
    exact (P.tori.smooth_at i x.1 x.2 (hx'.trans hr1.le)).continuousAt.continuousWithinAt
  obtain ⟨L, hL, _, hML, hSheets⟩ := hJac
  obtain ⟨n, H, w, hWeights, hSum, hCoords⟩ := hSheets K P r hr hr1 z₀ i
  refine ⟨L, n, H, w, hL, hComp, hSum, ?_⟩
  intro j
  obtain ⟨hV, hSmooth, hCompact, hSupport, _⟩ := hWeights j
  obtain ⟨hU, hT, hF, hG, _, _, hPos, hCV⟩ := hCoords j
  obtain ⟨hInv, hJS, hJP⟩ := sheet_native_regularity ν hν.ne' z₀ L (H j) hT hG hPos
  have hMap := native_measure_pushforward ν hν.ne' z₀ L hML q (H j) hV hU hT hF hJS hCV
  refine ⟨hV, hSmooth, hCompact, hSupport, hJS, hJP, hMap, ?_⟩
  intro V W _ _ _ _ _ _ F hFS hFK hFSupp
  obtain ⟨hOS, hOK, hOT⟩ := transported_smooth (H j) hInv _ hJS F hFS hFK hFSupp
  exact ⟨hOS, hOK, hOT, tested_integral ν z₀ L q (H j) hV hInv hJS hJP hMap V W F hFS hFK hFSupp⟩

#print axioms the_same_original_boundary_holonomy_tori_have_their_actual_cone_sheet_transpose

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyToriHaveTheirActualConeSheetTranspose
