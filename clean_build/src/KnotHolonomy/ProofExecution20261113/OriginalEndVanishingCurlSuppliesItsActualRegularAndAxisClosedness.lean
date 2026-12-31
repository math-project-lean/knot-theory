import KnotHolonomy.ProofExecution20261113.OriginalEndScalarOneFormCurlIsItsActualChartDerivative
import KnotHolonomy.ProofExecution20261113.OriginalEndClosedScalarOneFormHasItsActualGlobalPrimitive
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeMeasureSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndSpatialTangent
import KnotHolonomy.ProofExecution20261113.SmoothFirstCovariantTensor

noncomputable section

open Set Filter Function Topology Manifold Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators ENNReal
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.FullContracts20261013
open SingularAnalysis SphereIntegration
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalEndVanishingCurlSuppliesItsActualRegularAndAxisClosedness

def ExpectedWholeB2352 : Prop :=
  let E3 := EuclideanSpace ℝ (Fin 3)
  let E := ℝ × E2
  ∀ (K : Representative) (n : ℕ)
    (a : (p : S3) → TangentSpace (𝓡 3) p →L[ℝ] ℝ)
    (radius : Circle → ℝ) (aTube : Circle → E → E →L[ℝ] ℝ),
    0 < n → ∀ hn : (n : ℝ) ≠ 0,
    let P := KnotHolonomy.Family.KnotComplement.Complement K
    let Reg : Set S3 := (range K)ᶜ
    let μ := patchedConeMeasure K (n : ℝ)
    let g := BoundaryConeMetric.metric K (n : ℝ) hn
    let D := trivialNativeCovariantDerivative (M := P) (𝓡 3) ℝ
    let e := patchedConeFrame K (n : ℝ) 1
    let restrictForm := fun (q : P) => (a q.val).comp
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : P → S3) q)
    let T := fun (q : P) => ContinuousMultilinearMap.ofSubsingleton ℝ
      (TangentSpace (𝓡 3) q) ℝ (0 : Fin 1) (restrictForm q)
    let J := fun (q : P) (i j : Fin 3) =>
      CovariantSobolev.jetAt ℝ g D T 1 q ![e q i,e q j]
    let U := fun s : Circle =>
      Ioo (-Real.pi) Real.pi ×ˢ Metric.ball (0 : E2) (radius s)
    let Φ := fun (s : Circle) (x : E) =>
      tubeMap K (tubeSourceCover n (tubeLongitudeCover s x))
    let R := fun (c : CompatibleCover.deckSubgroup n) (x : E) =>
      (x.1, CompatibleCover.normalRotation c.val x.2)
    CovariantSobolev.SmoothTensor ℝ T →
    (∀ᵐ q ∂μ, J q 1 2 = J q 2 1 ∧ J q 2 0 = J q 0 2 ∧ J q 0 1 = J q 1 0) →
    (∀ s,
      0 < radius s ∧ radius s ≤ tubeRadius K ∧
      ContDiffOn ℝ ∞ (aTube s) (U s) ∧
      (∀ c x, x ∈ U s → ∀ v : E, aTube s (R c x) (R c v) = aTube s x v) ∧
      (∀ x ∈ U s, x.2 ≠ 0 → ∀ v : E,
        aTube s x v = a (Φ s x) (mfderiv 𝓘(ℝ,E) (𝓡 3) (Φ s) x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)))) →
    (∀ p ∈ Reg,
      let c := extChartAt (𝓡 3) p
      let coeff : E3 → E3 →L[ℝ] ℝ := fun x =>
        (a (c.symm x)).comp (mfderiv 𝓘(ℝ,E3) (𝓡 3) c.symm x)
      ∃ B : Set E3, IsOpen B ∧ Convex ℝ B ∧ c p ∈ B ∧ B ⊆ c.target ∧
        (∀ x ∈ B, c.symm x ∈ Reg) ∧ ContDiffOn ℝ ∞ coeff B ∧
        ∀ x ∈ B, ∀ v w : E3, fderiv ℝ coeff x v w = fderiv ℝ coeff x w v) ∧
    (∀ s, 0 < radius s ∧ radius s ≤ tubeRadius K ∧ ContDiffOn ℝ ∞ (aTube s) (U s) ∧
      (∀ x ∈ U s, ∀ v w : E, fderiv ℝ (aTube s) x v w = fderiv ℝ (aTube s) x w v) ∧
      (∀ c x, x ∈ U s → ∀ v : E, aTube s (R c x) (R c v) = aTube s x v) ∧
      ∀ x ∈ U s, x.2 ≠ 0 → ∀ v : E,
        aTube s x v = a (Φ s x) (mfderiv 𝓘(ℝ,E) (𝓡 3) (Φ s) x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)))

open CovariantSobolev FirstCovariantTensor
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Family.KnotComplement
open SmoothFirstCovariantTensor LocalTangentCalculus

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

private abbrev Three := EuclideanSpace ℝ (Fin 3)
private abbrev TubeCoordinates := ℝ × E2

private theorem actual_jet_row_continuous (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (T : Tensor (n := 3) (V := Bundle.Trivial (Complement K) ℝ) 1)
    (hT : SmoothTensor ℝ T) (i j : Fin 3) :
    let g := BoundaryConeMetric.metric K (n : ℝ) hn
    let D := trivialNativeCovariantDerivative (M := Complement K) (𝓡 3) ℝ
    let e := patchedConeFrame K (n : ℝ) 1
    Continuous (fun q => jetAt ℝ g D T 1 q ![e q i, e q j]) := by
  intro g D e
  let P := Complement K
  let J := fun q => firstTensor ℝ g D T hT q
  have hConnection (U : Set P) (hU : IsOpen U) :
      ContMDiffCovariantDerivativeOn (F := ℝ) ∞ D.toFun U := by
    refine ⟨?_⟩
    intro σ hσ
    have hσValue : ContMDiffOn (𝓡 3) 𝓘(ℝ,ℝ) ∞ σ U := by
      intro q hq
      exact ((contMDiffAt_trivial_section_iff (𝓡 3) ℝ σ q).mp
        ((hσ q hq).contMDiffAt (hU.mem_nhds hq))).contMDiffWithinAt
    exact local_tangentForm_section_contMDiffOn_of_evaluation U hU _
      (local_mvfderiv_evaluation_contMDiffOn U hU σ hσValue)
  have hJ : SmoothTensor ℝ J := firstTensor_smooth ℝ g D T hT hConnection
  let X : Fin 2 → VectorField (n := 3) (M := P) := ![(fun q => e q i), (fun q => e q j)]
  have hX (k : Fin 2) : ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (⟨q, X k q⟩ : TangentBundle (𝓡 3) P)) univ := by
    fin_cases k
    · exact (patchedConeFrame_contMDiff K hn 1 i).contMDiffOn
    · exact (patchedConeFrame_contMDiff K hn 1 j).contMDiffOn
  have hEval := tensorEvaluation_contMDiffOn ℝ J hJ univ isOpen_univ X hX
  have hEvalValue : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ (fun q => J q (fun k => X k q)) := by
    intro q
    exact (contMDiffAt_trivial_section_iff (𝓡 3) ℝ _ q).mp
      ((hEval q (mem_univ q)).contMDiffAt (by simp))
  have hRows : (fun q => J q (fun k => X k q)) = (fun q => jetAt ℝ g D T 1 q ![e q i, e q j]) := by
    funext q
    have hTuple : (fun k => X k q) = ![e q i, e q j] := by
      funext k
      fin_cases k <;> rfl
    exact (congrArg (J q) hTuple).trans (congrFun (firstTensor_full_value ℝ g D T hT q) _)
  rw [← hRows]
  exact hEvalValue.continuous

private theorem euclidean_closed_pullback_at
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : F → F →L[ℝ] ℝ) (f : E → F) (x : E)
    (hf : ContDiffAt ℝ ∞ f x) (ha : ContDiffAt ℝ ∞ a (f x))
    (hClosed : ∀ v w : F, fderiv ℝ a (f x) v w = fderiv ℝ a (f x) w v) :
    let pulled := fun z => (a (f z)).comp (fderiv ℝ f z)
    ContDiffAt ℝ ∞ pulled x ∧
      ∀ v w : E, fderiv ℝ pulled x v w = fderiv ℝ pulled x w v := by
  intro pulled
  have hf' : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (by simp)
  have hAf : ContDiffAt ℝ ∞ (fun z => a (f z)) x := ha.comp x hf
  refine ⟨hAf.clm_comp hf', ?_⟩
  have hSecond := hf.isSymmSndFDerivAt (by simp)
  have hRead (v w : E) : fderiv ℝ pulled x v w =
      a (f x) (fderiv ℝ (fderiv ℝ f) x v w) +
        fderiv ℝ a (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) := by
    change fderiv ℝ (fun z => (a (f z)).comp (fderiv ℝ f z)) x v w = _
    rw [fderiv_clm_comp (hAf.differentiableAt (by simp)) (hf'.differentiableAt (by simp))]
    rw [fderiv_fun_comp x (ha.differentiableAt (by simp)) (hf.differentiableAt (by simp))]
    rfl
  intro v w
  rw [hRead v w, hRead w v, hSecond.eq v w, hClosed (fderiv ℝ f x v) (fderiv ℝ f x w)]

private theorem same_tube_off_axis_dense :
    Dense {x : TubeCoordinates | x.2 ≠ 0} := by
  have hProduct : Dense ((univ : Set ℝ) ×ˢ ({(0 : E2)}ᶜ : Set E2)) :=
    dense_univ.prod (dense_compl_singleton (0 : E2))
  exact hProduct.mono (fun x hx => hx.2)

private def ambient_coeff
    (a : (p : S3) → TangentSpace (𝓡 3) p →L[ℝ] ℝ) (p : S3) :
    Three → Three →L[ℝ] ℝ :=
  fun z => (a ((extChartAt (𝓡 3) p).symm z)).comp
    (mfderiv 𝓘(ℝ,Three) (𝓡 3) (extChartAt (𝓡 3) p).symm z)

private theorem actual_restricted_chart_coeff_germ (K : Representative)
    (a : (p : S3) → TangentSpace (𝓡 3) p →L[ℝ] ℝ) (q : Complement K) :
    let c := extChartAt (𝓡 3) q
    let inc : Complement K → S3 := Subtype.val
    ambient_coeff a q.val =ᶠ[𝓝 (c q)] fun z =>
      ((a (inc (c.symm z))).comp (mfderiv (𝓡 3) (𝓡 3) inc (c.symm z))).comp
        (mfderiv 𝓘(ℝ,Three) (𝓡 3) c.symm z) := by
  intro c inc
  let cA := extChartAt (𝓡 3) q.val
  have hGermAtCentre : (cA.symm : Three → S3) =ᶠ[𝓝 (c q)] inc ∘ c.symm :=
    (complementOpen K).chartAt_subtype_val_symm_eventuallyEq (H := Three) (x := q)
  have hOpen : IsOpen c.target := isOpen_extChartAt_target q
  filter_upwards [hOpen.mem_nhds (mem_extChartAt_target q),
    eventually_eventually_nhds.mpr hGermAtCentre] with z hz hGermNear
  have hGerm : (cA.symm : Three → S3) =ᶠ[𝓝 z] inc ∘ c.symm := hGermNear
  have hBack : cA.symm z = inc (c.symm z) := hGerm.eq_of_nhds
  have hc : MDifferentiableAt 𝓘(ℝ,Three) (𝓡 3) c.symm z :=
    (((contMDiffOn_extChartAt_symm (I := 𝓡 3) (n := ∞) q) z hz).contMDiffAt
      (hOpen.mem_nhds hz)).mdifferentiableAt (by simp)
  have hInc : MDifferentiableAt (𝓡 3) (𝓡 3) inc (c.symm z) :=
    (contMDiff_subtype_val (I := 𝓡 3) (n := ∞)).mdifferentiableAt (by simp)
  have hBase := hGerm.mfderiv_eq (I := 𝓘(ℝ,Three)) (I' := 𝓡 3)
  change mfderiv 𝓘(ℝ,Three) (𝓡 3) cA.symm z =
    mfderiv 𝓘(ℝ,Three) (𝓡 3) (inc ∘ c.symm) z at hBase
  have hChain := hBase.trans (mfderiv_comp z hInc hc)
  apply ContinuousLinearMap.ext
  intro v
  let w : Three := (mfderiv (𝓡 3) (𝓡 3) inc (c.symm z))
    ((mfderiv 𝓘(ℝ,Three) (𝓡 3) c.symm z) v)
  have hw : (mfderiv 𝓘(ℝ,Three) (𝓡 3) cA.symm z) v = w :=
    congrArg (fun L : Three →L[ℝ] Three => L v) hChain
  change a (cA.symm z) ((mfderiv 𝓘(ℝ,Three) (𝓡 3) cA.symm z) v) = a (inc (c.symm z)) w
  exact (congrArg (a (cA.symm z)) hw).trans (congrArg (fun y : S3 => a y w) hBack)

private theorem actual_manifold_closed_pullback_at
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Representative) (a : (p : S3) → TangentSpace (𝓡 3) p →L[ℝ] ℝ)
    (hCentre : ∀ p ∈ (range K)ᶜ,
      let z := extChartAt (𝓡 3) p p
      ContDiffAt ℝ ∞ (ambient_coeff a p) z ∧
        ∀ v w : Three, fderiv ℝ (ambient_coeff a p) z v w = fderiv ℝ (ambient_coeff a p) z w v)
    (f : E → S3) (U : Set E) (hU : IsOpen U) (hF : ContMDiffOn 𝓘(ℝ,E) (𝓡 3) ∞ f U)
    (x : E) (hx : x ∈ U) (hxReg : f x ∈ (range K)ᶜ) :
    let actual : E → E →L[ℝ] ℝ := fun z => (a (f z)).comp (mfderiv 𝓘(ℝ,E) (𝓡 3) f z)
    ContDiffAt ℝ ∞ actual x ∧
      ∀ v w : E, fderiv ℝ actual x v w = fderiv ℝ actual x w v := by
  intro actual
  let p := f x
  let c := extChartAt (𝓡 3) p
  let ψ : E → Three := fun z => c (f z)
  have hp : p ∈ c.source := mem_extChartAt_source p
  have hFx : ContMDiffAt 𝓘(ℝ,E) (𝓡 3) ∞ f x := (hF x hx).contMDiffAt (hU.mem_nhds hx)
  have hChart (q : S3) (hq : q ∈ c.source) : ContMDiffAt (𝓡 3) 𝓘(ℝ,Three) ∞ c q :=
    contMDiffAt_extChartAt' (n := ∞) (by simpa only [c, extChartAt_source] using hq)
  have hψ : ContDiffAt ℝ ∞ ψ x := ((hChart p hp).comp x hFx).contDiffAt
  have hSource : ∀ᶠ y in 𝓝 x, f y ∈ c.source :=
    hFx.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds hp)
  obtain ⟨hAC, hACClosed⟩ := hCentre p hxReg
  obtain ⟨hLocal, hClosed⟩ :=
    euclidean_closed_pullback_at (ambient_coeff a p) ψ x hψ hAC hACClosed
  have hGerm : actual =ᶠ[𝓝 x] fun z => (ambient_coeff a p (ψ z)).comp (fderiv ℝ ψ z) := by
    filter_upwards [hSource, hU.mem_nhds hx] with y hy hyU
    have hFy : ContMDiffAt 𝓘(ℝ,E) (𝓡 3) ∞ f y := (hF y hyU).contMDiffAt (hU.mem_nhds hyU)
    have hIn : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,Three) ψ y :=
      ((hChart (f y) hy).comp y hFy).mdifferentiableAt (by simp)
    have hψy : ψ y ∈ c.target := c.map_source hy
    have hOut : MDifferentiableAt 𝓘(ℝ,Three) (𝓡 3) c.symm (ψ y) :=
      (((contMDiffOn_extChartAt_symm (I := 𝓡 3) (n := ∞) p) _ hψy).contMDiffAt
        ((isOpen_extChartAt_target p).mem_nhds hψy)).mdifferentiableAt (by simp)
    have hBack : (c.symm ∘ ψ) =ᶠ[𝓝 y] f := Filter.eventuallyEq_of_mem
      (hFy.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds hy))
      (fun z hz => c.left_inv hz)
    have hd := hBack.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓡 3)
    change mfderiv 𝓘(ℝ,E) (𝓡 3) (c.symm ∘ ψ) y = mfderiv 𝓘(ℝ,E) (𝓡 3) f y at hd
    have hChain := hd.symm.trans (mfderiv_comp y hOut hIn)
    rw [mfderiv_eq_fderiv] at hChain
    change (a (f y)).comp (mfderiv 𝓘(ℝ,E) (𝓡 3) f y) =
      ((a (c.symm (ψ y))).comp (mfderiv 𝓘(ℝ,Three) (𝓡 3) c.symm (ψ y))).comp (fderiv ℝ ψ y)
    rw [hChain, c.left_inv hy]
    rfl
  refine ⟨hLocal.congr_of_eventuallyEq hGerm, ?_⟩
  rw [hGerm.fderiv_eq]
  exact hClosed

open private actual_tube_image_regular from
  KnotHolonomy.ProofExecution20261113.OriginalEndClosedScalarOneFormHasItsActualGlobalPrimitive

/-- The same vanishing native curl supplies closedness in the actual regular and tube charts. -/
theorem the_same_original_end_vanishing_curl_supplies_its_actual_regular_and_axis_closedness : ExpectedWholeB2352 := by
  classical
  intro K n a radius aTube hnN hn P Reg μ g D e restrictForm T J U Φ R hT hCurl hAxis
  let _ : μ.IsOpenPosMeasure := FixedCone.patchedConeMeasure_fullSupport K hn
  have hJ (i j : Fin 3) : Continuous (fun q => J q i j) :=
    actual_jet_row_continuous K n hn T hT i j
  have h12 : (fun q => J q 1 2) = (fun q => J q 2 1) :=
    Measure.eq_of_ae_eq (hCurl.mono (fun _ h => h.1)) (hJ 1 2) (hJ 2 1)
  have h20 : (fun q => J q 2 0) = (fun q => J q 0 2) :=
    Measure.eq_of_ae_eq (hCurl.mono (fun _ h => h.2.1)) (hJ 2 0) (hJ 0 2)
  have h01 : (fun q => J q 0 1) = (fun q => J q 1 0) :=
    Measure.eq_of_ae_eq (hCurl.mono (fun _ h => h.2.2)) (hJ 0 1) (hJ 1 0)
  have hCentre : ∀ p ∈ Reg,
      let z := extChartAt (𝓡 3) p p
      ContDiffAt ℝ ∞ (ambient_coeff a p) z ∧
        ∀ v w : Three, fderiv ℝ (ambient_coeff a p) z v w = fderiv ℝ (ambient_coeff a p) z w v := by
    intro p hp z
    let q : P := ⟨p, hp⟩
    let c := extChartAt (𝓡 3) q
    let nativeCoeff : Three → Three →L[ℝ] ℝ := fun y =>
      (restrictForm (c.symm y)).comp (mfderiv 𝓘(ℝ,Three) (𝓡 3) c.symm y)
    have hActual := KnotHolonomy.ProofExecution20261113.OriginalEndScalarOneFormCurlIsItsActualChartDerivative.the_same_original_end_scalar_one_form_curl_is_its_actual_chart_derivative K n hn restrictForm hT q
    have hNativeSmooth : ContDiffAt ℝ ∞ nativeCoeff (c q) :=
      (hActual.1 (c q) (mem_extChartAt_target q)).contDiffAt
        ((isOpen_extChartAt_target q).mem_nhds (mem_extChartAt_target q))
    have hNativeClosed : ∀ v w : Three,
        fderiv ℝ nativeCoeff (c q) v w = fderiv ℝ nativeCoeff (c q) w v :=
      hActual.2.2.mpr ⟨congrFun h12 q, congrFun h20 q, congrFun h01 q⟩
    have hSame : ambient_coeff a p =ᶠ[𝓝 (c q)] nativeCoeff :=
      actual_restricted_chart_coeff_germ K a q
    change ContDiffAt ℝ ∞ (ambient_coeff a p) (c q) ∧
        ∀ v w : Three, fderiv ℝ (ambient_coeff a p) (c q) v w =
          fderiv ℝ (ambient_coeff a p) (c q) w v
    refine ⟨hNativeSmooth.congr_of_eventuallyEq hSame, ?_⟩
    rw [hSame.fderiv_eq]
    exact hNativeClosed
  constructor
  · intro p hp c coeff
    have hReg : IsOpen Reg := complement_isOpen K
    let W : Set Three := c.target ∩ c.symm ⁻¹' Reg
    have hW : IsOpen W := (continuousOn_extChartAt_symm (I := 𝓡 3) p).isOpen_inter_preimage
      (isOpen_extChartAt_target p) hReg
    have hWCentre : c p ∈ W :=
      ⟨mem_extChartAt_target p, by simpa only [c, mem_preimage, extChartAt_to_inv] using hp⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hWCentre)
    let B := Metric.ball (c p) r
    have hLocal (x : Three) (hx : x ∈ B) :
        ContDiffAt ℝ ∞ coeff x ∧
          ∀ v w : Three, fderiv ℝ coeff x v w = fderiv ℝ coeff x w v := by
      have hxW := hball hx
      exact actual_manifold_closed_pullback_at K a hCentre (c.symm : Three → S3) c.target
        (isOpen_extChartAt_target p) (contMDiffOn_extChartAt_symm p) x hxW.1 hxW.2
    exact ⟨B, Metric.isOpen_ball, convex_ball _ _, Metric.mem_ball_self hr,
      fun x hx => (hball hx).1, fun x hx => (hball hx).2,
      fun x hx => (hLocal x hx).1.contDiffWithinAt, fun x hx => (hLocal x hx).2⟩
  · intro s
    obtain ⟨hr, hRadius, hSmooth, hEquiv, hPull⟩ := hAxis s
    refine ⟨hr, hRadius, hSmooth, ?_, hEquiv, hPull⟩
    let off : Set TubeCoordinates := {x | x.2 ≠ 0}
    have hOffOpen : IsOpen off := by
      change IsOpen ((Prod.snd : TubeCoordinates → E2) ⁻¹' ({(0 : E2)}ᶜ : Set E2))
      exact isOpen_compl_singleton.preimage continuous_snd
    have hU : IsOpen (U s) := isOpen_Ioo.prod Metric.isOpen_ball
    have hΦ : ContMDiffOn 𝓘(ℝ,TubeCoordinates) (𝓡 3) ∞ (Φ s) off := by
      intro x hx
      change x.2 ≠ 0 at hx
      have hCover := tubeSourceCover_contMDiffAt n (x := tubeLongitudeCover s x)
        (show (tubeLongitudeCover s x).2 ≠ 0 from hx)
      exact ((tubeMap_contMDiff K).contMDiffAt.comp x
        (hCover.comp x (tubeLongitudeCover_contMDiff s).contMDiffAt)).contMDiffWithinAt
    have hTubeRegular (x : TubeCoordinates) (hx : x ∈ U s) (h0 : x.2 ≠ 0) :
        Φ s x ∈ Reg := by
      have hm : Φ s x ∈ Φ s '' {y ∈ U s | y.2 ≠ 0} := ⟨x, ⟨hx, h0⟩, rfl⟩
      rw [actual_tube_image_regular K n s hRadius] at hm
      exact hm.2
    have hLocalClosed (x : TubeCoordinates) (hx : x ∈ U s ∩ off) :
        ∀ v w : TubeCoordinates, fderiv ℝ (aTube s) x v w = fderiv ℝ (aTube s) x w v := by
      have hLocal := actual_manifold_closed_pullback_at K a hCentre (Φ s) off
        hOffOpen hΦ x hx.2 (hTubeRegular x hx.1 hx.2)
      have hGerm : aTube s =ᶠ[𝓝 x] fun y =>
          (a (Φ s y)).comp (mfderiv 𝓘(ℝ,TubeCoordinates) (𝓡 3) (Φ s) y) := by
        filter_upwards [(hU.inter hOffOpen).mem_nhds hx] with y hy
        apply ContinuousLinearMap.ext
        intro v
        exact hPull y hy.1 hy.2 v
      rw [hGerm.fderiv_eq]
      exact hLocal.2
    have hDense : U s ⊆ closure (U s ∩ off) := by
      intro x hx
      exact hU.inter_closure ⟨hx, same_tube_off_axis_dense x⟩
    have hDerivative : ContinuousOn (fderiv ℝ (aTube s)) (U s) :=
      hSmooth.continuousOn_fderiv_of_isOpen hU (by simp)
    have hEval (v w : TubeCoordinates) :
        ContinuousOn (fun y => fderiv ℝ (aTube s) y v w) (U s) :=
      (ContinuousLinearMap.apply ℝ ℝ w).continuous.comp_continuousOn
        ((ContinuousLinearMap.apply ℝ (TubeCoordinates →L[ℝ] ℝ) v).continuous.comp_continuousOn hDerivative)
    intro x hx v w
    have hEq : EqOn (fun y => fderiv ℝ (aTube s) y v w)
        (fun y => fderiv ℝ (aTube s) y w v) (U s ∩ off) :=
      fun y hy => hLocalClosed y hy v w
    exact (hEq.of_subset_closure (hEval v w) (hEval w v) inter_subset_left hDense) hx

end KnotHolonomy.ProofExecution20261113.OriginalEndVanishingCurlSuppliesItsActualRegularAndAxisClosedness
