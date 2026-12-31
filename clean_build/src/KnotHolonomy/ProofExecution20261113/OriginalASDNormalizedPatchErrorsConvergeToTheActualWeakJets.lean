import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedPatchHasItsActualQuantitativeNativeJetErrors
import KnotHolonomy.ProofExecution20261113.OriginalASDEndFrobeniusHasItsSmoothEquivariantSU2Retraction
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndHasItsNormalizedLocalGaugeJetCore
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedEndJetsHaveTheirSameWeightedCutoffErrors

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 4500000

open KnotHolonomy.FullContracts20261013.ASDSectors

open Bundle Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Manifold
namespace KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedPatchErrorsConvergeToTheActualWeakJets
universe u

private abbrev Z := Model 4
private abbrev X := ASDWeightedGauge.EndModel
private abbrev Coordinates := EuclideanSpace ℝ (Fin ASDWeightedGauge.endCoefficientDimension)
private abbrev Word (k : ℕ) := Fin k → Fin 4
private abbrev Family (μ : Measure Z) := ∀ k : ℕ, Word k → Lp X 2 μ
private abbrev DFamily := ∀ k : ℕ, (Z → X) → Word k → Z → X
private abbrev Coefficients := Fin 4 → Z → X →L[ℝ] X
private abbrev Tangent := Z → Fin 4 → Fin 4 → Fin 4 → ℝ
private abbrev d (i : Fin 4) : Z := EuclideanSpace.single i (1 : ℝ)
private abbrev δ (i : Fin 4) (f : Z → X) (x : Z) : X := fderiv ℝ f x (d i)

private def weightTest (ρ : Z → ℝ) (i : Fin 4) (ψ : Z → X) (x : Z) : X :=
  δ i ψ x + (fderiv ℝ ρ x (d i) / ρ x) • ψ x

private def correction (A : Coefficients) (Γ : Tangent) (k : ℕ) (i : Fin 4)
    (w : Word k) (v : Word k → X) (x : Z) : X :=
  A i x (v w) - ∑ l : Fin k, ∑ j : Fin 4, Γ x i (w l) j • v (Function.update w l j)

private abbrev patchPhys (B : Set Z) (ρ : Z → ℝ) : Measure Z :=
  ((volume : Measure Z).restrict B).withDensity (fun x => ENNReal.ofReal (ρ x))

private abbrev pairing (μ : Measure Z) (f g : Z → X) : ℝ :=
  ∫ x, inner ℝ (f x) (g x) ∂μ

private abbrev TestOn (W : Set Z) (ψ : Z → X) :=
  ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ W

private def WeakOn (μ : Measure Z) (W : Set Z) (ρ : Z → ℝ) (A : Coefficients)
    (Γ : Tangent) (m : ℕ) (J : Family μ) : Prop :=
  ∀ k, k < m → ∀ i (w : Word k) (ψ : Z → X), TestOn W ψ →
    pairing μ (J (k+1) (Fin.cons i w)) ψ =
      -pairing μ (J k w) (weightTest ρ i ψ) +
        pairing μ (fun x => correction A Γ k i w (fun a => J k a x) x) ψ

open private Window Window.mk weighted_finite weightedDelta delta pair
  from KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndWeakJetsHaveOneActualCovariantAxisApproximation
open private local_weighted_smooth_ibp restrict_local_phys
  from KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndHasItsNormalizedLocalGaugeJetCore
open private project project_formula project_contracts actual_su2_is_fixed
  from KnotHolonomy.ProofExecution20261113.OriginalASDEndFrobeniusHasItsSmoothEquivariantSU2Retraction

private def coordinates : X ≃ₗᵢ[ℝ] Coordinates :=
  (stdOrthonormalBasis ℝ X).repr

private theorem smooth_of_supported_on_open {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {O : Set Z} (hO : IsOpen O)
    {f : Z → F} (hf : ContDiffOn ℝ ∞ f O) (hs : tsupport f ⊆ O) :
    ContDiff ℝ ∞ f := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ O
  · exact hf.contDiffAt (hO.mem_nhds hx)
  · have hnear : ∀ᶠ y in 𝓝 x, f y = 0 := by
      have hnh : (tsupport f)ᶜ ∈ 𝓝 x :=
        (isClosed_tsupport f).isOpen_compl.mem_nhds (fun h => hx (hs h))
      filter_upwards [hnh] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    exact (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq hnear

private theorem support_of_pointwise_zero {F G : Type*} [Zero F] [Zero G]
    {f : Z → F} {g : Z → G} (h : ∀ x, f x = 0 → g x = 0) :
    tsupport g ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hxs
  by_contra hx
  exact hxs (h x (image_eq_zero_of_notMem_tsupport hx))

private theorem smooth_cutoff_near_compact {Q O : Set Z} (hQ : IsCompact Q) (hO : IsOpen O)
    (hQO : Q ⊆ O) :
    ∃ f : Z → ℝ, ContDiff ℝ ∞ f ∧ tsupport f ⊆ O ∧ ∀ x ∈ Q, f x = 1 := by
  obtain ⟨s, hs, hsub⟩ := hQ.exists_thickening_subset_open hO hQO
  have hsmall : 0 < s / 2 := half_pos hs
  obtain ⟨f,hf,_,hsup,hone⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) Metric.isOpen_thickening hQ.isClosed (Metric.self_subset_thickening hsmall Q)
  refine ⟨f,hf,?_,fun x hx => (hone x).1 hx⟩
  change closure (Function.support f) ⊆ O
  rw [hsup]
  exact (Metric.closure_thickening_subset_cthickening _ _).trans
    ((Metric.cthickening_subset_thickening' hs (half_lt_self hs) Q).trans hsub)

private theorem physical_ae_ball {B : Set Z} (hB : MeasurableSet B) (ρ : Z → ℝ) :
    ∀ᵐ x ∂patchPhys B ρ, x ∈ B :=
  (withDensity_absolutelyContinuous ((volume : Measure Z).restrict B) _).ae_le
    (ae_restrict_mem hB)

private theorem physical_eq_test_measure {B W : Set Z} (hW : IsOpen W) (hWB : W ⊆ B)
    (hnull : (volume : Measure Z) (B \ W) = 0) (ρ : Z → ℝ) :
    patchPhys B ρ = LocalWeightedMatrixIBP.localWeightedVolume W ρ := by
  have hWae : ∀ᵐ x ∂(volume : Measure Z).restrict B, x ∈ W := by
    rw [ae_iff]
    change ((volume : Measure Z).restrict B) Wᶜ = 0
    rw [Measure.restrict_apply hW.measurableSet.compl]
    simpa only [Set.sdiff_eq, Set.inter_comm] using hnull
  have hWphys : ∀ᵐ x ∂patchPhys B ρ, x ∈ W :=
    (withDensity_absolutelyContinuous ((volume : Measure Z).restrict B) _).ae_le hWae
  exact (Measure.restrict_eq_self_of_ae_mem hWphys).symm.trans
    (restrict_local_phys hW.measurableSet hWB ρ)

private theorem pair_congr_left {μ : Measure Z} {f g ψ : Z → X} (h : f =ᵐ[μ] g) :
    pairing μ f ψ = pairing μ g ψ :=
  integral_congr_ae (h.mono fun x hx => congrArg (fun a => inner ℝ a (ψ x)) hx)

private theorem pair_congr_right {μ : Measure Z} {f g ψ : Z → X} (h : g =ᵐ[μ] ψ) :
    pairing μ f g = pairing μ f ψ :=
  integral_congr_ae (h.mono fun x hx => congrArg (inner ℝ (f x)) hx)

private theorem integrable_pair {μ : Measure Z} {f ψ : Z → X} (hf : MemLp f 2 μ)
    (hψ : MemLp ψ 2 μ) : Integrable (fun x => inner ℝ (f x) (ψ x)) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hψ.toLp ψ)).congr ?_
  filter_upwards [hf.coeFn_toLp,hψ.coeFn_toLp] with x hfx hψx
  rw [hfx,hψx]

private theorem tendsto_pair {μ : Measure Z} {a : ℕ → Lp X 2 μ} {b : Lp X 2 μ}
    (h : Tendsto a atTop (𝓝 b)) {ψ : Z → X} (hψ : MemLp ψ 2 μ) :
    Tendsto (fun n => pairing μ (a n) ψ) atTop (𝓝 (pairing μ b ψ)) := by
  have hval (c : Lp X 2 μ) : inner ℝ c (hψ.toLp ψ) = pairing μ c ψ := by
    rw [L2.inner_def]
    exact pair_congr_right hψ.coeFn_toLp
  have hc : Continuous (fun c : Lp X 2 μ => inner ℝ c (hψ.toLp ψ)) :=
    continuous_id.inner continuous_const
  simpa only [Function.comp_def,hval] using (hc.tendsto b).comp h

private theorem fderiv_coordinates {f : Z → X} {x : Z} (hf : DifferentiableAt ℝ f x) (v : Z) :
    fderiv ℝ (fun y => coordinates (f y)) x v = coordinates (fderiv ℝ f x v) := by
  let L := coordinates.toContinuousLinearEquiv.toContinuousLinearMap
  have h := (L.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  exact DFunLike.congr_fun h v

private theorem weighted_test_mem {μ : Measure Z} [IsFiniteMeasure μ] {O W : Set Z} (hO : IsOpen O)
    {ρ : Z → ℝ} (hρ : ContDiffOn ℝ ∞ ρ O) (hρpos : ∀ x ∈ O, 0 < ρ x)
    (hWO : W ⊆ O) {ψ : Z → X} (hψ : TestOn W ψ) (i : Fin 4) :
    MemLp (weightTest ρ i ψ) 2 μ := by
  have hdρ : ContDiffOn ℝ ∞ (fun x => fderiv ℝ ρ x (d i)) O :=
    (hρ.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const
  have hdψ : ContDiff ℝ ∞ (fun x => δ i ψ x) :=
    (hψ.1.fderiv_right (by simp)).clm_apply contDiff_const
  have hlocal : ContDiffOn ℝ ∞ (weightTest ρ i ψ) O :=
    hdψ.contDiffOn.add ((hdρ.div hρ (fun x hx => (hρpos x hx).ne')).smul hψ.1.contDiffOn)
  have hsub : tsupport (weightTest ρ i ψ) ⊆ tsupport ψ := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra hnot
    have hd : δ i ψ x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hnot ((tsupport_fderiv_apply_subset ℝ (d i)) h))
    exact hx (by simp only [weightTest,hd,image_eq_zero_of_notMem_tsupport hnot,smul_zero,add_zero])
  have hs := smooth_of_supported_on_open hO hlocal (hsub.trans (hψ.2.2.trans hWO))
  exact hs.continuous.memLp_of_hasCompactSupport
    (hψ.2.1.of_isClosed_subset (isClosed_tsupport _) hsub)

private theorem locally_weighted_ibp {B O Q W : Set Z} {ρ : Z → ℝ}
    (hB : IsOpen B) (hO : IsOpen O) (hQ : IsCompact Q) (hBQ : B ⊆ Q)
    (hQO : Q ⊆ O) (hWB : W ⊆ B) (win : Window (patchPhys B ρ) B O ρ)
    {f ψ : Z → X} (hf : ContDiffOn ℝ ∞ f O) (hψ : TestOn W ψ) (i : Fin 4) :
    pairing (patchPhys B ρ) (δ i f) ψ = -pairing (patchPhys B ρ) f (weightTest ρ i ψ) := by
  obtain ⟨χ,hχ,hχsup,hχone⟩ := smooth_cutoff_near_compact hQ hO hQO
  let G : Z → X := fun x => χ x • f x
  have hG : ContDiff ℝ ∞ G :=
    smooth_of_supported_on_open hO (hχ.contDiffOn.smul hf)
      ((tsupport_smul_subset_left χ f).trans hχsup)
  have hEq : Set.EqOn G f B := fun x hx => by rw [show G x = χ x • f x from rfl,hχone x (hBQ hx),one_smul]
  have hDiffEq (x : Z) (hx : x ∈ B) : δ i G x = δ i f x := by
    have hnear : ∀ᶠ y in 𝓝 x, y ∈ B := hB.mem_nhds hx
    have hGerm : G =ᶠ[𝓝 x] f := hnear.mono (fun _ hy => hEq hy)
    exact DFunLike.congr_fun hGerm.fderiv_eq (d i)
  let L := coordinates.toContinuousLinearEquiv.toContinuousLinearMap
  let fA : Z → Coordinates := coordinates ∘ G
  let ψA : Z → Coordinates := coordinates ∘ ψ
  have hfA : ContDiff ℝ ∞ fA := L.contDiff.comp hG
  have hψA : ContDiff ℝ ∞ ψA := L.contDiff.comp hψ.1
  have hSupp : tsupport ψA ⊆ tsupport ψ :=
    support_of_pointwise_zero (fun x hx => by simp only [ψA,Function.comp_apply,hx,map_zero])
  have hComp : HasCompactSupport ψA := hψ.2.1.of_isClosed_subset (isClosed_tsupport _) hSupp
  have hIBP := local_weighted_smooth_ibp win hWB hfA ⟨hψA,hComp,hSupp.trans hψ.2.2⟩ i
  have hδ (x : Z) (hx : x ∈ B) : delta i fA x = coordinates (δ i f x) :=
    (fderiv_coordinates (hG.differentiable (by simp) x) (d i)).trans
      (congrArg coordinates (hDiffEq x hx))
  have hWeighted (x : Z) : weightedDelta ρ i ψA x = coordinates (weightTest ρ i ψ x) := by
    change fderiv ℝ (fun y => coordinates (ψ y)) x (d i) +
      (fderiv ℝ ρ x (d i) / ρ x) • (coordinates (ψ x)) =
        coordinates (δ i ψ x + (fderiv ℝ ρ x (d i) / ρ x) • ψ x)
    rw [fderiv_coordinates (hψ.1.differentiable (by simp) x),map_add,map_smul]
  have h₁ : pairing (patchPhys B ρ) (δ i f) ψ = pair (patchPhys B ρ) (delta i fA) ψA := by
    apply integral_congr_ae
    filter_upwards [physical_ae_ball hB.measurableSet ρ] with x hx
    rw [hδ x hx]
    exact (coordinates.inner_map_map _ _).symm
  have h₂ : pairing (patchPhys B ρ) f (weightTest ρ i ψ) =
      pair (patchPhys B ρ) fA (weightedDelta ρ i ψA) := by
    apply integral_congr_ae
    filter_upwards [physical_ae_ball hB.measurableSet ρ] with x hx
    rw [hWeighted x, show fA x = coordinates (f x) from congrArg coordinates (hEq hx)]
    exact (coordinates.inner_map_map _ _).symm
  rw [h₁,h₂]
  exact hIBP

private theorem pairing_separates {B W O : Set Z} {ρ : Z → ℝ} (hW : IsOpen W)
    (hWB : W ⊆ B) (hWO : W ⊆ O) (hnull : (volume : Measure Z) (B \ W) = 0)
    (hρ : ContDiffOn ℝ ∞ ρ O) [IsFiniteMeasure (patchPhys B ρ)] {f g : Lp X 2 (patchPhys B ρ)}
    (h : ∀ ψ : Z → X, TestOn W ψ → pairing (patchPhys B ρ) f ψ = pairing (patchPhys B ρ) g ψ) :
    f = g := by
  let μ := patchPhys B ρ
  let z : Z → X := fun x => f x - g x
  let zA : Z → Coordinates := coordinates ∘ z
  let L := coordinates.toContinuousLinearEquiv.toContinuousLinearMap
  have hμ : μ = LocalWeightedMatrixIBP.localWeightedVolume W ρ := physical_eq_test_measure hW hWB hnull ρ
  have hz : MemLp z 2 μ := (Lp.memLp f).sub (Lp.memLp g)
  have hzA : MemLp zA 2 μ := L.comp_memLp' hz
  have hzero (ψA : Z → Coordinates) (hS : ContDiff ℝ ∞ ψA)
      (hC : HasCompactSupport ψA) (hWψ : tsupport ψA ⊆ W) :
      (∫ x, inner ℝ (zA x) (ψA x) ∂μ) = 0 := by
    let ψ : Z → X := coordinates.symm ∘ ψA
    have hψS : ContDiff ℝ ∞ ψ := coordinates.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp hS
    have hSupp : tsupport ψ ⊆ tsupport ψA :=
      support_of_pointwise_zero (fun x hx => by simp only [ψ,Function.comp_apply,hx,map_zero])
    have hψC : HasCompactSupport ψ := hC.of_isClosed_subset (isClosed_tsupport _) hSupp
    have hψ : TestOn W ψ := ⟨hψS,hψC,hSupp.trans hWψ⟩
    have hψMem : MemLp ψ 2 μ := hψS.continuous.memLp_of_hasCompactSupport hψC
    have hist : (∫ x, inner ℝ (zA x) (ψA x) ∂μ) = pairing μ f ψ - pairing μ g ψ := by
      have hPoint (x : Z) : inner ℝ (zA x) (ψA x) =
          inner ℝ (f x) (ψ x) - inner ℝ (g x) (ψ x) := by
        rw [← inner_sub_left]
        have hψx : coordinates (ψ x) = ψA x := coordinates.apply_symm_apply _
        rw [← hψx]
        exact coordinates.inner_map_map (z x) (ψ x)
      simp_rw [hPoint]
      exact integral_sub (integrable_pair (Lp.memLp f) hψMem) (integrable_pair (Lp.memLp g) hψMem)
    rw [hist,h ψ hψ,sub_self]
  have hA : ∀ᵐ x ∂μ, zA x = 0 := by
    rw [hμ] at hzA hzero ⊢
    exact LocalWeightedTestSeparation.ae_eq_zero_of_smooth_tests W ρ hW
      (hρ.continuousOn.mono hWO) zA hzA hzero
  apply Lp.ext
  filter_upwards [hA] with x hx
  apply sub_eq_zero.mp
  apply coordinates.injective
  simpa only [zA,Function.comp_apply,map_zero] using hx

private theorem continuous_of_supported_on_open {F : Type*}
    [NormedAddCommGroup F] {O : Set Z} (hO : IsOpen O)
    {f : Z → F} (hf : ContinuousOn f O) (hs : tsupport f ⊆ O) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ O
  · exact hf.continuousAt (hO.mem_nhds hx)
  · have hnear : f =ᶠ[𝓝 x] fun _ => (0 : F) := by
      have hnh : (tsupport f)ᶜ ∈ 𝓝 x :=
        (isClosed_tsupport f).isOpen_compl.mem_nhds (fun h => hx (hs h))
      filter_upwards [hnh] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    exact continuousAt_const.congr_of_eventuallyEq hnear

private theorem adjoint_test_mem {μ : Measure Z} [IsFiniteMeasure μ] {O W : Set Z}
    (hO : IsOpen O) (hWO : W ⊆ O) {L : Z → X →L[ℝ] X}
    (hL : ContinuousOn L O) {ψ : Z → X} (hψ : TestOn W ψ) :
    MemLp (fun x => (L x).adjoint (ψ x)) 2 μ := by
  let test : Z → X := fun x => (L x).adjoint (ψ x)
  have hsub : tsupport test ⊆ tsupport ψ :=
    support_of_pointwise_zero (fun x hx => by simp only [test,hx,map_zero])
  have hA : Continuous (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := X) (F := X)) :=
    ContinuousLinearMap.adjoint.continuous
  have hcont : ContinuousOn test O :=
    (hA.comp_continuousOn hL).clm_apply hψ.1.continuous.continuousOn
  have ht := continuous_of_supported_on_open hO hcont (hsub.trans (hψ.2.2.trans hWO))
  exact ht.memLp_of_hasCompactSupport (hψ.2.1.of_isClosed_subset (isClosed_tsupport _) hsub)

private theorem scalar_test_mem {μ : Measure Z} [IsFiniteMeasure μ] {O W : Set Z}
    (hO : IsOpen O) (hWO : W ⊆ O) {c : Z → ℝ} (hc : ContinuousOn c O)
    {ψ : Z → X} (hψ : TestOn W ψ) : MemLp (fun x => c x • ψ x) 2 μ := by
  have hsup := tsupport_smul_subset_right c ψ
  exact (continuous_of_supported_on_open hO (hc.smul hψ.1.continuous.continuousOn)
    (hsup.trans (hψ.2.2.trans hWO))).memLp_of_hasCompactSupport
      (hψ.2.1.of_isClosed_subset (isClosed_tsupport _) hsup)

private theorem tangent_entry_smooth {O : Set Z} {Γ : Tangent} (hΓ : ContDiffOn ℝ ∞ Γ O)
    (i l j : Fin 4) : ContDiffOn ℝ ∞ (fun x => Γ x i l j) O := by
  exact ((contDiffOn_pi.mp ((contDiffOn_pi.mp ((contDiffOn_pi.mp hΓ) i)) l)) j)

private theorem correction_pair_formula {μ : Measure Z} {A : Coefficients} {Γ : Tangent}
    {k : ℕ} {i : Fin 4} {w : Word k} {u : Word k → Z → X} {ψ : Z → X}
    (hu : ∀ v, MemLp (u v) 2 μ)
    (hA : MemLp (fun x => (A i x).adjoint (ψ x)) 2 μ)
    (hΓ : ∀ (l : Fin k) (j : Fin 4), MemLp (fun x => Γ x i (w l) j • ψ x) 2 μ) :
    Integrable (fun x => inner ℝ (correction A Γ k i w (fun v => u v x) x) (ψ x)) μ ∧
    pairing μ (fun x => correction A Γ k i w (fun v => u v x) x) ψ =
      pairing μ (u w) (fun x => (A i x).adjoint (ψ x)) -
        ∑ l : Fin k, ∑ j : Fin 4, pairing μ (u (Function.update w l j)) (fun x => Γ x i (w l) j • ψ x) := by
  let a (x : Z) := inner ℝ (u w x) ((A i x).adjoint (ψ x))
  let b (l : Fin k) (j : Fin 4) (x : Z) :=
    inner ℝ (u (Function.update w l j) x) (Γ x i (w l) j • ψ x)
  have ha : Integrable a μ := integrable_pair (hu w) hA
  have hb (l : Fin k) (j : Fin 4) : Integrable (b l j) μ :=
    integrable_pair (hu (Function.update w l j)) (hΓ l j)
  have hsumRow (l : Fin k) : Integrable (fun x => ∑ j : Fin 4, b l j x) μ :=
    integrable_finsetSum _ (fun j _ => hb l j)
  have hsumAll : Integrable (fun x => ∑ l : Fin k, ∑ j : Fin 4, b l j x) μ :=
    integrable_finsetSum _ (fun l _ => hsumRow l)
  have hPoint (x : Z) : inner ℝ (correction A Γ k i w (fun v => u v x) x) (ψ x) =
      a x - ∑ l : Fin k, ∑ j : Fin 4, b l j x := by
    unfold correction a b
    rw [inner_sub_left, ← (A i x).adjoint_inner_right]
    simp only [sum_inner,real_inner_smul_left,real_inner_smul_right]
  refine ⟨(ha.sub hsumAll).congr (Eventually.of_forall fun x => (hPoint x).symm),?_⟩
  change (∫ x, inner ℝ (correction A Γ k i w (fun v => u v x) x) (ψ x) ∂μ) =
    (∫ x, a x ∂μ) - ∑ l : Fin k, ∑ j : Fin 4, ∫ x, b l j x ∂μ
  simp_rw [hPoint]
  rw [integral_sub ha hsumAll,integral_finsetSum _ (fun l _ => hsumRow l)]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  exact integral_finsetSum _ (fun j _ => hb l j)

private theorem strong_correction_pair {μ : Measure Z} [IsFiniteMeasure μ]
    {O W : Set Z} (hO : IsOpen O) (hWO : W ⊆ O)
    {A : Coefficients} {Γ : Tangent} (hA : ∀ i, ContDiffOn ℝ ∞ (A i) O)
    (hΓ : ContDiffOn ℝ ∞ Γ O)
    {k : ℕ} (i : Fin 4) (w : Word k) {ψ : Z → X} (hψ : TestOn W ψ)
    {a : Word k → ℕ → Lp X 2 μ} {b : Word k → Lp X 2 μ}
    (ht : ∀ v, Tendsto (a v) atTop (𝓝 (b v))) :
    Tendsto (fun n => pairing μ
      (fun x => correction A Γ k i w (fun v => a v n x) x) ψ) atTop
      (𝓝 (pairing μ (fun x => correction A Γ k i w (fun v => b v x) x) ψ)) := by
  have hAdj := adjoint_test_mem (μ := μ) hO hWO (hA i).continuousOn hψ
  have hSc (l : Fin k) (j : Fin 4) :=
    scalar_test_mem (μ := μ) hO hWO (tangent_entry_smooth hΓ i (w l) j).continuousOn hψ
  have hlim := (tendsto_pair (ht w) hAdj).sub
    (tendsto_finsetSum Finset.univ (fun l (_ : l ∈ Finset.univ) =>
      tendsto_finsetSum Finset.univ (fun j (_ : j ∈ Finset.univ) =>
        tendsto_pair (ht (Function.update w l j)) (hSc l j))))
  rw [← (correction_pair_formula (fun v => Lp.memLp (b v)) hAdj hSc).2] at hlim
  exact hlim.congr (fun n => (correction_pair_formula (fun v => Lp.memLp (a v n)) hAdj hSc).2.symm)

private theorem recursive_smooth {O : Set Z} (hO : IsOpen O)
    {A : Coefficients} {Γ : Tangent} (hA : ∀ i, ContDiffOn ℝ ∞ (A i) O)
    (hΓ : ContDiffOn ℝ ∞ Γ O) {D : DFamily}
    (h₀ : ∀ f, D 0 f (fun j => Fin.elim0 j) = f)
    (hNext : ∀ k f i (w : Word k) x, D (k+1) f (Fin.cons i w) x =
      δ i (D k f w) x + correction A Γ k i w (fun v => D k f v x) x)
    {f : Z → X} (hf : ContDiff ℝ ∞ f) :
    ∀ k (w : Word k), ContDiffOn ℝ ∞ (D k f w) O := by
  intro k
  induction k with
  | zero =>
    intro w
    have hw : w = (fun j => Fin.elim0 j) := Subsingleton.elim _ _
    rw [hw,h₀]
    exact hf.contDiffOn
  | succ k ih =>
    intro w
    let i := w 0
    let v := Fin.tail w
    have hw : Fin.cons i v = w := Fin.cons_self_tail w
    rw [← hw]
    have hEq : D (k+1) f (Fin.cons i v) =
      fun x => δ i (D k f v) x + correction A Γ k i v (fun a => D k f a x) x :=
      funext (hNext k f i v)
    rw [hEq]
    have hd : ContDiffOn ℝ ∞ (fun x => δ i (D k f v) x) O :=
      ((ih v).fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const
    have hc : ContDiffOn ℝ ∞ (fun x => correction A Γ k i v (fun a => D k f a x) x) O := by
      unfold correction
      apply ((hA i).clm_apply (ih v)).sub
      apply ContDiffOn.sum
      intro l _
      apply ContDiffOn.sum
      intro j _
      exact (tangent_entry_smooth hΓ i (v l) j).smul (ih (Function.update v l j))
    exact hd.add hc

private theorem weak_of_strong_recursive {B O Q W : Set Z} {ρ : Z → ℝ}
    [IsFiniteMeasure (patchPhys B ρ)]
    (hB : IsOpen B) (hO : IsOpen O) (hQ : IsCompact Q) (hBQ : B ⊆ Q)
    (hQO : Q ⊆ O) (hWB : W ⊆ B) (win : Window (patchPhys B ρ) B O ρ)
    (hρ : ContDiffOn ℝ ∞ ρ O) (hρpos : ∀ x ∈ O, 0 < ρ x)
    {A : Coefficients} {Γ : Tangent} (hA : ∀ i, ContDiffOn ℝ ∞ (A i) O)
    (hΓ : ContDiffOn ℝ ∞ Γ O) {D : DFamily}
    (h₀ : ∀ f, D 0 f (fun j => Fin.elim0 j) = f)
    (hNext : ∀ k f i (w : Word k) x, D (k+1) f (Fin.cons i w) x =
      δ i (D k f w) x + correction A Γ k i w (fun v => D k f v x) x)
    {m : ℕ} {f : ℕ → Z → X} (hf : ∀ n, ContDiff ℝ ∞ (f n))
    {a : ∀ k : ℕ, Word k → ℕ → Lp X 2 (patchPhys B ρ)} {b : Family (patchPhys B ρ)}
    (hAE : ∀ k, k ≤ m → ∀ w n, (fun x : Z => a k w n x) =ᵐ[patchPhys B ρ] D k (f n) w)
    (hLim : ∀ k, k ≤ m → ∀ w, Tendsto (a k w) atTop (𝓝 (b k w))) :
    WeakOn (patchPhys B ρ) W ρ A Γ m b := by
  intro k hk i w ψ hψ
  let μ := patchPhys B ρ
  let _ : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (patchPhys B ρ))
  have hWO := hWB.trans (hBQ.trans hQO)
  have hψM : MemLp ψ 2 μ := hψ.1.continuous.memLp_of_hasCompactSupport hψ.2.1
  have hWeighted := weighted_test_mem (μ := μ) hO hρ hρpos hWO hψ i
  have hLeft := tendsto_pair (hLim (k+1) hk (Fin.cons i w)) hψM
  have hRight := ((tendsto_pair (hLim k hk.le w) hWeighted).neg).add
    (strong_correction_pair hO hWO hA hΓ i w hψ (hLim k hk.le))
  have hAdj := adjoint_test_mem (μ := μ) hO hWO (hA i).continuousOn hψ
  have hSc (l : Fin k) (j : Fin 4) :=
    scalar_test_mem (μ := μ) hO hWO (tangent_entry_smooth hΓ i (w l) j).continuousOn hψ
  have hApprox (n : ℕ) : pairing μ (a (k+1) (Fin.cons i w) n) ψ =
      -pairing μ (a k w n) (weightTest ρ i ψ) +
        pairing μ (fun x => correction A Γ k i w (fun v => a k v n x) x) ψ := by
    let g := D k (f n) w
    let next := D (k+1) (f n) (Fin.cons i w)
    let corr : Z → X := fun x => correction A Γ k i w (fun v => D k (f n) v x) x
    have hg : ContDiffOn ℝ ∞ g O := recursive_smooth hO hA hΓ h₀ hNext (hf n) k w
    have hCorrAE : (fun x => correction A Γ k i w (fun v => a k v n x) x) =ᵐ[μ] corr := by
      have hall : ∀ᵐ x ∂μ, ∀ v, a k v n x = D k (f n) v x :=
        Filter.eventually_all.mpr (fun v => hAE k hk.le v n)
      exact hall.mono fun x hx => congrArg (fun z => correction A Γ k i w z x) (funext hx)
    have hIntCorr : Integrable (fun x => inner ℝ (corr x) (ψ x)) μ :=
      ((correction_pair_formula (fun v => Lp.memLp (a k v n)) hAdj hSc).1).congr
        (hCorrAE.mono fun x hx => congrArg (fun z => inner ℝ z (ψ x)) hx)
    have hIntNext : Integrable (fun x => inner ℝ (next x) (ψ x)) μ :=
      integrable_pair ((Lp.memLp (a (k+1) (Fin.cons i w) n)).ae_eq (hAE (k+1) hk (Fin.cons i w) n)) hψM
    have hSum (x : Z) : inner ℝ (next x) (ψ x) =
        inner ℝ (δ i g x) (ψ x) + inner ℝ (corr x) (ψ x) := by
      change inner ℝ (D (k+1) (f n) (Fin.cons i w) x) (ψ x) = _
      rw [hNext,inner_add_left]
    have hIntD : Integrable (fun x => inner ℝ (δ i g x) (ψ x)) μ :=
      (hIntNext.sub hIntCorr).congr (Eventually.of_forall fun x => by
        change inner ℝ (next x) (ψ x) - inner ℝ (corr x) (ψ x) = _
        rw [hSum,add_sub_cancel_right])
    calc
      _ = pairing μ next ψ := pair_congr_left (hAE (k+1) hk (Fin.cons i w) n)
      _ = pairing μ (δ i g) ψ + pairing μ corr ψ := by
        simp_rw [pairing,hSum]
        exact integral_add hIntD hIntCorr
      _ = -pairing μ g (weightTest ρ i ψ) + pairing μ corr ψ := by
        rw [locally_weighted_ibp hB hO hQ hBQ hQO hWB win hg hψ i]
      _ = _ := by
        rw [← pair_congr_left (hAE k hk.le w n),← pair_congr_left hCorrAE]
  exact tendsto_nhds_unique hLeft (hRight.congr (fun n => (hApprox n).symm))

private theorem original_slots_unique {B O W : Set Z} {ρ : Z → ℝ}
    [IsFiniteMeasure (patchPhys B ρ)] (hW : IsOpen W) (hWB : W ⊆ B) (hWO : W ⊆ O)
    (hnull : (volume : Measure Z) (B \ W) = 0) (hρ : ContDiffOn ℝ ∞ ρ O)
    {A : Coefficients} {Γ : Tangent} {m : ℕ} {b J : Family (patchPhys B ρ)}
    (hzero : b 0 (fun j => Fin.elim0 j) = J 0 (fun j => Fin.elim0 j))
    (hb : WeakOn (patchPhys B ρ) W ρ A Γ m b) (hJ : WeakOn (patchPhys B ρ) W ρ A Γ m J) :
    ∀ k, k ≤ m → ∀ w : Word k, b k w = J k w := by
  intro k
  induction k with
  | zero =>
    intro hk w
    have hw : w = (fun j => Fin.elim0 j) := Subsingleton.elim _ _
    rwa [hw]
  | succ k ih =>
    intro hk w
    have hk' : k < m := hk
    let i := w 0
    let a := Fin.tail w
    have hw : Fin.cons i a = w := Fin.cons_self_tail w
    rw [← hw]
    apply pairing_separates hW hWB hWO hnull hρ
    intro ψ hψ
    have hLower : b k = J k := funext (ih hk'.le)
    rw [hb k hk' i a ψ hψ,hJ k hk' i a ψ hψ,hLower]

theorem the_same_normalized_patch_errors_converge_to_all_original_weak_jet_values :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := ASDGeometry.Complement G;
  let E := S.bundle;
  let H := S.endGeometry;
  let V := SU2Model;
  let X := ASDWeightedGauge.EndModel;
  let Y := ASDWeightedGauge.EndFiber E;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : M, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q;
  let Z := Model 4;
  let m := S.order;
  let op := ASDAdjoint.FrobeniusEnd.toEnd V;
  let ofOp := (ASDAdjoint.FrobeniusEnd.operatorEquiv V).symm;
  let one : X := ofOp (ContinuousLinearMap.id ℂ V);
  let adj := fun a : X => ofOp (op a).adjoint;
  let trace := ASDAdjoint.FrobeniusEnd.trace V;
  let skew := fun a : X => (1/2 : ℝ) • (a - adj a);
  let removeTrace := fun a : X => a - (((trace a) / 2 : ℂ) • one);
  let twoDet := fun (v w : V) => v 0 * w 1 - v 1 * w 0;
  let SU := fun a : X =>
    (∀ v w : V, inner ℂ (op a v) (op a w) = inner ℂ v w) ∧
    ∀ v w : V, twoDet (op a v) (op a w) = twoDet v w;
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let δ := fun (i : Fin 4) (f : Z → X) (x : Z) => fderiv ℝ f x (d i);
  let δword := fun (word : List (Fin 4)) (v : Z → X) => word.foldr δ v;
  let Word := fun k : ℕ => Fin k → Fin 4;
  let empty : Word 0 := fun j => Fin.elim0 j;
  4 ≤ m →
  ∃ (P : X →L[ℝ] X) (retract R : X → X) (η : ℝ → ℝ) (lip : ℝ),
    (∀ a, P a = ((trace a).re / 2) • one + removeTrace (skew a)) ∧
    (∀ a, retract a = (‖P a‖)⁻¹ • P a) ∧
    (∀ a, R a = (Real.sqrt (‖P a‖ ^ 2 + η (‖P a‖ ^ 2)))⁻¹ • P a) ∧
    ContDiff ℝ ∞ R ∧ 0 < lip ∧ (∀ a b, ‖R a - R b‖ ≤ lip * ‖a - b‖) ∧
    ∀ (O : Set Z) (r : ℝ), IsOpen O → 0 < r →
      let Q := Metric.closedBall (0 : Z) r;
      let B := Metric.ball (0 : Z) r;
      Q ⊆ O →
      ∀ (W : Set Z), IsOpen W → W ⊆ B → (volume : Measure Z) (B \ W) = 0 →
      ∀ (ρ : Z → ℝ), Measurable ρ → ContDiffOn ℝ ∞ ρ O →
        (∀ x ∈ O, 0 < ρ x) →
      let phys := ((volume : Measure Z).restrict B).withDensity (fun x => ENNReal.ofReal (ρ x));
      let weighted := fun (i : Fin 4) (ψ : Z → X) (x : Z) =>
        δ i ψ x + (fderiv ℝ ρ x (d i) / ρ x) • ψ x;
      ∀ (A : Fin 4 → Z → X →L[ℝ] X) (Γ : Z → Fin 4 → Fin 4 → Fin 4 → ℝ),
        (∀ i, ContDiffOn ℝ ∞ (A i) O) → ContDiffOn ℝ ∞ Γ O →
      let corr := fun (k : ℕ) (i : Fin 4) (w : Word k) (u : Word k → X) (x : Z) =>
        A i x (u w) - ∑ l : Fin k, ∑ j : Fin 4, Γ x i (w l) j • u (Function.update w l j);
      ∃ (D : ∀ k : ℕ, (Z → X) → Word k → Z → X),
        (∀ f, D 0 f empty = f) ∧
        (∀ k f i (w : Word k) x, D (k+1) f (Fin.cons i w) x =
          δ i (D k f w) x + corr k i w (fun a => D k f a x) x) ∧
        ∀ (B₀ : ℝ), 1 ≤ B₀ →
          let expn : List (Fin 4) → ℝ≥0∞ := fun word =>
            if word.length + 4 ≤ m then ∞ else if word.length + 2 ≤ m then 8 else
              if word.length + 1 ≤ m then 4 else 2;
          ∃ C_Q : ℝ, 0 < C_Q ∧
          ∀ (v : ℕ → Z → X) (u : Z → X) (ε : ℕ → ℝ)
            (J : ∀ k : ℕ, Word k → Lp X 2 phys),
            (∀ n, ContDiff ℝ ∞ (v n) ∧ (∀ x ∈ Q, ‖v n x‖ ≤ B₀) ∧
              ∀ word, word.length ≤ m → MemLp (δword word (v n)) (expn word) phys ∧
                eLpNorm (δword word (v n)) (expn word) phys ≤ ENNReal.ofReal B₀) →
            (∀ x ∈ Q, SU (u x)) → TendstoUniformlyOn v u atTop Q →
            (∀ n x, x ∈ Q → ‖v n x - u x‖ ≤ (1/4 : ℝ)) →
            (∀ N, 0 ≤ ε N) → Tendsto ε atTop (nhds 0) →
            (∀ N n n', N ≤ n → N ≤ n' →
              (∀ x ∈ Q, ‖v n x - v n' x‖ ≤ ε N) ∧
              ∀ word, word.length ≤ m →
                eLpNorm (fun x => δword word (v n) x - δword word (v n') x) (expn word) phys ≤ ENNReal.ofReal (ε N)) →
            ((fun x : Z => J 0 empty x) =ᵐ[phys] u) →
            (∀ k, k < m → ∀ i (w : Word k) (ψ : Z → X), ContDiff ℝ ∞ ψ →
              HasCompactSupport ψ → tsupport ψ ⊆ W →
              (∫ x : Z, inner ℝ (J (k+1) (Fin.cons i w) x) (ψ x) ∂phys) =
                -(∫ x : Z, inner ℝ (J k w x) (weighted i ψ x) ∂phys) +
                (∫ x : Z, inner ℝ (corr k i w (fun a => J k a x) x) (ψ x) ∂phys)) →
            ∃ app : ∀ k : ℕ, Word k → ℕ → Lp X 2 phys,
              (∀ n x, x ∈ Q → R (v n x) = retract (v n x) ∧ SU (R (v n x))) ∧
              ∀ k, k ≤ m → ∀ w : Word k,
                (∀ n, (fun x : Z => app k w n x) =ᵐ[phys] D k (R ∘ v n) w) ∧
                Tendsto (app k w) atTop (nhds (J k w)) ∧
                ∀ N n, N ≤ n → ‖app k w n - J k w‖ ≤ C_Q * ε N
:= by
  classical
  intro K disk ν omega S G M E H V X Y
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  let _ : ∀ q : M, NormedAddCommGroup (E.Fiber q) := ASDSectors.FramedSU2Bundle.normedFiber E
  let _ : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) := ASDSectors.FramedSU2Bundle.hermitianFiber E
  let _ : ∀ q : M, NormedSpace ℝ (E.Fiber q) := ASDSectors.FramedSU2Bundle.realNormedFiber E
  let _ : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) := ASDSectors.FramedSU2Bundle.scalarTower E
  let _ : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  let _ : ∀ q : M, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  intro Z m op ofOp one adj trace skew removeTrace twoDet SU dir deltaOp deltaWord Word empty hm
  obtain ⟨P,retract,R,η,lip,hP,hRet,hηS,hηN,hηsmall,hηlarge,hR,hRS,hlip,hRLip,hRnorm,hNear,
    hFix,hConj,hChain,hPatch⟩ :=
    OriginalASDNormalizedPatchHasItsActualQuantitativeNativeJetErrors.the_same_end_normalization_controls_every_actual_native_jet_error
  have hSameP : P = project := ContinuousLinearMap.ext fun a => (hP a).trans (project_formula a).symm
  refine ⟨P,retract,R,η,lip,hP,hRet,hR,hRS,hlip,hRLip,?_⟩
  intro O r hO hr Q B hQO W hW hWB hNull ρ hρMe hρ hPos phys weighted A Γ hA hΓ corr
  have hQ : IsCompact Q := isCompact_closedBall _ _
  have hB : IsOpen B := Metric.isOpen_ball
  have hBQ : B ⊆ Q := Metric.ball_subset_closedBall
  have hBO : B ⊆ O := hBQ.trans hQO
  let _ : IsFiniteMeasure phys := weighted_finite (hρ.continuousOn.mono hQO)
  have hPhysOn : ∀ᵐ x ∂phys, x ∈ B := physical_ae_ball hB.measurableSet ρ
  have hRestrictQ : phys.restrict Q = phys :=
    Measure.restrict_eq_self_of_ae_mem (hPhysOn.mono hBQ)
  have hClosure : closure B ⊆ Q := closure_minimal hBQ Metric.isClosed_closedBall
  have win : Window phys B O ρ := Window.mk hB hO hBO
    (hQ.of_isClosed_subset isClosed_closure hClosure) (hClosure.trans hQO)
    hPhysOn (hρ.mono hBO) (fun x hx => hPos x (hBO hx))
  have hJets := hPatch Q O phys hQ hO hQO A Γ hA hΓ
  dsimp only at hJets
  rw [hRestrictQ] at hJets
  obtain ⟨D,hD₀,hDstep,hBounds⟩ := hJets
  have hNext (k : ℕ) (f : Z → X) (i : Fin 4) (w : Word k) (x : Z) :
      D (k+1) f (Fin.cons i w) x =
        deltaOp i (D k f w) x + corr k i w (fun a => D k f a x) x := by
    rw [hDstep]
    exact add_sub_assoc _ _ _
  refine ⟨D,hD₀,hNext,?_⟩
  intro B₀ hB₀ expn
  obtain ⟨C_Q,hCQ,hErrors,hQuant⟩ := hBounds m hm B₀ hB₀
  refine ⟨C_Q,hCQ,?_⟩
  intro v u ε J hv hu hUnif hQuarter hε hεLim hTail hZeroJ hWeakJ
  obtain ⟨a,b,n₀,hEventually,hZeroB,hAll⟩ := hQuant v u ε hv hu hUnif hε hεLim hTail
  have hAllN (n : ℕ) (x : Z) (hx : x ∈ Q) :
      R (v n x) = retract (v n x) ∧ SU (R (v n x)) := by
    obtain ⟨hNorm,hFixed⟩ := actual_su2_is_fixed (u x) (hu x hx)
    have hDiff := project_contracts (u x - v n x)
    rw [map_sub,hFixed,norm_sub_rev (u x) (v n x)] at hDiff
    have hN := norm_sub_norm_le (u x) (project (v n x))
    rw [hNorm] at hN
    have hLower : (3/4 : ℝ) ≤ ‖project (v n x)‖ := by
      linarith [hQuarter n x hx]
    apply hNear
    rw [hSameP]
    exact (by norm_num : (1/4 : ℝ) ≤ 3/4).trans hLower
  have hLim (k : ℕ) (hk : k ≤ m) (w : Word k) :=
    (hAll k hk w).2.1
  have hAE (k : ℕ) (hk : k ≤ m) (w : Word k) (n : ℕ) :=
    (hAll k hk w).1 n
  have hWeakB : WeakOn phys W ρ A Γ m b :=
    weak_of_strong_recursive hB hO hQ hBQ hQO hWB win hρ hPos hA hΓ hD₀ hNext
      (f := fun n => R ∘ v n) (fun n => hRS.comp (hv n).1) hAE hLim
  have hJW : WeakOn phys W ρ A Γ m J := by
    intro k hk i w ψ hψ
    exact hWeakJ k hk i w ψ hψ.1 hψ.2.1 hψ.2.2
  have hZero : b 0 empty = J 0 empty := Lp.ext (hZeroB.trans hZeroJ.symm)
  have hSame := original_slots_unique hW hWB (hWB.trans hBO) hNull hρ hZero hWeakB hJW
  refine ⟨a,hAllN,?_⟩
  intro k hk w
  refine ⟨(hAll k hk w).1,?_⟩
  simpa only [hSame k hk w] using (hAll k hk w).2

end KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedPatchErrorsConvergeToTheActualWeakJets
