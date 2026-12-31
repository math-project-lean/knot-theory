import KnotHolonomy.ProofExecution20261113.OriginalASDActualExteriorEndSpectralColorsHaveTheirFourPhysicalWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDActualPhysicalEndHasItsSpectralGreenIdentity
import KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryBodyChartHasItsActualWeightedScalarCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryBodyCoefficientsNormalizeInTheirSameActualSmallCell
import KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryChartL2HasItsActualReadAndZeroExtension
import KnotHolonomy.ProofExecution20261113.OriginalASDSecondOrderChartHasItsExactDensityGreenPairing
import KnotHolonomy.ProofExecution20261113.OriginalASDEndChartTransitionPreservesAllFourWeakFirstJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularGreenSolutionHasItsNativeLocalizedH2Return

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 8000000

open scoped Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualExteriorEndGreenAndFirstJetsEnterTheirOrdinaryChart

universe u

section Internal

open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge
open KnotHolonomy.ProofExecution20261113

private abbrev E4 := Model 4
private abbrev axis4 (i : Fin 4) : E4 := EuclideanSpace.single i (1 : ℝ)
private abbrev part4 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (f : E4 → F) (x : E4) : F := fderiv ℝ f x (axis4 i)

private theorem exists_exterior_tube_radius (K : Representative) (p₀ : Complement K) :
    ∃ R : ℝ, 0 < R ∧ R ≤ tubeRadius K ∧ p₀ ∉ complementTubeBall K R := by
  by_cases hp : p₀ ∈ puncturedTube K
  · let R := min (tubeRadius K) ‖(tubeInverse K p₀).2‖
    have hRpos : 0 < R :=
      lt_min (tubeRadius_pos K) (norm_pos_iff.mpr (tubeInverse_normal_ne_zero K hp))
    have hRle : R ≤ tubeRadius K := min_le_left _ _
    refine ⟨R, hRpos, hRle, ?_⟩
    rw [mem_complementTubeBall_iff K hRle]
    rintro ⟨_, hlt⟩
    exact not_lt_of_ge (min_le_right (tubeRadius K) ‖(tubeInverse K p₀).2‖) hlt
  · refine ⟨tubeRadius K, tubeRadius_pos K, le_rfl, ?_⟩
    intro hmem
    exact hp (complementTubeBall_subset K le_rfl hmem)

private theorem exists_time_bump (lo hi : ℝ) (hlo : lo < hi) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧
      (∀ t ∈ Icc lo hi, θ t = 1) ∧
      ∃ Cθ : ℝ, 0 ≤ Cθ ∧ ∀ t : ℝ, |θ t| ≤ Cθ ∧ |deriv θ t| ≤ Cθ := by
  let mid : ℝ := (lo + hi) / 2
  let rIn : ℝ := (hi - lo) / 2 + 1
  let rOut : ℝ := (hi - lo) / 2 + 2
  have hrIn : 0 < rIn := by dsimp [rIn]; linarith
  have hrInOut : rIn < rOut := by dsimp [rIn, rOut]; linarith
  let B : ContDiffBump mid := ⟨rIn, rOut, hrIn, hrInOut⟩
  have hSmooth : ContDiff ℝ ∞ (B : ℝ → ℝ) := B.contDiff
  have hComp : HasCompactSupport (B : ℝ → ℝ) := B.hasCompactSupport
  have hDerivCont : Continuous (deriv (B : ℝ → ℝ)) := hSmooth.continuous_deriv (by simp)
  have hDerivComp : HasCompactSupport (deriv (B : ℝ → ℝ)) := hComp.deriv
  obtain ⟨C₁, hC₁⟩ := hComp.exists_bound_of_continuousOn hSmooth.continuous.continuousOn
  obtain ⟨C₂, hC₂⟩ := hDerivComp.exists_bound_of_continuousOn hDerivCont.continuousOn
  let Cθ := max 0 (max C₁ C₂)
  refine ⟨B, hSmooth, ?_, Cθ, le_max_left _ _, ?_⟩
  · intro t ht
    apply B.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> dsimp [B, mid, rIn] <;> linarith [ht.1, ht.2]
  · intro t
    constructor
    · by_cases ht : t ∈ tsupport (B : ℝ → ℝ)
      · have h1 : |B t| ≤ C₁ := by simpa only [Real.norm_eq_abs] using hC₁ t ht
        exact h1.trans ((le_max_left C₁ C₂).trans (le_max_right 0 _))
      · rw [image_eq_zero_of_notMem_tsupport ht, abs_zero]
        exact le_max_left _ _
    · by_cases ht : t ∈ tsupport (deriv (B : ℝ → ℝ))
      · have h2 : |deriv (B : ℝ → ℝ) t| ≤ C₂ := by simpa only [Real.norm_eq_abs] using hC₂ t ht
        exact h2.trans ((le_max_right C₁ C₂).trans (le_max_right 0 _))
      · rw [image_eq_zero_of_notMem_tsupport ht, abs_zero]
        exact le_max_left _ _

set_option linter.style.haveILetI false in
private theorem genuine_end_inverse {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) (side : Bool) (seed : UnitS3 × Completion.PositiveTime) :
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    let em := ASDGeometry.openEndMap (d := d) side;
    IsOpen (range em) ∧ ContMDiff Completion.ambientEndModel (𝓡 4) ∞ em ∧
    ∃ inv : Completion.Ambient d → UnitS3 × Completion.PositiveTime,
      (∀ p, inv (em p) = p) ∧
      (∀ x ∈ range em, em (inv x) = x ∧ ContMDiffAt (𝓡 4) Completion.ambientEndModel ∞ inv x) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro em
  have he : Topology.IsOpenEmbedding em := by
    cases side
    · exact G.innerOpenEnd_openEmbedding
    · exact G.outerOpenEnd_openEmbedding
  have hi : IsImmersion Completion.ambientEndModel (𝓡 4) ∞ em := by
    cases side
    · exact G.innerOpenEnd_immersion
    · exact G.outerOpenEnd_immersion
  letI : Nonempty (UnitS3 × Completion.PositiveTime) := ⟨seed⟩
  let chart := he.toOpenPartialHomeomorph em
  let inv := chart.symm
  have hRight (x : Completion.Ambient d) (hx : x ∈ range em) : em (inv x) = x :=
    he.toOpenPartialHomeomorph_right_inv em hx
  refine ⟨he.isOpen_range, fun p => (hi.isImmersionAt p).contMDiffAt,
    inv, fun _ => he.toOpenPartialHomeomorph_left_inv em, ?_⟩
  intro x hx
  have hCont : ContinuousAt inv x := by
    apply chart.continuousOn_symm.continuousAt
    rw [show chart.target = range em from he.toOpenPartialHomeomorph_target em]
    exact he.isOpen_range.mem_nhds hx
  have hGerm : em ∘ inv =ᶠ[𝓝 x] id := by
    filter_upwards [he.isOpen_range.mem_nhds hx] with y hy using hRight y hy
  have hComp : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (em ∘ inv) x :=
    contMDiffAt_id.congr_of_eventuallyEq hGerm
  exact ⟨hRight x hx, (ContMDiffAt.iff_comp_isImmersionAtOfComplement
    ((hi.isImmersionAt (inv x)).isImmersionAtOfComplement_complement)).mpr ⟨hCont, hComp⟩⟩

private theorem cylinder_measurePreserving {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y] (ν : Measure X) (μ : Measure Y) (s : Set Y)
    (hs : IsOpen s) (e : X ≃ₜ s) (hMap : Measure.map (fun x => (e x).val) ν = μ.restrict s) :
    MeasurePreserving e ν (Measure.comap (Subtype.val : s → Y) μ) := by
  have hEmb : MeasurableEmbedding (Subtype.val : s → Y) :=
    MeasurableEmbedding.subtype_coe hs.measurableSet
  refine ⟨e.continuous.measurable, ?_⟩
  have hLift : Measure.map (Subtype.val : s → Y) (Measure.map e ν) =
      Measure.map (Subtype.val : s → Y) (Measure.comap (Subtype.val : s → Y) μ) := by
    rw [Measure.map_map hEmb.measurable e.continuous.measurable,
      map_comap_subtype_coe hs.measurableSet μ]
    exact hMap
  have hComap := congrArg (Measure.comap (Subtype.val : s → Y)) hLift
  simpa only [hEmb.comap_map] using hComap

private theorem prodMap_id_qmp {T X Y : Type*}
    [MeasurableSpace T] [MeasurableSpace X] [MeasurableSpace Y]
    {dt : Measure T} {μ : Measure X} {ν : Measure Y}
    [SFinite dt] [SFinite μ] [SFinite ν]
    {g : X → Y} (hg : Measure.QuasiMeasurePreserving g μ ν) :
    Measure.QuasiMeasurePreserving (Prod.map id g) (dt.prod μ) (dt.prod ν) := by
  have hMeas : Measurable (Prod.map (id : T → T) g) :=
    measurable_fst.prodMk (hg.measurable.comp measurable_snd)
  refine ⟨hMeas, Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_⟩
  rw [Measure.map_apply hMeas hs]
  rw [Measure.prod_apply hs] at hs0
  have hZeroAE : ∀ᵐ t ∂dt, ν (Prod.mk t ⁻¹' s) = 0 :=
    (lintegral_eq_zero_iff (measurable_measure_prodMk_left hs)).mp hs0
  rw [Measure.prod_apply (hMeas hs)]
  apply (lintegral_eq_zero_iff (measurable_measure_prodMk_left (hMeas hs))).mpr
  filter_upwards [hZeroAE] with t ht
  have hPre : Prod.mk t ⁻¹' (Prod.map (id : T → T) g ⁻¹' s) = g ⁻¹' (Prod.mk t ⁻¹' s) := rfl
  rw [hPre]
  exact hg.preimage_null ht

private theorem ae_prod_of_ae_ae_aemeasurable {T X A : Type*}
    [MeasurableSpace T] [MeasurableSpace X]
    [TopologicalSpace A] [SecondCountableTopology A] [T2Space A] [MeasurableSpace A] [BorelSpace A]
    {dt : Measure T} {μ : Measure X} [SFinite dt] [SFinite μ]
    {f g : T × X → A} (hf : AEMeasurable f (dt.prod μ)) (hg : AEMeasurable g (dt.prod μ))
    (h : ∀ᵐ t ∂dt, ∀ᵐ x ∂μ, f (t, x) = g (t, x)) :
    f =ᵐ[dt.prod μ] g := by
  have h1 : ∀ᵐ t ∂dt, ∀ᵐ x ∂μ, f (t, x) = hf.mk f (t, x) :=
    Measure.ae_ae_of_ae_prod hf.ae_eq_mk
  have h2 : ∀ᵐ t ∂dt, ∀ᵐ x ∂μ, g (t, x) = hg.mk g (t, x) :=
    Measure.ae_ae_of_ae_prod hg.ae_eq_mk
  have hmk_iter : ∀ᵐ t ∂dt, ∀ᵐ x ∂μ, hf.mk f (t, x) = hg.mk g (t, x) := by
    filter_upwards [h, h1, h2] with t ht ht1 ht2
    filter_upwards [ht, ht1, ht2] with x hx hx1 hx2
    exact hx1.symm.trans (hx.trans hx2)
  have hSet : MeasurableSet {z : T × X | hf.mk f z = hg.mk g z} :=
    measurableSet_eq_fun hf.measurable_mk hg.measurable_mk
  have hmk : hf.mk f =ᵐ[dt.prod μ] hg.mk g :=
    (Measure.ae_prod_iff_ae_ae hSet).mpr hmk_iter
  exact hf.ae_eq_mk.trans (hmk.trans hg.ae_eq_mk.symm)

private theorem compact_test_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : Set E4} (hW : IsOpen W) {rho : E4 → ℝ} (hρ : ContDiffOn ℝ ∞ rho W)
    {v : E4 → F} (hv : ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ W) :
    ContDiff ℝ ∞ (fun x => rho x • v x) ∧
      HasCompactSupport (fun x => rho x • v x) ∧
      tsupport (fun x => rho x • v x) ⊆ W := by
  have hSupport : tsupport (fun x => rho x • v x) ⊆ tsupport v :=
    tsupport_smul_subset_right rho v
  refine ⟨?_, hv.2.1.of_isClosed_subset (isClosed_tsupport _) hSupport, hSupport.trans hv.2.2⟩
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ W
  · exact ((hρ.smul hv.1.contDiffOn) x hx).contDiffAt (hW.mem_nhds hx)
  · have he : (fun y => rho y • v y) =ᶠ[𝓝 x] (fun _ => (0 : F)) := by
      filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds (fun h => hx (hv.2.2 h))]
        with y hy
      simp only [image_eq_zero_of_notMem_tsupport hy, smul_zero]
    exact contDiffAt_const.congr_of_eventuallyEq he

private theorem integrable_of_continuousOn_compact_support {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {μ : Measure E4} [IsLocallyFiniteMeasure μ]
    {K : Set E4} (hK : IsCompact K) {f : E4 → Z} (hf : ContinuousOn f K)
    (hZero : ∀ x ∉ K, f x = 0) : Integrable f μ := by
  have hInd : K.indicator f = f := by
    funext x
    by_cases hx : x ∈ K
    · exact indicator_of_mem hx f
    · rw [indicator_of_notMem hx, hZero x hx]
  rw [← hInd, integrable_indicator_iff hK.measurableSet]
  exact ContinuousOn.integrableOn_compact hK hf

private theorem flat_compact_pairing_separates {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {W : Set E4} (hW : IsOpen W)
    {P Q : E4 → F} (hP : ContinuousOn P W) (hQ : ContinuousOn Q W)
    (hTests : ∀ f : E4 → F, (ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ W) →
      (∫ x in W, inner ℝ (f x) (P x)) = ∫ x in W, inner ℝ (f x) (Q x)) :
    EqOn P Q W := by
  let μ := (volume : Measure E4).restrict W
  let H := fun x => P x - Q x
  have hH : ContinuousOn H W := hP.sub hQ
  have hLoc : LocallyIntegrableOn H W μ := hH.locallyIntegrableOn hW.measurableSet
  have hAE : ∀ᵐ x ∂μ, x ∈ W → H x = 0 := by
    apply hW.ae_eq_zero_of_integral_contDiff_smul_eq_zero hLoc
    intro φ hφ hComp hSupp
    have hContV : ContinuousOn (fun x => φ x • H x) (tsupport φ) :=
      hφ.continuous.continuousOn.smul (hH.mono hSupp)
    have hV : Integrable (fun x => φ x • H x) μ :=
      integrable_of_continuousOn_compact_support hComp hContV
        (fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx, zero_smul])
    apply integral_eq_zero_of_forall_integral_inner_eq_zero ℝ _ hV
    intro c
    let f : E4 → F := fun x => φ x • c
    have hf : ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ W :=
      ⟨hφ.smul_const c, hComp.smul_right, (tsupport_smul_subset_left φ (fun _ => c)).trans hSupp⟩
    have hPair := hTests f hf
    have hIntSide {R : E4 → F} (hR : ContinuousOn R W) :
        Integrable (fun x => inner ℝ (f x) (R x)) μ :=
      integrable_of_continuousOn_compact_support hComp
        ((hf.1.continuous.continuousOn).inner (hR.mono hSupp)) (fun x hx => by
          simp only [f, image_eq_zero_of_notMem_tsupport hx, zero_smul, inner_zero_left])
    calc
      _ = ∫ x, inner ℝ (f x) (P x) - inner ℝ (f x) (Q x) ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          change inner ℝ c (φ x • (P x - Q x)) =
            inner ℝ (φ x • c) (P x) - inner ℝ (φ x • c) (Q x)
          rw [real_inner_smul_right, inner_sub_right, real_inner_smul_left,
            real_inner_smul_left, mul_sub]
      _ = 0 := by rw [integral_sub (hIntSide hP) (hIntSide hQ), hPair, sub_self]
  have hEq : P =ᵐ[μ] Q := by
    filter_upwards [ae_restrict_mem hW.measurableSet, hAE] with x hx h
    exact sub_eq_zero.mp (h hx)
  exact Measure.eqOn_open_of_ae_eq hEq hW hP hQ

private theorem derivative_eqOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : Set E4} (hW : IsOpen W) {f g : E4 → F} (h : EqOn f g W) (i : Fin 4) :
    EqOn (part4 i f) (part4 i g) W := by
  intro x hx
  have he : f =ᶠ[𝓝 x] g := Filter.Eventually.mono (hW.mem_nhds hx) (fun _ hy => h hy)
  exact congrArg (fun L : E4 →L[ℝ] F => L (axis4 i)) he.fderiv_eq

private def indexZeroEquiv (r : ℕ) : TensorHSReadout.Index 4 r 0 ≃ Fin r where
  toFun k := k.2
  invFun j := (fun i : Fin 0 => Fin.elim0 i, j)
  left_inv _ := Prod.ext (Subsingleton.elim _ _) rfl
  right_inv _ := rfl

private def packZeroIsometry (r : ℕ) {Ad : Type*}
    [NormedAddCommGroup Ad] [InnerProductSpace ℝ Ad] (bF : OrthonormalBasis (Fin r) ℝ Ad) :
    Ad ≃ₗᵢ[ℝ] EuclideanSpace ℝ (TensorHSReadout.Index 4 r 0) :=
  bF.repr.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (indexZeroEquiv r).symm)

private theorem packZeroIsometry_apply (r : ℕ) {Ad : Type*}
    [NormedAddCommGroup Ad] [InnerProductSpace ℝ Ad] (bF : OrthonormalBasis (Fin r) ℝ Ad)
    (v : Ad) (k : TensorHSReadout.Index 4 r 0) :
    packZeroIsometry r bF v k = ⟪v, bF k.2⟫_ℝ := by
  change bF.repr v ((indexZeroEquiv r) k) = ⟪v, bF k.2⟫_ℝ
  rw [bF.repr_apply_apply]
  exact real_inner_comm v (bF k.2)

private theorem packZeroIsometry_symm_eq_decode (r : ℕ) {Ad : Type*}
    [NormedAddCommGroup Ad] [InnerProductSpace ℝ Ad] (bF : OrthonormalBasis (Fin r) ℝ Ad)
    (w : EuclideanSpace ℝ (TensorHSReadout.Index 4 r 0)) :
    (packZeroIsometry r bF).symm w =
      ∑ j : Fin r, w ((fun i : Fin 0 => Fin.elim0 i), j) • bF j := by
  apply (packZeroIsometry r bF).injective
  rw [(packZeroIsometry r bF).apply_symm_apply]
  apply PiLp.ext
  intro k
  rw [packZeroIsometry_apply, sum_inner]
  simp_rw [real_inner_smul_left, orthonormal_iff_ite.mp bF.orthonormal, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact congrArg w (Prod.ext (Subsingleton.elim _ _) rfl)

private def adjointCLM {F G : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G] :
    (F →L[ℝ] G) →L[ℝ] (G →L[ℝ] F) :=
  (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := F) (F := G)).toContinuousLinearEquiv.toContinuousLinearMap

private theorem isometryEquiv_adjoint_symm {F G : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (L : F ≃ₗᵢ[ℝ] G) :
    adjointCLM (L.symm.toLinearIsometry.toContinuousLinearMap) =
      L.toLinearIsometry.toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  change inner ℝ (L.symm.toLinearIsometry.toContinuousLinearMap.adjoint x) y = inner ℝ (L x) y
  rw [ContinuousLinearMap.adjoint_inner_left]
  change inner ℝ x (L.symm y) = inner ℝ (L x) y
  have h := L.inner_map_map x (L.symm y)
  simpa only [L.apply_symm_apply] using h.symm

private theorem clm_contDiffAt_of_basis {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : E4 → EuclideanSpace ℝ ι →L[ℝ] G) (x₀ : E4)
    (hCol : ∀ i : ι, ContDiffAt ℝ ∞ (fun x => A x (EuclideanSpace.single i (1 : ℝ))) x₀) :
    ContDiffAt ℝ ∞ A x₀ := by
  let proj (i : ι) : EuclideanSpace ℝ ι →L[ℝ] ℝ := PiLp.proj 2 (fun _ : ι => ℝ) i
  have hExpand (x : E4) : A x = ∑ i : ι, (proj i).smulRight (A x (EuclideanSpace.single i (1 : ℝ))) := by
    apply ContinuousLinearMap.ext
    intro v
    have hv : v = ∑ i : ι, v.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
      simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        ((EuclideanSpace.basisFun ι ℝ).sum_repr v).symm
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, sum_apply, ContinuousLinearMap.smulRight_apply]
    rfl
  rw [show A = fun x => ∑ i : ι, (proj i).smulRight (A x (EuclideanSpace.single i (1 : ℝ))) from
    funext hExpand]
  apply ContDiffAt.sum
  intro i _
  let lift : G →L[ℝ] (EuclideanSpace ℝ ι →L[ℝ] G) :=
    (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ ι) G) (proj i)
  exact lift.contDiff.contDiffAt.comp x₀ (hCol i)

end Internal

set_option maxRecDepth 8192 in
set_option maxHeartbeats 36000000 in
set_option synthInstance.maxHeartbeats 450000 in
set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.unusedVariables false in
set_option linter.unusedTactic false in
theorem the_actual_exterior_normal_value_and_load_supply_the_same_native_regular_green_inputs :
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
  let timeSet : Set ℝ := Set.Ioi 1;
  let Time := ↥timeSet;
  let E := fun e : Bool =>
    KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e);
  let Cyl := fun e => E e × Time;
  let baseVol := fun e : Bool =>
    KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure
      (ASDGeometry.endKnot (K := K) e) (ν : ℝ);
  let timeVol := (volume : Measure ℝ).comap (Subtype.val : Time → ℝ);
  let cylVol := fun e : Bool => (baseVol e).prod timeVol;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let Color := KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.HilbertSU2;
  let idColor := AdjointModelIdentification.modelIdentification.val;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let Δ := scalarNativeDeltaCore S.bundle J g Aref Dref;
  let φ := S.weight;
  let ad0 := ASDAdjoint.AdjointModel;
  let adjFib := ASDAdjoint.Fiber S.bundle;
  let tanFib := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad0 →L[ℝ] ad0;
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad0 adjFib q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad0 adjFib a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) tanFib a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) tanFib q).symmL ℝ q))) →
  S.GeometryConditions →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
    (fun e : Bool => e = false) → S.BoundaryIsFlat →
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e z (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
        readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      let physVol := fun e : Bool => Measure.comap (fun q : ↥(region e) => (q.val : P)) (S.measure : Measure P);
      ∃ cyl : ∀ e : Bool, Cyl e ≃ₜ (region e : Set P),
        (∀ e (p : Cyl e),
          (((cyl e p).val : P).val : Completion.Ambient disk) =
            endMap e (p.1.val,⟨p.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) p.2.property⟩)) ∧
        (∀ e (p : Cyl e), readTime e (cyl e p).val = p.2.val) ∧
        (∀ e, Measure.map (fun p : Cyl e => (cyl e p).val) (cylVol e) =
          S.measure.restrict (region e)) ∧
        ∀ (e : Bool) (hν : 0 < (ν : ℝ)) (z₀ : Circle),
          let Kb := ASDGeometry.endKnot (K := K) e;
          let B := KnotHolonomy.Family.KnotComplement.Complement Kb;
          let μ := patchedConeMeasure Kb (ν : ℝ);
          let EndR := Lp Color 2 μ;
          let EndH := FixedCone.H Kb (ν : ℝ);
          let A := (S.boundary e).val;
          let hA := (S.boundary e).property.1;
          let hreg := (S.boundary e).property.2;
          let T := FixedCone.minimalHessian Kb hν z₀ A hA hreg;
          let V := lp (fun _ : ℕ => ℂ) 2;
          let dt := (volume : Measure ℝ);
          let L := Lp V 2 dt;
          let paired := fun (x₀ x₁ y₀ y₁ : Color) =>
            ((inner ℝ x₀ y₀ + inner ℝ x₁ y₁ : ℝ) : ℂ) +
              Complex.I * ((inner ℝ x₀ y₁ - inner ℝ x₁ y₀ : ℝ) : ℂ);
          ∀ (b : HilbertBasis ℕ ℂ V) (freq : Bool → ℕ → ℝ)
            (C : V ≃ₗᵢ[ℝ] WithLp 2 (EndR × EndR)) (ι : EndR →ₗᵢ[ℝ] EndH),
            (∀ f : EndR, (fun y : B => ι f y) =ᵐ[μ] fun y => FixedCone.zeroFormInclusion (f y)) →
            (∀ j : ℕ, 0 ≤ freq e j) →
            (∀ x : V, C ((Complex.I : ℂ) • x) = WithLp.toLp 2 (-(C x).snd,(C x).fst)) →
            IsClosed (T.graph : Set (EndH × EndH)) →
            (∀ x a y z : EndH, (x,a) ∈ T.graph → (y,z) ∈ T.graph →
              inner ℝ a y = inner ℝ x z) →
            let W := WithLp 2 (EndH × EndH);
            let includePair : V → W := fun v => WithLp.toLp 2 (ι (C v).fst, ι (C v).snd);
            let pairGraph : W → W → Prop := fun x y =>
              (x.fst,y.fst) ∈ T.graph ∧ (x.snd,y.snd) ∈ T.graph;
            (∀ j : ℕ, ∃ h : W, pairGraph (includePair (b j)) h ∧
              pairGraph h (includePair (((freq e j : ℂ)^2) • b j))) →
            ∀ (TB : V →ₗ.[ℂ] V),
              (∀ x y : V, (x,y) ∈ TB.graph ↔
                ∀ j : ℕ, b.repr y j = ((freq e j : ℂ)^2) * b.repr x j) →
              (∀ R : ℝ, Set.Finite {j : ℕ | freq e j ≤ R}) →
              let F := scalarFourierModes b;
              let q := normalWeight freq e;
              let τ := normalTimeFrequency;
              let ang := fun a : ℝ × ℕ => freq e a.2;
              let δ := S.delta false;
              ∀ (T0 Tt Ttt Tww Bop : L →L[ℂ] L),
                (∀ f : L, (fun a => F (T0 f) a) =ᵐ[ScalarModeMeasure]
                  fun a => (q a : ℂ)⁻¹ * F f a) →
                (∀ f : L, (fun a => F (Tt f) a) =ᵐ[ScalarModeMeasure]
                  fun a => (Complex.I * (τ a : ℂ) / (q a : ℂ)) * F f a) →
                (∀ f : L, (fun a => F (Ttt f) a) =ᵐ[ScalarModeMeasure]
                  fun a => (-((τ a : ℂ)^2) / (q a : ℂ)) * F f a) →
                (∀ f : L, (fun a => F (Tww f) a) =ᵐ[ScalarModeMeasure]
                  fun a => ((ang a : ℂ)^2 / (q a : ℂ)) * F f a) →
                (∀ f : L, (fun a => F (Bop f) a) =ᵐ[ScalarModeMeasure]
                  fun a => (normalSymbol δ freq e a / (q a : ℂ)) * F f a) →
                ∃ (Full : Fin 2 → L →L[ℝ] Lp Color 2 (μ.prod dt))
                  (Local : Fin 2 → L →L[ℝ] Lp Color 2 (physVol e)),
                  (∀ (j : Fin 2) (f : L), ‖Local j f‖ ≤ ‖Full j f‖ ∧ ‖Full j f‖ ≤ ‖f‖) ∧
                  (∀ f : L, ∀ᵐ t : ℝ ∂dt,
                    ((fun y : B => (C (f t)).fst y) =ᵐ[μ] fun y => Full 0 f (y,t)) ∧
                    ((fun y : B => (C (f t)).snd y) =ᵐ[μ] fun y => Full 1 f (y,t))) ∧
                  (∀ (j : Fin 2) (f : L),
                    (fun z : Cyl e => Local j f (cyl e z)) =ᵐ[cylVol e]
                      fun z => Full j f (z.1,z.2.val)) ∧
                  let read := fun (q : P) (x : ASDAdjoint.Fiber S.bundle q) =>
                    (idColor (originalActualAdjointEndCoefficient S.bundle e q x) : Color);
                   ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ → (∀ p : P, 0 < φ p) →
                   ∀ a : P, a ∈ region e →
                     let Eu := Model 4;
                     let I0 := TensorHSReadout.Index 4 ASDDomains.coefficientDimension 0;
                     let W0 := EuclideanSpace ℝ I0;
                     let C0 := extChartAt (𝓡 4) a;
                     let U := AdjointTensorChartReadout.chartDomain S.bundle J a;
                     let bF := stdOrthonormalBasis ℝ ad0;
                     let read0 := AdjointTensorChartReadout.localReadout S.bundle J (p := 0) g a bF;
                     let Mat := Matrix (Fin 4) (Fin 4) ℝ;
                     let gram := fun x : Eu => (CovariantSobolev.chartMetric g a x : Mat);
                     let mi := fun A : Mat => @Inv.inv Mat Matrix.inv A;
                     let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
                     let D := fun (i : Fin 4) (w : Eu → W0) x => fderiv ℝ w x (dir i);
                     let Tensor := ASDAdjoint.CovariantTensor S.bundle 0;
                     ∃ W : Set Eu, IsOpen W ∧ C0 a ∈ W ∧ IsCompact (closure W) ∧ closure W ⊆ U ∧
                       (∀ x ∈ closure W, C0.symm x ∈ region e) ∧
                       ∃ (lo hi : ℝ), 1 < lo ∧ lo < hi ∧
                         (∀ x ∈ closure W, readTime e (C0.symm x) ∈ Icc lo hi) ∧
                         ∃ (lower : Fin 4 → Eu → W0 →L[ℝ] W0) (zero : Eu → W0 →L[ℝ] W0)
                           (Change : Eu → Color ≃ₗᵢ[ℝ] W0),
                           ContDiffOn ℝ ∞ gram W ∧ (∀ x ∈ W, Matrix.PosDef (gram x)) ∧
                           (∀ i, ContDiffOn ℝ ∞ (lower i) W) ∧ ContDiffOn ℝ ∞ zero W ∧
                           (∀ x ∈ W, ∀ v : Tensor,
                             Change x (read (C0.symm x) (v (C0.symm x) 0)) = read0 v x) ∧
                           let locWeight := φ ∘ C0.symm;
                           let Pord := fun (w : Eu → W0) (x : Eu) =>
                             -(∑ i : Fin 4, ∑ j : Fin 4, (mi (gram x)) i j • D i (D j w) x) +
                               (∑ i : Fin 4, lower i x (D i w x)) + zero x (w x);
                           (∀ v : Tensor, CovariantSobolev.SmoothTensor ad0 v → ∀ x ∈ W,
                             Pord (read0 v) x = (locWeight x)⁻¹ •
                               read0 (Δ (fun p => φ p • v p)) x) ∧
                           let mW := (volume : Measure Eu).restrict W;
                           let LW := Lp W0 2 mW;
                           let Test := fun (v : Eu → W0) =>
                             ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ W;
                           let Qflat := fun (v : Eu → W0) (x : Eu) =>
                             -(∑ j : Fin 4, ∑ i : Fin 4, D j (D i (fun y => (mi (gram y)) i j • v y)) x) -
                               (∑ i : Fin 4, D i (fun y => (lower i y).adjoint (v y)) x) + (zero x).adjoint (v x);
                           let get := fun (j : Fin 2) (s : L) (x : Eu) =>
                             @dite W0 (C0.symm x ∈ region e) (Classical.propDecidable _)
                               (fun h => Change x (Local j s ⟨C0.symm x,h⟩)) (fun _ => 0);
                           ∀ (f : L) (j : Fin 2), ∃ (u y : LW) (du : Fin 4 → LW),
                             (fun x : Eu => u x) =ᵐ[mW] get j (T0 f) ∧
                             (fun x : Eu => y x) =ᵐ[mW] get j (Bop f) ∧
                             (∀ v, Test v →
                               (∫ x : Eu, inner ℝ (u x) (Qflat v x) ∂mW) =
                                 ∫ x : Eu, inner ℝ (y x) (v x) ∂mW) ∧
                             ∀ i v, Test v →
                               (∫ x : Eu, inner ℝ (du i x) (v x) ∂mW) =
                                 -(∫ x : Eu, inner ℝ (u x) (D i v x) ∂mW) := by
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
  letI := G.ambientT2
  intro timeSet Time E Cyl baseVol timeVol cylVol endMap Color idColor J g Aref Dref Δ φ
    ad0 adjFib tanFib AdjMap TanMap hAdj hTan hGeom hReg hFlat region readTime hOpen hRegion hTime physVol
  -- Step 0: Real-color physical end Green pairing via B1279.
  obtain ⟨cyl, hPoint, hReadTime, hVol, hPhysical⟩ :=
    OriginalASDEachPhysicalEndColorHasTheSameSupportedWeakGreenPairing.the_same_original_physical_end_green_law_holds_for_each_supported_real_test
      S hGeom hReg hFlat region readTime hOpen hRegion hTime
  refine ⟨cyl, hPoint, hReadTime, hVol, ?_⟩
  intro e hν z₀ Kb B μ EndR EndH A hA hreg T V dt L paired
    b freq C ι hι hFreq hRot hClosed hSym Wpair includePair pairGraph hModes TB hTB hFinite
    F qfreq τ ang δ T0 Tt Ttt Tww Bop hT0 hTt hTtt hTww hBop
  obtain ⟨Full, Local, hNorm, hFull, hLocal, _hComplexGreen, hRealGreen⟩ :=
    hPhysical e hν z₀ b freq C ι hι hFreq hRot hClosed hSym hModes TB hTB hFinite
      T0 Tt Ttt Tww Bop hT0 hTt hTtt hTww hBop
  refine ⟨Full, Local, hNorm, hFull, hLocal, ?_⟩
  intro read hφSmooth hφPos a ha Eu I0 W0 C0 U bF read0 Mat gram mi dir D Tensor
  letI : IsFiniteMeasure μ := patchedConeMeasure_isFinite Kb hν
  -- Step 1: Ordinary chart coefficients and weighted operator from B1226.
  obtain ⟨hU, hCenter, hLocWeightSmooth, hLocWeightPos, hKsm, _hKpos, hCoreOp,
      lower, zero, hLowerU, hZeroU, hNOp, hGramSmoothU, hGramPosU, hKInvU, _hNormCell⟩ :=
    OriginalASDOrdinaryBodyCoefficientsNormalizeInTheirSameActualSmallCell.the_same_actual_regular_scalar_chart_selects_its_normalized_physical_cell
      S hGeom hφSmooth hφPos a
  have hPordOnU (v : Tensor) (hv : CovariantSobolev.SmoothTensor ad0 v) (x : Eu) (hx : x ∈ U) :
      -(∑ i : Fin 4, ∑ j : Fin 4, (mi (gram x)) i j • D i (D j (read0 v)) x) +
        (∑ i : Fin 4, lower i x (D i (read0 v) x)) + zero x (read0 v x) =
      (φ (C0.symm x))⁻¹ • read0 (Δ (fun p => φ p • v p)) x := by
    have h1 := hNOp (read0 v) (AdjointTensorChartReadout.localReadout_smooth S.bundle J g a bF v hv) x hx
    rw [hKInvU x hx] at h1
    exact h1.symm.trans (hCoreOp v hv x hx)
  -- Step 2: Exterior point (p₀, t₀) and AGY46 four weak jets.
  let p₀t₀ : Cyl e := (cyl e).symm ⟨a, ha⟩
  let p₀ : B := p₀t₀.1
  let t₀ : Time := p₀t₀.2
  have hp₀t₀_eq : cyl e p₀t₀ = ⟨a, ha⟩ := (cyl e).apply_symm_apply ⟨a, ha⟩
  have ht₀_gt : 1 < t₀.val := t₀.property
  have hReadTime_a : readTime e a = t₀.val := by
    have h := hReadTime e p₀t₀
    rw [hp₀t₀_eq] at h
    exact h
  obtain ⟨R, hR, hRt, hp₀Out⟩ := exists_exterior_tube_radius Kb p₀
  have hνNat : ν ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero] at hν
    exact lt_irrefl 0 hν
  obtain ⟨_Tt, _Ttt, _Tw, _Ttw, _Tww, _, _, _, _, _, _, _, _, _, _, _, _,
      _Aop, _Atop, _, _, _, _, _Inc, _Pick, _, _, _, _, hAGY46⟩ :=
    OriginalASDActualExteriorEndSpectralColorsHaveTheirFourPhysicalWeakJets.the_same_native_spectral_colors_have_four_weak_jets_in_the_actual_exterior_chart.{0}
      Kb ν hνNat z₀ (S.boundary e) V b freq e C ι hι hFreq hRot hModes TB hTB T0 hT0
  obtain ⟨chi, eta, _Gh1, E_st, _hchiC, _hetaC, hetaGerm, _hchi1, _hbase, _hsmall, _hGVal,
      hCoordVal, hCoordMP, hJetForColor⟩ :=
    hAGY46 R hR hRt p₀ hp₀Out
  let Spatial := SpatialHessian.Spatial
  let affine := KnotHolonomy.Dots.Development.FixedConeFamilyBridge.nativeFrozenSpatialChange
    Kb hν.ne' z₀ p₀
  let sc : B → Spatial := fun p =>
    affine.symm (KnotHolonomy.Dots.Development.FixedConeBridge.nativeSpatialCoordinates Kb z₀ p)
  let coord : ℝ × Spatial → Eu := fun z => E_st (WithLp.toLp 2 z)
  -- Step 3: Explicit smooth coordinate transition e_trans : OpenPartialHomeomorph Eu Eu on O_end.
  let O_end : Set Eu := U ∩ C0.symm ⁻¹' region e
  have hUSubTarget : U ⊆ C0.target := fun _ hx => hx.1
  have hO_end_open : IsOpen O_end :=
    ((continuousOn_extChartAt_symm (I := 𝓡 4) a).mono hUSubTarget).isOpen_inter_preimage hU (hOpen e)
  have hx₀_O_end : C0 a ∈ O_end := by
    refine ⟨hCenter, ?_⟩
    change C0.symm (C0 a) ∈ region e
    rw [C0.left_inv (mem_extChartAt_source a)]
    exact ha
  let seedEnd : UnitS3 × Completion.PositiveTime :=
    (p₀.val, ⟨t₀.val, lt_trans (by norm_num : (0 : ℝ) < 1) ht₀_gt⟩)
  obtain ⟨hEndRangeOpen, hEmSmooth, inv_end, hInvLeft, hInvRight⟩ :=
    genuine_end_inverse G e seedEnd
  let fromEuToEnd : Eu → UnitS3 × Completion.PositiveTime := fun x => inv_end (C0.symm x).val
  have hFromEuEq (x : Eu) (hx : x ∈ O_end) :
      let z := (cyl e).symm ⟨C0.symm x, hx.2⟩
      fromEuToEnd x = (z.1.val, ⟨z.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) z.2.property⟩) := by
    intro z
    have hp : (C0.symm x).val = endMap e (z.1.val, ⟨z.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) z.2.property⟩) := by
      have hc := hPoint e z
      rw [(cyl e).apply_symm_apply ⟨C0.symm x, hx.2⟩] at hc
      exact hc
    change inv_end (C0.symm x).val = _
    rw [hp]
    exact hInvLeft _
  have hFromEuSmooth (x : Eu) (hx : x ∈ O_end) :
      ContMDiffAt 𝓘(ℝ, Eu) Completion.ambientEndModel ∞ fromEuToEnd x := by
    have hMemRange : (C0.symm x).val ∈ range (endMap e) := by
      obtain ⟨z, hz, _, hq⟩ := (hRegion e (C0.symm x)).mp hx.2
      exact ⟨z, congrArg Subtype.val hq⟩
    have hInvAt := (hInvRight (C0.symm x).val hMemRange).2
    have hSubAt : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (Subtype.val : P → Completion.Ambient disk) (C0.symm x) :=
      (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen)).contMDiffAt
    have hC0sAt : ContMDiffAt 𝓘(ℝ, Eu) (𝓡 4) ∞ C0.symm x :=
      (contMDiffOn_extChartAt_symm (I := 𝓡 4) a).contMDiffAt
        ((isOpen_extChartAt_target a).mem_nhds (hUSubTarget hx.1))
    exact hInvAt.comp x (hSubAt.comp x hC0sAt)
  let b_coord : Eu → B := fun x =>
    if h : (fromEuToEnd x).1 ∉ Set.range Kb then ⟨(fromEuToEnd x).1, h⟩ else p₀
  have hb_coord_eq (x : Eu) (hx : x ∈ O_end) : b_coord x = ((cyl e).symm ⟨C0.symm x, hx.2⟩).1 := by
    have hf := hFromEuEq x hx
    have h1 : (fromEuToEnd x).1 = (((cyl e).symm ⟨C0.symm x, hx.2⟩).1).val := congrArg Prod.fst hf
    have hnot : (fromEuToEnd x).1 ∉ Set.range Kb := h1.symm ▸ (((cyl e).symm ⟨C0.symm x, hx.2⟩).1).property
    apply Subtype.ext
    simp only [b_coord, dite_eq_left hnot]
    exact h1
  have ht_coord_eq (x : Eu) (hx : x ∈ O_end) :
      (fromEuToEnd x).2.val = ((cyl e).symm ⟨C0.symm x, hx.2⟩).2.val := by
    have hf := hFromEuEq x hx
    exact congrArg (fun p : UnitS3 × Completion.PositiveTime => p.2.val) hf
  have ht_readTime_eq (x : Eu) (hx : x ∈ O_end) :
      (fromEuToEnd x).2.val = readTime e (C0.symm x) := by
    rw [ht_coord_eq x hx]
    have h := hReadTime e ((cyl e).symm ⟨C0.symm x, hx.2⟩)
    rw [(cyl e).apply_symm_apply ⟨C0.symm x, hx.2⟩] at h
    exact h.symm
  have hb_coord_smooth (x : Eu) (hx : x ∈ O_end) :
      ContMDiffAt 𝓘(ℝ, Eu) (𝓡 3) ∞ b_coord x := by
    apply (ContMDiffAt.subtypeVal_comp_iff
      (KnotHolonomy.Family.KnotComplement.complementOpen Kb) b_coord x).mp
    apply (hFromEuSmooth x hx).fst.congr_of_eventuallyEq
    filter_upwards [hO_end_open.mem_nhds hx] with y hy
    change (b_coord y).val = (fromEuToEnd y).1
    rw [hb_coord_eq y hy]
    exact (congrArg Prod.fst (hFromEuEq y hy)).symm
  have ht_coord_smooth (x : Eu) (hx : x ∈ O_end) :
      ContDiffAt ℝ ∞ (fun y => (fromEuToEnd y).2.val) x :=
    ((contMDiff_subtype_val (I := 𝓘(ℝ, ℝ)) (U := Completion.positiveTimeOpen)).contMDiffAt.comp x
      (hFromEuSmooth x hx).snd).contDiffAt
  have hsc_coord_smooth (x : Eu) (hx : x ∈ O_end) :
      ContDiffAt ℝ ∞ (fun y => sc (b_coord y)) x := by
    have hnat := (KnotHolonomy.Dots.Development.FixedConeBridge.nativeSpatialCoordinates_contMDiff Kb z₀).contMDiffAt.comp x
      (hb_coord_smooth x hx)
    exact affine.symm.contDiff.contDiffAt.comp x hnat.contDiffAt
  let fwd : Eu → Eu := fun x => coord ((fromEuToEnd x).2.val, sc (b_coord x))
  have hFwdSmooth : ContDiffOn ℝ ∞ fwd O_end := by
    intro x hx
    have hPair : ContDiffAt ℝ ∞ (fun y => ((fromEuToEnd y).2.val, sc (b_coord y))) x :=
      (ht_coord_smooth x hx).prodMk (hsc_coord_smooth x hx)
    have hLin : ContDiff ℝ ∞ coord :=
      E_st.toContinuousLinearEquiv.contDiff.comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Spatial).symm.contDiff
    exact (hLin.contDiffAt.comp x hPair).contDiffWithinAt
  -- Inverse map bwd on V_tgt.
  let unpack : Eu → ℝ × Spatial := fun y => WithLp.ofLp (E_st.symm y)
  have hUnpackSmooth : ContDiff ℝ ∞ unpack :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Spatial).contDiff.comp
      E_st.symm.toContinuousLinearEquiv.contDiff
  let toR3 : Eu → R3 := fun y =>
    KnotHolonomy.Dots.Development.FixedConeBridge.nativeSpatialToCoordinate (affine (unpack y).2)
  have hToR3Smooth : ContDiff ℝ ∞ toR3 :=
    (KnotHolonomy.Dots.Development.FixedConeBridge.nativeSpatialToCoordinate.contDiff.comp
      affine.contDiff).comp hUnpackSmooth.snd
  let V_raw : Set Eu := {y : Eu | 1 < (unpack y).1 ∧ toR3 y ∈ complementCoordinateOpen Kb z₀}
  have hV_raw_open : IsOpen V_raw :=
    (isOpen_Ioi.preimage hUnpackSmooth.fst.continuous).inter
      ((complementCoordinateOpen Kb z₀).isOpen.preimage hToR3Smooth.continuous)
  let p_of : Eu → B := fun y =>
    if h : toR3 y ∈ complementCoordinateOpen Kb z₀ then
      complementParametrization Kb z₀ ⟨toR3 y, h⟩
    else p₀
  let t_of : Eu → Completion.PositiveTime := fun y =>
    if h : 0 < (unpack y).1 then ⟨(unpack y).1, h⟩
    else ⟨t₀.val, lt_trans (by norm_num : (0 : ℝ) < 1) ht₀_gt⟩
  let amb_of : Eu → Completion.Ambient disk := fun y => endMap e ((p_of y).val, t_of y)
  have hAmbOffSurface (y : Eu) (hy : y ∈ V_raw) :
      amb_of y ∉ Set.range (Completion.surfaceMap disk) := by
    let tm : Time := ⟨(unpack y).1, hy.1⟩
    have hCylEq := hPoint e (p_of y, tm)
    have htPos : 0 < (unpack y).1 := lt_trans (by norm_num : (0 : ℝ) < 1) hy.1
    have htp : t_of y = ⟨tm.val, lt_trans (by norm_num : (0 : ℝ) < 1) tm.property⟩ := by
      simp only [t_of, dite_eq_left htPos, tm]
    have hEq : amb_of y = ((cyl e (p_of y, tm)).val).val := by
      rw [hCylEq]
      simp only [amb_of, htp]
      rfl
    rw [hEq]
    exact ((cyl e (p_of y, tm)).val).property
  let q_of : Eu → P := fun y =>
    if h : amb_of y ∉ Set.range (Completion.surfaceMap disk) then ⟨amb_of y, h⟩ else a
  have hq_of_val (y : Eu) (hy : y ∈ V_raw) : (q_of y).val = amb_of y := by
    simp only [q_of, dite_eq_left (hAmbOffSurface y hy)]
  have hq_of_cyl (y : Eu) (hy : y ∈ V_raw) :
      q_of y = (cyl e (p_of y, ⟨(unpack y).1, hy.1⟩)).val := by
    apply Subtype.ext
    rw [hq_of_val y hy, hPoint e (p_of y, ⟨(unpack y).1, hy.1⟩)]
    have htPos : 0 < (unpack y).1 := lt_trans (by norm_num : (0 : ℝ) < 1) hy.1
    simp only [amb_of, t_of, dite_eq_left htPos]
    rfl
  have hq_of_smooth (y : Eu) (hy : y ∈ V_raw) : ContMDiffAt 𝓘(ℝ, Eu) (𝓡 4) ∞ q_of y := by
    apply (ContMDiffAt.subtypeVal_comp_iff G.complementOpen q_of y).mp
    have hp_val_smooth : ContMDiffAt 𝓘(ℝ, Eu) (𝓡 3) ∞ (fun z => (p_of z).val) y := by
      have hRot : ContMDiffAt 𝓘(ℝ, Eu) (𝓡 3) ∞ (fun z => rotatedChart (Kb z₀) (toR3 z)) y :=
        (rotatedChart_contMDiff (Kb z₀)).contMDiffAt.comp y hToR3Smooth.contDiffAt.contMDiffAt
      apply hRot.congr_of_eventuallyEq
      filter_upwards [((complementCoordinateOpen Kb z₀).isOpen.preimage hToR3Smooth.continuous).mem_nhds hy.2]
        with z hz
      have hz' : toR3 z ∈ complementCoordinateOpen Kb z₀ := hz
      have hpz : p_of z = complementParametrization Kb z₀ ⟨toR3 z, hz'⟩ := dite_eq_left hz'
      change (p_of z).val = rotatedChart (Kb z₀) (toR3 z)
      rw [hpz]
      rfl
    have ht_smooth : ContMDiffAt 𝓘(ℝ, Eu) 𝓘(ℝ, ℝ) ∞ t_of y := by
      apply (ContMDiffAt.subtypeVal_comp_iff Completion.positiveTimeOpen t_of y).mp
      apply hUnpackSmooth.fst.contDiffAt.contMDiffAt.congr_of_eventuallyEq
      filter_upwards [(isOpen_Ioi.preimage hUnpackSmooth.fst.continuous).mem_nhds
        (lt_trans (by norm_num : (0 : ℝ) < 1) hy.1)] with z hz
      have hz' : 0 < (unpack z).1 := hz
      have htz : t_of z = ⟨(unpack z).1, hz'⟩ := dite_eq_left hz'
      change (t_of z).val = (unpack z).1
      rw [htz]
    have hamb : ContMDiffAt 𝓘(ℝ, Eu) (𝓡 4) ∞ amb_of y :=
      (hEmSmooth ((p_of y).val, t_of y)).comp y (hp_val_smooth.prodMk ht_smooth)
    apply hamb.congr_of_eventuallyEq
    filter_upwards [hV_raw_open.mem_nhds hy] with z hz
    exact hq_of_val z hz
  let P_end : Set P := C0.source ∩ C0 ⁻¹' O_end
  have hP_end_open : IsOpen P_end :=
    (continuousOn_extChartAt (I := 𝓡 4) a).isOpen_inter_preimage (isOpen_extChartAt_source a) hO_end_open
  have hP_end_eq : P_end = C0.symm '' O_end := by
    ext q
    constructor
    · rintro ⟨hqS, hqO⟩
      exact ⟨C0 q, hqO, C0.left_inv hqS⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨C0.map_target (hUSubTarget hx.1),
        by change C0 (C0.symm x) ∈ O_end; rwa [C0.right_inv (hUSubTarget hx.1)]⟩
  let V_tgt : Set Eu := V_raw ∩ q_of ⁻¹' P_end
  have hV_tgt_open : IsOpen V_tgt :=
    (show ContinuousOn q_of V_raw from fun y hy => (hq_of_smooth y hy).continuousAt.continuousWithinAt).isOpen_inter_preimage
      hV_raw_open hP_end_open
  let bwd : Eu → Eu := fun y => C0 (q_of y)
  have hBwdSmooth : ContDiffOn ℝ ∞ bwd V_tgt := by
    intro y hy
    have hC0At : ContMDiffAt (𝓡 4) 𝓘(ℝ, Eu) ∞ C0 (q_of y) :=
      contMDiffAt_extChartAt' (I := 𝓡 4) (by simpa only [C0, extChartAt_source] using hy.2.1)
    exact (hC0At.comp y (hq_of_smooth y hy.1)).contDiffAt.contDiffWithinAt
  have hFwdMap (x : Eu) (hx : x ∈ O_end) : fwd x ∈ V_tgt := by
    have hUnp : unpack (fwd x) = ((fromEuToEnd x).2.val, sc (b_coord x)) := by
      change WithLp.ofLp (E_st.symm (E_st (WithLp.toLp 2 ((fromEuToEnd x).2.val, sc (b_coord x))))) = _
      rw [E_st.symm_apply_apply]
    have hR3 : toR3 (fwd x) = complementCoordinates Kb z₀ (b_coord x) := by
      simp only [toR3, hUnp, sc]
      rw [affine.apply_symm_apply,
        KnotHolonomy.Dots.Development.FixedConeBridge.nativeSpatialCoordinates,
        KnotHolonomy.Dots.Development.FixedConeBridge.nativeSpatialToCoordinate.apply_symm_apply]
    have hTimeGt : 1 < (unpack (fwd x)).1 := by
      rw [hUnp, ht_coord_eq x hx]
      exact ((cyl e).symm ⟨C0.symm x, hx.2⟩).2.property
    have hInRaw : fwd x ∈ V_raw := ⟨hTimeGt, hR3.symm ▸ complementCoordinates_mem Kb z₀ (b_coord x)⟩
    have hPof : p_of (fwd x) = b_coord x := by
      simp only [p_of, dite_eq_left hInRaw.2]
      apply Subtype.ext
      change rotatedChart (Kb z₀) (toR3 (fwd x)) = (b_coord x).val
      rw [hR3]
      exact rotatedChart_right_inv _ _ (complementPoint_ne_pole Kb z₀ (b_coord x))
    have hQof : q_of (fwd x) = C0.symm x := by
      rw [hq_of_cyl (fwd x) hInRaw, hPof, hb_coord_eq x hx]
      have hTm : (⟨(unpack (fwd x)).1, hInRaw.1⟩ : Time) = ((cyl e).symm ⟨C0.symm x, hx.2⟩).2 := by
        apply Subtype.ext
        change (unpack (fwd x)).1 = ((cyl e).symm ⟨C0.symm x, hx.2⟩).2.val
        rw [hUnp]
        exact ht_coord_eq x hx
      rw [hTm]
      exact congrArg Subtype.val ((cyl e).apply_symm_apply ⟨C0.symm x, hx.2⟩)
    refine ⟨hInRaw, ?_⟩
    change q_of (fwd x) ∈ P_end
    rw [hQof, hP_end_eq]
    exact ⟨x, hx, rfl⟩
  have hBwdMap (y : Eu) (hy : y ∈ V_tgt) : bwd y ∈ O_end := hy.2.2
  have hLeftInv (x : Eu) (hx : x ∈ O_end) : bwd (fwd x) = x := by
    have hInTgt := hFwdMap x hx
    have hUnp : unpack (fwd x) = ((fromEuToEnd x).2.val, sc (b_coord x)) := by
      change WithLp.ofLp (E_st.symm (E_st (WithLp.toLp 2 ((fromEuToEnd x).2.val, sc (b_coord x))))) = _
      rw [E_st.symm_apply_apply]
    have hR3 : toR3 (fwd x) = complementCoordinates Kb z₀ (b_coord x) := by
      simp only [toR3, hUnp, sc]
      rw [affine.apply_symm_apply,
        KnotHolonomy.Dots.Development.FixedConeBridge.nativeSpatialCoordinates,
        KnotHolonomy.Dots.Development.FixedConeBridge.nativeSpatialToCoordinate.apply_symm_apply]
    have hPof : p_of (fwd x) = b_coord x := by
      simp only [p_of, dite_eq_left hInTgt.1.2]
      apply Subtype.ext
      change rotatedChart (Kb z₀) (toR3 (fwd x)) = (b_coord x).val
      rw [hR3]
      exact rotatedChart_right_inv _ _ (complementPoint_ne_pole Kb z₀ (b_coord x))
    have hQof : q_of (fwd x) = C0.symm x := by
      rw [hq_of_cyl (fwd x) hInTgt.1, hPof, hb_coord_eq x hx]
      have hTm : (⟨(unpack (fwd x)).1, hInTgt.1.1⟩ : Time) = ((cyl e).symm ⟨C0.symm x, hx.2⟩).2 := by
        apply Subtype.ext
        change (unpack (fwd x)).1 = ((cyl e).symm ⟨C0.symm x, hx.2⟩).2.val
        rw [hUnp]
        exact ht_coord_eq x hx
      rw [hTm]
      exact congrArg Subtype.val ((cyl e).apply_symm_apply ⟨C0.symm x, hx.2⟩)
    change C0 (q_of (fwd x)) = x
    rw [hQof, C0.right_inv (hUSubTarget hx.1)]
  have hRightInv (y : Eu) (hy : y ∈ V_tgt) : fwd (bwd y) = y := by
    have hx : bwd y ∈ O_end := hy.2.2
    have hC0s : C0.symm (bwd y) = q_of y := C0.left_inv hy.2.1
    have hCylSymm : (cyl e).symm ⟨C0.symm (bwd y), hx.2⟩ = (p_of y, ⟨(unpack y).1, hy.1.1⟩) := by
      apply (cyl e).injective
      rw [(cyl e).apply_symm_apply]
      apply Subtype.ext
      change C0.symm (bwd y) = (cyl e (p_of y, ⟨(unpack y).1, hy.1.1⟩)).val
      rw [hC0s]
      exact hq_of_cyl y hy.1
    have htEq : (fromEuToEnd (bwd y)).2.val = (unpack y).1 := by
      rw [ht_coord_eq (bwd y) hx, hCylSymm]
    have hbEq : b_coord (bwd y) = p_of y := by
      rw [hb_coord_eq (bwd y) hx, hCylSymm]
    have hscEq : sc (p_of y) = (unpack y).2 := by
      have hComp : complementCoordinates Kb z₀ (p_of y) = toR3 y := by
        simp only [p_of, dite_eq_left hy.1.2, complementCoordinates, complementParametrization]
        exact rotatedChart_left_inv _ _
      simp only [sc, KnotHolonomy.Dots.Development.FixedConeBridge.nativeSpatialCoordinates,
        hComp, toR3]
      rw [KnotHolonomy.Dots.Development.FixedConeBridge.nativeSpatialToCoordinate.symm_apply_apply,
        affine.symm_apply_apply]
    change coord ((fromEuToEnd (bwd y)).2.val, sc (b_coord (bwd y))) = y
    rw [htEq, hbEq, hscEq]
    change E_st (WithLp.toLp 2 (WithLp.ofLp (E_st.symm y))) = y
    rw [WithLp.toLp_ofLp, E_st.apply_symm_apply]
  let e_trans : OpenPartialHomeomorph Eu Eu :=
    { toFun := fwd
      invFun := bwd
      source := O_end
      target := V_tgt
      map_source' := hFwdMap
      map_target' := hBwdMap
      left_inv' := hLeftInv
      right_inv' := hRightInv
      open_source := hO_end_open
      open_target := hV_tgt_open
      continuousOn_toFun := hFwdSmooth.continuousOn
      continuousOn_invFun := hBwdSmooth.continuousOn }
  -- Step 4: Smooth fiber isometry Change : Eu → Color ≃ₗᵢ[ℝ] W0 matching read and read0.
  let pack0 : ad0 ≃ₗᵢ[ℝ] W0 := packZeroIsometry ASDDomains.coefficientDimension bF
  have hEndFrame (x : Eu) (hx : x ∈ O_end) :
      ∃ F_end : ASDAdjoint.Fiber S.bundle (C0.symm x) ≃ₗᵢ[ℝ] ad0,
        ∀ w, originalActualAdjointEndCoefficient S.bundle e (C0.symm x) w = F_end w := by
    obtain ⟨z, hz, _, hEq⟩ := (hRegion e (C0.symm x)).mp hx.2
    rw [← hEq]
    exact original_actual_adjoint_end_coefficient_is_same_unitary_value S.bundle e z hz
  have hEndBase (x : Eu) (hx : x ∈ O_end) :
      (C0.symm x).val ∈ (if e then S.bundle.outer else S.bundle.inner).baseSet := by
    obtain ⟨z, hz, _, hEq⟩ := (hRegion e (C0.symm x)).mp hx.2
    rw [← hEq]
    let ep : UnitS3 × Completion.EndTime := (z.1, Completion.positiveTimeToEndTime z.2)
    cases e
    · exact S.bundle.inner_end ⟨ep, rfl⟩
    · exact S.bundle.outer_end ⟨ep, rfl⟩
  let Change : Eu → Color ≃ₗᵢ[ℝ] W0 := fun x =>
    if hx : x ∈ O_end then
      let F_end := (hEndFrame x hx).choose
      let F_tr := AdjointUnitaryFrame.frameIsometry S.bundle J a (C0.symm x) hx.1.2
      idColor.symm.trans (F_end.symm.trans (F_tr.trans pack0))
    else
      idColor.symm.trans pack0
  have hChangeRead (x : Eu) (hx : x ∈ O_end) (v : Tensor) :
      Change x (read (C0.symm x) (v (C0.symm x) 0)) = read0 v x := by
    simp only [Change, dite_eq_left hx]
    let F_end := (hEndFrame x hx).choose
    have hF_end := (hEndFrame x hx).choose_spec
    let F_tr := AdjointUnitaryFrame.frameIsometry S.bundle J a (C0.symm x) hx.1.2
    change pack0 (F_tr (F_end.symm (idColor.symm (idColor
      (originalActualAdjointEndCoefficient S.bundle e (C0.symm x) (v (C0.symm x) 0)))))) = read0 v x
    rw [idColor.symm_apply_apply, hF_end, F_end.symm_apply_apply]
    rw [AdjointTensorChartReadout.localReadout_full_value]
    apply PiLp.ext
    intro k
    rw [packZeroIsometry_apply]
    change ⟪(trivializationAt ad0 adjFib a).continuousLinearEquivAt ℝ (C0.symm x) hx.1.2
        (v (C0.symm x) 0), bF k.2⟫_ℝ =
      ⟪(trivializationAt ad0 adjFib a).continuousLinearMapAt ℝ (C0.symm x)
        (v (C0.symm x) (fun j => ChartSmoothMetricFrame.nativeFrame g a x (k.1 j))), bF k.2⟫_ℝ
    have hz0 : (fun j : Fin 0 => ChartSmoothMetricFrame.nativeFrame g a x (k.1 j)) = 0 :=
      Subsingleton.elim _ _
    rw [hz0]
    exact congrArg (fun z => ⟪z, bF k.2⟫_ℝ)
      (congrFun (Bundle.Trivialization.coe_continuousLinearEquivAt_eq (R := ℝ)
        (trivializationAt ad0 adjFib a) hx.1.2) (v (C0.symm x) 0))
  have hChangeSmooth : ContDiffOn ℝ ∞ (fun x : Eu => (Change x).toLinearIsometry.toContinuousLinearMap) O_end := by
    intro x₀ hx₀
    have hSymmAt : ContDiffAt ℝ ∞ (fun x : Eu => (Change x).symm.toLinearIsometry.toContinuousLinearMap) x₀ := by
      apply clm_contDiffAt_of_basis
      intro idx
      let w0 : W0 := EuclideanSpace.single idx (1 : ℝ)
      obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp hO_end_open x₀ hx₀
      let B_loc : ContDiffBump x₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
      let f_loc : Eu → W0 := fun x => B_loc x • w0
      have hf_smooth : ContDiff ℝ ∞ f_loc := B_loc.contDiff.smul contDiff_const
      have hf_tsupp : tsupport f_loc ⊆ Metric.closedBall x₀ (r / 2) := by
        refine (tsupport_smul_subset_left (B_loc : Eu → ℝ) (fun _ => w0)).trans ?_
        exact closure_minimal (by rw [B_loc.support_eq]; exact Metric.ball_subset_closedBall)
          Metric.isClosed_closedBall
      have hCBSub : Metric.closedBall x₀ (r / 2) ⊆ U := fun y hy =>
        (hBall (Metric.closedBall_subset_ball (by linarith) hy)).1
      obtain ⟨T_loc, hT_loc_val, hT_loc_smooth, _hT_loc_read, _hT_loc_comp, _hT_loc_supp, _⟩ :=
        OriginalASDRegularLocalFunctionRestoresItsActualCompactCores.the_same_regular_local_function_zero_extends_to_the_actual_two_native_cores
          S hGeom a (Metric.closedBall x₀ (r / 2)) (isCompact_closedBall x₀ (r / 2)) hCBSub
          f_loc hf_smooth hf_tsupp
      let σ : ASDAdjoint.Section S.bundle := fun q => T_loc q 0
      have hσ : ASDAdjoint.SmoothSection S.bundle J σ :=
        original_smooth_scalar_tensor_has_smooth_native_section S.bundle J T_loc hT_loc_smooth
      have hCoefAt : ContMDiffAt (𝓡 4) 𝓘(ℝ, ad0) ∞
          (fun q => originalActualAdjointEndCoefficient S.bundle e q (σ q)) (C0.symm x₀) :=
        original_actual_adjoint_end_coefficient_smooth S.bundle J e σ hσ (C0.symm x₀) (hEndBase x₀ hx₀)
      have hC0sAt : ContMDiffAt 𝓘(ℝ, Eu) (𝓡 4) ∞ C0.symm x₀ :=
        (contMDiffOn_extChartAt_symm (I := 𝓡 4) a).contMDiffAt
          ((isOpen_extChartAt_target a).mem_nhds (hUSubTarget hx₀.1))
      have hReadAt : ContDiffAt ℝ ∞
          (fun x => idColor (originalActualAdjointEndCoefficient S.bundle e (C0.symm x) (σ (C0.symm x)))) x₀ :=
        idColor.toContinuousLinearEquiv.contDiff.contDiffAt.comp x₀ (hCoefAt.comp x₀ hC0sAt).contDiffAt
      apply hReadAt.congr_of_eventuallyEq
      filter_upwards [hO_end_open.mem_nhds hx₀, Metric.ball_mem_nhds x₀ (show (0 : ℝ) < r / 4 by positivity)]
        with x hx hxb
      simp only [Change, dite_eq_left hx]
      let F_end := (hEndFrame x hx).choose
      have hF_end := (hEndFrame x hx).choose_spec
      let F_tr := AdjointUnitaryFrame.frameIsometry S.bundle J a (C0.symm x) hx.1.2
      have hB1 : B_loc x = 1 := B_loc.one_of_mem_closedBall (Metric.ball_subset_closedBall hxb)
      have hqS : C0.symm x ∈ C0.source ∧ C0.symm x ∈ (trivializationAt ad0 adjFib a).baseSet :=
        ⟨C0.map_target (hUSubTarget hx.1), hx.1.2⟩
      have hσx : σ (C0.symm x) = F_tr.symm (pack0.symm w0) := by
        change T_loc (C0.symm x) 0 = _
        rw [hT_loc_val (C0.symm x) 0]
        dsimp only []
        have hqS' : C0.symm x ∈ (extChartAt (𝓡 4) a).source ∧
            C0.symm x ∈ (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a).baseSet := hqS
        rw [ite_eq_left hqS']
        have hRt : (extChartAt (𝓡 4) a) (C0.symm x) = x := C0.right_inv (hUSubTarget hx.1)
        rw [hRt]
        have hfx : f_loc x = w0 := by simp only [f_loc, hB1, one_smul]
        rw [hfx]
        refine (congrArg ((trivializationAt ad0 adjFib a).symmL ℝ (C0.symm x))
          (packZeroIsometry_symm_eq_decode ASDDomains.coefficientDimension bF w0).symm).trans ?_
        apply F_tr.injective
        rw [F_tr.apply_symm_apply]
        change (trivializationAt ad0 adjFib a).continuousLinearEquivAt ℝ (C0.symm x) hx.1.2
          ((trivializationAt ad0 adjFib a).symmL ℝ (C0.symm x) (pack0.symm w0)) = pack0.symm w0
        exact (congrFun (Bundle.Trivialization.coe_continuousLinearEquivAt_eq (R := ℝ)
          (trivializationAt ad0 adjFib a) hx.1.2) _).trans
          ((trivializationAt ad0 adjFib a).continuousLinearMapAt_symmL hx.1.2 (pack0.symm w0))
      change idColor (F_end (F_tr.symm (pack0.symm w0))) =
        idColor (originalActualAdjointEndCoefficient S.bundle e (C0.symm x) (σ (C0.symm x)))
      rw [hσx, hF_end]
    have hAdjAt : ContDiffAt ℝ ∞
        (fun x : Eu => adjointCLM (F := W0) (G := Color)
          ((Change x).symm.toLinearIsometry.toContinuousLinearMap)) x₀ :=
      (adjointCLM (F := W0) (G := Color)).contDiff.contDiffAt.comp x₀ hSymmAt
    have hEqFun : (fun x : Eu => (Change x).toLinearIsometry.toContinuousLinearMap) =
        fun x : Eu => adjointCLM (F := W0) (G := Color)
          ((Change x).symm.toLinearIsometry.toContinuousLinearMap) :=
      funext fun x => (isometryEquiv_adjoint_symm (Change x)).symm
    rw [hEqFun]
    exact hAdjAt.contDiffWithinAt
  -- Step 5: Choose lo, hi, smooth time bump θ, and small open cell W around C0 a.
  let lo : ℝ := (1 + t₀.val) / 2
  let hi : ℝ := t₀.val + 1
  have h1lo : 1 < lo := by dsimp [lo]; linarith
  have hlohi : lo < hi := by dsimp [lo, hi]; linarith
  have ht₀_Ioo : t₀.val ∈ Ioo lo hi := ⟨by dsimp [lo]; linarith, by dsimp [hi]; linarith⟩
  obtain ⟨θ, hθSmooth, hθOne, hθBounds⟩ := exists_time_bump lo hi hlohi
  obtain ⟨S_eta, hS_eta_sub, hS_eta_open, hS_eta_mem⟩ := eventually_nhds_iff.mp hetaGerm
  have hsc_contOn : ContinuousOn (fun x => sc (b_coord x)) O_end :=
    fun x hx => (hsc_coord_smooth x hx).continuousAt.continuousWithinAt
  have ht_contOn : ContinuousOn (fun x => (fromEuToEnd x).2.val) O_end :=
    fun x hx => (ht_coord_smooth x hx).continuousAt.continuousWithinAt
  let O_eta : Set Eu := O_end ∩ (fun x => sc (b_coord x)) ⁻¹' S_eta
  have hO_eta_open : IsOpen O_eta := hsc_contOn.isOpen_inter_preimage hO_end_open hS_eta_open
  let N_good : Set Eu := O_eta ∩ (fun x => (fromEuToEnd x).2.val) ⁻¹' Ioo lo hi
  have hN_good_open : IsOpen N_good :=
    (ht_contOn.mono inter_subset_left).isOpen_inter_preimage hO_eta_open isOpen_Ioo
  have hx₀_N_good : C0 a ∈ N_good := by
    have hb0 : b_coord (C0 a) = p₀ := by
      rw [hb_coord_eq (C0 a) hx₀_O_end]
      have hEq : (⟨C0.symm (C0 a), hx₀_O_end.2⟩ : region e) = ⟨a, ha⟩ :=
        Subtype.ext (C0.left_inv (mem_extChartAt_source a))
      rw [hEq]
    have ht0 : (fromEuToEnd (C0 a)).2.val = t₀.val := by
      rw [ht_readTime_eq (C0 a) hx₀_O_end, C0.left_inv (mem_extChartAt_source a), hReadTime_a]
    refine ⟨⟨hx₀_O_end, ?_⟩, ?_⟩
    · change sc (b_coord (C0 a)) ∈ S_eta
      rwa [hb0]
    · change (fromEuToEnd (C0 a)).2.val ∈ Ioo lo hi
      rwa [ht0]
  obtain ⟨rW, hrW, hBallGood⟩ := Metric.isOpen_iff.mp hN_good_open (C0 a) hx₀_N_good
  let W : Set Eu := Metric.ball (C0 a) (rW / 2)
  have hW_open : IsOpen W := Metric.isOpen_ball
  have hW_center : C0 a ∈ W := Metric.mem_ball_self (by positivity)
  have hW_clos_sub_ball : closure W ⊆ Metric.ball (C0 a) rW :=
    Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by linarith))
  have hW_clos_sub_good : closure W ⊆ N_good := hW_clos_sub_ball.trans hBallGood
  have hW_clos_sub_Oend : closure W ⊆ O_end := fun x hx => (hW_clos_sub_good hx).1.1
  have hW_clos_sub_U : closure W ⊆ U := fun x hx => (hW_clos_sub_Oend hx).1
  have hW_clos_compact : IsCompact (closure W) :=
    (isCompact_closedBall (C0 a) (rW / 2)).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  have hW_clos_reg : ∀ x ∈ closure W, C0.symm x ∈ region e := fun x hx => (hW_clos_sub_Oend hx).2
  have hW_clos_time : ∀ x ∈ closure W, readTime e (C0.symm x) ∈ Icc lo hi := by
    intro x hx
    rw [← ht_readTime_eq x (hW_clos_sub_Oend hx)]
    exact Ioo_subset_Icc_self (hW_clos_sub_good hx).2
  have hW_clos_eta : ∀ x ∈ closure W, eta (sc (b_coord x)) = 1 :=
    fun x hx => hS_eta_sub (sc (b_coord x)) (hW_clos_sub_good hx).1.2
  have hW_sub_Oend : W ⊆ O_end := subset_closure.trans hW_clos_sub_Oend
  have hW_sub_U : W ⊆ U := subset_closure.trans hW_clos_sub_U
  -- Emit W, lo, hi, lower, zero, Change and verify coefficient / Pord properties.
  refine ⟨W, hW_open, hW_center, hW_clos_compact, hW_clos_sub_U, hW_clos_reg,
    lo, hi, h1lo, hlohi, hW_clos_time, lower, zero, Change,
    hGramSmoothU.mono hW_sub_U, fun x hx => hGramPosU x (hW_sub_U hx),
    fun i => (hLowerU i).mono hW_sub_U, hZeroU.mono hW_sub_U,
    fun x hx v => hChangeRead x (hW_sub_Oend hx) v, ?_⟩
  intro locWeight Pord
  refine ⟨fun v hv x hx => hPordOnU v hv x (hW_sub_U hx), ?_⟩
  intro mW LW Test Qflat get
  -- Step 6A: Measure-preserving chart pullback between muDensW and (physVol e).restrict D_W.
  let ρ : Eu → ℝ := AdjointCoordinateDensity.density G g a
  have hρSmoothW : ContDiffOn ℝ ∞ ρ W :=
    (AdjointCoordinateDensity.density_contDiffOn g a).mono (hW_sub_U.trans hUSubTarget)
  have hρPosW (x : Eu) (hx : x ∈ W) : 0 < ρ x :=
    AdjointCoordinateDensity.density_pos g a x (hUSubTarget (hW_sub_U hx))
  let muDensW : Measure Eu := mW.withDensity (fun x => ENNReal.ofReal (ρ x))
  let Pw : Set P := C0.source ∩ C0 ⁻¹' W
  have hPw_open : IsOpen Pw :=
    (continuousOn_extChartAt (I := 𝓡 4) a).isOpen_inter_preimage (isOpen_extChartAt_source a) hW_open
  have hPw_eq_img : Pw = C0.symm '' W := by
    ext q
    constructor
    · rintro ⟨hqS, hqW⟩
      exact ⟨C0 q, hqW, C0.left_inv hqS⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨C0.map_target (hUSubTarget (hW_sub_U hx)),
        by change C0 (C0.symm x) ∈ W; rwa [C0.right_inv (hUSubTarget (hW_sub_U hx))]⟩
  have hPw_sub_reg : Pw ⊆ region e := by
    rw [hPw_eq_img]
    rintro q ⟨x, hx, rfl⟩
    exact hW_clos_reg x (subset_closure hx)
  let D_W : Set (region e : Set P) := (Subtype.val : region e → P) ⁻¹' Pw
  have hDW_open : IsOpen D_W := hPw_open.preimage continuous_subtype_val
  have hAEM_src : AEMeasurable C0 (S.measure.restrict C0.source) :=
    MetricVolumeChartRestriction.chart_aemeasurable_restrict_source a S.measure
  have hAEM_Pw : AEMeasurable C0 (S.measure.restrict Pw) :=
    hAEM_src.mono_measure (Measure.restrict_mono_set S.measure inter_subset_left)
  have hMapPw : Measure.map C0 (S.measure.restrict Pw) = muDensW := by
    have hMapFull := AdjointCoordinateDensity.metricVolume_map_density g a S.measure hGeom.volume
    apply Measure.ext
    intro Bset hBset
    rw [Measure.map_apply_of_aemeasurable hAEM_Pw hBset,
      Measure.restrict_apply' hPw_open.measurableSet]
    have hSetEq : C0 ⁻¹' Bset ∩ Pw = C0 ⁻¹' (Bset ∩ W) ∩ C0.source := by
      ext q; simp only [mem_inter_iff, mem_preimage, Pw]; tauto
    rw [hSetEq, ← Measure.restrict_apply' (isOpen_extChartAt_source a).measurableSet,
      ← Measure.map_apply_of_aemeasurable hAEM_src (hBset.inter hW_open.measurableSet), hMapFull]
    change (((volume : Measure Eu).restrict C0.target).withDensity (fun x => ENNReal.ofReal (ρ x)))
      (Bset ∩ W) = muDensW Bset
    rw [← Measure.restrict_apply' hW_open.measurableSet,
      restrict_withDensity hW_open.measurableSet,
      Measure.restrict_restrict_of_subset (hW_sub_U.trans hUSubTarget)]
  let toRegVal : Eu → P := W.piecewise C0.symm (fun _ => a)
  have hToRegVal_meas : Measurable toRegVal :=
    ((continuousOn_extChartAt_symm (I := 𝓡 4) a).mono
      (hW_sub_U.trans hUSubTarget)).measurable_piecewise continuousOn_const hW_open.measurableSet
  have hToRegVal_reg (x : Eu) : toRegVal x ∈ region e := by
    by_cases hx : x ∈ W
    · rw [show toRegVal x = C0.symm x from Set.piecewise_eq_of_mem W C0.symm (fun _ => a) hx]
      exact hW_clos_reg x (subset_closure hx)
    · rw [show toRegVal x = a from Set.piecewise_eq_of_notMem W C0.symm (fun _ => a) hx]
      exact ha
  let toReg : Eu → region e := fun x => ⟨toRegVal x, hToRegVal_reg x⟩
  have hToReg_meas : Measurable toReg := hToRegVal_meas.subtype_mk
  have hToReg_onW (x : Eu) (hx : x ∈ W) : toReg x = ⟨C0.symm x, hW_clos_reg x (subset_closure hx)⟩ := by
    apply Subtype.ext
    exact Set.piecewise_eq_of_mem W C0.symm (fun _ => a) hx
  have hMapToRegVal : Measure.map toRegVal muDensW = S.measure.restrict Pw := by
    calc
      Measure.map toRegVal muDensW
          = Measure.map toRegVal (Measure.map C0 (S.measure.restrict Pw)) := by rw [hMapPw]
      _ = Measure.map (toRegVal ∘ C0) (S.measure.restrict Pw) :=
            hToRegVal_meas.aemeasurable.map_map_of_aemeasurable hAEM_Pw
      _ = S.measure.restrict Pw := by
            have hId : (toRegVal ∘ C0) =ᵐ[S.measure.restrict Pw] id :=
              ae_restrict_of_forall_mem hPw_open.measurableSet fun q hq => by
                change W.piecewise C0.symm (fun _ => a) (C0 q) = q
                rw [Set.piecewise_eq_of_mem W C0.symm (fun _ => a) hq.2, C0.left_inv hq.1]
            exact (Measure.map_congr hId).trans Measure.map_id
  have hToRegMP : MeasurePreserving toReg muDensW ((physVol e).restrict D_W) := by
    let k : region e → P := Subtype.val
    have hk : MeasurableEmbedding k := MeasurableEmbedding.subtype_coe (hOpen e).measurableSet
    refine ⟨hToReg_meas, ?_⟩
    have hMapK : Measure.map k (Measure.map toReg muDensW) = Measure.map k ((physVol e).restrict D_W) := by
      rw [Measure.map_map hk.measurable hToReg_meas]
      change Measure.map toRegVal muDensW = Measure.map k ((S.measure.comap k).restrict (k ⁻¹' Pw))
      rw [hMapToRegVal, ← hk.comap_restrict, map_comap_subtype_coe (hOpen e).measurableSet,
        Measure.restrict_restrict (hOpen e).measurableSet, inter_eq_right.mpr hPw_sub_reg]
    have h := congrArg (Measure.comap k) hMapK
    simpa only [hk.comap_map] using h
  -- Compact density bounds on closure W from B1230.
  let Pq : Set P := C0.source ∩ C0 ⁻¹' closure W
  obtain ⟨hPq_compact, hMapPq, lo_ρ, hi_ρ, hlo_ρ, hhi_ρ, hρBounds, hLoDensQ, hHiDensQ, _⟩ :=
    OriginalASDOrdinaryChartL2HasItsActualReadAndZeroExtension.the_actual_regular_chart_has_its_bounded_read_and_supported_zero_extension
      S hGeom a (closure W) hW_clos_compact (hW_clos_sub_U.trans hUSubTarget)
  have hLoW : ENNReal.ofReal lo_ρ • mW ≤ muDensW := by
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hW_open.measurableSet] with x hx
    exact ENNReal.ofReal_le_ofReal (hρBounds x (subset_closure hx)).1
  have hHiW : muDensW ≤ ENNReal.ofReal hi_ρ • mW := by
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hW_open.measurableSet] with x hx
    exact ENNReal.ofReal_le_ofReal (hρBounds x (subset_closure hx)).2
  have hlo0 : ENNReal.ofReal lo_ρ ≠ 0 := (ENNReal.ofReal_pos.mpr hlo_ρ).ne'
  have hloInvTop : (ENNReal.ofReal lo_ρ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hlo0
  have hmW_le_muDensW : mW ≤ (ENNReal.ofReal lo_ρ)⁻¹ • muDensW := calc
    mW = (ENNReal.ofReal lo_ρ)⁻¹ • (ENNReal.ofReal lo_ρ • mW) := by
          rw [smul_smul, ENNReal.inv_mul_cancel hlo0 ENNReal.ofReal_ne_top, one_smul]
    _ ≤ (ENNReal.ofReal lo_ρ)⁻¹ • muDensW := smul_le_smul_left _ hLoW
  have hPq_finite : S.measure Pq < ⊤ := by
    have hMapUniv : (Measure.map C0 (S.measure.restrict Pq)) Set.univ = S.measure Pq := by
      have hAEM_Pq : AEMeasurable C0 (S.measure.restrict Pq) :=
        hAEM_src.mono_measure (Measure.restrict_mono_set S.measure inter_subset_left)
      rw [Measure.map_apply_of_aemeasurable hAEM_Pq MeasurableSet.univ, Set.preimage_univ,
        Measure.restrict_apply_univ]
    rw [← hMapUniv, hMapPq]
    have hle := hHiDensQ Set.univ
    simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ] at hle
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hW_clos_compact.measure_lt_top)
  have hρMeasW : AEMeasurable (fun x => ENNReal.ofReal (ρ x)) mW :=
    (hρSmoothW.continuousOn.aemeasurable hW_open.measurableSet).ennreal_ofReal
  have hMuDensW_integral {f_int : Eu → ℝ} :
      (∫ x, f_int x ∂muDensW) = ∫ x, ρ x * f_int x ∂mW := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hρMeasW
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hW_open.measurableSet] with x hx
    rw [ENNReal.toReal_ofReal (hρPosW x hx).le, smul_eq_mul]
  -- Step 6B: Reciprocal-weight operator Q_op equals ρ⁻¹ • Qflat (ρ • ·) on W via B1233 + B1169 + B1283.
  let Core2 := ASDDomains.OrbifoldCore S.bundle J S.atlas g S.measure Aref Dref 0 2
  let Core1 := ASDDomains.OrbifoldCore S.bundle J S.atlas g S.measure Aref Dref 0 1
  have hLiftCore (w : Eu → W0) (hw : Test w) :
      ∃ c2 : Core2,
        let Tw := c2.val.val
        (∀ q u, Tw q u = @ite (ASDAdjoint.Fiber S.bundle q)
          (q ∈ C0.source ∧ q ∈ (trivializationAt ad0 adjFib a).baseSet)
          (Classical.propDecidable _)
          ((trivializationAt ad0 adjFib a).symmL ℝ q
            (∑ j : Fin ASDDomains.coefficientDimension,
              w (C0 q) ((fun i : Fin 0 => Fin.elim0 i), j) • bF j)) 0) ∧
        Set.EqOn (read0 Tw) w U ∧
        IsCompact (C0.symm '' tsupport w) ∧
        (∀ q : P, q ∉ C0.symm '' tsupport w → Tw q = 0) ∧
        (∀ q : region e, readTime e q.val ∉ Icc lo hi → Tw q.val 0 = 0) := by
    obtain ⟨Tw, hTwVal, _hTwSm, hTwRead, hTwComp, hTwSupp, hTwCores⟩ :=
      OriginalASDRegularLocalFunctionRestoresItsActualCompactCores.the_same_regular_local_function_zero_extends_to_the_actual_two_native_cores
        S hGeom a (closure W) hW_clos_compact hW_clos_sub_U w hw.1 (hw.2.2.trans subset_closure)
    obtain ⟨_c0, c2, _, hc2⟩ := hTwCores hAdj hTan
    refine ⟨c2, ?_, ?_, hTwComp, ?_, ?_⟩
    · rw [hc2]; exact hTwVal
    · rw [hc2]; exact hTwRead
    · intro q hq
      rw [hc2]
      apply ContinuousMultilinearMap.ext
      intro u
      by_contra hne
      exact hq (hTwSupp (subset_closure ⟨u, hne⟩))
    · intro q hqTime
      have hqNot : q.val ∉ C0.symm '' tsupport w := by
        rintro ⟨x, hx, hxq⟩
        apply hqTime
        rw [← hxq]
        exact hW_clos_time x (subset_closure (hw.2.2 hx))
      have hz : c2.val.val q.val = 0 := by
        rw [hc2]
        apply ContinuousMultilinearMap.ext
        intro u
        by_contra hne
        exact hqNot (hTwSupp (subset_closure ⟨u, hne⟩))
      rw [hz]; rfl
  have hScaleLift {w : Eu → W0} (hw : Test w) {r_loc : Eu → ℝ} (hr : ContDiffOn ℝ ∞ r_loc W)
      {r_glob : P → ℝ} (hrEq : ∀ x ∈ W, r_loc x = r_glob (C0.symm x))
      {Tw Trw : Tensor}
      (hTw : ∀ q u, Tw q u = @ite (ASDAdjoint.Fiber S.bundle q)
          (q ∈ C0.source ∧ q ∈ (trivializationAt ad0 adjFib a).baseSet)
          (Classical.propDecidable _)
          ((trivializationAt ad0 adjFib a).symmL ℝ q
            (∑ j : Fin ASDDomains.coefficientDimension,
              w (C0 q) ((fun i : Fin 0 => Fin.elim0 i), j) • bF j)) 0)
      (hTrw : ∀ q u, Trw q u = @ite (ASDAdjoint.Fiber S.bundle q)
          (q ∈ C0.source ∧ q ∈ (trivializationAt ad0 adjFib a).baseSet)
          (Classical.propDecidable _)
          ((trivializationAt ad0 adjFib a).symmL ℝ q
            (∑ j : Fin ASDDomains.coefficientDimension,
              (r_loc (C0 q) • w (C0 q)) ((fun i : Fin 0 => Fin.elim0 i), j) • bF j)) 0) :
      Trw = fun p => r_glob p • Tw p := by
    funext q
    apply ContinuousMultilinearMap.ext
    intro u
    change Trw q u = r_glob q • Tw q u
    rw [hTrw q u, hTw q u]
    by_cases hq : q ∈ C0.source ∧ q ∈ (trivializationAt ad0 adjFib a).baseSet
    · simp only [ite_eq_left hq]
      by_cases hqW : C0 q ∈ W
      · have hEqR : r_loc (C0 q) = r_glob q := by
          rw [hrEq (C0 q) hqW, C0.left_inv hq.1]
        have hSum : (∑ j : Fin ASDDomains.coefficientDimension,
            (r_loc (C0 q) • w (C0 q)) ((fun i : Fin 0 => Fin.elim0 i), j) • bF j) =
            r_glob q • ∑ j : Fin ASDDomains.coefficientDimension,
              w (C0 q) ((fun i : Fin 0 => Fin.elim0 i), j) • bF j := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          change (r_loc (C0 q) * w (C0 q) ((fun i : Fin 0 => Fin.elim0 i), j)) • bF j =
            r_glob q • (w (C0 q) ((fun i : Fin 0 => Fin.elim0 i), j) • bF j)
          rw [hEqR, mul_smul]
        rw [hSum, map_smul]
      · have hw0 : w (C0 q) = 0 := image_eq_zero_of_notMem_tsupport fun h => hqW (hw.2.2 h)
        simp [hw0]
    · simp [hq]
  have hRead0Inner (S₁ S₂ : Tensor) (x : Eu) (hx : x ∈ W) :
      inner ℝ (S₁ (C0.symm x) 0) (S₂ (C0.symm x) 0) = inner ℝ (read0 S₁ x) (read0 S₂ x) := by
    let F_tr := AdjointUnitaryFrame.frameIsometry S.bundle J a (C0.symm x) (hW_sub_U hx).2
    have hEq (S_ten : Tensor) : read0 S_ten x = pack0 (F_tr (S_ten (C0.symm x) 0)) := by
      rw [AdjointTensorChartReadout.localReadout_full_value]
      apply PiLp.ext
      intro k
      rw [packZeroIsometry_apply]
      change ⟪(trivializationAt ad0 adjFib a).continuousLinearMapAt ℝ (C0.symm x)
          (S_ten (C0.symm x) (fun j => ChartSmoothMetricFrame.nativeFrame g a x (k.1 j))), bF k.2⟫_ℝ =
        ⟪(trivializationAt ad0 adjFib a).continuousLinearEquivAt ℝ (C0.symm x) (hW_sub_U hx).2
          (S_ten (C0.symm x) 0), bF k.2⟫_ℝ
      have hz0 : (fun j : Fin 0 => ChartSmoothMetricFrame.nativeFrame g a x (k.1 j)) = 0 :=
        Subsingleton.elim _ _
      rw [hz0]
      exact congrArg (fun z => ⟪z, bF k.2⟫_ℝ)
        (congrFun (Bundle.Trivialization.coe_continuousLinearEquivAt_eq (R := ℝ)
          (trivializationAt ad0 adjFib a) (hW_sub_U hx).2) (S_ten (C0.symm x) 0)).symm
    rw [hEq S₁, hEq S₂, pack0.inner_map_map, F_tr.inner_map_map]
  have hMeasureInnerEq (S₁ S₂ : Tensor)
      (hS₁ : CovariantSobolev.SmoothTensor ad0 S₁) (hS₂ : CovariantSobolev.SmoothTensor ad0 S₂)
      (hZeroOut : ∀ q : P, q ∉ Pw → inner ℝ (S₁ q 0) (S₂ q 0) = 0) :
      (∫ q : P, inner ℝ (S₁ q 0) (S₂ q 0) ∂S.measure) =
        ∫ x : Eu, inner ℝ (read0 S₁ x) (ρ x • read0 S₂ x) ∂mW := by
    let g_chart : Eu → ℝ := fun x => inner ℝ (read0 S₁ x) (read0 S₂ x)
    have hCont : ContinuousOn g_chart W :=
      ((AdjointTensorChartReadout.localReadout_smooth S.bundle J g a bF S₁ hS₁).continuousOn.mono hW_sub_U).inner
        ((AdjointTensorChartReadout.localReadout_smooth S.bundle J g a bF S₂ hS₂).continuousOn.mono hW_sub_U)
    have hAESM : AEStronglyMeasurable g_chart muDensW :=
      (hCont.aestronglyMeasurable hW_open.measurableSet).mono_ac
        (Measure.absolutelyContinuous_of_le_smul hHiW)
    calc
      (∫ q : P, inner ℝ (S₁ q 0) (S₂ q 0) ∂S.measure)
          = ∫ q : P, inner ℝ (S₁ q 0) (S₂ q 0) ∂(S.measure.restrict Pw) := by
            rw [← integral_indicator hPw_open.measurableSet]
            apply integral_congr_ae
            filter_upwards with q
            by_cases hq : q ∈ Pw
            · exact (Set.indicator_of_mem hq (fun q => inner ℝ (S₁ q 0) (S₂ q 0))).symm
            · rw [Set.indicator_of_notMem hq, hZeroOut q hq]
      _ = ∫ q : P, g_chart (C0 q) ∂(S.measure.restrict Pw) := by
            apply integral_congr_ae
            filter_upwards [ae_restrict_mem hPw_open.measurableSet] with q hq
            have hC0q : C0 q ∈ W := hq.2
            have hLeft := C0.left_inv hq.1
            dsimp only [g_chart]
            rw [← hRead0Inner S₁ S₂ (C0 q) hC0q, hLeft]
      _ = ∫ x : Eu, g_chart x ∂(Measure.map C0 (S.measure.restrict Pw)) :=
            (integral_map hAEM_Pw (hMapPw.symm ▸ hAESM)).symm
      _ = ∫ x : Eu, g_chart x ∂muDensW := by rw [hMapPw]
      _ = ∫ x : Eu, ρ x * g_chart x ∂mW := hMuDensW_integral
      _ = ∫ x : Eu, inner ℝ (read0 S₁ x) (ρ x • read0 S₂ x) ∂mW := by
            apply integral_congr_ae
            filter_upwards with x
            exact (real_inner_smul_right (read0 S₁ x) (read0 S₂ x) (ρ x)).symm
  have hGramInvSmoothW (i j : Fin 4) : ContDiffOn ℝ ∞ (fun x => (mi (gram x)) i j) W := by
    have hKij : ContDiffOn ℝ ∞ (fun x =>
        (fun i' j' : Fin 4 => ∑ l : Fin 4,
          (ChartSmoothMetricFrame.frameCoeff g a x l).ofLp i' *
          (ChartSmoothMetricFrame.frameCoeff g a x l).ofLp j' : Mat) i j) U :=
      (contDiffOn_pi.mp ((contDiffOn_pi.mp hKsm) i)) j
    exact (hKij.mono hW_sub_U).congr fun x hx => by
      have h := congrFun (congrFun (hKInvU x (hW_sub_U hx)) i) j
      exact h.symm
  have hDeltaZeroMemLp (c2 : Core2) :
      MemLp (CovariantSobolev.weightedJet ad0 g Dref.val ASDDomains.coefficientBasis (fun _ => 1)
        (Δ c2.val.val) 0) 2 (S.measure.restrict Pq) := by
    letI : IsFiniteMeasure (S.measure.restrict Pq) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using hPq_finite⟩
    have hSm : CovariantSobolev.SmoothTensor ad0 (Δ c2.val.val) :=
      original_scalar_native_delta_core_smooth S.bundle J g Aref Dref c2.val.val c2.val.property.1
    have hMeas :=
      OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel.the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets
        S hAdj hTan 0 (Δ c2.val.val) hSm (fun _ => 1) measurable_const 0
    have hAESM_jet : AEStronglyMeasurable
        (CovariantSobolev.weightedJet ad0 g Dref.val ASDDomains.coefficientBasis (fun _ => 1)
          (Δ c2.val.val) 0) (S.measure.restrict Pq) := by
      let Jet := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0
      letI : MeasurableSpace Jet := borel Jet
      letI : BorelSpace Jet := ⟨rfl⟩
      exact hMeas.aestronglyMeasurable
    let T0jet := AdjointHigherCovariantJets.smoothJetTensor S.bundle J g Aref Dref (Δ c2.val.val) hSm 0
    have hSm0 := AdjointHigherCovariantJets.smoothJetTensor_smooth S.bundle J g Aref Dref (Δ c2.val.val) hSm 0
    have hCont : ContinuousOn (fun z => ‖AdjointTensorChartReadout.localReadout S.bundle J g a bF T0jet z‖) (closure W) :=
      ((AdjointTensorChartReadout.localReadout_smooth S.bundle J g a bF T0jet hSm0).continuousOn.mono
        hW_clos_sub_U).norm
    obtain ⟨B_bd, hB_bd⟩ := hW_clos_compact.bddAbove_image hCont
    apply MemLp.of_bound hAESM_jet B_bd
    filter_upwards [ae_restrict_mem hPq_compact.measurableSet] with q hq
    have hz : C0 q ∈ closure W := hq.2
    have hLeft : C0.symm (C0 q) = q := C0.left_inv hq.1
    have hReadNorm := AdjointTensorChartReadout.localReadout_norm_oldCFC S.bundle J g a bF
      ASDDomains.coefficientBasis T0jet (C0 q) (hW_clos_sub_U hz)
    have hEq := LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
      ad0 g Dref.val ASDDomains.coefficientBasis (fun _ => 1) (Δ c2.val.val) 0 q (T0jet q)
      (AdjointHigherCovariantJets.smoothJetTensor_full_value S.bundle J g Aref Dref (Δ c2.val.val) hSm 0 q).symm
    rw [hEq, one_smul, ← hLeft, ← hReadNorm]
    exact hB_bd ⟨C0 q, hz, rfl⟩
  -- Pointwise identification: for any Test w with lift Tw, ρ x • Q_op w x = Qflat (ρ • w) x on W.
  have hQopEqQflat (w : Eu → W0) (hw : Test w) (c_w : Core2)
      (hCwVal : ∀ q u, c_w.val.val q u = @ite (ASDAdjoint.Fiber S.bundle q)
          (q ∈ C0.source ∧ q ∈ (trivializationAt ad0 adjFib a).baseSet)
          (Classical.propDecidable _)
          ((trivializationAt ad0 adjFib a).symmL ℝ q
            (∑ j : Fin ASDDomains.coefficientDimension,
              w (C0 q) ((fun i : Fin 0 => Fin.elim0 i), j) • bF j)) 0)
      (hCwRead : Set.EqOn (read0 c_w.val.val) w U)
      (hCwZero : ∀ q : P, q ∉ C0.symm '' tsupport w → c_w.val.val q = 0) :
      let Tw := c_w.val.val
      let Q_op := fun x : Eu => locWeight x • read0 (Δ (fun p => (φ p)⁻¹ • Tw p)) x
      EqOn (fun x => ρ x • Q_op x) (Qflat (fun y => ρ y • w y)) W := by
    intro Tw Q_op
    have hwInv : Test (fun x => (locWeight x)⁻¹ • w x) :=
      compact_test_smul hW_open
        ((hLocWeightSmooth.mono hW_sub_U).inv fun x hx => (hLocWeightPos x (hW_sub_U hx)).ne') hw
    obtain ⟨c_bw, hCbwVal, _hCbwRead, hCbwComp, hCbwZero, _⟩ := hLiftCore _ hwInv
    have hbwEq : c_bw.val.val = fun p => (φ p)⁻¹ • Tw p :=
      hScaleLift hw
        ((hLocWeightSmooth.mono hW_sub_U).inv fun x hx => (hLocWeightPos x (hW_sub_U hx)).ne')
        (fun _ _ => rfl) hCwVal hCbwVal
    have hDeltaBwSm : CovariantSobolev.SmoothTensor ad0 (Δ (fun p => (φ p)⁻¹ • Tw p)) := by
      rw [← hbwEq]
      exact original_scalar_native_delta_core_smooth S.bundle J g Aref Dref c_bw.val.val c_bw.val.property.1
    have hQopCont : ContinuousOn (fun x => ρ x • Q_op x) W :=
      hρSmoothW.continuousOn.smul
        ((hLocWeightSmooth.continuousOn.mono hW_sub_U).smul
          ((AdjointTensorChartReadout.localReadout_smooth S.bundle J g a bF _ hDeltaBwSm).continuousOn.mono
            hW_sub_U))
    have hAdjEq (x : Eu) :
        -(∑ j : Fin 4, ∑ i : Fin 4,
            D j (D i (fun y => (ρ y * (mi (gram y)) i j) • w y)) x) -
          (∑ i : Fin 4, D i (fun y => (ρ y) • (lower i y).adjoint (w y)) x) +
          (ρ x) • (zero x).adjoint (w x) =
        Qflat (fun y => ρ y • w y) x := by
      have h1 (i j : Fin 4) : (fun y => (ρ y * (mi (gram y)) i j) • w y) =
          fun y => (mi (gram y)) i j • (ρ y • w y) := by
        funext y; rw [mul_comm, mul_smul]
      have h2 (i : Fin 4) : (fun y => ρ y • (lower i y).adjoint (w y)) =
          fun y => (lower i y).adjoint (ρ y • w y) := by
        funext y; rw [map_smul]
      have h3 : ρ x • (zero x).adjoint (w x) = (zero x).adjoint (ρ x • w x) := by rw [map_smul]
      simp only [Qflat, h1, h2, h3]
      rfl
    have hB1283_w :=
      OriginalASDSecondOrderChartHasItsExactDensityGreenPairing.the_second_order_green_pairing_is_the_exact_density_formal_adjoint.{0}
        W0 W hW_open ρ (fun i j x => (mi (gram x)) i j) lower zero
        hρSmoothW hρPosW hGramInvSmoothW (fun i => (hLowerU i).mono hW_sub_U) (hZeroU.mono hW_sub_U)
    have hQflatCont : ContinuousOn (Qflat (fun y => ρ y • w y)) W := by
      have hContQ := (hB1283_w w w hw hw).2.1
      have hContScaled := hρSmoothW.continuousOn.smul hContQ
      apply hContScaled.congr
      intro x hx
      symm
      change ρ x • ((ρ x)⁻¹ • _) = Qflat (fun y => ρ y • w y) x
      rw [smul_smul, mul_inv_cancel₀ (hρPosW x hx).ne', one_smul]
      exact hAdjEq x
    apply flat_compact_pairing_separates hW_open hQopCont hQflatCont
    intro f_t hf_t
    -- Lift f_t and locWeight • f_t to cores via B1233.
    obtain ⟨c_f, hCfVal, hCfRead, _hCfComp, hCfZero, _⟩ := hLiftCore f_t hf_t
    have hfW : Test (fun x => locWeight x • f_t x) :=
      compact_test_smul hW_open (hLocWeightSmooth.mono hW_sub_U) hf_t
    obtain ⟨c_af, hCafVal, _hCafRead, hCafComp, hCafZero, _⟩ := hLiftCore _ hfW
    have hafEq : c_af.val.val = fun p => φ p • c_f.val.val p :=
      hScaleLift hf_t (hLocWeightSmooth.mono hW_sub_U) (fun _ _ => rfl) hCfVal hCafVal
    let a₁ : Core1 := ⟨⟨c_af.val.val, c_af.val.property.1,
      fun j => c_af.val.property.2 ⟨j.val, by omega⟩⟩, c_af.property⟩
    let b₁ : Core1 := ⟨⟨c_bw.val.val, c_bw.val.property.1,
      fun j => c_bw.val.property.2 ⟨j.val, by omega⟩⟩, c_bw.property⟩
    let amb : P → Completion.Ambient disk := Subtype.val
    have hKSub (H : Set P) (hH : IsCompact H) (hHPq : H ⊆ Pq) (T_ten : Tensor)
        (hZ : ∀ q : P, q ∉ H → T_ten q = 0) :
        IsCompact (closure (amb '' {p : P | T_ten p 0 ≠ 0})) ∧
        amb ⁻¹' closure (amb '' {p : P | T_ten p 0 ≠ 0}) ⊆ Pq := by
      have hImgComp : IsCompact (amb '' H) := hH.image continuous_subtype_val
      have hSubImg : amb '' {p : P | T_ten p 0 ≠ 0} ⊆ amb '' H := by
        rintro _ ⟨p, hp, rfl⟩
        refine ⟨p, ?_, rfl⟩
        by_contra hnot
        exact hp (by rw [hZ p hnot]; rfl)
      have hClosSub : closure (amb '' {p : P | T_ten p 0 ≠ 0}) ⊆ amb '' H :=
        closure_minimal hSubImg hImgComp.isClosed
      refine ⟨hImgComp.of_isClosed_subset isClosed_closure hClosSub, ?_⟩
      intro q hq
      obtain ⟨p, hp, hpq⟩ := hClosSub hq
      have he : p = q := Subtype.ext hpq
      exact hHPq (he ▸ hp)
    have hHafPq : C0.symm '' tsupport (fun x => locWeight x • f_t x) ⊆ Pq := by
      rintro q ⟨x, hx, rfl⟩
      have hxC : x ∈ closure W := subset_closure (hfW.2.2 hx)
      exact ⟨C0.map_target (hUSubTarget (hW_clos_sub_U hxC)),
        by change C0 (C0.symm x) ∈ closure W; rwa [C0.right_inv (hUSubTarget (hW_clos_sub_U hxC))]⟩
    have hHbwPq : C0.symm '' tsupport (fun x => (locWeight x)⁻¹ • w x) ⊆ Pq := by
      rintro q ⟨x, hx, rfl⟩
      have hxC : x ∈ closure W := subset_closure (hwInv.2.2 hx)
      exact ⟨C0.map_target (hUSubTarget (hW_clos_sub_U hxC)),
        by change C0 (C0.symm x) ∈ closure W; rwa [C0.right_inv (hUSubTarget (hW_clos_sub_U hxC))]⟩
    obtain ⟨hKaComp, hKaPq⟩ := hKSub _ hCafComp hHafPq a₁.val.val hCafZero
    obtain ⟨hKbComp, hKbPq⟩ := hKSub _ hCbwComp hHbwPq b₁.val.val hCbwZero
    have hGradA : MemLp (fun p => originalScalarGradientCoefficientIsometry ASDDomains.coefficientDimension
        (CovariantSobolev.weightedJet ad0 g Dref.val ASDDomains.coefficientBasis (fun _ => 1) a₁.val.val 1 p))
        2 (S.measure.restrict (amb ⁻¹' closure (amb '' {p : P | b₁.val.val p 0 ≠ 0}))) :=
      ((originalScalarGradientCoefficientIsometry ASDDomains.coefficientDimension).toLinearIsometry.toContinuousLinearMap.comp_memLp'
        (c_af.val.property.2 ⟨1, by omega⟩)).restrict _
    have hGradB : MemLp (fun p => originalScalarGradientCoefficientIsometry ASDDomains.coefficientDimension
        (CovariantSobolev.weightedJet ad0 g Dref.val ASDDomains.coefficientBasis (fun _ => 1) b₁.val.val 1 p))
        2 (S.measure.restrict (amb ⁻¹' closure (amb '' {p : P | a₁.val.val p 0 ≠ 0}))) :=
      ((originalScalarGradientCoefficientIsometry ASDDomains.coefficientDimension).toLinearIsometry.toContinuousLinearMap.comp_memLp'
        (c_bw.val.property.2 ⟨1, by omega⟩)).restrict _
    have hZeroDa : MemLp (CovariantSobolev.weightedJet ad0 g Dref.val ASDDomains.coefficientBasis (fun _ => 1)
        (Δ a₁.val.val) 0)
        2 (S.measure.restrict (amb ⁻¹' closure (amb '' {p : P | b₁.val.val p 0 ≠ 0}))) :=
      (hDeltaZeroMemLp c_af).mono_measure (Measure.restrict_mono_set S.measure hKbPq)
    have hZeroDb : MemLp (CovariantSobolev.weightedJet ad0 g Dref.val ASDDomains.coefficientBasis (fun _ => 1)
        (Δ b₁.val.val) 0)
        2 (S.measure.restrict (amb ⁻¹' closure (amb '' {p : P | a₁.val.val p 0 ≠ 0}))) :=
      (hDeltaZeroMemLp c_bw).mono_measure (Measure.restrict_mono_set S.measure hKaPq)
    have hB1169 :=
      (OriginalASDReferenceScalarWeightHasItsActualReciprocalGreenAdjoint.the_actual_weighted_reference_operator_and_reciprocal_weight_have_their_same_volume_green_identity
        S hTan hGeom c_f.val.val Tw a₁ b₁ hafEq hbwEq hKaComp hKbComp hZeroDa hGradA hZeroDb hGradB).2.2
    -- Rewrite both sides of hB1169 into integrals on mW.
    let N_ten : Tensor := fun p => (φ p)⁻¹ • Δ (fun q => φ q • c_f.val.val q) p
    let Nast_ten : Tensor := fun p => φ p • Δ (fun q => (φ q)⁻¹ • Tw q) p
    have hScalarMulSmooth (r_fn : P → ℝ) (hr : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ r_fn)
        (T_ten : Tensor) (hT : CovariantSobolev.SmoothTensor ad0 T_ten) :
        CovariantSobolev.SmoothTensor ad0 (fun p => r_fn p • T_ten p) := by
      intro q index
      have hSc : ContDiffOn ℝ ∞ (r_fn ∘ (extChartAt (𝓡 4) q).symm) (extChartAt (𝓡 4) q).target :=
        (hr.comp_contMDiffOn (contMDiffOn_extChartAt_symm q)).contDiffOn
      apply ((hSc.mono inter_subset_left).smul (hT q index)).congr
      intro y hy
      exact ((trivializationAt ad0 adjFib q).linear ℝ hy.2).2 _ _
    have hDeltaAfSm : CovariantSobolev.SmoothTensor ad0 (Δ (fun q => φ q • c_f.val.val q)) := by
      rw [← hafEq]
      exact original_scalar_native_delta_core_smooth S.bundle J g Aref Dref c_af.val.val c_af.val.property.1
    have hN_sm : CovariantSobolev.SmoothTensor ad0 N_ten := by
      intro q index
      have hSc : ContDiffOn ℝ ∞ (fun y => (φ ((extChartAt (𝓡 4) q).symm y))⁻¹) (extChartAt (𝓡 4) q).target :=
        ((hφSmooth.comp_contMDiffOn (contMDiffOn_extChartAt_symm q)).contDiffOn).inv
          fun y _ => (hφPos _).ne'
      apply ((hSc.mono inter_subset_left).smul (hDeltaAfSm q index)).congr
      intro y hy
      exact ((trivializationAt ad0 adjFib q).linear ℝ hy.2).2 _ _
    have hNast_sm : CovariantSobolev.SmoothTensor ad0 Nast_ten :=
      hScalarMulSmooth φ hφSmooth _ hDeltaBwSm
    have hRead0Smul (r_fn : P → ℝ) (T_ten : Tensor) (x : Eu) :
        read0 (fun p => r_fn p • T_ten p) x = r_fn (C0.symm x) • read0 T_ten x := by
      rw [AdjointTensorChartReadout.localReadout_full_value]
      apply PiLp.ext
      intro k
      change ⟪(trivializationAt ad0 adjFib a).continuousLinearMapAt ℝ (C0.symm x)
        (r_fn (C0.symm x) • T_ten (C0.symm x) _), bF k.2⟫_ℝ =
        r_fn (C0.symm x) * ⟪(trivializationAt ad0 adjFib a).continuousLinearMapAt ℝ (C0.symm x)
          (T_ten (C0.symm x) _), bF k.2⟫_ℝ
      rw [map_smul, real_inner_smul_left]
    have hLHS_eq :
        (∫ p : P, inner ℝ ((φ p)⁻¹ • Δ (fun q => φ q • c_f.val.val q) p 0) (Tw p 0) ∂S.measure) =
        ∫ x : Eu, inner ℝ (Pord f_t x) (ρ x • w x) ∂mW := by
      have hZeroOut (q : P) (hq : q ∉ Pw) : inner ℝ (N_ten q 0) (Tw q 0) = 0 := by
        have hNot : q ∉ C0.symm '' tsupport w := by
          rintro ⟨x, hx, rfl⟩
          exact hq (by rw [hPw_eq_img]; exact ⟨x, hw.2.2 hx, rfl⟩)
        change inner ℝ (N_ten q 0) (c_w.val.val q 0) = 0
        rw [hCwZero q hNot]; simp
      have hStep := hMeasureInnerEq N_ten Tw hN_sm c_w.val.property.1 hZeroOut
      refine hStep.trans ?_
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hW_open.measurableSet] with x hx
      have hReadN : read0 N_ten x = Pord f_t x := by
        rw [hRead0Smul, ← hPordOnU c_f.val.val c_f.val.property.1 x (hW_sub_U hx)]
        have hEqCf : EqOn (read0 c_f.val.val) f_t W := hCfRead.mono hW_sub_U
        have hD1 (i : Fin 4) : D i (read0 c_f.val.val) x = D i f_t x :=
          derivative_eqOn hW_open hEqCf i hx
        have hD2 (i j : Fin 4) : D i (D j (read0 c_f.val.val)) x = D i (D j f_t) x :=
          derivative_eqOn hW_open (derivative_eqOn hW_open hEqCf j) i hx
        simp only [Pord, hEqCf hx, hD1, hD2]
        rfl
      rw [hReadN, hCwRead (hW_sub_U hx)]
    have hRHS_eq :
        (∫ p : P, inner ℝ (c_f.val.val p 0) (φ p • Δ (fun q => (φ q)⁻¹ • Tw q) p 0) ∂S.measure) =
        ∫ x : Eu, inner ℝ (f_t x) (ρ x • Q_op x) ∂mW := by
      have hZeroOut (q : P) (hq : q ∉ Pw) : inner ℝ (c_f.val.val q 0) (Nast_ten q 0) = 0 := by
        have hNot : q ∉ C0.symm '' tsupport f_t := by
          rintro ⟨x, hx, rfl⟩
          exact hq (by rw [hPw_eq_img]; exact ⟨x, hf_t.2.2 hx, rfl⟩)
        rw [hCfZero q hNot]; simp
      have hStep := hMeasureInnerEq c_f.val.val Nast_ten c_f.val.property.1 hNast_sm hZeroOut
      refine hStep.trans ?_
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hW_open.measurableSet] with x hx
      rw [hCfRead (hW_sub_U hx), hRead0Smul]
      rfl
    have hFlatB1283 := (hB1283_w f_t w hf_t hw).2.2.2.2.2.2.2
    have hFlatQflat :
        (∫ x : Eu, inner ℝ (Pord f_t x) (ρ x • w x) ∂mW) =
        ∫ x : Eu, inner ℝ (f_t x) (Qflat (fun y => ρ y • w y) x) ∂mW := by
      refine hFlatB1283.trans ?_
      apply integral_congr_ae
      filter_upwards with x
      rw [hAdjEq x]
    exact hRHS_eq.symm.trans (hB1169.symm.trans (hLHS_eq.trans hFlatQflat))
  -- Step 6C: Main B1284 transport, y construction, and flat Green equation for each (f, j).
  have hQMP_sc : Measure.QuasiMeasurePreserving sc μ (volume : Measure Spatial) :=
    (KnotHolonomy.Dots.Development.FixedConeFamilyBridge.spatialLinear_quasiMeasurePreserving affine.symm).comp
      (KnotHolonomy.Dots.Development.FixedConeBridge.nativeSpatialCoordinates_quasiMeasurePreserving Kb (ν : ℝ) z₀)
  have hQMP_coord : Measure.QuasiMeasurePreserving (fun z : ℝ × B => coord (z.1, sc z.2))
      (dt.prod μ) (volume : Measure Eu) :=
    hCoordMP.quasiMeasurePreserving.comp (prodMap_id_qmp hQMP_sc)
  have hCylMP : MeasurePreserving (cyl e) (cylVol e) (physVol e) :=
    cylinder_measurePreserving (cylVol e) S.measure (region e) (hOpen e) (cyl e) (hVol e)
  have hTimeMap : Measure.map (Subtype.val : Time → ℝ) timeVol = dt.restrict timeSet :=
    map_comap_subtype_coe measurableSet_Ioi dt
  letI : SigmaFinite timeVol :=
    SigmaFinite.of_map timeVol measurable_subtype_coe.aemeasurable (by rw [hTimeMap]; infer_instance)
  let emb : Cyl e → B × ℝ := fun z => (z.1, z.2.val)
  have hEmbQMP : Measure.QuasiMeasurePreserving emb (cylVol e) (μ.prod dt) := by
    have hMeas : Measurable emb := measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd)
    have hMap : Measure.map emb (cylVol e) = μ.prod (dt.restrict timeSet) := by
      change Measure.map (Prod.map id (Subtype.val : Time → ℝ)) ((baseVol e).prod timeVol) = _
      rw [← Measure.map_prod_map (baseVol e) timeVol measurable_id measurable_subtype_coe,
        Measure.map_id, hTimeMap]
    refine ⟨hMeas, ?_⟩
    rw [hMap, show μ.prod (dt.restrict timeSet) = (μ.prod dt).restrict (Set.univ ×ˢ timeSet) by
      rw [← Measure.prod_restrict, Measure.restrict_univ]]
    exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  -- Apply B1284 once to e_trans, W, Change.
  have hB1284 :=
    OriginalASDEndChartTransitionPreservesAllFourWeakFirstJets.the_actual_nonlinear_chart_and_frame_transport_the_same_four_weak_jets.{0, 0}
      Color W0 e_trans W hW_open hW_clos_compact hW_clos_sub_Oend hFwdSmooth hBwdSmooth
      (fun x => (Change x).toLinearIsometry.toContinuousLinearMap) hChangeSmooth
  obtain ⟨_hVopen, _hJacSm, _hJacPos, _hMPe, _Cb, _hCbPos, _hCbTop, hTransportJets⟩ := hB1284
  intro f j
  let jBool : Bool := decide (j = 1)
  obtain ⟨v_agy, dv_agy, hv_mem, hdv_mem, hv_read, hv_weak⟩ :=
    (hJetForColor f jBool).2.2.2.2.2.2.2.2 θ hθSmooth hθBounds
  have hVWeakOnImg : ∀ i ψ, (ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ (e_trans : Eu → Eu) '' W) →
      (∫ y : Eu, inner ℝ (dv_agy i y) (ψ y) ∂(volume.restrict ((e_trans : Eu → Eu) '' W))) =
        -(∫ y : Eu, inner ℝ (v_agy y) (fderiv ℝ ψ y (dir i)) ∂(volume.restrict ((e_trans : Eu → Eu) '' W))) := by
    intro i ψ hψ
    have hL : (∫ y : Eu, inner ℝ (dv_agy i y) (ψ y) ∂(volume.restrict ((e_trans : Eu → Eu) '' W))) =
        ∫ y : Eu, inner ℝ (dv_agy i y) (ψ y) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hψ.2.2 h)), inner_zero_right]
    have hR : (∫ y : Eu, inner ℝ (v_agy y) (fderiv ℝ ψ y (dir i)) ∂(volume.restrict ((e_trans : Eu → Eu) '' W))) =
        ∫ y : Eu, inner ℝ (v_agy y) (fderiv ℝ ψ y (dir i)) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      rw [image_eq_zero_of_notMem_tsupport (fun h => hy (((tsupport_fderiv_apply_subset ℝ (dir i)).trans hψ.2.2) h)),
        inner_zero_right]
    rw [hL, hR]
    exact (hv_weak ψ hψ.1 hψ.2.1 i).2.2
  obtain ⟨hqMem, hdqMem, _hEst, hqWeak⟩ :=
    hTransportJets v_agy dv_agy (hv_mem.restrict _) (fun i => (hdv_mem i).restrict _) hVWeakOnImg
  let q_fn : Eu → W0 := fun x => Change x (v_agy (e_trans x))
  let dq_fn : Fin 4 → Eu → W0 := fun i x =>
    fderiv ℝ (fun z : Eu => (Change z).toLinearIsometry.toContinuousLinearMap) x (dir i) (v_agy (e_trans x)) +
      Change x (∑ k : Fin 4, (fderiv ℝ (fun z : Eu => e_trans z) x (dir i)).ofLp k • dv_agy k (e_trans x))
  let u : LW := hqMem.toLp q_fn
  let du : Fin 4 → LW := fun i => (hdqMem i).toLp (dq_fn i)
  -- Verify u =ᵐ[mW] get j (T0 f).
  have hv_ae_prod : (fun z : B × ℝ => v_agy (coord (z.2, sc z.1))) =ᵐ[μ.prod dt]
      fun z : B × ℝ => (θ z.2 * eta (sc z.1)) • Full j (T0 f) z := by
    have hIter : ∀ᵐ t ∂dt, ∀ᵐ p ∂μ,
        v_agy (coord (t, sc p)) = (θ t * eta (sc p)) • Full j (T0 f) (p, t) := by
      filter_upwards [hv_read, hFull (T0 f)] with t ht hFt
      filter_upwards [ht, hFt.1, hFt.2] with p hp hF0 hF1
      fin_cases j
      · change v_agy (coord (t, sc p)) = (θ t * eta (sc p)) • Full 0 (T0 f) (p, t)
        have h0 : v_agy (coord (t, sc p)) = (θ t * eta (sc p)) • (C (T0 f t)).fst p := hp
        exact h0.trans (congrArg ((θ t * eta (sc p)) • ·) hF0)
      · change v_agy (coord (t, sc p)) = (θ t * eta (sc p)) • Full 1 (T0 f) (p, t)
        have h1 : v_agy (coord (t, sc p)) = (θ t * eta (sc p)) • (C (T0 f t)).snd p := hp
        exact h1.trans (congrArg ((θ t * eta (sc p)) • ·) hF1)
    have hLeftAEM : AEMeasurable (fun z : ℝ × B => v_agy (coord (z.1, sc z.2))) (dt.prod μ) :=
      hv_mem.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving hQMP_coord
    have hFullSwapAEM : AEMeasurable (fun z : ℝ × B => Full j (T0 f) (z.2, z.1)) (dt.prod μ) :=
      (Lp.aestronglyMeasurable (Full j (T0 f))).aemeasurable.comp_quasiMeasurePreserving
        Measure.measurePreserving_swap.quasiMeasurePreserving
    have hRightAEM : AEMeasurable (fun z : ℝ × B => (θ z.1 * eta (sc z.2)) • Full j (T0 f) (z.2, z.1)) (dt.prod μ) := by
      have hScalar : Continuous (fun z : ℝ × B => θ z.1 * eta (sc z.2)) :=
        (hθSmooth.continuous.comp continuous_fst).mul
          (eta.continuous.comp ((affine.symm.continuous.comp
            (KnotHolonomy.Dots.Development.FixedConeBridge.nativeSpatialCoordinates_contMDiff Kb z₀).continuous).comp
            continuous_snd))
      exact hScalar.measurable.aemeasurable.smul hFullSwapAEM
    have hOnDtMu := ae_prod_of_ae_ae_aemeasurable hLeftAEM hRightAEM hIter
    exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp hOnDtMu
  have hv_ae_cyl : ∀ᵐ z : Cyl e ∂cylVol e,
      v_agy (coord (z.2.val, sc z.1)) = (θ z.2.val * eta (sc z.1)) • Local j (T0 f) (cyl e z) := by
    filter_upwards [hEmbQMP.ae_eq_comp hv_ae_prod, hLocal j (T0 f)] with z hz hloc
    exact hz.trans (congrArg ((θ z.2.val * eta (sc z.1)) • ·) hloc.symm)
  have hv_ae_phys : ∀ᵐ q : region e ∂physVol e,
      v_agy (coord (((cyl e).symm q).2.val, sc ((cyl e).symm q).1)) =
        (θ ((cyl e).symm q).2.val * eta (sc ((cyl e).symm q).1)) • Local j (T0 f) q := by
    have hSymmMP : MeasurePreserving (cyl e).symm (physVol e) (cylVol e) :=
      hCylMP.symm (cyl e).toMeasurableEquiv
    filter_upwards [hSymmMP.quasiMeasurePreserving.ae_eq_comp hv_ae_cyl] with q hq
    simpa only [Function.comp_apply, (cyl e).apply_symm_apply q] using hq
  have hu_ae : (fun x : Eu => u x) =ᵐ[mW] get j (T0 f) := by
    have hPull : ∀ᵐ x : Eu ∂muDensW,
        v_agy (coord (((cyl e).symm (toReg x)).2.val, sc ((cyl e).symm (toReg x)).1)) =
          (θ ((cyl e).symm (toReg x)).2.val * eta (sc ((cyl e).symm (toReg x)).1)) •
            Local j (T0 f) (toReg x) :=
      hToRegMP.quasiMeasurePreserving.ae (ae_restrict_of_ae hv_ae_phys)
    have hPullW := (Measure.absolutelyContinuous_of_le_smul hmW_le_muDensW).ae_le hPull
    filter_upwards [hqMem.coeFn_toLp, hPullW, ae_restrict_mem hW_open.measurableSet] with x hux hpx hxW
    have hxO : x ∈ O_end := hW_sub_Oend hxW
    have hToRegEq : toReg x = ⟨C0.symm x, hW_clos_reg x (subset_closure hxW)⟩ := hToReg_onW x hxW
    rw [hToRegEq] at hpx
    have hTheta1 : θ (((cyl e).symm ⟨C0.symm x, hW_clos_reg x (subset_closure hxW)⟩).2.val) = 1 := by
      apply hθOne
      rw [← ht_coord_eq x hxO, ht_readTime_eq x hxO]
      exact hW_clos_time x (subset_closure hxW)
    have hEta1 : eta (sc (((cyl e).symm ⟨C0.symm x, hW_clos_reg x (subset_closure hxW)⟩).1)) = 1 := by
      rw [← hb_coord_eq x hxO]
      exact hW_clos_eta x (subset_closure hxW)
    have hTransEq : e_trans x = coord (((cyl e).symm ⟨C0.symm x, hW_clos_reg x (subset_closure hxW)⟩).2.val,
        sc (((cyl e).symm ⟨C0.symm x, hW_clos_reg x (subset_closure hxW)⟩).1)) := by
      change coord ((fromEuToEnd x).2.val, sc (b_coord x)) = _
      rw [ht_coord_eq x hxO, hb_coord_eq x hxO]
    have hux' : u x = Change x (v_agy (e_trans x)) := hux
    have hGet : get j (T0 f) x = Change x (Local j (T0 f) ⟨C0.symm x, hW_clos_reg x (subset_closure hxW)⟩) :=
      dite_eq_left (hW_clos_reg x (subset_closure hxW))
    rw [hux', hGet, hTransEq, hpx, hTheta1, hEta1, mul_one, one_smul]
  -- Construct y : LW with y =ᵐ[mW] get j (Bop f).
  have hGetMemLp (s : L) : MemLp (get j s) 2 mW := by
    have hPullBase : MemLp (fun x => Local j s (toReg x)) 2 muDensW :=
      ((Lp.memLp (Local j s)).restrict D_W).comp_measurePreserving hToRegMP
    have hPullW : MemLp (fun x => Local j s (toReg x)) 2 mW :=
      hPullBase.of_measure_le_smul hloInvTop hmW_le_muDensW
    have hChAESM : AEStronglyMeasurable (fun x : Eu => (Change x).toLinearIsometry.toContinuousLinearMap) mW :=
      (hChangeSmooth.continuousOn.mono hW_sub_Oend).aestronglyMeasurable hW_open.measurableSet
    have hCompAESM : AEStronglyMeasurable (fun x => Change x (Local j s (toReg x))) mW :=
      (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (hChAESM.prodMk hPullW.aestronglyMeasurable)
    have hCompMem : MemLp (fun x => Change x (Local j s (toReg x))) 2 mW :=
      hPullW.mono hCompAESM (Eventually.of_forall fun x => ((Change x).norm_map _).le)
    have hAE : (fun x => Change x (Local j s (toReg x))) =ᵐ[mW] get j s := by
      filter_upwards [ae_restrict_mem hW_open.measurableSet] with x hxW
      have hGet : get j s x = Change x (Local j s ⟨C0.symm x, hW_clos_reg x (subset_closure hxW)⟩) :=
        dite_eq_left (hW_clos_reg x (subset_closure hxW))
      rw [hGet, hToReg_onW x hxW]
    exact (memLp_congr_ae hAE).mp hCompMem
  have hyMem : MemLp (get j (Bop f)) 2 mW := hGetMemLp (Bop f)
  let y : LW := hyMem.toLp (get j (Bop f))
  have hy_ae : (fun x : Eu => y x) =ᵐ[mW] get j (Bop f) := hyMem.coeFn_toLp
  refine ⟨u, y, du, hu_ae, hy_ae, ?_, ?_⟩
  -- Flat Green equation for all Test v.
  · intro v hv
    let w : Eu → W0 := fun x => (ρ x)⁻¹ • v x
    have hw : Test w :=
      compact_test_smul hW_open (hρSmoothW.inv fun x hx => (hρPosW x hx).ne') hv
    obtain ⟨c_w, hCwVal, hCwRead, hCwComp, hCwZero, hCwTime⟩ := hLiftCore w hw
    have hQopEq := hQopEqQflat w hw c_w hCwVal hCwRead hCwZero
    have hRhoW (x : Eu) (hx : x ∈ W) : ρ x • w x = v x := by
      dsimp only [w]
      rw [smul_smul, mul_inv_cancel₀ (hρPosW x hx).ne', one_smul]
    have hQflatEq : EqOn (Qflat (fun y => ρ y • w y)) (Qflat v) W := by
      intro x hx
      have hD1 (i : Fin 4) : D i (fun y => (lower i y).adjoint (ρ y • w y)) x =
          D i (fun y => (lower i y).adjoint (v y)) x :=
        derivative_eqOn hW_open (fun y hy => congrArg (lower i y).adjoint (hRhoW y hy)) i hx
      have hD2 (i j : Fin 4) :
          D j (D i (fun y => (mi (gram y)) i j • (ρ y • w y))) x =
          D j (D i (fun y => (mi (gram y)) i j • v y)) x :=
        derivative_eqOn hW_open
          (derivative_eqOn hW_open (fun y hy => congrArg ((mi (gram y)) i j • ·) (hRhoW y hy)) i) j hx
      change -(∑ j : Fin 4, ∑ i : Fin 4, D j (D i (fun y => (mi (gram y)) i j • (ρ y • w y))) x) -
          (∑ i : Fin 4, D i (fun y => (lower i y).adjoint (ρ y • w y)) x) + (zero x).adjoint (ρ x • w x) =
        -(∑ j : Fin 4, ∑ i : Fin 4, D j (D i (fun y => (mi (gram y)) i j • v y)) x) -
          (∑ i : Fin 4, D i (fun y => (lower i y).adjoint (v y)) x) + (zero x).adjoint (v x)
      rw [Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => hD2 i j)),
        Finset.sum_congr rfl (fun i _ => hD1 i), hRhoW x hx]
    have hQopToQflat (x : Eu) (hx : x ∈ W) :
        ρ x • (locWeight x • read0 (Δ (fun p => (φ p)⁻¹ • c_w.val.val p)) x) = Qflat v x :=
      (hQopEq hx).trans (hQflatEq hx)
    -- Apply B1279 real-color supported Green pairing on D_W.
    have hDW_sub (q : region e) (hq : q.val ∈ C0.symm '' tsupport w) : q ∈ D_W := by
      change q.val ∈ Pw
      rw [hPw_eq_img]
      obtain ⟨x, hx, hxq⟩ := hq
      exact ⟨x, hw.2.2 hx, hxq⟩
    obtain ⟨_hSuppG, _hUG, _hUstarG, hPairG⟩ :=
      hRealGreen (C0.symm '' tsupport w) hCwComp.isClosed lo hi h1lo hlohi.le c_w hCwZero hCwTime
    obtain ⟨hIntL, hIntR, hGreenEq⟩ := hPairG D_W hDW_open.measurableSet hDW_sub f j
    -- Push both sides from (physVol e).restrict D_W to muDensW via hToRegMP, then to mW.
    have hChangeIntegral (s : L) (g_phys : region e → Color) (g_chart : Eu → W0)
        (hInt : Integrable (fun q : region e => inner ℝ (Local j s q) (g_phys q)) (physVol e))
        (hMatch : ∀ x ∈ W, Change x (g_phys (toReg x)) = g_chart x) :
        (∫ q : region e, inner ℝ (Local j s q) (g_phys q) ∂((physVol e).restrict D_W)) =
          ∫ x : Eu, inner ℝ (get j s x) (ρ x • g_chart x) ∂mW := by
      have hAESM : AEStronglyMeasurable (fun q : region e => inner ℝ (Local j s q) (g_phys q))
          (Measure.map toReg muDensW) := by
        rw [hToRegMP.map_eq]
        exact hInt.aestronglyMeasurable.restrict
      calc
        (∫ q : region e, inner ℝ (Local j s q) (g_phys q) ∂((physVol e).restrict D_W))
            = ∫ q : region e, inner ℝ (Local j s q) (g_phys q) ∂(Measure.map toReg muDensW) := by
                rw [hToRegMP.map_eq]
        _ = ∫ x : Eu, inner ℝ (Local j s (toReg x)) (g_phys (toReg x)) ∂muDensW :=
              integral_map hToReg_meas.aemeasurable hAESM
        _ = ∫ x : Eu, ρ x * inner ℝ (Local j s (toReg x)) (g_phys (toReg x)) ∂mW :=
              hMuDensW_integral
        _ = ∫ x : Eu, inner ℝ (get j s x) (ρ x • g_chart x) ∂mW := by
              apply integral_congr_ae
              filter_upwards [ae_restrict_mem hW_open.measurableSet] with x hx
              have hGet : get j s x = Change x (Local j s ⟨C0.symm x, hW_clos_reg x (subset_closure hx)⟩) :=
                dite_eq_left (hW_clos_reg x (subset_closure hx))
              rw [← (Change x).inner_map_map, hMatch x hx, real_inner_smul_right, hGet, hToReg_onW x hx]
    have hRead0Smul' (r_fn : P → ℝ) (T_ten : Tensor) (x : Eu) :
        read0 (fun p => r_fn p • T_ten p) x = r_fn (C0.symm x) • read0 T_ten x := by
      rw [AdjointTensorChartReadout.localReadout_full_value]
      apply PiLp.ext
      intro k
      change ⟪(trivializationAt ad0 adjFib a).continuousLinearMapAt ℝ (C0.symm x)
        (r_fn (C0.symm x) • T_ten (C0.symm x) _), bF k.2⟫_ℝ =
        r_fn (C0.symm x) * ⟪(trivializationAt ad0 adjFib a).continuousLinearMapAt ℝ (C0.symm x)
          (T_ten (C0.symm x) _), bF k.2⟫_ℝ
      rw [map_smul, real_inner_smul_left]
    have hL_side := hChangeIntegral (Bop f)
      (fun q : region e => read q.val (c_w.val.val q.val 0)) w hIntL
      (fun x hx => by
        rw [hToReg_onW x hx]
        exact (hChangeRead x (hW_sub_Oend hx) c_w.val.val).trans (hCwRead (hW_sub_U hx)))
    let Nast_w : Tensor := fun p => φ p • Δ (fun q => (φ q)⁻¹ • c_w.val.val q) p
    have hR_side := hChangeIntegral (T0 f)
      (fun q : region e => read q.val (φ q.val • Δ (fun p : P => (φ p)⁻¹ • c_w.val.val p) q.val 0))
      (fun x => locWeight x • read0 (Δ (fun p => (φ p)⁻¹ • c_w.val.val p)) x) hIntR
      (fun x hx => by
        rw [hToReg_onW x hx]
        change Change x (read (C0.symm x) (Nast_w (C0.symm x) 0)) = _
        exact (hChangeRead x (hW_sub_Oend hx) Nast_w).trans (hRead0Smul' φ _ x))
    calc
      (∫ x : Eu, inner ℝ (u x) (Qflat v x) ∂mW)
          = ∫ x : Eu, inner ℝ (get j (T0 f) x)
              (ρ x • (locWeight x • read0 (Δ (fun p => (φ p)⁻¹ • c_w.val.val p)) x)) ∂mW := by
            apply integral_congr_ae
            filter_upwards [hu_ae, ae_restrict_mem hW_open.measurableSet] with x hux hx
            rw [hux, hQopToQflat x hx]
      _ = ∫ q : region e, inner ℝ (Local j (T0 f) q)
            (read q.val (φ q.val • Δ (fun p : P => (φ p)⁻¹ • c_w.val.val p) q.val 0))
            ∂((physVol e).restrict D_W) := hR_side.symm
      _ = ∫ q : region e, inner ℝ (Local j (Bop f) q)
            (read q.val (c_w.val.val q.val 0)) ∂((physVol e).restrict D_W) := hGreenEq.symm
      _ = ∫ x : Eu, inner ℝ (get j (Bop f) x) (ρ x • w x) ∂mW := hL_side
      _ = ∫ x : Eu, inner ℝ (y x) (v x) ∂mW := by
            apply integral_congr_ae
            filter_upwards [hy_ae, ae_restrict_mem hW_open.measurableSet] with x hyx hx
            rw [hyx, hRhoW x hx]
  -- Weak first derivatives from B1284.
  · intro i v hv
    have hL : (∫ x : Eu, inner ℝ (du i x) (v x) ∂mW) =
        ∫ x : Eu, inner ℝ (dq_fn i x) (v x) ∂mW := by
      apply integral_congr_ae
      filter_upwards [(hdqMem i).coeFn_toLp] with x hx
      have hx' : du i x = dq_fn i x := hx
      rw [hx']
    have hR : (∫ x : Eu, inner ℝ (u x) (D i v x) ∂mW) =
        ∫ x : Eu, inner ℝ (q_fn x) (D i v x) ∂mW := by
      apply integral_congr_ae
      filter_upwards [hqMem.coeFn_toLp] with x hx
      have hx' : u x = q_fn x := hx
      rw [hx']
    rw [hL, hR]
    exact (hqWeak i v hv).2.2

end KnotHolonomy.ProofExecution20261113.OriginalASDActualExteriorEndGreenAndFirstJetsEnterTheirOrdinaryChart
