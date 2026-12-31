import KnotHolonomy.ProofExecution20261113.OriginalASDLocalizedEquivariantHighSolutionReturnsItsActualNativePatch
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceWeakPairMovesToTheSameEndChart
import KnotHolonomy.ProofExecution20261113.OriginalASDAxisEndReferenceDifferenceAndNativeReturn

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

open scoped InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalASDAxisNativePatchKeepsTheSameLowReadAndAllItsOrderedSupport

universe u


open private exists_constant_val_model_vector from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceWeakPairMovesToTheSameEndChart

open private isometry_measurePreserving_ball from
  KnotHolonomy.ProofExecution20261113.OriginalASDLocalizedEquivariantHighSolutionReturnsItsActualNativePatch

private abbrev V4 := Model 4
private abbrev NativeValue :=
  CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
private theorem exists_same_native_scalar
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (z : ASDGeometry.Complement G → NativeValue),
      ∃ T : ASDAdjoint.CovariantTensor E 0, ∀ q,
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 0)
          ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (T q) = z q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g z
  let model (q : ASDGeometry.Complement G) := (exists_constant_val_model_vector E J g (z q)).choose
  let T : ASDAdjoint.CovariantTensor E 0 := fun q =>
    ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace (𝓡 4) q)
      ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).symmL ℝ q (model q))
  exact ⟨T, fun q => (exists_constant_val_model_vector E J g (z q)).choose_spec q⟩

/-- On the off-axis source the deck map leaves the physical point fixed and acts
on the actual fiber coordinate by the original chart isotropy. -/
private theorem same_scalar_cover_read_under_deck
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G)
    {ν : ℕ} {omega : ℝ} (C : ASDAdjoint.OrbifoldChart E ν omega)
    (T : ASDAdjoint.CovariantTensor E 0) (j : ℤ)
    (L : V4 → V4) (M : ASDAdjoint.AdjointModel → ASDAdjoint.AdjointModel)
    (hL : ∀ x, L x = ASDAdjoint.deckCoordinates ν j x)
    (hM : ∀ v, M v = C.isotropy j v) :
    let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
    let read (z : Off) := C.fiberIsometry z (T (ASDAdjoint.coverPoint ν C.chart z) 0);
    ∃ hOff : MapsTo L Off Off, ∀ z : Off, read ⟨L z.val, hOff z.property⟩ = M (read z) := by
  intro Off read
  have hOff : MapsTo L Off Off := by
    intro x hx
    change L x ∈ ASDGeometry.uniformizingSource G ν C.chart ∧
      ASDGeometry.uniformizingMap G ν C.chart (L x) ∉ range (Completion.surfaceMap disk)
    rw [hL, C.deck_base j x hx.1]
    exact ⟨C.deck_source j x hx.1, hx.2⟩
  refine ⟨hOff, ?_⟩
  intro z
  let w : Off := ⟨L z.val, hOff z.property⟩
  have hb : ASDAdjoint.coverPoint ν C.chart w = ASDAdjoint.coverPoint ν C.chart z :=
    Subtype.ext ((congrArg (ASDGeometry.uniformizingMap G ν C.chart) (hL z.val)).trans
      (C.deck_base j z.val z.property.1))
  have hTransport := original_native_tensor_base_transport E 0 T hb 0 0
    (fun i => Fin.elim0 i)
  change C.fiberIsometry w (T (ASDAdjoint.coverPoint ν C.chart w) 0) = M (read z)
  rw [hTransport, hM]
  exact C.deck_fibers j z w (hL z.val) hb _

private def extend_punctured_read
    {A : Type*} [Zero A] (Off : Set V4) (g : Off → A) (x : V4) : A := by
  classical
  exact if hx : x ∈ Off then g ⟨x, hx⟩ else 0

/-- Off-axis readout under the punctured density determines the same almost
everywhere readout in the flat ball. -/
private theorem punctured_read_extends_ae
    {A : Type*} [Zero A] (Off : Set V4) (hOff : MeasurableSet Off)
    (x₀ : V4) (R : ℝ) (ρ : V4 → ℝ) (hρ : Measurable ρ) (hPos : ∀ x, 0 < ρ x) :
    let W := Metric.ball x₀ R;
    let vol := (volume : Measure V4);
    let flat := vol.restrict W;
    let inc := (Subtype.val : Off → V4);
    let punctured := ((vol.comap inc).withDensity (fun z => ENNReal.ofReal (ρ z.val))).restrict
      (inc ⁻¹' W);
    ∀ (f : V4 → A) (g : Off → A),
      (∀ᵐ x ∂flat, x ∈ Off) →
      (fun z : Off => f z.val) =ᵐ[punctured] g →
      f =ᵐ[flat] extend_punctured_read Off g := by
  classical
  intro W vol flat inc punctured f g hFull hRead
  have hInc : MeasurableEmbedding inc := MeasurableEmbedding.subtype_coe hOff
  have hW : MeasurableSet W := Metric.isOpen_ball.measurableSet
  have hMeasure : punctured = (flat.comap inc).withDensity (fun z => ENNReal.ofReal (ρ z.val)) := by
    dsimp only [punctured, flat]
    rw [restrict_withDensity (hInc.measurable hW), hInc.comap_restrict]
  have hAC : flat.comap inc ≪ punctured := by
    rw [hMeasure]
    apply withDensity_absolutelyContinuous'
      ((hρ.comp hInc.measurable).ennreal_ofReal.aemeasurable)
    exact Eventually.of_forall fun x => (ENNReal.ofReal_pos.mpr (hPos x.val)).ne'
  have hMap : (flat.comap inc).map inc = flat := by
    rw [hInc.map_comap, Subtype.range_coe, Measure.restrict_eq_self_of_ae_mem hFull]
  rw [← hMap]
  apply hInc.ae_map_iff.mpr
  filter_upwards [hAC.ae_eq hRead] with z hz
  change f z.val = extend_punctured_read Off g z.val
  simpa only [extend_punctured_read, dite_eq_left z.property] using hz

set_option linter.unusedVariables false in
private theorem native_equivariance_from_punctured_scalar
    {A : Type*} [Zero A] (Off : Set V4) (hOff : MeasurableSet Off)
    (x₀ : V4) (R : ℝ) (ρ : V4 → ℝ) (hρ : Measurable ρ) (hPos : ∀ x, 0 < ρ x)
    (L : V4 ≃ₗᵢ[ℝ] V4) (M : A → A) (hFix : L x₀ = x₀)
    (hMap : MapsTo L Off Off) :
    let W := Metric.ball x₀ R;
    let vol := (volume : Measure V4);
    let flat := vol.restrict W;
    let phys := flat.withDensity (fun x => ENNReal.ofReal (ρ x));
    let inc := (Subtype.val : Off → V4);
    let punctured := ((vol.comap inc).withDensity (fun z => ENNReal.ofReal (ρ z.val))).restrict
      (inc ⁻¹' W);
    ∀ (f : V4 → A) (g : Off → A),
      (∀ᵐ x ∂flat, x ∈ Off) →
      (fun z : Off => f z.val) =ᵐ[punctured] g →
      (∀ z : Off, g ⟨L z.val, hMap z.property⟩ = M (g z)) →
      (fun x => M (f (L.symm x))) =ᵐ[phys] f := by
  classical
  intro W vol flat phys inc punctured f g hFull hRead hDeck
  let gFull := extend_punctured_read Off g
  have hEq : f =ᵐ[flat] gFull :=
    punctured_read_extends_ae Off hOff x₀ R ρ hρ hPos f g hFull hRead
  have hMP : MeasurePreserving L flat flat := isometry_measurePreserving_ball x₀ R L hFix
  have hForward : (fun x => f (L x)) =ᵐ[flat] (fun x => M (f x)) := by
    filter_upwards [hFull, hEq, hMP.quasiMeasurePreserving.ae_eq_comp hEq] with x hx h1 h2
    change f (L x) = gFull (L x) at h2
    rw [h2, h1]
    simpa only [gFull, extend_punctured_read, dite_eq_left hx, dite_eq_left (hMap hx)] using
      hDeck ⟨x, hx⟩
  have hInvFix : L.symm x₀ = x₀ := by
    have h := congrArg L.symm hFix
    simpa only [LinearIsometryEquiv.symm_apply_apply] using h.symm
  have hInvMP : MeasurePreserving L.symm flat flat :=
    isometry_measurePreserving_ball x₀ R L.symm hInvFix
  have hPhys : phys ≪ flat := withDensity_absolutelyContinuous _ _
  apply hPhys.ae_eq
  filter_upwards [hInvMP.quasiMeasurePreserving.ae_eq_comp hForward] with x hx
  change f (L (L.symm x)) = M (f (L.symm x)) at hx
  rw [L.apply_symm_apply] at hx
  exact hx.symm

private theorem ordered_energy_of_norm_bound
    (k : ℕ) (v : (j : Fin (k + 1)) → (Fin j.val → Fin 4) → ℝ)
    (C t : ℝ) (ht : 0 ≤ t)
    (hBound : t ≤ C * ∑ j : Fin (k + 1), ∑ a : Fin j.val → Fin 4, v j a) :
    t ^ 2 ≤ (C ^ 2 * (Fintype.card (Σ j : Fin (k + 1), Fin j.val → Fin 4) : ℝ)) *
      ∑ j : Fin (k + 1), ∑ a : Fin j.val → Fin 4, (v j a) ^ 2 := by
  let Slot := Σ j : Fin (k + 1), Fin j.val → Fin 4
  let w (slot : Slot) := v slot.1 slot.2
  have hSum : (∑ slot : Slot, w slot) = ∑ j : Fin (k + 1), ∑ a : Fin j.val → Fin 4, v j a :=
    Fintype.sum_sigma w
  have hSqSum : (∑ slot : Slot, w slot ^ 2) =
      ∑ j : Fin (k + 1), ∑ a : Fin j.val → Fin 4, (v j a) ^ 2 :=
    Fintype.sum_sigma (fun slot => w slot ^ 2)
  have hCS : (∑ slot : Slot, w slot) ^ 2 ≤ (Fintype.card Slot : ℝ) * ∑ slot : Slot, w slot ^ 2 := by
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Slot => (1 : ℝ)) w
  rw [hSum, hSqSum] at hCS
  calc
    t ^ 2 ≤ (C * ∑ j : Fin (k + 1), ∑ a : Fin j.val → Fin 4, v j a) ^ 2 :=
      pow_le_pow_left₀ ht hBound 2
    _ = C ^ 2 * (∑ j : Fin (k + 1), ∑ a : Fin j.val → Fin 4, v j a) ^ 2 := mul_pow _ _ _
    _ ≤ (C ^ 2 * (Fintype.card Slot : ℝ)) *
        ∑ j : Fin (k + 1), ∑ a : Fin j.val → Fin 4, (v j a) ^ 2 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hCS (sq_nonneg C)

private theorem ordered_energy_of_slot_bound
    (k : ℕ) (v : (j : Fin (k + 1)) → (Fin j.val → Fin 4) → ℝ)
    (E : ℝ) (h : ∀ j a, (v j a) ^ 2 ≤ E) :
    (∑ j : Fin (k + 1), ∑ a : Fin j.val → Fin 4, (v j a) ^ 2) ≤
      (Fintype.card (Σ j : Fin (k + 1), Fin j.val → Fin 4) : ℝ) * E := by
  let Slot := Σ j : Fin (k + 1), Fin j.val → Fin 4
  rw [← Fintype.sum_sigma (fun slot : Slot => (v slot.1 slot.2) ^ 2)]
  calc
    _ ≤ ∑ _ : Slot, E := Finset.sum_le_sum fun slot _ => h slot.1 slot.2
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
theorem the_actual_axis_read_returns_its_cutoff_native_window_and_all_slot_energy :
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
  let b := ASDDomains.coefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  let μ := S.measure;
  0 < ν →
  S.GeometryConditions →
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let phi := ASDGeometry.uniformizingMap G ν C.chart;
    let V := Model 4;
    let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
    let pc := fun z : Off => ASDAdjoint.coverPoint ν C.chart z;
    let nF := Module.finrank ℝ ad;
    let F := EuclideanSpace ℝ (Fin nF);
    let e : ad ≃ₗᵢ[ℝ] F := (stdOrthonormalBasis ℝ ad).repr;
    let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let δ := fun (i : Fin 4) (v : V → F) x => fderiv ℝ v x (dir i);
    let vol := (volume : Measure V);
    let box : Set V := {x | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
    let ρ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s);
    let Tensor := ASDAdjoint.CovariantTensor E 0;
    let native0 := fun (T : Tensor) (q : P) =>
      CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b (T q);
    ∀ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) × (ad ≃ₗᵢ[ℝ] ad))) [Fintype Gamma],
      let act := fun (h : Gamma) (f : V → ad) (x : V) => h.val.2 (f (h.val.1.symm x));
      let isDeck := fun (h : Gamma) (j : ℤ) =>
        (∀ x : V, h.val.1 x = ASDAdjoint.deckCoordinates ν j x) ∧
        (∀ v : ad, h.val.2 v = C.isotropy j v);
      (∀ h : Gamma, ∃ j : ℤ, isDeck h j) → (∀ j : ℤ, ∃ h : Gamma, isDeck h j) →
      ∀ (q₀ : P) (k : ℕ) (x₀ : V) (R r : ℝ), 0 < r → r < R →
        (∀ h : Gamma, h.val.1 x₀ = x₀) →
        let ec := originalComplementAdaptedChart G C.chart q₀;
        Metric.closedBall x₀ R ⊆ U → Metric.closedBall (0 : V) R ⊆ box →
        (∀ z : Off, z.val ∈ Metric.closedBall x₀ R → pc z ∈ ec.target) →
        let W := Metric.ball x₀ R;
        let Q := Metric.closedBall x₀ r;
        let Phys := {q : P | q.val ∈ phi '' Q};
        Phys ⊆ ec.target → (∀ z : Off, pc z ∈ Phys ↔ z.val ∈ Q) →
        let flat := vol.restrict W;
        let phys := flat.withDensity (fun x => ENNReal.ofReal (ρ x));
        let mZ := ((vol.comap (Subtype.val : Off → V)).withDensity
          (fun z => ENNReal.ofReal (ρ z.val))).restrict ((Subtype.val : Off → V) ⁻¹' W);
        let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 k;
        let Jet := ASDDomains.JetSpace μ 0 k;
        let Native := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
        let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 k;
        ∀ (β : P → ℝ) (χ : V → ℝ),
          Measurable β → (∀ q, 0 ≤ β q ∧ β q ≤ 1) → (∀ q ∉ Phys, β q = 0) →
          ContDiff ℝ ∞ χ → tsupport χ ⊆ Q →
          (∀ h : Gamma, ∀ x : V, χ (h.val.1 x) = χ x) →
          (∀ z : Off, χ z.val = β (pc z)) →
          ∀ (X : Submodule ℝ Jet), (X : Set Jet) = Native →
            ∀ strip : Set P, MeasurableSet strip → Phys ⊆ strip →
            let Z := CovariantSobolev.JetValue (n := 4)
              (r := ASDDomains.coefficientDimension) 0 0;
            ∃ (Dsum Dslot : ℝ), 0 < Dsum ∧ 0 < Dslot ∧
              ∀ (x0 : Lp Z 2 μ) (G₀ : Lp Z 2 μ →L[ℝ] Lp ad 2 phys),
                let u := G₀ x0;
                (∀ T : Tensor, (native0 T) =ᵐ[μ] (fun q : P => x0 q) →
                  (fun z : Off => u z.val) =ᵐ[mZ] (fun z => C.fiberIsometry z (T (pc z) 0))) →
                ∀ jets : List (Fin 4) → Lp F 2 flat,
                  ((fun x : V => jets [] x) =ᵐ[flat] (fun x => e (u x))) →
                  (∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
                    ∀ v : V → F, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ W →
                      (∫ x : V, inner ℝ (jets (i :: word) x) (v x) ∂flat) =
                        -(∫ x : V, inner ℝ (jets word x) (δ i v x) ∂flat)) →
                  ∃ (T : Tensor) (x : X) (core : ℕ → Core),
                    (∀ q : P, native0 T q = x0 q) ∧ MemLp (native0 T) 2 μ ∧
                    (∀ h : Gamma, act h (fun x : V => u x) =ᵐ[phys] (fun x : V => u x)) ∧
                    ((fun z : Off => u z.val) =ᵐ[mZ] (fun z => C.fiberIsometry z (T (pc z) 0))) ∧
                    Tendsto (fun j => coreJet (core j)) atTop (𝓝 x.val) ∧
                    (∀ j : Fin (k+1), ∀ᵐ q ∂μ, q ∉ Phys → x.val.ofLp j q = 0) ∧
                    (∀ j : Fin (k+1), ∀ᵐ q ∂μ, q ∉ strip → x.val.ofLp j q = 0) ∧
                    ((fun q : P => x.val.ofLp 0 q) =ᵐ[μ] (fun q => β q • x0 q)) ∧
                    (‖x‖ ^ 2 ≤ Dsum * ∑ j : Fin (k+1), ∑ a : Fin j.val → Fin 4,
                      ‖jets (List.ofFn a)‖ ^ 2) ∧
                    (∀ E : ℝ, 0 ≤ E → (∀ word, word.length ≤ k → ‖jets word‖ ^ 2 ≤ E) →
                      ‖x‖ ^ 2 ≤ Dslot * E)
 := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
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
  intro E J g Aref Dref b ad μ hν hGeom Adj Tan AdjMap TanMap hAdj hTan s
    C U phi V Off pc nF F e dir δ vol box ρ Tensor native0
    Gamma iGamma act isDeck hFromDeck hToDeck q₀ k x₀ R r hr hrR hx₀Fix
    ec hClosedU hClosedBox hEc W Q Phys hPhysEc hPhysOff flat phys mZ
    Core Jet Native coreJet β χ hβMeas hβ01 hβZero hχSmooth hχSupp hχDeck hχOff X hX
    strip _hStrip hPhysStrip Z
  letI : Fintype Gamma := iGamma
  have hRet :=
    OriginalASDLocalizedEquivariantHighSolutionReturnsItsActualNativePatch.the_same_compact_equivariant_scalar_solution_returns_its_actual_native_higher_patch
      S hν hGeom hAdj hTan s Gamma hFromDeck hToDeck q₀ k x₀ R r hr hrR hx₀Fix
      hClosedU hClosedBox hEc hPhysEc hPhysOff β χ hβMeas hβ01 hβZero hχSmooth hχSupp
      hχDeck hχOff X hX
  obtain ⟨D, hD, hReturn⟩ := hRet
  let Slot := Σ j : Fin (k + 1), Fin j.val → Fin 4
  let N : ℝ := Fintype.card Slot
  have hN : 0 < N := by
    haveI : Nonempty Slot := ⟨⟨0, fun _ => 0⟩⟩
    change 0 < (Fintype.card Slot : ℝ)
    exact_mod_cast Fintype.card_pos (α := Slot)
  let Dsum := D ^ 2 * N
  let Dslot := Dsum * N
  have hDsum : 0 < Dsum := mul_pos (pow_pos hD 2) hN
  have hDslot : 0 < Dslot := mul_pos hDsum hN
  have hDensity :=
    OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure.the_same_original_cone_density_controls_full_cover_and_punctured_tests
      ν hν (S.metricData.surfaceMetrics s)
  have hρMeas : Measurable ρ := hDensity.1.continuous.measurable
  have hρPos : ∀ x, 0 < ρ x := hDensity.2.1
  have hOffMeas : MeasurableSet Off := (original_off_axis_source_isOpen G ν C.chart).measurableSet
  have hOffAE : ∀ᵐ z ∂flat, z ∈ Off := by
    have hBall : ∀ᵐ z ∂flat, z ∈ W := ae_restrict_mem Metric.isOpen_ball.measurableSet
    have hAxis : ∀ᵐ z ∂flat, ASDGeometry.normalProjection z ≠ 0 :=
      ae_mono Measure.restrict_le_self original_normal_axis_ae_nonzero
    filter_upwards [hBall, hAxis] with z hz hn
    change z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart
    rw [original_off_axis_source_eq]
    exact ⟨hClosedU (Metric.ball_subset_closedBall hz), hn⟩
  refine ⟨Dsum, Dslot, hDsum, hDslot, ?_⟩
  intro x0 G₀ u hGRead jets hJets0 hJetsWeak
  obtain ⟨T, hNative⟩ := exists_same_native_scalar E J g (fun q : P => x0 q)
  have hT : ∀ q : P, native0 T q = x0 q := hNative
  have hTMem : MemLp (native0 T) 2 μ := by
    rw [funext hT]
    exact Lp.memLp x0
  have hCoverRead : (fun z : Off => u z.val) =ᵐ[mZ]
      (fun z => C.fiberIsometry z (T (pc z) 0)) :=
    hGRead T (Eventually.of_forall hT)
  have hEquiv : ∀ h : Gamma, act h (fun x : V => u x) =ᵐ[phys] (fun x : V => u x) := by
    intro h
    obtain ⟨j, hJ⟩ := hFromDeck h
    obtain ⟨hOff, hDeck⟩ :=
      same_scalar_cover_read_under_deck E C T j h.val.1 h.val.2 hJ.1 hJ.2
    exact native_equivariance_from_punctured_scalar Off hOffMeas x₀ R ρ hρMeas hρPos
      h.val.1 h.val.2 (hx₀Fix h) hOff (fun x => u x)
      (fun z => C.fiberIsometry z (T (pc z) 0)) hOffAE hCoverRead hDeck
  obtain ⟨x, core, hCore, hNorm, hSupport, hZero⟩ :=
    hReturn u T hEquiv hTMem hCoverRead jets hJets0 hJetsWeak
  have hOnStrip : ∀ j : Fin (k+1), ∀ᵐ q ∂μ, q ∉ strip → x.val.ofLp j q = 0 := by
    intro j
    filter_upwards [hSupport j] with q hq hOutside
    exact hq (fun hInside => hOutside (hPhysStrip hInside))
  have hSameZero :
      (fun q : P => x.val.ofLp 0 q) =ᵐ[μ] (fun q => β q • x0 q) := by
    filter_upwards [hZero] with q hq
    have hSmul : native0 (fun p => β p • T p) q = β q • native0 T q :=
      (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b).map_smul (β q) (T q)
    exact hq.trans (hSmul.trans (congrArg (fun z => β q • z) (hT q)))
  have hEnergy : ‖x‖ ^ 2 ≤ Dsum * ∑ j : Fin (k+1), ∑ a : Fin j.val → Fin 4,
      ‖jets (List.ofFn a)‖ ^ 2 :=
    ordered_energy_of_norm_bound k (fun _ a => ‖jets (List.ofFn a)‖) D ‖x‖ (norm_nonneg _) hNorm
  refine ⟨T, x, core, hT, hTMem, hEquiv, hCoverRead, hCore, hSupport, hOnStrip, hSameZero, hEnergy, ?_⟩
  intro bound _hBound hSlot
  have hTotal :
      (∑ j : Fin (k+1), ∑ a : Fin j.val → Fin 4, ‖jets (List.ofFn a)‖ ^ 2) ≤ N * bound :=
    ordered_energy_of_slot_bound k (fun _ a => ‖jets (List.ofFn a)‖) bound
      (fun j a => hSlot (List.ofFn a) (by simpa using Nat.lt_succ_iff.mp j.isLt))
  exact hEnergy.trans ((mul_le_mul_of_nonneg_left hTotal hDsum.le).trans_eq (mul_assoc _ _ _).symm)

end KnotHolonomy.ProofExecution20261113.OriginalASDAxisNativePatchKeepsTheSameLowReadAndAllItsOrderedSupport

