import KnotHolonomy.ProofExecution20261113.OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalASDActualUniformizingCokernelChartHasItsMeasureAndDeckInputs
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredCoverCokernelHasItsPhysicalSmoothLocalLift
import KnotHolonomy.ProofExecution20261113.OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceInhomogeneousWeakEquationEntersEveryActualFullAxisCover
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFoundation
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFullAxisSobolev
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientScalarFirstOrder
import KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder
import KnotHolonomy.ProofExecution20261113.OriginalASDBothActualEndsHaveInfiniteVolumeTails

noncomputable section
open Filter Set Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.ProofContracts20261013.ModuliFourGeometry Bundle KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm MeasureTheory Function KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped ContDiff Manifold _root_.Topology BigOperators Matrix.Norms.Elementwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 560000
set_option maxHeartbeats 26000000
open scoped InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open private inner_integrable_from_two_native_l2 from KnotHolonomy.ProofExecution20261113.OriginalASDReferenceInhomogeneousWeakEquationEntersEveryActualFullAxisCover

namespace KnotHolonomy.ProofExecution20261113.OriginalShiftedReferenceResidualHasItsActualSmoothAxisLift

universe u

theorem the_same_shifted_reference_residual_has_an_actual_smooth_local_lift_at_every_axis_point :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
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
  let μ := S.measure;
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let T := ASDAdjoint.CovariantTensor E 0;
  let coef := fun (v : T) (q : P) =>
    (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b (v q) : Z);
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
  let Native := fun k => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
  let Jet := fun k => ASDDomains.JetSpace μ 0 k;
  ∀ Y : Submodule ℝ (Jet 0), (Y : Set (Jet 0)) = Native 0 →
  let zeroY := fun (y : Y) => y.val.ofLp 0;
  let M := Completion.Ambient disk;
  let Δ₀ := scalarNativeDeltaCore E J g Aref Dref;
  let resolvent := fun (W : T) (p : P) => coef (Δ₀ W + W) p;
  let test := fun (z : Y) (W : T) (p : P) => inner ℝ (zeroY z p) (resolvent W p);
  ∀ v : Y,
    (∀ (a : Core) (Kc : Set M), IsCompact Kc → (∀ p : P, p.val ∉ Kc → a.val.val p = 0) →
      (∫ p : P, test v a.val.val p ∂μ) = 0) →
    ∃ v₀ : T, (∀ p, coef v₀ p = zeroY v p) ∧
    ∀ s : Completion.Surface disk,
      let C := S.atlas.charts s;
      let U := ASDGeometry.uniformizingSource G ν C.chart;
      let V := Model 4;
      let Z := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
      let pc := fun z : Z => ASDAdjoint.coverPoint ν C.chart z;
      let ρ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s);
      let vol := (volume : Measure V);
      let mZ := (vol.comap (Subtype.val : Z → V)).withDensity
        (fun z => ENNReal.ofReal (ρ z.val));
      let raw := ASDAdjoint.localLift E C (fun p => v₀ p 0);
      Measure.IsOpenPosMeasure mZ ∧ Measure.QuasiMeasurePreserving pc mZ μ ∧
      (∀ x ∈ U, ∃ (W : Set V) (lift : V → ad),
        IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ ContDiffOn ℝ ∞ lift W ∧
        lift =ᵐ[vol.restrict W] raw) ∧
      (∀ k : ℤ,
        MapsTo (ASDAdjoint.deckCoordinates ν k) U U ∧
        MeasurePreserving (ASDAdjoint.deckCoordinates ν k) (vol.restrict U) (vol.restrict U) ∧
        (fun x : V => raw (ASDAdjoint.deckCoordinates ν k x)) =ᵐ[vol.restrict U]
          (fun x => C.isotropy k (raw x)))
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
  intro E J g Aref Dref b ad hGeom Adj Tan AdjMap TanMap hAdj hTan μ Coeff
    Tensor coef Core Native Jet Y hY zeroY M Δref resolvent test y hTest
  obtain ⟨region,readTime,_,_,_,hopen,hread,_,hTimeM,hTime,_⟩ :=
    OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder.the_original_two_open_ends_supply_the_literal_region_time_origins_and_product_measure
      S hGeom
  obtain ⟨_,hTail⟩ :=
    OriginalASDBothActualEndsHaveInfiniteVolumeTails.each_same_original_physical_end_tail_has_infinite_volume
      S hGeom region readTime hopen hread hTime (fun e => (hTimeM e).2)
  have hBody : {q : P | q ∈ region true ∧ 3 ≤ readTime true q}.Nonempty := by
    by_contra h
    have he := (hTail true 3).2
    rw [Set.not_nonempty_iff_eq_empty.mp h,measure_empty] at he
    exact ENNReal.zero_ne_top he
  obtain ⟨a₀,_⟩ := hBody
  let basis := ASDDomains.coefficientBasis
  let modelIso := originalModelCFCCoefficientEquiv ASDDomains.coefficientDimension basis
  let fIso (p : P) := CFCMetricReadout.originalFiberIsometry (V := Adj) ad p basis
  have hOnto (p : P) : Function.Surjective (fIso p) := by
    intro v
    let fib := CovariantSobolev.fiberCoordinates ad (V := Adj) p
    let a := fib.symm (modelIso.symm v)
    refine ⟨a,?_⟩
    change CFCMetricReadout.originalFiberIsometry ad p basis a = v
    rw [original_actual_native_CFC_fiber_coefficients_equal_fixed_model_CFC E J
      ASDDomains.coefficientDimension basis p a]
    change modelIso (fib (fib.symm (modelIso.symm v))) = v
    rw [fib.apply_symm_apply,modelIso.apply_symm_apply]
  let rep (p : P) := LinearIsometryEquiv.ofSurjective (fIso p) (hOnto p)
  let read (v : Y) (p : P) :=
    ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => Tan p)
      ((rep p).symm (WithLp.toLp 2 (fun i => zeroY v p (Fin.elim0,i))))
  have hCFC (v : Y) (p : P) : coef (read v) p = zeroY v p := by
    apply PiLp.ext
    rintro ⟨idx,j⟩
    change ((rep p) ((rep p).symm (WithLp.toLp 2
      (fun i => zeroY v p (Fin.elim0,i))))) j = zeroY v p (idx,j)
    rw [LinearIsometryEquiv.apply_symm_apply]
    have hempty : idx = Fin.elim0 := Subsingleton.elim _ _
    subst idx
    rfl
  have hNeg : ∀ᵐ q ∂μ, zeroY (-y) q = -(zeroY y q) := by
    change ∀ᵐ q ∂μ, (-(zeroY y)) q = -(zeroY y q)
    exact Lp.coeFn_neg _
  have hNegRead : ∀ᵐ q ∂μ, read (-y) q 0 = -(read y q 0) := by
    filter_upwards [hNeg] with q hq
    apply (fIso q).injective
    rw [map_neg]
    apply PiLp.ext
    intro i
    have hi := congrArg (fun z : Coeff => z (Fin.elim0,i))
      ((hCFC (-y) q).trans (hq.trans (congrArg Neg.neg (hCFC y q).symm)))
    exact hi
  let jet (v : Tensor) (j : ℕ) :=
    CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) v j
  have hZ (v : Tensor) (q : P) : jet v 0 q = coef v q := by
    change CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) v 0 q = _
    rw [original_zero_weighted_jet_eq_weighted_tensor E J g Aref Dref v]
    apply PiLp.ext
    intro idx
    exact one_mul _
  let tr := scalarSecondJetTrace ASDDomains.coefficientDimension
  have hDelta (a : Core) : MemLp (coef (Δref a.val.val)) 2 μ := by
    have h2 : MemLp (jet a.val.val 2) 2 μ := a.val.property.2 (2 : Fin 3)
    let j₂ := h2.toLp _
    refine (memLp_congr_ae ?_).mp (Lp.memLp (tr.compLpL 2 μ j₂))
    filter_upwards [tr.coeFn_compLpL j₂,h2.coeFn_toLp] with q hq hq'
    have h₂ : j₂ q = jet a.val.val 2 q := hq'
    rw [hq]
    change tr (j₂ q) = coef (Δref a.val.val) q
    rw [h₂,← hZ]
    change scalarSecondJetTrace ASDDomains.coefficientDimension
      (CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) a.val.val 2 q) =
      CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) (Δref a.val.val) 0 q
    rw [original_zero_weighted_jet_eq_weighted_tensor]
    exact original_scalar_delta_core_trace_readout E J g Aref Dref a.val.val a.val.property.1 q
  have hGreen (a : Core) (ha : ∃ Kc : Set M, IsCompact Kc ∧
        ∀ p : P, p.val ∉ Kc → a.val.val p = 0) :
      MemLp (coef a.val.val) 2 μ ∧ MemLp (coef (Δref a.val.val)) 2 μ ∧
      (∫ p : P, inner ℝ (coef (read y) p) (coef (Δref a.val.val) p) ∂μ) =
        ∫ p : P, inner ℝ (coef (read (-y)) p) (coef a.val.val p) ∂μ := by
    obtain ⟨Kc,hK,hs⟩ := ha
    have hh : MemLp (coef a.val.val) 2 μ := by
      rw [← funext (hZ a.val.val)]
      exact a.val.property.2 (0 : Fin 3)
    refine ⟨hh,hDelta a,?_⟩
    have hy := Lp.memLp (zeroY y)
    have hD := inner_integrable_from_two_native_l2 μ hy (hDelta a)
    have hV := inner_integrable_from_two_native_l2 μ hy hh
    have he (p : P) : test y a.val.val p =
        inner ℝ (zeroY y p) (coef (Δref a.val.val) p) +
        inner ℝ (zeroY y p) (coef a.val.val p) := by
      have hsplit : coef (Δref a.val.val + a.val.val) p =
          coef (Δref a.val.val) p + coef a.val.val p :=
        map_add (CFCMetricReadout.originalTensorReadout (V := Adj) ad g p b)
          (Δref a.val.val p) (a.val.val p)
      change inner ℝ (zeroY y p) (coef (Δref a.val.val + a.val.val) p) = _
      rw [hsplit,inner_add_right]
    have hZero := hTest a Kc hK hs
    rw [funext he,integral_add hD hV] at hZero
    simp only [hCFC]
    refine (eq_neg_of_add_eq_zero_left hZero).trans ?_
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [hNeg] with q hq
    rw [hq,inner_neg_left]
  let A : ASDSetup.Raw.{u} disk ν omega := { S with weight := fun _ => 1 }
  have hAux : A.GeometryConditions :=
    ⟨hGeom.order_admissible,hGeom.metric,hGeom.volume,hGeom.ambient_smooth,hGeom.ambient_su2,
     hGeom.parallelReduction,hGeom.angular,hGeom.normalReference,hGeom.ends,hGeom.atlasReduction,
     hGeom.coverConnection⟩
  have hWeightSmooth : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ A.weight := contMDiff_const
  have hPos (q : P) : 0 < A.weight q := Real.zero_lt_one
  have hRead (v : Y) : coef (read v) =ᵐ[μ] (fun p => A.weight p • zeroY v p) := by
    filter_upwards with p
    rw [hCFC]
    exact (one_smul ℝ _).symm
  refine ⟨read y,hCFC y,?_⟩
  intro s C U Vc Z pc ρ vol mZ raw
  let w : Vc → ℝ := fun _ => 1
  have hwDiff : ContDiffOn ℝ ∞ w U := contDiffOn_const
  have hwPos : ∀ x ∈ U, 0 < w x := fun _ _ => Real.zero_lt_one
  have hwRead : ∀ z : Z, w z.val = A.weight (pc z) := fun _ => rfl
  obtain ⟨_,_,_,Gamma,iGamma,hActual,hFromDeck,hCenter,hFree,_⟩ :=
    OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter.same_original_axis_chart_has_its_actual_finite_free_punctured_deck S s
  letI : Fintype Gamma := iGamma
  have hGamma (h : Gamma) : MapsTo (h.val.1 : Vc → Vc) U U := (hCenter h).2
  obtain ⟨hOpenPos,hPres,hQuasi,hDeck,hNeighborhood,hReciprocalRead⟩ :=
    OriginalASDActualUniformizingCokernelChartHasItsMeasureAndDeckInputs.the_same_actual_cone_cover_preserves_the_native_measure_and_reciprocal_deck_read
      A hAux s Gamma hActual hFromDeck a₀
  have hRecip (p : P) : read y p 0 = A.weight p • read y p 0 := (one_smul ℝ _).symm
  obtain ⟨hRawDeck,hReadWeight⟩ := hReciprocalRead (read y) (read y) w hRecip hwRead hwPos
  obtain ⟨gc,B,_,_,hGram,hGramPos,hLower,hZero,hOperator⟩ :=
    OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients.the_actual_normalized_reference_scalar_laplacian_has_its_same_full_cover_principal_and_lower_fields
      A hAux hWeightSmooth s w hwDiff hwPos hwRead
  let d : Fin 4 → Vc := fun i => EuclideanSpace.single i (1 : ℝ)
  let Mat := Matrix (Fin 4) (Fin 4) ℝ
  let EndA := ad →L[ℝ] ad
  let gram (x : Vc) : Mat := fun i j =>
    gc.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (d i))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (d j))
  let Γ (i j k : Fin 4) (x : Vc) := (originalCoverChristoffelLinear gc x (d i) (d j)).ofLp k
  let I := ContinuousLinearMap.id ℝ ad
  let Bφ (i : Fin 4) (x : Vc) := B x (d i) + ((w x)⁻¹ * fderiv ℝ w x (d i)) • I
  let lower (k : Fin 4) (x : Vc) : EndA :=
    -∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv Mat Matrix.inv (gram x)) i j) •
      (((if j = k then Bφ i x else 0) + (if i = k then Bφ j x else 0)) - (Γ i j k x) • I)
  let zero (x : Vc) : EndA :=
    -∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv Mat Matrix.inv (gram x)) i j) •
      (fderiv ℝ (Bφ j) x (d i) + (Bφ i x).comp (Bφ j x) -
        ∑ k : Fin 4, (Γ i j k x) • Bφ k x)
  let Pcover (θ : Vc → ad) (x : Vc) : ad :=
    -(∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv Mat Matrix.inv (gram x)) i j) •
      fderiv ℝ (fun z => fderiv ℝ θ z (d j)) x (d i)) +
      (∑ i : Fin 4, lower i x (fderiv ℝ θ x (d i))) + zero x (θ x)
  change ContDiffOn ℝ ∞ gram U at hGram
  change (∀ x ∈ U, Matrix.PosDef (gram x)) at hGramPos
  change (∀ i, ContDiffOn ℝ ∞ (lower i) U) at hLower
  change ContDiffOn ℝ ∞ zero U at hZero
  let Nnative (T : Tensor) (p : P) :=
    (A.weight p)⁻¹ • Δref (fun q => A.weight q • T q) p 0
  have hNativeRead (T : Tensor) (θ : Vc → ad) (hT : CovariantSobolev.SmoothTensor ad T)
      (hθ : ContDiffOn ℝ ∞ θ U)
      (hθRead : ∀ z : Z, θ z.val = C.fiberIsometry z (T (pc z) 0)) (z : Z) :
      Pcover θ z.val = C.fiberIsometry z (Nnative T (pc z)) :=
    (hOperator T θ hT hθ hθRead z).symm
  have hWeak :=
    (OriginalASDReferenceInhomogeneousWeakEquationEntersEveryActualFullAxisCover.the_two_native_values_satisfy_the_same_inhomogeneous_reference_weak_equation_on_the_full_axis
      A hAux s hAdj hTan hWeightSmooth hPos Gamma hGamma hActual hFromDeck hFree
      gram lower zero hGram hGramPos hLower hZero hNativeRead).2 a₀
  have hν : 0 < ν := hGeom.metric.1
  obtain ⟨hρDiff,hρPos,_,hDensity⟩ :=
    OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure.the_same_original_cone_density_controls_full_cover_and_punctured_tests
      ν hν (S.metricData.surfaceMetrics s)
  let zero' := fun z => zero z + ContinuousLinearMap.id ℝ ad
  have hZero' : ContDiffOn ℝ ∞ zero' U := hZero.add contDiffOn_const
  refine ⟨hOpenPos,hQuasi,?_,?_⟩
  · intro x hx
    obtain ⟨W,hW,hxW,hCompact,hSub,hWDeck,hImage⟩ := hNeighborhood x hx
    let phys := (vol.restrict W).withDensity (fun x => ENNReal.ofReal (ρ x))
    have hGiven := hWeak W hW hCompact hSub hWDeck hImage w hwDiff hwPos hwRead
      (fun _ _ _ => rfl) Y hY read y (-y) (hRead y) (hRead (-y))
    obtain ⟨vG,fG,hvGRead,hfGRead,_,_,_,hZeroTests⟩ := hGiven (by
      intro a ha
      simp only [show A.weight = (fun _ => (1 : ℝ)) from rfl,inv_one,one_pow,one_smul]
      exact hGreen a ha)
    have hvGR : (fun z : Z => vG z.val) =ᵐ[mZ.restrict (Subtype.val ⁻¹' W)]
        (fun z => C.fiberIsometry z (read y (pc z) 0)) := by
      simpa only [show A.weight = (fun _ => (1 : ℝ)) from rfl,inv_one,one_smul] using hvGRead
    have hfGR : (fun z : Z => fG z.val) =ᵐ[mZ.restrict (Subtype.val ⁻¹' W)]
        (fun z => C.fiberIsometry z (read (-y) (pc z) 0)) := by
      simpa only [show A.weight = (fun _ => (1 : ℝ)) from rfl,inv_one,one_smul] using hfGRead
    have hRawAE : raw =ᵐ[phys] (fun z : Vc => (w z)⁻¹ • vG z) :=
      hReadWeight W hW hCompact hSub hWDeck vG hvGR
    have hWU : W ⊆ U := subset_closure.trans hSub
    let axis : Set Vc := {x | ASDGeometry.normalProjection x = 0}
    obtain ⟨_,_,_,_,hIncl⟩ :=
      hDensity Gamma (fun h => by obtain ⟨k,hk,_⟩ := hActual h; exact ⟨k,hk⟩)
        W hW hCompact hWDeck
    have hWOff : W \ axis ⊆ Z := by
      intro z hz
      exact (Set.ext_iff.mp (original_off_axis_source_eq ν C.chart) z).mpr
        ⟨hWU hz.1,hz.2⟩
    let mw := mZ.restrict (Subtype.val ⁻¹' W)
    have hIncMP : MeasurePreserving (Subtype.val : Z → Vc) mw phys :=
      hIncl Z (original_off_axis_source_isOpen G ν C.chart).measurableSet hWOff
    have hPoint : (fun z => fG z) =ᵐ[phys] (fun z => -vG z) := by
      have hq : ∀ᵐ z ∂mw, read (-y) (pc z) 0 = -(read y (pc z) 0) :=
        (hQuasi.ae hNegRead).filter_mono (ae_mono Measure.restrict_le_self)
      have hz : (fun z : Z => (-fG) z.val) =ᵐ[mw]
          (fun z => C.fiberIsometry z (read y (pc z) 0)) := by
        have hneg := hIncMP.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_neg fG)
        filter_upwards [hfGR,hq,hneg] with z hf hn ht
        change (-fG) z.val = -(fG z.val) at ht
        rw [ht,hf,hn,map_neg,neg_neg]
      have he := (hReadWeight W hW hCompact hSub hWDeck (-fG) hz).symm.trans hRawAE
      filter_upwards [he,Lp.coeFn_neg fG] with z hez hneg
      change (-fG) z = -(fG z) at hneg
      simp only [w,inv_one,one_smul] at hez
      exact neg_eq_iff_eq_neg.mp (hneg.symm.trans hez)
    have hZeroIntegral (f : Vc → ad) (hf : ContDiff ℝ ∞ f) (hfs : HasCompactSupport f)
        (hfW : tsupport f ⊆ W) :
        (∫ z : Vc, inner ℝ (vG z) (Pcover f z + f z) ∂phys) = 0 := by
      obtain ⟨_,_,hi,hj,he⟩ := hZeroTests f ⟨hf,hfs,hfW⟩
      let Qstar : Vc → ad :=
        fun z => (w z)^2 • Pcover (fun t => ((w t)⁻¹)^2 • f t) z
      have hQ : Qstar = Pcover f := by
        simp only [Qstar,w,inv_one,one_pow,one_smul]
      change Integrable (fun z : Vc => inner ℝ (vG z) (Qstar z)) phys at hi
      change (∫ z : Vc, inner ℝ (vG z) (Qstar z) ∂phys) = _ at he
      rw [hQ] at hi he
      have hr : (fun z => inner ℝ (vG z) (Pcover f z + f z)) =ᵐ[phys]
          (fun z => inner ℝ (vG z) (Pcover f z) - inner ℝ (fG z) (f z)) := by
        filter_upwards [hPoint] with z hz
        simp only [hz,inner_add_right,inner_neg_left,sub_neg_eq_add]
      rw [integral_congr_ae hr,integral_sub hi hj,he,sub_self]
    obtain ⟨O,lift,hO,hxO,_,hOW,hLiftSmooth,hFlatAE,_⟩ :=
      OriginalASDMeasuredCoverCokernelHasItsPhysicalSmoothLocalLift.the_same_measured_elliptic_cover_value_has_its_native_smooth_reciprocal_local_representative
        W x hW hxW gram lower zero' ρ w (hGram.mono hWU) (fun z hz => hGramPos z (hWU hz))
        (fun i => (hLower i).mono hWU) (hZero'.mono hWU)
        hρDiff.contDiffOn (fun z _ => hρPos z) (hwDiff.mono hWU) (fun z hz => hwPos z (hWU hz))
        vG (by
          intro f hf hfs hfW
          have hp := hZeroIntegral f hf hfs hfW
          simp only [Pcover,zero',ContinuousLinearMap.add_apply,ContinuousLinearMap.id_apply,add_assoc] at hp ⊢
          exact hp)
        raw hRawAE
    exact ⟨O,lift,hO,hxO,subset_closure.trans (hOW.trans hWU),hLiftSmooth,hFlatAE⟩
  · intro k
    refine ⟨(hDeck k).1,(hDeck k).2,?_⟩
    filter_upwards [ae_restrict_mem (μ := vol) C.uniformizing_open.measurableSet] with z hz
    exact hRawDeck k hz

end KnotHolonomy.ProofExecution20261113.OriginalShiftedReferenceResidualHasItsActualSmoothAxisLift
