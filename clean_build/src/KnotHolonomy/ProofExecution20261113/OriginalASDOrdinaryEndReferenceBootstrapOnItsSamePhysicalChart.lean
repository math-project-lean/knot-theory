import KnotHolonomy.ProofExecution20261113.OriginalASDRegularEndPatchReadsItsActualPerturbationAndGainsOrder
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceLaplacianPreservesLocalJetEnergy
import KnotHolonomy.ProofExecution20261113.OriginalASDTranslatedRegularEndHasTheSameFullReadAndOrderedWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDOrderedWeakJetsRestrictUniquelyToTheSameSmallerChart
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceWeakPairMovesToTheSameEndChart
import KnotHolonomy.ProofExecution20261113.OriginalASDTransportedEndReferenceWeakPairHasItsActualOrdinaryHighChart
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceEquationReturnsTheSameOrderedJetsOnShrunkenPhysicalBalls

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 4000000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryEndReferenceBootstrapOnItsSamePhysicalChart
universe u


/-- Ordered weak derivatives use the same physical coordinates on every ball. -/
private abbrev Weak {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (O : Set (Model 4)) (k : ℕ) (v : List (Fin 4) → Lp F 2 (volume.restrict O)) : Prop :=
  ∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
    ∀ ψ : Model 4 → F, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ O →
      (∫ z, inner ℝ (v (i :: word) z) (ψ z) ∂volume.restrict O) =
        -(∫ z, inner ℝ (v word z) (fderiv ℝ ψ z (EuclideanSpace.single i (1 : ℝ)))
          ∂volume.restrict O)

open private weak_iso compLpL_isometric measurable_chart_piecewise l2_energy
  from KnotHolonomy.ProofExecution20261113.OriginalASDTranslatedRegularEndHasTheSameFullReadAndOrderedWeakJets

open private flat_ac_withDensity affineHomeomorph
  from KnotHolonomy.ProofExecution20261113.OriginalASDReferenceEquationReturnsTheSameOrderedJetsOnShrunkenPhysicalBalls

private theorem restricted_chart_map
    {Y : Type*} [MeasurableSpace Y] {q : Model 4 → Y} {ρ : Model 4 → ℝ}
    {U O : Set (Model 4)} {Ω Ω' : Set Y} {μ : Measure Y}
    (hO : MeasurableSet O) (hOU : O ⊆ U) (hΩ' : MeasurableSet Ω')
    (hΩ'Ω : Ω' ⊆ Ω)
    (hq : AEMeasurable q ((volume.restrict U).withDensity (fun z => ENNReal.ofReal (ρ z))))
    (hMap : Measure.map q ((volume.restrict U).withDensity (fun z => ENNReal.ofReal (ρ z))) =
      μ.restrict Ω)
    (hPre : (q ⁻¹' Ω') =ᵐ[(volume.restrict U).withDensity (fun z => ENNReal.ofReal (ρ z))] O) :
    Measure.map q ((volume.restrict O).withDensity (fun z => ENNReal.ofReal (ρ z))) =
      μ.restrict Ω' := by
  have hSet : ((volume.restrict U).withDensity (fun z => ENNReal.ofReal (ρ z))).restrict
      (q ⁻¹' Ω') = (volume.restrict O).withDensity (fun z => ENNReal.ofReal (ρ z)) := by
    rw [Measure.restrict_congr_set hPre, restrict_withDensity hO,
      Measure.restrict_restrict_of_subset hOU]
  rw [← hSet, ← Measure.restrict_map_of_aemeasurable hq hΩ', hMap,
    Measure.restrict_restrict_of_subset hΩ'Ω]

private theorem restricted_shift
    {Y : Type*} [MeasurableSpace Y] {p : Y → Y} {μ : Measure Y}
    {Ω Ω' target target' : Set Y}
    (hp : MeasurePreserving p (μ.restrict Ω) (μ.restrict target))
    (hΩ'Ω : Ω' ⊆ Ω) (ht : MeasurableSet target') (htt : target' ⊆ target)
    (hPre : (p ⁻¹' target') =ᵐ[μ.restrict Ω] Ω') :
    MeasurePreserving p (μ.restrict Ω') (μ.restrict target') := by
  refine ⟨hp.measurable, ?_⟩
  rw [← Measure.restrict_restrict_of_subset hΩ'Ω, ← Measure.restrict_congr_set hPre,
    ← Measure.restrict_map_of_aemeasurable hp.measurable.aemeasurable ht, hp.map_eq,
    Measure.restrict_restrict_of_subset htt]

private theorem l2_energy_transport
    {M P Z H A : Type*} [MeasurableSpace M] [MeasurableSpace P]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [NormedAddCommGroup H]
    [NormedSpace ℝ H] [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    {phys : Measure M} {μ : Measure P} {target : Set P} {p : M → P}
    (hp : MeasurePreserving p phys (μ.restrict target))
    (Read : P → Z →L[ℝ] H) (Dread : M → H →L[ℝ] A)
    (hR : ∀ᵐ z ∂phys, Isometry (Read (p z))) (hD : ∀ᵐ z ∂phys, Isometry (Dread z))
    (v : Lp A 2 phys) (w : Lp Z 2 μ)
    (hRead : (fun z => v z) =ᵐ[phys] fun z => Dread z (Read (p z) (w (p z)))) :
    ‖v‖ ^ 2 = ∫ q in target, ‖w q‖ ^ 2 ∂μ := by
  rw [l2_energy]
  calc
    (∫ z, ‖v z‖ ^ 2 ∂phys) = ∫ z, ‖w (p z)‖ ^ 2 ∂phys := by
      apply integral_congr_ae
      filter_upwards [hRead, hR, hD] with z hv hr hd
      have h₁ := hr.dist_eq (w (p z)) 0
      have h₂ := hd.dist_eq (Read (p z) (w (p z))) 0
      simp only [dist_eq_norm, map_zero, sub_zero] at h₁ h₂
      rw [hv, h₂, h₁]
    _ = ∫ q, ‖w q‖ ^ 2 ∂Measure.map p phys := by
      have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).mp (Lp.memLp w)
      exact (integral_map hp.measurable.aemeasurable
        (hp.map_eq.symm ▸ (hi.mono_measure Measure.restrict_le_self).aestronglyMeasurable)).symm
    _ = _ := by rw [hp.map_eq]

private theorem weak_sub {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {O : Set (Model 4)} {k : ℕ} {a b : List (Fin 4) → Lp F 2 (volume.restrict O)}
    (ha : Weak O k a) (hb : Weak O k b) : Weak O k (fun w => a w - b w) := by
  intro word i hw v hv hc ht
  let μ : Measure (Model 4) := volume.restrict O
  let dv : Model 4 → F := fun z => fderiv ℝ v z (EuclideanSpace.single i (1 : ℝ))
  have hvm : MemLp v 2 μ := hv.continuous.memLp_of_hasCompactSupport hc
  have hdSmooth : ContDiff ℝ ∞ dv := (hv.fderiv_right (by simp)).clm_apply contDiff_const
  have hdv : MemLp dv 2 μ := hdSmooth.continuous.memLp_of_hasCompactSupport (hc.fderiv_apply ℝ _)
  have subPair (A B : Lp F 2 μ) (ψ : Model 4 → F) (hψ : MemLp ψ 2 μ) :
      (∫ z, inner ℝ ((A - B) z) (ψ z) ∂μ) =
        (∫ z, inner ℝ (A z) (ψ z) ∂μ) - ∫ z, inner ℝ (B z) (ψ z) ∂μ := by
    have hp (C : Lp F 2 μ) : Integrable (fun z => inner ℝ (C z) (ψ z)) μ :=
      (L2.integrable_inner (𝕜 := ℝ) C (hψ.toLp ψ)).congr
        (hψ.coeFn_toLp.mono fun z hz => congrArg (inner ℝ (C z)) hz)
    rw [← integral_sub (hp A) (hp B)]
    exact integral_congr_ae ((Lp.coeFn_sub A B).mono fun z hz => by
      simp only [hz, Pi.sub_apply, inner_sub_left])
  change (∫ z, inner ℝ ((a (i :: word) - b (i :: word)) z) (v z) ∂μ) =
    -(∫ z, inner ℝ ((a word - b word) z) (dv z) ∂μ)
  rw [subPair _ _ v hvm, subPair _ _ dv hdv, ha word i hw v hv hc ht, hb word i hw v hv hc ht]
  ring

private theorem weak_postcompose {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (A : F ≃ₗᵢ[ℝ] F) {O : Set (Model 4)} {k : ℕ}
    (v : List (Fin 4) → Lp F 2 (volume.restrict O)) (hv : Weak O k v) :
    ∃ q : List (Fin 4) → Lp F 2 (volume.restrict O), Weak O k q ∧
      (∀ word, (fun z => q word z) =ᵐ[volume.restrict O] fun z => A (v word z)) ∧
      (∀ word, ‖q word‖ = ‖v word‖) := by
  let q (word : List (Fin 4)) := A.toContinuousLinearMap.compLpL 2 (volume.restrict O) (v word)
  have hq (word : List (Fin 4)) : (fun z => q word z) =ᵐ[volume.restrict O]
      fun z => A (v word z) :=
    A.toContinuousLinearMap.coeFn_compLpL (p := 2) (μ := volume.restrict O) (v word)
  exact ⟨q, (weak_iso A O k v q hq).mpr hv, hq,
    fun word => compLpL_isometric A (volume.restrict O) (v word)⟩

private def wordCount (k : ℕ) : ℝ :=
  ∑ j : Fin (k+1), ∑ _ : Fin j.val → Fin 4, (1 : ℝ)

private theorem wordCount_nonneg (k : ℕ) : 0 ≤ wordCount k :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => zero_le_one

private theorem mass_le {F : Type} [NormedAddCommGroup F] {μ : Measure (Model 4)}
    (k : ℕ) (v : List (Fin 4) → Lp F 2 μ) (C : ℝ)
    (h : ∀ word, word.length ≤ k → ‖v word‖ ≤ C) :
    (∑ j : Fin (k+1), ∑ a : Fin j.val → Fin 4, ‖v (List.ofFn a)‖) ≤ wordCount k * C := by
  unfold wordCount
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun a _ => by
    rw [one_mul]
    exact h _ (by simpa using Nat.lt_succ_iff.mp j.isLt)

private def the_same_actual_low_scalar_solution_has_high_order_jets_on_the_translated_regular_interiorExpected : Prop :=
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
          let W0 := EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDDomains.coefficientDimension 0);
          let lith := b.repr;
          let H0 := SU2HilbertTrace.HilbertSU2;
          let model := AdjointModelIdentification.modelIdentification.val;
          let Δref := scalarNativeDeltaCore E J g S.reference.val.val Dref;
          let Tstar := fun (T : ASDAdjoint.CovariantTensor E 0) (q : P) =>
            S.weight q • Δref (fun p => (S.weight p)⁻¹ • T p) q;
          ∀ (L : V ≃L[ℝ] V) (R : W0 ≃ₗᵢ[ℝ] ad) (Uhat : Set V),
            let coord := fun z : V => c a₀ + L z;
            let qMap := fun z : V => c.symm (coord z);
            let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|;
            let ρ := fun z : V => jac * AdjointCoordinateDensity.density G g a₀ (coord z);
            let Ω := c.source ∩ c ⁻¹' (coord '' Uhat);
            let phys := (vol.restrict Uhat).withDensity (fun z => ENNReal.ofReal (ρ z));
            let box := {z : V | ∀ i : Fin 4, z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
            IsOpen Uhat → (0 : V) ∈ Uhat → closure Uhat ⊆ coord ⁻¹' U ∩ box →
            IsOpen Ω → Ω ⊆ Uend →
            ContDiffOn ℝ ∞ ρ Uhat → (∀ z ∈ Uhat, 0 < ρ z) →
            Measure.map qMap phys = μ.restrict Ω →
            ContDiffOn ℝ ∞ (fun z => readTime e (qMap z)) Uhat →
            let T0 := ASDAdjoint.CovariantTensor E 0;
            let E0 := F →L[ℝ] F;
            let Z0 := CovariantSobolev.JetValue (n := 4)
              (r := ASDDomains.coefficientDimension) 0 0;
            let val0 := fun (T : T0) (q : P) =>
              (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 0)
                ad g q ASDDomains.coefficientBasis (T q) : Z0);
            let chartRead := AdjointTensorChartReadout.localReadout E J (p := 0) g a₀ b;
            let fiber := fun z : V =>
              (trivializationAt ad (ASDAdjoint.Fiber E) a₀).continuousLinearMapAt ℝ (qMap z);
            let read0 := fun (T : T0) (z : V) => b.repr (fiber z (T (qMap z) 0));
            let dir := fun (z : V) (i : Fin 4) =>
              mfderiv (𝓘(ℝ, V)) (𝓡 4) qMap z (d i);
            let Mat := Matrix (Fin 4) (Fin 4) ℝ;
            let gram := fun z : V => (fun i j : Fin 4 => g.tensor (qMap z) (dir z i) (dir z j) : Mat);
            let grad := fun (v : V → F) (i : Fin 4) (z : V) => fderiv ℝ v z (d i);
            let rankZeroIndex : Fin ASDDomains.coefficientDimension ≃
                TensorHSReadout.Index 4 ASDDomains.coefficientDimension 0 :=
              { toFun := fun j => (Fin.elim0, j)
                invFun := Prod.snd
                left_inv := fun _ => rfl
                right_inv := by
                  intro j
                  apply Prod.ext
                  · exact Subsingleton.elim _ _
                  · rfl };
            let slotIso : F ≃ₗᵢ[ℝ] W0 := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ rankZeroIndex;
            let restore : F ≃ₗᵢ[ℝ] F := (slotIso.trans (R.trans lith)).symm;
            ∀ (gV : SmoothMetric (n := 4) V)
              (B : Fin 4 → V → E0) (H : V → F →L[ℝ] F →L[ℝ] F),
              (∀ z ∈ Uhat, Matrix.PosDef (gram z)) →
              (∀ z ∈ Uhat, ∀ i j : Fin 4,
                gV.tensor z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (d i))
                  ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (d j)) = gram z i j) →
              (∀ i, ContDiffOn ℝ ∞ (B i) Uhat) → ContDiffOn ℝ ∞ H Uhat →
              (∀ z ∈ Uhat, ∀ a b₀ : ASDAdjoint.Fiber E (qMap z),
                H z (b.repr (fiber z a)) (b.repr (fiber z b₀)) =
                  b.repr (fiber z (originalAdjointCommutator (E.Fiber (qMap z)) a b₀))) →
              (∀ T : T0, CovariantSobolev.SmoothTensor ad T → ∀ z ∈ Uhat, ∀ i : Fin 4,
                b.repr (fiber z (CovariantSobolev.jetAt ad g Dref.val T 1 (qMap z)
                  (fun _ => dir z i))) = grad (read0 T) i z + B i z (read0 T z)) →
            ∀ (gramStar : V → Mat) (lowerStar : Fin 4 → V → ad →L[ℝ] ad)
              (zeroStar : V → ad →L[ℝ] ad),
              ContDiffOn ℝ ∞ gramStar Uhat → (∀ z ∈ Uhat, (gramStar z).PosDef) →
              (∀ i, ContDiffOn ℝ ∞ (lowerStar i) Uhat) → ContDiffOn ℝ ∞ zeroStar Uhat →
              let Pstar := fun (v : V → ad) (z : V) =>
                -(∑ i : Fin 4, ∑ j : Fin 4,
                  ((@Inv.inv Mat Matrix.inv (gramStar z)) i j) •
                    fderiv ℝ (fun y => fderiv ℝ v y (d j)) z (d i)) +
                (∑ i : Fin 4, lowerStar i z (fderiv ℝ v z (d i))) + zeroStar z (v z);
              (∀ T : T0, CovariantSobolev.SmoothTensor ad T → ∀ z ∈ Uhat,
                Pstar (fun y => R (chartRead T (coord y))) z = R (chartRead (Tstar T) (coord z))) →
            let s := S.order;
            let Jet := fun p k : ℕ => ASDDomains.JetSpace μ p k;
            let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ S.reference.val.val Dref p k;
            let C2 := ASDDomains.OrbifoldCore E J S.atlas g μ S.reference.val.val Dref 0 2;
            let C0 := ASDDomains.OrbifoldCore E J S.atlas g μ S.reference.val.val Dref 0 0;
            let jet2 := ASDDomains.jetMap E J S.atlas g μ S.reference.val.val Dref 0 2;
            let jet0 := ASDDomains.jetMap E J S.atlas g μ S.reference.val.val Dref 0 0;
            4 ≤ s →
            ∀ (XA : Submodule ℝ (Jet 1 s)), (XA : Set (Jet 1 s)) = Native 1 s →
            ∀ (A : Tensor) (aH : XA)
              (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E S.reference.val.val A)),
              CovariantSobolev.SmoothTensor ad A →
              (∀ᵐ q ∂μ, val A q = S.weight q • aH.val.ofLp 0 q) →
            ∀ (X : (j : ℕ) → Submodule ℝ (Jet 0 j)),
              (∀ j, (X j : Set (Jet 0 j)) = Native 0 j) →
              ∀ (L₀ Nref : X 2 →L[ℝ] X 0),
                (∀ (u : C2) (x : X 2), x.val = jet2 u →
                  let U := fun q => S.weight q • u.val.val q;
                  ∃ v : C0, v.val.val = (fun q => (S.weight q)⁻¹ • Δref U q) ∧
                    (Nref x).val = jet0 v) →
                (∀ (u : C2) (x : X 2), x.val = jet2 u →
                  let U := fun q => S.weight q • u.val.val q;
                  let actual := scalarNativeDeltaCore E J g (ASDAdjoint.addToConnection E S.reference.val.val A) DA U;
                  (fun q => ((L₀-Nref) x).val.ofLp 0 q) =ᵐ[μ]
                    val0 (fun q => (S.weight q)⁻¹ • (actual q - Δref U q))) →
              ∀ (rmax : ℝ), 0 < rmax → Metric.closedBall (0 : V) rmax ⊆ Uhat →
                ∃ (rFinal D : ℝ), 0 < rFinal ∧ rFinal ≤ rmax ∧ 0 < D ∧
                ∀ (a : ℝ) (ha : 0 ≤ a) (f : OpenPartialHomeomorph P P)
                  (Read : P → Z0 →L[ℝ] H0) (Dread : V → H0 →L[ℝ] ad),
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
                  (∀ q ∈ region e, Isometry (Read q)) →
                  (∀ q ∈ region e, ∀ T : T0,
                    Read q (val0 T q) = model (originalActualAdjointEndCoefficient E e q (T q 0))) →
                  (∀ z ∈ Uhat, Isometry (Dread z)) →
                  (∀ v : H0, @Measurable V ad (borel V) (borel ad) (Uhat.indicator (fun z => Dread z v))) →
                  (∀ z ∈ Uhat, ∀ T : T0,
                    Dread z (Read (qMap z) (val0 T (qMap z))) = R (chartRead T (coord z))) →
                  let push : P → P := by classical exact (region e).piecewise f id;
                  let target := {q : P | q ∈ tail ∧ f.symm q ∈ Ω};
                  MeasurePreserving push (μ.restrict Ω) (μ.restrict target) →
                  ∀ (x : X 2) (y : X (s-1)), (L₀ x).val.ofLp 0 = y.val.ofLp 0 →
                  ∀ (uG fG : Lp ad 2 phys),
                    (fun z : V => uG z) =ᵐ[phys]
                      (fun z => Dread z (Read (f (qMap z)) (x.val.ofLp 0 (f (qMap z))))) →
                    (fun z : V => fG z) =ᵐ[phys]
                      (fun z => Dread z (Read (f (qMap z)) ((Nref x).val.ofLp 0 (f (qMap z))))) →
                    (∀ v : V → ad, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ Uhat →
                      (∫ z : V, inner ℝ (uG z) (Pstar v z) ∂phys) =
                        ∫ z : V, inner ℝ (fG z) (v z) ∂phys) →
                    let inner := Metric.ball (0 : V) rFinal;
                    let flat := vol.restrict inner;
                    let energy :=
                      (∑ i : Fin 3, ∫ q in target, ‖x.val.ofLp i q‖^2 ∂μ) +
                      (∑ i : Fin (s-1+1), ∫ q in target, ‖y.val.ofLp i q‖^2 ∂μ);
                    ∃ jets : List (Fin 4) → Lp F 2 flat,
                      W F inner (s+1) jets ∧
                      ((fun z : V => jets [] z) =ᵐ[flat] fun z => restore (lith (uG z))) ∧
                      ∀ word, word.length ≤ s+1 → ‖jets word‖^2 ≤ D * energy


private theorem le_sqrt_energy {a C e : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) (he : 0 ≤ e)
    (h : a ^ 2 ≤ C * e) : a ≤ Real.sqrt C * Real.sqrt e := by
  apply (sq_le_sq₀ ha (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
  rwa [mul_pow, Real.sq_sqrt hC, Real.sq_sqrt he]

theorem the_same_actual_low_scalar_solution_has_high_order_jets_on_the_translated_regular_interior :
    the_same_actual_low_scalar_solution_has_high_order_jets_on_the_translated_regular_interiorExpected := by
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
  intro E J g Dref μ ad endMap hGeom reducible hEnd Adj AdjV Tan AdjMap TanMap
    preferredAdj fixedAdj preferredTan fixedTan hFrames region readTime hRegionOpen hRegion hTime
    e a₀ Uend hUend ha₀ hEndSub V c U d vol r Tensor F I Coeff b slot Z val W iter
    W0 lith H0 model Δref Tstar L R Uhat coord qMap jac ρ Ω phys box
    hUhat hZero hClosure hΩ hΩEnd hρ hρpos hMap hReadTime
    T0 E0 Z0 val0 chartRead fiber read0 dir Mat gram grad rankZeroIndex slotIso restore
    gV B H hGramPos hGram hB hH hHval hBval
    gramStar lowerStar zeroStar hGramStar hGramStarPos hLowerStar hZeroStar Pstar hPstar
    s Jet Native C2 C0 jet2 jet0 hs XA hXA A aH DA hA hAvalue X hX L₀ Nref hNref hDifference
    rmax hRmax hRmaxSub

  obtain ⟨Rreg, η, hRreg, hηpos, hηlt, _, gainAt⟩ :=
    OriginalASDReferenceEquationReturnsTheSameOrderedJetsOnShrunkenPhysicalBalls.the_same_original_reference_pair_has_two_more_jet_orders_on_each_shrunken_physical_ball
      Uhat (0 : V) hUhat hZero gramStar lowerStar zeroStar ρ
      hGramStar hGramStarPos hLowerStar hZeroStar hρ hρpos
  obtain ⟨N, Cref, hSameRef, _, hRefEnergy⟩ :=
    OriginalASDReferenceLaplacianPreservesLocalJetEnergy.the_same_weight_conjugated_reference_laplacian_has_locality_and_all_order_native_energy
      S hGeom (fun a => (hFrames a).2.2.2) reducible hEnd region hRegionOpen hRegion X hX Nref hNref

  -- Fix all radii using the original chart before introducing the translation.
  let t₀ : ℝ := min rmax Rreg / 2
  have ht₀ : 0 < t₀ := half_pos (lt_min hRmax hRreg)
  have htMax : t₀ ≤ rmax :=
    (half_le_self (lt_min hRmax hRreg).le).trans (min_le_left _ _)
  have htReg : t₀ ≤ Rreg :=
    (half_le_self (lt_min hRmax hRreg).le).trans (min_le_right _ _)
  let γ := η * (η / 2)
  have hγ : 0 < γ := mul_pos hηpos (half_pos hηpos)
  have hγle : γ ≤ 1 := by
    exact (mul_le_mul hηlt.le (show η / 2 ≤ 1 by linarith) (half_pos hηpos).le zero_le_one).trans_eq
      (one_mul _)
  let rad (j : ℕ) := t₀ * γ ^ j
  let mid (j : ℕ) := (η / 2) * rad j
  have hRad (j : ℕ) : 0 < rad j := mul_pos ht₀ (pow_pos hγ j)
  have hRadLe (j : ℕ) : rad j ≤ t₀ := by
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hγ.le hγle) ht₀.le).trans_eq (mul_one _)
  have hMid (j : ℕ) : 0 < mid j := mul_pos (half_pos hηpos) (hRad j)
  have hMidLt (j : ℕ) : mid j < rad j := by
    exact (mul_lt_mul_of_pos_right (show η / 2 < 1 by linarith) (hRad j)).trans_eq (one_mul _)
  have hMidLe (j : ℕ) : mid j ≤ t₀ := (hMidLt j).le.trans (hRadLe j)
  have hRadSucc (j : ℕ) : rad (j + 1) = η * mid j := by
    dsimp only [rad, mid, γ]
    rw [pow_succ]
    ring
  let O (t : ℝ) := Metric.ball (0 : V) t
  let Kset (t : ℝ) := Metric.closedBall (0 : V) t
  let Ωball (t : ℝ) := c.source ∩ c ⁻¹' (coord '' O t)
  let μball (t : ℝ) : Measure V := (vol.restrict (O t)).withDensity (fun z => ENNReal.ofReal (ρ z))
  have hInside : Uhat ⊆ coord ⁻¹' U := subset_closure.trans (hClosure.trans inter_subset_left)
  have hInsideBox : Uhat ⊆ box := subset_closure.trans (hClosure.trans inter_subset_right)
  have hClosedSub {t : ℝ} (ht : t ≤ t₀) : Kset t ⊆ Uhat :=
    (Metric.closedBall_subset_closedBall (ht.trans htMax)).trans hRmaxSub
  have hBallSub {t : ℝ} (ht : t ≤ t₀) : O t ⊆ Uhat :=
    Metric.ball_subset_closedBall.trans (hClosedSub ht)
  have hClBall (t : ℝ) : closure (O t) ⊆ Kset t :=
    closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  have hCompBall (t : ℝ) : IsCompact (closure (O t)) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (hClBall t)
  let coordHomeo := affineHomeomorph (c a₀) L
  have hΩball (t : ℝ) : IsOpen (Ωball t) :=
    isOpen_extChartAt_preimage' a₀ (coordHomeo.isOpenMap _ Metric.isOpen_ball)
  have hΩsub {t : ℝ} (ht : t ≤ t₀) : Ωball t ⊆ Ω :=
    fun q hq => ⟨hq.1, Set.image_mono (hBallSub ht) hq.2⟩
  have hct (z : V) (hz : z ∈ Uhat) : coord z ∈ c.target := (hInside hz).1
  have hqCont : ContinuousOn qMap Uhat :=
    (continuousOn_extChartAt_symm (I := 𝓡 4) a₀).comp
      coordHomeo.continuous.continuousOn hct
  have hqSrc (z : V) (hz : z ∈ Uhat) : qMap z ∈ c.source := c.map_target (hct z hz)
  have hqBack (z : V) (hz : z ∈ Uhat) : c (qMap z) = coord z := c.right_inv (hct z hz)
  have hqΩ (z : V) (hz : z ∈ Uhat) : qMap z ∈ Ω :=
    ⟨hqSrc z hz, z, hz, (hqBack z hz).symm⟩
  have hqRegion (z : V) (hz : z ∈ Uhat) : qMap z ∈ region e :=
    hEndSub (hΩEnd (hqΩ z hz))
  have hPhysU : ∀ᵐ z ∂phys, z ∈ Uhat :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hUhat.measurableSet)
  let qLocal := Uhat.piecewise qMap (fun _ => a₀)
  have hqMeas : Measurable qLocal := measurable_chart_piecewise hUhat hqCont a₀
  have hqEq : qLocal =ᵐ[phys] qMap :=
    hPhysU.mono fun z hz => Set.piecewise_eq_of_mem _ _ _ hz
  have hqMP : MeasurePreserving qLocal phys (μ.restrict Ω) :=
    ⟨hqMeas, (Measure.map_congr hqEq).trans hMap⟩
  have hMapBall (t : ℝ) (ht : t ≤ t₀) : Measure.map qMap (μball t) = μ.restrict (Ωball t) := by
    have hPre : (qMap ⁻¹' Ωball t) =ᵐ[phys] O t := by
      filter_upwards [hPhysU] with z hz
      apply propext
      constructor
      · rintro ⟨_, y, hy, he⟩
        rw [hqBack z hz] at he
        exact coordHomeo.injective he ▸ hy
      · intro hzO
        exact ⟨hqSrc z hz, z, hzO, (hqBack z hz).symm⟩
    exact restricted_chart_map Metric.isOpen_ball.measurableSet (hBallSub ht)
      (hΩball t).measurableSet (hΩsub ht) (hqMeas.aemeasurable.congr hqEq) hMap hPre
  have hPhysBallLe {t : ℝ} (ht : t ≤ t₀) : μball t ≤ phys := by
    have hEq : phys.restrict (O t) = μball t := by
      dsimp only [phys, μball]
      rw [restrict_withDensity Metric.isOpen_ball.measurableSet,
        Measure.restrict_restrict_of_subset (hBallSub ht)]
    rw [← hEq]
    exact Measure.restrict_le_self
  have hPhysBallMono {u v : ℝ} (huv : u ≤ v) : μball u ≤ μball v := by
    have hEq : (μball v).restrict (O u) = μball u := by
      dsimp only [μball]
      rw [restrict_withDensity Metric.isOpen_ball.measurableSet,
        Measure.restrict_restrict_of_subset (Metric.ball_subset_ball huv)]
    rw [← hEq]
    exact Measure.restrict_le_self
  have hFlatAC {t : ℝ} (ht : t ≤ t₀) : vol.restrict (O t) ≪ μball t :=
    flat_ac_withDensity Metric.isOpen_ball (hBallSub ht) hρ hρpos

  -- B1536 supplies the actual dense-core read and both native jet orders on each ball.
  have readsAt (t : ℝ) (ht : t ≤ t₀) :=
    (OriginalASDTranslatedRegularEndHasTheSameFullReadAndOrderedWeakJets.the_translated_regular_end_has_the_literal_full_L2_read_and_its_same_ordered_weak_jets
      S hGeom reducible hEnd hFrames region readTime hRegionOpen hRegion hTime
      e a₀ Uend hUend ha₀ hEndSub L R Uhat (O t) hUhat Metric.isOpen_ball
      (hCompBall t) ((hClBall t).trans (hClosedSub ht)) hInside hΩ hΩEnd
      hρ hρpos (hMapBall t ht)).2
  have readsMain (j : ℕ) := readsAt (rad j) (hRadLe j)
  have readsMid (j : ℕ) := readsAt (mid j) (hMidLe j)
  choose Mmain Dmain _hMmain hDmain readMain using readsMain
  choose Mmid Dmid _hMmid hDmid readMid using readsMid

  -- Choose only the finite family of perturbation and elliptic constants used below.
  have perturbationAt (j : Fin (s-1)) :=
    OriginalASDRegularEndPatchReadsItsActualPerturbationAndGainsOrder.the_actual_ordinary_transported_hessian_difference_is_the_same_closed_operator_on_its_weak_jets
      S hGeom reducible hEnd hFrames region readTime hRegionOpen hRegion hTime
      e a₀ Uend hUend ha₀ hEndSub L Uhat (O (rad j)) hUhat Metric.isOpen_ball
      (hCompBall _) ((hClBall _).trans (hClosedSub (hRadLe j))) hInside hΩ hΩEnd hρ hρpos
      (hMapBall _ (hRadLe j)) hReadTime (O (mid j)) Metric.isOpen_ball (hCompBall _)
      ((hClBall _).trans (Metric.closedBall_subset_ball (hMidLt j)))
      ⟨rad j, mid j, hMid j, hMidLt j, rfl, rfl,
        fun z hz => ⟨hClosedSub (hRadLe j) hz, hInsideBox (hClosedSub (hRadLe j) hz)⟩⟩
      gV B H hGramPos hGram hB hH hHval hBval hs (j.val + 1) (by omega)
  choose Cp hCp perturb using perturbationAt
  have ellipticAt (j : Fin (s-1)) :=
    gainAt (mid j) (hMid j) ((hMidLe j).trans htReg) (j.val + 1)
  choose Ce hCe elliptic using ellipticAt

  let aEnergy : ℝ := ∑ i : Fin (s+1), ‖aH.val.ofLp i‖ ^ 2
  have haEnergy : 0 ≤ aEnergy := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let aBound (j : Fin (s-1)) := 4 * wordCount s * Real.sqrt (Cp j * aEnergy)
  let pScale (j : Fin (s-1)) (C : ℝ) :=
    Cp j * (aBound j + aBound j ^ 2) * (wordCount (j.val + 2) * C)
  let stepScale (j : Fin (s-1)) (C : ℝ) :=
    Ce j * ((1 + Real.sqrt (Cref 0)) +
      wordCount (j.val + 1) * (Real.sqrt (Dmid j (s-1)) + pScale j C))
  let bound : ℕ → ℝ :=
    Nat.rec (Real.sqrt (Dmain 0 2)) fun j C =>
      if hj : j < s-1 then stepScale ⟨j, hj⟩ C else 1
  have hBoundPos (n : ℕ) : 0 < bound n := by
    induction n with
    | zero => exact Real.sqrt_pos.2 (hDmain 0 2)
    | succ j ih =>
      change 0 < (if hj : j < s-1 then stepScale ⟨j, hj⟩ (bound j) else 1)
      split
      · rename_i hj
        have hC₁ := hCe ⟨j, hj⟩
        have hC₂ := (hCp ⟨j, hj⟩).le
        have hWord₁ := wordCount_nonneg (j+1)
        have hWord₂ := wordCount_nonneg (j+2)
        have hWordA := wordCount_nonneg s
        dsimp only [stepScale, pScale, aBound]
        positivity
      · exact zero_lt_one
  let Cfinal := bound (s-1) ^ 2
  refine ⟨rad (s-1), Cfinal, hRad _, (hRadLe _).trans htMax, sq_pos_of_pos (hBoundPos _), ?_⟩


  intro a ha f Read Dread tail hSource hTarget hf hfi hIso hForward hReadIso hReadVal
    hDreadIso hDreadMeas hDreadVal push target hPush x y hy uG fG huG hfG hWeak window flat energy

  let targetBall (t : ℝ) := {q : P | q ∈ tail ∧ f.symm q ∈ Ωball t}
  have hFullTargetOpen : IsOpen target := by
    change IsOpen (tail ∩ f.symm ⁻¹' Ω)
    rw [← hTarget]
    exact f.continuousOn_symm.isOpen_inter_preimage f.open_target hΩ
  have hBallTargetSub {t : ℝ} (ht : t ≤ t₀) : targetBall t ⊆ target :=
    fun _ hq => ⟨hq.1, hΩsub ht hq.2⟩
  have hShift {q : P} (hq : q ∈ region e) : f q ∈ tail :=
    hTarget ▸ f.map_source (hSource.symm ▸ hq)
  have hPushAt (t : ℝ) (ht : t ≤ t₀) :
      MeasurePreserving push (μ.restrict (Ωball t)) (μ.restrict (targetBall t)) := by
    have hOpen : IsOpen (targetBall t) := by
      change IsOpen (tail ∩ f.symm ⁻¹' Ωball t)
      rw [← hTarget]
      exact f.continuousOn_symm.isOpen_inter_preimage f.open_target (hΩball t)
    apply restricted_shift hPush (hΩsub ht) hOpen.measurableSet (hBallTargetSub ht)
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with q hq
    have hqR : q ∈ region e := hEndSub (hΩEnd hq)
    have hp : push q = f q := Set.piecewise_eq_of_mem _ _ _ hqR
    have hInv : f.symm (f q) = q := f.left_inv (hSource.symm ▸ hqR)
    change (push q ∈ tail ∧ f.symm (push q) ∈ Ωball t) = (q ∈ Ωball t)
    rw [hp, hInv]
    exact propext (and_iff_right (hShift hqR))
  let p : V → P := push ∘ qLocal
  have hpMP : MeasurePreserving p phys (μ.restrict target) := hPush.comp hqMP
  have hp (z : V) (hz : z ∈ Uhat) : p z = f (qMap z) := by
    change push (qLocal z) = _
    rw [show qLocal z = qMap z from Set.piecewise_eq_of_mem _ _ _ hz]
    exact Set.piecewise_eq_of_mem _ _ _ (hqRegion z hz)
  have hRiso : ∀ᵐ z ∂phys, Isometry (Read (p z)) := hPhysU.mono fun z hz => by
    rw [hp z hz]
    exact hReadIso _ (hShift (hqRegion z hz)).1
  have hDiso : ∀ᵐ z ∂phys, Isometry (Dread z) := hPhysU.mono hDreadIso
  let rValue (v : Lp Z0 2 μ) (z : V) :=
    Dread z (Read (f (qMap z)) (v (f (qMap z))))
  have hPhysNorm (v : Lp ad 2 phys) (w : Lp Z0 2 μ)
      (hw : (fun z => v z) =ᵐ[phys] rValue w) :
      ‖v‖ ^ 2 = ∫ q in target, ‖w q‖ ^ 2 ∂μ := by
    apply l2_energy_transport hpMP Read Dread hRiso hDiso v w
    filter_upwards [hw, hPhysU] with z hz hzU
    simpa only [rValue, hp z hzU] using hz

  let Ex : ℝ := ∑ i : Fin 3, ∫ q in target, ‖x.val.ofLp i q‖ ^ 2 ∂μ
  let Ey : ℝ := ∑ i : Fin (s-1+1), ∫ q in target, ‖y.val.ofLp i q‖ ^ 2 ∂μ
  have hEx : 0 ≤ Ex := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hEy : 0 ≤ Ey := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have henergy : 0 ≤ energy := add_nonneg hEx hEy
  have hExEnergy : Ex ≤ energy := le_add_of_nonneg_right hEy
  have hEyEnergy : Ey ≤ energy := le_add_of_nonneg_left hEx
  have hIntSq {Y : Type} [NormedAddCommGroup Y] (v : Lp Y 2 μ) :
      Integrable (fun q => ‖v q‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  have hMonotone {Y : Type} [NormedAddCommGroup Y] (v : Lp Y 2 μ)
      {O₁ O₂ : Set P} (hsub : O₁ ⊆ O₂) :
      (∫ q in O₁, ‖v q‖ ^ 2 ∂μ) ≤ ∫ q in O₂, ‖v q‖ ^ 2 ∂μ :=
    integral_mono_measure (Measure.restrict_mono hsub le_rfl)
      (Eventually.of_forall fun _ => sq_nonneg _) ((hIntSq v).mono_measure Measure.restrict_le_self)
  have huBound : ‖uG‖ ≤ Real.sqrt energy := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt henergy, hPhysNorm uG (x.val.ofLp 0) huG]
    apply le_trans ?_ hExEnergy
    exact Finset.single_le_sum (f := fun i : Fin 3 => ∫ q in target, ‖x.val.ofLp i q‖ ^ 2 ∂μ)
      (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ 0)
  have hfBound : ‖fG‖ ≤ Real.sqrt (Cref 0) * Real.sqrt energy := by
    apply le_sqrt_energy (norm_nonneg _) (hRefEnergy 0).1.le henergy
    rw [hPhysNorm fG ((Nref x).val.ofLp 0) hfG]
    apply le_trans ?_ (mul_le_mul_of_nonneg_left hExEnergy (hRefEnergy 0).1.le)
    have hh := ((hRefEnergy 0).2.2 target hFullTargetOpen.measurableSet).1 x
    change (∑ j : Fin 1, ∫ q in target, ‖(N 0 x).val.ofLp j q‖ ^ 2 ∂μ) ≤ Cref 0 * Ex at hh
    simpa only [hSameRef, Fin.sum_univ_one] using hh
  have hAenergyAt (t : ℝ) :
      (∑ i : Fin (s+1), ∫ q in targetBall t, ‖aH.val.ofLp i q‖ ^ 2 ∂μ) ≤ aEnergy := by
    apply Finset.sum_le_sum
    intro i _
    rw [l2_energy]
    exact integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall fun _ => sq_nonneg _) (hIntSq _)

  have readMainActual (j : ℕ) :=
    readMain j a ha f Read Dread hSource hTarget hf hfi hIso hForward hReadIso hReadVal
      hDreadIso hDreadMeas hDreadVal (hPushAt (rad j) (hRadLe j))
  have readMidActual (j : ℕ) :=
    readMid j a ha f Read Dread hSource hTarget hf hfi hIso hForward hReadIso hReadVal
      hDreadIso hDreadMeas hDreadVal (hPushAt (mid j) (hMidLe j))
  let nativeView (w : Lp Z0 2 μ) (z : V) := restore (lith (rValue w z))
  have hReadAgrees (t : ℝ) (ht : t ≤ t₀) (G₀ : Lp Z0 2 μ →L[ℝ] Lp F 2 (vol.restrict (O t)))
      (hG₀ : ∀ w, (fun z => G₀ w z) =ᵐ[μball t] nativeView w)
      (v : Lp ad 2 phys) (w : Lp Z0 2 μ)
      (hv : (fun z => v z) =ᵐ[phys] rValue w) :
      (fun z => G₀ w z) =ᵐ[vol.restrict (O t)] fun z => restore (lith (v z)) := by
    apply (hFlatAC ht).ae_eq
    refine (hG₀ w).trans (ae_mono (hPhysBallLe ht) ?_)
    exact hv.mono fun z hz => congrArg (fun v : ad => restore (lith v)) hz.symm

  have hStage (j : ℕ) (hj : j ≤ s-1) :
      ∃ u : List (Fin 4) → Lp F 2 (vol.restrict (O (rad j))),
        Weak (O (rad j)) (j+2) u ∧
        ((fun z : V => u [] z) =ᵐ[vol.restrict (O (rad j))] fun z => restore (lith (uG z))) ∧
        ∀ word, word.length ≤ j+2 → ‖u word‖ ≤ bound j * Real.sqrt energy := by
    induction j with
    | zero =>
      obtain ⟨G₀, hG₀, _, _, supply⟩ := readMainActual 0
      obtain ⟨read, readZero, readBound, _, readWeak⟩ := supply 2 (X 2) (hX 2)
      refine ⟨fun word => read word x, readWeak x, ?_, ?_⟩
      · change (fun z : V => read [] x z) =ᵐ[vol.restrict (O (rad 0))]
            fun z => restore (lith (uG z))
        rw [readZero x]
        exact hReadAgrees (rad 0) (hRadLe 0) G₀ hG₀ uG (x.val.ofLp 0) huG
      · intro word hword
        apply le_sqrt_energy (norm_nonneg _) (hDmain 0 2).le henergy
        apply (readBound word hword x).trans
        apply mul_le_mul_of_nonneg_left _ (hDmain 0 2).le
        exact le_trans
          (Finset.sum_le_sum fun i _ => hMonotone (x.val.ofLp i) (hBallTargetSub (hRadLe 0)))
          hExEnergy
    | succ j ih =>
      have hjlt : j < s-1 := by omega
      let Jstage : Fin (s-1) := ⟨j, hjlt⟩
      obtain ⟨u, hu, hu0, huStageBound⟩ := ih (by omega)
      obtain ⟨Gmain, hGmain, _, hGmainCore, readMainJets⟩ := readMainActual j
      obtain ⟨readLow, readLowZero, _, _, readLowWeak⟩ := readMainJets 2 (X 2) (hX 2)
      let dx (i : Fin 4) := readLow [i]
      have hdx (x' : X 2) (i : Fin 4) (v : V → F)
          (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) (ht : tsupport v ⊆ O (rad j)) :
          (∫ z : V, inner ℝ (dx i x' z) (v z) ∂vol.restrict (O (rad j))) =
            -(∫ z : V, inner ℝ (Gmain (x'.val.ofLp 0) z) (grad v i z)
              ∂vol.restrict (O (rad j))) := by
        have hh := readLowWeak x' [] i (by simp) v hv hc ht
        simpa only [dx, readLowZero x'] using hh
      have huMainZero : (fun z : V => u [] z) =ᵐ[vol.restrict (O (rad j))]
          fun z => Gmain (x.val.ofLp 0) z :=
        hu0.trans (hReadAgrees (rad j) (hRadLe j) Gmain hGmain uG (x.val.ofLp 0) huG).symm
      obtain ⟨ajet, _, _, hAj, perturbJets⟩ := perturb Jstage a ha f hSource hTarget hf hfi
        hIso hForward (hPushAt (rad j) (hRadLe j)) XA hXA A aH DA hA hAvalue
        (X 2) (X 0) (hX 2) (hX 0) L₀ Nref Gmain dx hGmainCore hDifference hdx
      obtain ⟨out, hOut, _, hOut0, hOutBounds⟩ := perturbJets x u hu huMainZero
      have hAjEach (i : Fin 4) (word : List (Fin 4)) (hw : word.length ≤ s) :
          ‖ajet i word‖ ≤ Real.sqrt (Cp Jstage * aEnergy) := by
        apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
        rw [Real.sq_sqrt (mul_nonneg (hCp Jstage).le haEnergy)]
        exact (hAj i word hw).trans
          (mul_le_mul_of_nonneg_left (hAenergyAt (rad j)) (hCp Jstage).le)
      let aMass : ℝ :=
        ∑ i : Fin 4, ∑ k : Fin (s+1), ∑ w : Fin k.val → Fin 4, ‖ajet i (List.ofFn w)‖
      have haMass : 0 ≤ aMass :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
      have haBound : aMass ≤ aBound Jstage := by
        calc
          aMass ≤ ∑ _ : Fin 4, wordCount s * Real.sqrt (Cp Jstage * aEnergy) :=
            Finset.sum_le_sum fun i _ => mass_le s (ajet i) _ (hAjEach i)
          _ = aBound Jstage := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_ofNat, aBound, mul_assoc]
      have hMassU := mass_le (j+2) u (bound j * Real.sqrt energy) huStageBound
      have hPertBound (word : List (Fin 4)) (hw : word.length ≤ j+1) :
          ‖out word‖ ≤ pScale Jstage (bound j) * Real.sqrt energy := by
        have hABNonneg : 0 ≤ aBound Jstage := haMass.trans haBound
        have hAQ := (sq_le_sq₀ haMass hABNonneg).2 haBound
        have hMassNonneg : 0 ≤
            ∑ k : Fin (j+2+1), ∑ w : Fin k.val → Fin 4, ‖u (List.ofFn w)‖ :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
        calc
          ‖out word‖ ≤ Cp Jstage * (aMass + aMass ^ 2) *
              (∑ k : Fin (j+2+1), ∑ w : Fin k.val → Fin 4, ‖u (List.ofFn w)‖) :=
            hOutBounds word hw
          _ ≤ Cp Jstage * (aBound Jstage + aBound Jstage ^ 2) *
              (wordCount (j+2) * (bound j * Real.sqrt energy)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add haBound hAQ) (hCp Jstage).le)
              hMassU hMassNonneg (mul_nonneg (hCp Jstage).le (add_nonneg hABNonneg (sq_nonneg _)))
          _ = _ := by dsimp only [pScale, Jstage]; ring

      -- Subtract the actual difference from the same high native right-hand side.
      obtain ⟨Gmid, hGmid, _, _, readMidJets⟩ := readMidActual j
      obtain ⟨readY, readYZero, readYBound, _, readYWeak⟩ :=
        readMidJets (s-1) (X (s-1)) (hX (s-1))
      have hGCompare (w : Lp Z0 2 μ) : (fun z : V => Gmain w z) =ᵐ[vol.restrict (O (mid j))]
          fun z => Gmid w z := by
        have hOnMid : (fun z : V => Gmain w z) =ᵐ[μball (mid j)] nativeView w :=
          ae_mono (hPhysBallMono (hMidLt j).le) (hGmain w)
        exact (hFlatAC (hMidLe j)).ae_eq (hOnMid.trans (hGmid w).symm)
      have hOutSlot : out [] = Gmid (((L₀-Nref) x).val.ofLp 0) :=
        Lp.ext (hOut0.trans (hGCompare _))
      have hDiffLp : ((L₀-Nref) x).val.ofLp 0 =
          (L₀ x).val.ofLp 0 - (Nref x).val.ofLp 0 := by
        rw [sub_apply]
        rfl
      let sourceLit : List (Fin 4) → Lp F 2 (vol.restrict (O (mid j))) :=
        fun word => readY word y - out word
      have hSourceLit : Weak (O (mid j)) (j+1) sourceLit := by
        apply weak_sub _ hOut
        intro word i hi
        exact readYWeak y word i (by omega)
      have hSourceLitValue : sourceLit [] = Gmid ((Nref x).val.ofLp 0) := by
        change readY [] y - out [] = _
        rw [readYZero y, hOutSlot, hDiffLp, map_sub, hy, sub_sub_cancel]
      have hSourceLit0 : (fun z : V => sourceLit [] z) =ᵐ[vol.restrict (O (mid j))]
          fun z => restore (lith (fG z)) := by
        rw [hSourceLitValue]
        exact hReadAgrees (mid j) (hMidLe j) Gmid hGmid fG ((Nref x).val.ofLp 0) hfG
      obtain ⟨source, hSourceJets, hSourceAE, hSourceNorm⟩ :=
        weak_postcompose restore.symm sourceLit hSourceLit
      have hSource0 : (fun z : V => source [] z) =ᵐ[vol.restrict (O (mid j))]
          fun z => lith (fG z) := by
        filter_upwards [hSourceAE [], hSourceLit0] with z hz hz'
        rw [hz, hz', LinearIsometryEquiv.symm_apply_apply]
      have hYnorm (word : List (Fin 4)) (hw : word.length ≤ j+1) :
          ‖readY word y‖ ≤ Real.sqrt (Dmid j (s-1)) * Real.sqrt energy := by
        apply le_sqrt_energy (norm_nonneg _) (hDmid j (s-1)).le henergy
        apply (readYBound word (by omega) y).trans
        apply mul_le_mul_of_nonneg_left _ (hDmid j (s-1)).le
        exact le_trans (Finset.sum_le_sum fun i _ =>
          hMonotone (y.val.ofLp i) (hBallTargetSub (hMidLe j))) hEyEnergy
      have hSourceBound (word : List (Fin 4)) (hw : word.length ≤ j+1) :
          ‖source word‖ ≤ (Real.sqrt (Dmid j (s-1)) + pScale Jstage (bound j)) * Real.sqrt energy := by
        rw [hSourceNorm]
        calc
          ‖sourceLit word‖ ≤ ‖readY word y‖ + ‖out word‖ := norm_sub_le _ _
          _ ≤ _ := by rw [add_mul]; exact add_le_add (hYnorm word hw) (hPertBound word hw)
      have hSrcMass := mass_le (j+1) source _ hSourceBound
      have hSourceForPde (word : List (Fin 4)) (i : Fin 4) (hw : word.length < j+1)
          (v : V → F) (hv : ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O (mid j)) :=
        hSourceJets word i hw v hv.1 hv.2.1 hv.2.2
      obtain ⟨v, hv0, hv, hvBound⟩ := elliptic Jstage uG fG hWeak source hSource0 hSourceForPde
      have hvWeak : Weak (O (η * mid j)) (j+1+2) v :=
        fun word i hw test ht hc hs => hv word i hw test ⟨ht, hc, hs⟩
      obtain ⟨vLit, hvLit, hvLitAE, hvLitNorm⟩ := weak_postcompose restore v hvWeak
      have hvLit0 : (fun z : V => vLit [] z) =ᵐ[vol.restrict (O (η * mid j))]
          fun z => restore (lith (uG z)) :=
        (hvLitAE []).trans (hv0.mono fun z hz => congrArg restore hz)
      have hStepEq : bound (j+1) = stepScale Jstage (bound j) := by
        change (if hj' : j < s-1 then stepScale ⟨j, hj'⟩ (bound j) else 1) = _
        rw [dite_eq_left hjlt]
      rw [hRadSucc j]
      refine ⟨vLit, hvLit, hvLit0, ?_⟩
      intro word hw
      rw [hvLitNorm, hStepEq]
      have hvB := hvBound word.length word.get hw
      rw [List.ofFn_get] at hvB
      apply hvB.trans
      calc
        _ ≤ Ce Jstage * (Real.sqrt energy + Real.sqrt (Cref 0) * Real.sqrt energy +
            wordCount (j+1) * ((Real.sqrt (Dmid j (s-1)) + pScale Jstage (bound j)) * Real.sqrt energy)) :=
          mul_le_mul_of_nonneg_left (add_le_add (add_le_add huBound hfBound) hSrcMass) (hCe Jstage).le
        _ = _ := by dsimp only [stepScale, Jstage]; ring

  obtain ⟨jets, hJets, hJetsZero, hJetsNorm⟩ := hStage (s-1) le_rfl
  have hOrder : s - 1 + 2 = s + 1 := by omega
  rw [hOrder] at hJets hJetsNorm
  refine ⟨jets, hJets, hJetsZero, ?_⟩
  intro word hw
  have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hBoundPos _).le (Real.sqrt_nonneg _))).2
    (hJetsNorm word hw)
  simpa only [Cfinal, mul_pow, Real.sq_sqrt henergy] using hsq

end KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryEndReferenceBootstrapOnItsSamePhysicalChart
