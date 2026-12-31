import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceCartanHighColumnHasItsSameTwoStripEnergy
import KnotHolonomy.ProofExecution20261113.OriginalASDSameAxisEndAnchorCarriesH2AndHigherNativeInputs
import KnotHolonomy.ProofExecution20261113.OriginalASDFixedTensorCoordinateSlicesPreserveTheSameOrderedWeakJets

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameTranslatedReferenceCartanForcingRetainsItsTwoStripEnergy

universe u

private theorem substrip_energy_le_same_slot {P F : Type*} [MeasurableSpace P]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {μ : Measure P} {target strip : Set P}
    (hsub : target ⊆ strip) (x : Lp F 2 μ) (z : Lp F 2 (μ.restrict strip))
    (hz : (fun q : P => z q) =ᵐ[μ.restrict strip] fun q => x q) :
    (∫ q in target, ‖x q‖^2 ∂μ) ≤ ‖z‖^2 := by
  have hInt : Integrable (fun q : P => ‖x q‖^2) μ := by
    simpa only [real_inner_self_eq_norm_sq] using (L2.integrable_inner (𝕜 := ℝ) x x)
  calc
    _ ≤ ∫ q in strip, ‖x q‖^2 ∂μ :=
      integral_mono_measure (Measure.restrict_mono hsub le_rfl)
        (Eventually.of_forall (fun q : P => sq_nonneg ‖x q‖))
        (hInt.mono_measure Measure.restrict_le_self)
    _ = _ := by
      rw [← real_inner_self_eq_norm_sq z,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hz] with q hq
      rw [real_inner_self_eq_norm_sq,hq]

set_option linter.style.haveILetI false in
theorem the_original_reference_cartan_column_gives_its_same_translated_weak_forcing_with_two_strip_energy :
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
  let g := S.metricData.metric;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
    (fun e : Bool => e = false) →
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
  let cyl := UnitS3 × Completion.PositiveTime;
  let em := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let off := fun e z => em e z ∉ Set.range (Completion.surfaceMap disk);
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
    (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
    (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    (∀ e (z : cyl) (hz : off e z), 1 < z.2.val → readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    (∀ e q, readTime e q = actualCompletedHeight disk q.val) →
    (∀ e, Continuous (readTime e)) →
    ∀ ζ : ASDAdjoint.CovariantTensor E 0,
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
        (fun q => (⟨q,ζ q 0⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) (region false) →
      (∀ q ∈ region false, ‖ζ q 0‖ = 1 ∧ ∀ v : TangentSpace (𝓡 4) q,
        CovariantSobolev.jetAt ad g Dref.val ζ 1 q (fun _ => v) = 0) →
      let χ : P → ℝ := by
        classical
        exact fun q => if q ∈ region false then Real.smoothTransition (readTime false q-2) else 0;
      let cR : ASDAdjoint.CovariantTensor E 0 := fun q => χ q • ζ q;
      let Δref := scalarNativeDeltaCore E S.adjoint g S.reference.val.val Dref;
      let fR := fun q : P => (S.weight q)⁻¹ • Δref cR q;
      let J := S.adjoint;
      let μ := S.measure;
      let Aref := S.reference.val.val;
      let b := ASDDomains.coefficientBasis;
      let Tensor := ASDAdjoint.CovariantTensor E 0;
      let Jet := fun k : ℕ => ASDDomains.JetSpace μ 0 k;
      let Native := fun k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
      let Sob := fun k : ℕ => ASDDomains.Sobolev E J S.atlas g μ Aref Dref 0 k;
      let Core := fun k : ℕ => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 k;
      let jet := fun (k : ℕ) (a : Core k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 k a;
      let coeff := fun (T : Tensor) (j : ℕ) => CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) T j;
      ∀ (X : (k : ℕ) → Submodule ℝ (Jet k)),
        (∀ k, (X k : Set (Jet k)) = Native k) →
        ∀ (encY : X 0 ≃ₜ Sob 0) (readY : X 0 → Tensor) (gRef : ℝ →L[ℝ] X 0),
          (∀ y, (encY y).val = y.val) →
          (∀ y, ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 0 0 S.weight (encY y) (readY y)) →
          (∀ c : ℝ, ∀ᵐ q ∂μ, readY (gRef c) q 0 = Δref (c • cR) q 0) →
          let strip := fun s : Bool × ℕ => {q : P | q ∈ region s.1 ∧
            readTime s.1 q ∈ Set.Ioo ((5/4 : ℝ) + s.2) (13/4 + s.2)};
          let allowed : Finset (Bool × ℕ) := {(false,0),(false,1)};
          let Z := fun j : ℕ => CovariantSobolev.JetValue (n := 4)
            (r := ASDDomains.coefficientDimension) 0 j;
          ∃ (core : ∀ k : ℕ, Core k) (gHigh : ∀ k : ℕ, ℝ →L[ℝ] X k),
            (∀ k, (core k).val.val = fR) ∧
            (∀ k (c : ℝ), (gHigh k c).val = c • jet k (core k)) ∧
            (∀ (k : ℕ) (down : X k →L[ℝ] X 0),
              (∀ y, (down y).val.ofLp 0 = y.val.ofLp 0) →
              down.comp (gHigh k) = gRef) ∧
            ∀ k : ℕ, ∃ Dshell > (0 : ℝ),
              let V := Model 4;
              let vol := (volume : Measure V);
              let rank := Module.finrank ℝ ad;
              let F := EuclideanSpace ℝ (Fin rank);
              let Coord := EuclideanSpace ℝ (TensorHSReadout.Index 4 rank 0);
              let lith := (stdOrthonormalBasis ℝ ad).repr;
              let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
              let Weak := fun (W : Set V) (A : Type) [NormedAddCommGroup A] [InnerProductSpace ℝ A]
                (jets : List (Fin 4) → Lp A 2 (vol.restrict W)) =>
                ∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
                  ∀ v : V → A, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ W →
                    (∫ z : V, inner ℝ (jets (i :: word) z) (v z) ∂(vol.restrict W)) =
                      -(∫ z : V, inner ℝ (jets word z) (fderiv ℝ v z (d i)) ∂(vol.restrict W));
              ∀ (s : Completion.Surface disk),
                let C := S.atlas.charts s;
                let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
                let inc : Off → V := Subtype.val;
                let pc := fun z : Off => ASDAdjoint.coverPoint ν C.chart z;
                let ρ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s);
                ∀ W : Set V, IsOpen W →
                let flat := vol.restrict W;
                let phys := flat.withDensity (fun z => ENNReal.ofReal (ρ z));
                let mZ := ((vol.comap inc).withDensity (fun z => ENNReal.ofReal (ρ z.val))).restrict (inc ⁻¹' W);
                ∀ (f : P → P) (target : Set P) (index : Bool × ℕ), target ⊆ strip index →
                  ∀ (down : X k →L[ℝ] X 0), (∀ y, (down y).val.ofLp 0 = y.val.ofLp 0) →
                  ∀ (R₀ : Off → Z 0 →L[ℝ] ad) (G₀ : Lp (Z 0) 2 μ →L[ℝ] Lp ad 2 phys)
                    (change₀ : Off → Z 0 →L[ℝ] Coord) (Dread : ℝ),
                    0 < Dread →
                    (∀ z : Off, z.val ∈ W → ∀ y : Z 0,
                      change₀ z y = (WithLp.toLp 2 (fun i : TensorHSReadout.Index 4 rank 0 =>
                        lith (R₀ z y) i.2) : Coord)) →
                    (∀ b : Lp (Z 0) 2 μ,
                      (fun z : Off => G₀ b z.val) =ᵐ[mZ] fun z => R₀ z (b (f (pc z)))) →
                    ∀ (read : List (Fin 4) → X k →L[ℝ] Lp Coord 2 flat),
                      (∀ x : X k, (fun z : Off => read [] x z.val) =ᵐ[mZ]
                        fun z => change₀ z (x.val.ofLp 0 (f (pc z)))) →
                      (∀ x : X k, Weak W Coord (fun word => read word x)) →
                      (∀ word, word.length ≤ k → ∀ x : X k, ‖read word x‖ ^ 2 ≤
                        Dread * ∑ j : Fin (k+1), ∫ q in target, ‖x.val.ofLp j q‖ ^ 2 ∂μ) →
                      ∀ c : ℝ, ∃ jets : List (Fin 4) → Lp F 2 flat,
                        Weak W F jets ∧
                        ((fun z : Off => jets [] z.val) =ᵐ[mZ] fun z => lith (G₀ ((gRef c).val.ofLp 0) z.val)) ∧
                        (∀ word, word.length ≤ k →
                          ‖jets word‖^2 ≤ (Dread * Dshell) * c^2 *
                            (if index ∈ allowed then (1 : ℝ) else 0)) ∧
                        (index ∉ allowed → ∀ word, word.length ≤ k → jets word = 0)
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

  intro E g Dref ad hGeom hRegular Adj AdjV Tan AdjMap TanMap preferredAdj fixedAdj
    preferredTan fixedTan hFrames cyl em off region readTime hOpen hDis hRegion hTimeRead
    hReadHeight hTimeContinuous ζ hζ hζPar χ cR Δref fR J μ Aref b Tensor Jet Native Sob Core jet coeff
    X hX encY readY gRef hEnc hPhys hRef strip allowed Z
  obtain ⟨core,gHigh,hCore,hHigh,hDown,hEnergy⟩ :=
    OriginalASDReferenceCartanHighColumnHasItsSameTwoStripEnergy.the_original_high_reference_cartan_column_is_supported_on_the_same_two_incoming_strips
      S hGeom hRegular hFrames region readTime hOpen hDis hRegion hTimeRead hReadHeight hTimeContinuous
      ζ hζ hζPar X hX encY readY gRef hEnc hPhys hRef
  refine ⟨core,gHigh,hCore,hHigh,hDown,?_⟩
  intro k
  obtain ⟨Dshell,hDShell,hShell⟩ := hEnergy k
  refine ⟨Dshell,hDShell,?_⟩
  intro V vol rank F Coord lith d Weak s C Off inc pc ρ W hW flat phys mZ f target index hTarget
    down hDownZero R₀ G₀ change₀ Dread hDread hScalar hG read hRead hWeak hReadBound c
  obtain ⟨slots,hSlotRead,_,hStripBound⟩ := hShell c
  have hNativeBound : (∑ j : Fin (k+1), ∫ q in target, ‖(gHigh k c).val.ofLp j q‖^2 ∂μ) ≤
      Dshell * c^2 * (if index ∈ allowed then (1 : ℝ) else 0) := by
    refine le_trans ?_ (hStripBound index)
    apply Finset.sum_le_sum
    intro j _
    exact substrip_energy_le_same_slot hTarget ((gHigh k c).val.ofLp j) (slots j index) (hSlotRead j index)
  obtain ⟨take,hTake,_,hWeakTake⟩ :=
    OriginalASDFixedTensorCoordinateSlicesPreserveTheSameOrderedWeakJets.the_actual_tensor_coordinate_slices_preserve_ordered_weak_jets_and_local_l2_energy
      rank
  let empty : Fin 0 → Fin 4 := fun i => Fin.elim0 i
  let jets := fun word => (take 0 empty).compLp (read word (gHigh k c))
  have hOut := hWeakTake 0 empty W k (fun word => read word (gHigh k c))
    (fun word i hi v hv => hWeak (gHigh k c) word i hi v hv.1 hv.2.1 hv.2.2)
  have hOff : IsOpen Off := C.offAxis_open
  have hInc : MeasurableEmbedding inc := MeasurableEmbedding.subtype_coe hOff.measurableSet
  have hOW : ∀ᵐ z ∂mZ, z.val ∈ W := ae_restrict_mem (hW.measurableSet.preimage hInc.measurable)
  have hIncQ : Measure.QuasiMeasurePreserving inc mZ flat := by
    have hEq : mZ = (flat.comap inc).withDensity (fun z => ENNReal.ofReal (ρ z.val)) := by
      dsimp only [mZ,flat]
      rw [restrict_withDensity (hW.measurableSet.preimage hInc.measurable),hInc.comap_restrict]
    have hAC : mZ ≪ flat.comap inc := by
      rw [hEq]
      exact withDensity_absolutelyContinuous _ _
    have hBase : Measure.QuasiMeasurePreserving inc (flat.comap inc) flat := by
      refine ⟨hInc.measurable,?_⟩
      rw [map_comap_subtype_coe hOff.measurableSet]
      exact Measure.restrict_le_self.absolutelyContinuous
    exact hBase.mono_left hAC
  have hLow : down (gHigh k c) = gRef c :=
    congrArg (fun L : ℝ →L[ℝ] X 0 => L c) (hDown k down hDownZero)
  have hLowValue : (gHigh k c).val.ofLp 0 = (gRef c).val.ofLp 0 :=
    (hDownZero (gHigh k c)).symm.trans (congrArg (fun y : X 0 => y.val.ofLp 0) hLow)
  have hOutBound (word : List (Fin 4)) (hw : word.length ≤ k) :
      ‖jets word‖^2 ≤ (Dread * Dshell) * c^2 * (if index ∈ allowed then (1 : ℝ) else 0) := calc
    _ ≤ ‖read word (gHigh k c)‖^2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hOut.2.2.1 word)
    _ ≤ Dread * (∑ j : Fin (k+1), ∫ q in target, ‖(gHigh k c).val.ofLp j q‖^2 ∂μ) :=
      hReadBound word hw (gHigh k c)
    _ ≤ Dread * (Dshell * c^2 * (if index ∈ allowed then (1 : ℝ) else 0)) :=
      mul_le_mul_of_nonneg_left hNativeBound hDread.le
    _ = _ := by ring
  refine ⟨jets,?_,?_,hOutBound,?_⟩
  · intro word i hi v hv hc hs
    exact hOut.1 word i hi v ⟨hv,hc,hs⟩
  · have hOutRead := hIncQ.ae_eq_comp (hOut.2.1 [])
    filter_upwards [hOW,hOutRead,hRead (gHigh k c),hG ((gRef c).val.ofLp 0)] with z hz hOutAt hReadAt hGAt
    change jets [] z.val = take 0 empty (read [] (gHigh k c) z.val) at hOutAt
    rw [hOutAt,hReadAt,hLowValue]
    let value : Z 0 := (gRef c).val.ofLp 0 (f (pc z))
    change take 0 empty (change₀ z value) = lith (G₀ ((gRef c).val.ofLp 0) z.val)
    calc
      _ = take 0 empty (WithLp.toLp 2 (fun i : TensorHSReadout.Index 4 rank 0 =>
          lith (R₀ z value) i.2) : Coord) := congrArg (take 0 empty) (hScalar z hz value)
      _ = lith (R₀ z value) := by
        apply PiLp.ext
        intro i
        exact hTake 0 empty _ i
      _ = _ := (congrArg (fun v : ad => lith v) hGAt).symm
  · intro hout word hw
    have hs : ‖jets word‖^2 ≤ 0 := by simpa [hout] using hOutBound word hw
    have hn := (sq_le_sq₀ (norm_nonneg (jets word)) (by norm_num : 0 ≤ (0 : ℝ))).mp (by simpa using hs)
    exact norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))

end KnotHolonomy.ProofExecution20261113.OriginalASDSameTranslatedReferenceCartanForcingRetainsItsTwoStripEnergy
