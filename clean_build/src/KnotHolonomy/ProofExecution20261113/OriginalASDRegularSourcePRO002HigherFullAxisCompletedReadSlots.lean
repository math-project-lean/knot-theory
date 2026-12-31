import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisWeakDensityTransport
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002HigherOriginalBracketRows
open OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002HigherFullAxisWeakDensityTransport
open scoped Topology ContDiff Manifold ENNReal BigOperators InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 180000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisCompletedReadSlots
universe u

/-- The actual source and both actual target native submodules carry fixed
bounded full-axis twelve-coordinate reads. At every order the source reads
retain their original core derivatives, and the target read retains every
literal normalized physical representative in flat volume. This is a forward
read of admitted original objects; no native return is assumed or concluded. -/
theorem same_original_native_source_and_target_have_their_full_axis_twelve_read_slots :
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
  S.GeometryConditions → 0 < ν →
  let Aref := S.reference.val.val;
  ∀ (s : Completion.Surface disk) (q0 : P),
    let chart := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν chart.chart;
    let Off := ASDAdjoint.OffAxisSource (G := G) ν chart.chart;
    let pc := fun z : Off => ASDAdjoint.coverPoint ν chart.chart z;
    let ec := originalComplementAdaptedChart G chart.chart q0;
    let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let basis := stdOrthonormalBasis ℝ ad;
    let lit := fun (p : ℕ) (T : ASDAdjoint.CovariantTensor E p) (z : Off) =>
      (WithLp.toLp 2 (fun i : TensorHSReadout.Index 4 (Module.finrank ℝ ad) p =>
        basis.repr (chart.fiberIsometry z (T (pc z)
          (fun j => ASDAdjoint.coverTangent ν chart.chart z (dir (i.1 j))))) i.2) : FullRead p);
    ∀ (hcolor : Module.finrank ℝ ad = 3) (W : Set (Model 4)),
      IsOpen W → IsCompact (closure W) → closure W ⊆ U →
      (∀ z : Off, z.val ∈ closure W → pc z ∈ ec.target) →
      let flat := (volume : Measure (Model 4)).restrict W;
      ∀ (k : ℕ), 1 ≤ k →
      ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace μ k))
        (TY : Submodule ℝ (ASDLinearization.TargetSpace μ k))
        (hSX : (SX : Set _) = ASDLinearization.SourceSet E J S.atlas g μ S.reference Dref k)
        (hTY : (TY : Set _) = ASDLinearization.TargetSet E J S.atlas g μ S.reference Dref k),
      ∃ (J0 : SX →L[ℝ] Lp Twelve 2 flat)
        (JD : Fin 4 → SX →L[ℝ] Lp Twelve 2 flat)
        (R : TY →L[ℝ] Lp Twelve 2 flat),
        (∀ (b0 : ASDLinearization.InputCore E J S.atlas g μ S.reference Dref k) (x : SX),
          x.val = ASDDomains.jetMap E J S.atlas g μ Aref Dref 1 k b0 →
          let theta := originalOrbifoldTensorLift E chart 1 b0.val.val (b0.property s);
          let read := fun z => tensorBodyRead (theta z);
          ContDiffOn ℝ ∞ read W ∧ ((fun z => J0 x z) =ᵐ[flat] read) ∧
          ∀ i : Fin 4, (fun z => JD i x z) =ᵐ[flat]
            fun z => fderiv ℝ read z (dir i)) ∧
        (∀ (x : SX) (i : Fin 4) (v : Model 4 → Twelve), ContDiff ℝ ∞ v →
          HasCompactSupport v → tsupport v ⊆ W →
          (∫ z : Model 4, inner ℝ (JD i x z) (v z) ∂flat) =
            -(∫ z : Model 4, inner ℝ (J0 x z) (fderiv ℝ v z (dir i)) ∂flat)) ∧
        (∀ (y : TY)
          (u0 : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 0 (k-1))
          (u2 : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 2 (k-1)),
          y.val = WithLp.toLp 2 (u0.val,u2.val) →
          ∀ (T0 : ASDAdjoint.CovariantTensor E 0) (T2 : ASDAdjoint.CovariantTensor E 2),
          ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 0 (k-1) (fun _ => 1) u0 T0 →
          ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 2 (k-1) (fun _ => 1) u2 T2 →
          ∀ᵐ z ∂flat, ∃ hz : z ∈ Off,
            R y z = scalarReadTwelve hcolor (lit 0 T0 ⟨z,hz⟩) +
              twoReadTwelve hcolor (lit 2 T2 ⟨z,hz⟩)) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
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
  intro E J g Dref μ ad hGeom hNu Aref s q0 chart U Off pc ec dir basis lit
    hcolor W hW hCompact hWU hTarget flat k hK SX TY hSX hTY
  have hWU' : W ⊆ U := subset_closure.trans hWU
  let X0 := originalNativeSobolevSubmodule S 0 (k-1)
  let X2 := originalNativeSobolevSubmodule S 2 (k-1)
  have hX0 := originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 0 (k-1)
  have hX2 := originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 2 (k-1)
  let Y0 : TY →L[ℝ] X0 :=
    ((actualOriginalTargetScalarJetProjection S k).comp TY.subtypeL).codRestrict X0 (fun y => by
      change (WithLp.ofLp y.val).1 ∈ (X0 : Set _)
      rw [hX0]
      apply actual_original_target_scalar_jet_mem_sobolev_set S k y.val
      rw [←hTY]
      exact y.property)
  let Y2 : TY →L[ℝ] X2 :=
    ((actualOriginalTargetTwoFormJetProjection S k).comp TY.subtypeL).codRestrict X2 (fun y => by
      change (WithLp.ofLp y.val).2 ∈ (X2 : Set _)
      rw [hX2]
      apply actual_original_target_two_form_jet_mem_sobolev_set S k y.val
      rw [←hTY]
      exact y.property)
  obtain ⟨C1,hC1,r1,hb1,hc1,hw1,hz1,hp1⟩ :=
    OriginalASDCompletedNativeTensorsHaveTheirActualFiniteFullCoverWeakCoordinateJets.the_same_completed_native_tensor_has_all_bounded_ordered_full_cover_weak_jets
      S hNu hGeom s q0 1 k W hW hCompact hWU hTarget SX hSX
  obtain ⟨C0,hC0,r0,hb0,hc0,hw0,hz0,hp0⟩ :=
    OriginalASDCompletedNativeTensorsHaveTheirActualFiniteFullCoverWeakCoordinateJets.the_same_completed_native_tensor_has_all_bounded_ordered_full_cover_weak_jets
      S hNu hGeom s q0 0 (k-1) W hW hCompact hWU hTarget X0 hX0
  obtain ⟨C2,hC2,r2,hb2,hc2,hw2,hz2,hp2⟩ :=
    OriginalASDCompletedNativeTensorsHaveTheirActualFiniteFullCoverWeakCoordinateJets.the_same_completed_native_tensor_has_all_bounded_ordered_full_cover_weak_jets
      S hNu hGeom s q0 2 (k-1) W hW hCompact hWU hTarget X2 hX2
  let e := oneReadTwelve hcolor
  let sig := e.toContinuousLinearEquiv.toContinuousLinearMap
  let sigInv := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let tau0 := scalarReadTwelve hcolor
  let tau2 := twoReadTwelve hcolor
  let J0 : SX →L[ℝ] Lp Twelve 2 flat := (sig.compLpL 2 flat).comp (r1 [])
  let JD (i : Fin 4) : SX →L[ℝ] Lp Twelve 2 flat := (sig.compLpL 2 flat).comp (r1 [i])
  let R : TY →L[ℝ] Lp Twelve 2 flat :=
    (tau0.compLpL 2 flat).comp ((r0 []).comp Y0) +
      (tau2.compLpL 2 flat).comp ((r2 []).comp Y2)
  let coeff := fun (p : ℕ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ad) =>
    (WithLp.toLp 2 (fun i : TensorHSReadout.Index 4 (Module.finrank ℝ ad) p =>
      basis.repr (T (fun j => dir (i.1 j))) i.2) : FullRead p)
  have hOne (T : CoverOneTensor) : sig (coeff 1 T) = tensorBodyRead T := by
    apply PiLp.ext
    rintro ⟨c,i⟩
    rw [tensorBodyRead_has_all_twelve_literal_coordinates]
    change oneReadTwelve hcolor (coeff 1 T) (c,i) = _
    rw [oneReadTwelve_value]
    simp only [coeff,basis,dir,EuclideanSpace.basisFun_apply]
    rfl
  have hCore (b0 : ASDLinearization.InputCore E J S.atlas g μ S.reference Dref k)
      (x : SX) (hx : x.val = ASDDomains.jetMap E J S.atlas g μ Aref Dref 1 k b0) :
      let theta := originalOrbifoldTensorLift E chart 1 b0.val.val (b0.property s)
      let read := fun z => tensorBodyRead (theta z)
      ContDiffOn ℝ ∞ read W ∧ ((fun z => J0 x z) =ᵐ[flat] read) ∧
      ∀ i : Fin 4, (fun z => JD i x z) =ᵐ[flat]
        fun z => fderiv ℝ read z (dir i) := by
    intro theta read
    have hTheta : ContDiffOn ℝ ∞ theta U :=
      original_orbifold_tensor_lift_smooth E chart 1 b0.val.val (b0.property s)
    have hValues := original_orbifold_tensor_lift_value E chart 1 b0.val.val (b0.property s)
    have hCoreRead := hc1 b0 x hx theta hTheta hValues
    have hReadSmooth : ContDiffOn ℝ ∞ read W := by
      change ContDiffOn ℝ ∞ ((tensorBodyRead : CoverOneTensor → BodyValue) ∘ theta) W
      exact (ContinuousLinearMap.contDiff tensorBodyRead).comp_contDiffOn (hTheta.mono hWU')
    have hEq : (fun z => sig (coeff 1 (theta z))) = read := funext fun z => hOne (theta z)
    have hCoeffEq : (fun z => coeff 1 (theta z)) = fun z => sigInv (read z) := by
      funext z
      change coeff 1 (theta z) = sigInv (tensorBodyRead (theta z))
      rw [←hOne (theta z)]
      exact (e.symm_apply_apply (coeff 1 (theta z))).symm
    have hCoeffSmooth : ContDiffOn ℝ ∞ (fun z => coeff 1 (theta z)) W := by
      rw [hCoeffEq]
      exact sigInv.contDiff.comp_contDiffOn hReadSmooth
    refine ⟨hReadSmooth,?_,?_⟩
    · filter_upwards [sig.coeFn_compLpL (r1 [] x),hCoreRead [] (by simp)] with z hz hr
      change sig.compLpL 2 flat (r1 [] x) z = _
      rw [hz,hr]
      exact hOne (theta z)
    · intro i
      filter_upwards [sig.coeFn_compLpL (r1 [i] x),hCoreRead [i] (by simpa using hK),
        ae_restrict_mem hW.measurableSet] with z hz hr hzW
      change sig.compLpL 2 flat (r1 [i] x) z = _
      rw [hz,hr]
      change sig (fderiv ℝ (fun y => coeff 1 (theta y)) z (dir i)) = _
      rw [←hEq]
      exact (congrArg (fun L => L (dir i))
        ((sig.hasFDerivAt.comp z ((hCoeffSmooth.contDiffAt (hW.mem_nhds hzW)).differentiableAt
          (by simp)).hasFDerivAt).fderiv)).symm
  have hWeak (x : SX) (i : Fin 4) (v : Model 4 → Twelve) (hv : ContDiff ℝ ∞ v)
      (hvC : HasCompactSupport v) (hvW : tsupport v ⊆ W) :
      (∫ z : Model 4, inner ℝ (JD i x z) (v z) ∂flat) =
        -(∫ z : Model 4, inner ℝ (J0 x z) (fderiv ℝ v z (dir i)) ∂flat) := by
    exact same_fixed_isometry_preserves_the_actual_four_weak_derivatives e W (r1 [] x)
      (fun i => r1 [i] x) (fun i v hv hc hs => hw1 x [] i (by simpa only [List.length_nil] using (show 0 < k by omega)) v hv hc hs)
      i v hv hvC hvW
  have hOut (y : TY)
      (u0 : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 0 (k-1))
      (u2 : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 2 (k-1))
      (hy : y.val = WithLp.toLp 2 (u0.val,u2.val))
      (T0 : ASDAdjoint.CovariantTensor E 0) (T2 : ASDAdjoint.CovariantTensor E 2)
      (hP0 : ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 0 (k-1) (fun _ => 1) u0 T0)
      (hP2 : ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 2 (k-1) (fun _ => 1) u2 T2) :
      ∀ᵐ z ∂flat, ∃ hz : z ∈ Off,
        R y z = tau0 (lit 0 T0 ⟨z,hz⟩) + tau2 (lit 2 T2 ⟨z,hz⟩) := by
    have hn0 : (fun q => (Y0 y).val 0 q) =ᵐ[μ] fun q =>
        CFCMetricReadout.originalTensorReadout ad g q ASDDomains.coefficientBasis (T0 q) := by
      change (fun q => (WithLp.ofLp y.val).1 0 q) =ᵐ[μ] _
      rw [hy]
      exact same_original_unweighted_physical_realization_has_its_actual_zero_read S 0 (k-1) u0 T0 hP0
    have hn2 : (fun q => (Y2 y).val 0 q) =ᵐ[μ] fun q =>
        CFCMetricReadout.originalTensorReadout ad g q ASDDomains.coefficientBasis (T2 q) := by
      change (fun q => (WithLp.ofLp y.val).2 0 q) =ᵐ[μ] _
      rw [hy]
      exact same_original_unweighted_physical_realization_has_its_actual_zero_read S 2 (k-1) u2 T2 hP2
    have h0Flat : ∀ᵐ z ∂flat, ∃ hz : z ∈ Off,
        r0 [] (Y0 y) z = lit 0 T0 ⟨z,hz⟩ :=
      same_original_full_cover_weak_read_has_its_flat_almost_everywhere_value
        S hNu s W hW hWU' (fun z => r0 [] (Y0 y) z.val = lit 0 T0 z)
        (hz0 (Y0 y) T0 hn0.symm)
    have h2Flat : ∀ᵐ z ∂flat, ∃ hz : z ∈ Off,
        r2 [] (Y2 y) z = lit 2 T2 ⟨z,hz⟩ :=
      same_original_full_cover_weak_read_has_its_flat_almost_everywhere_value
        S hNu s W hW hWU' (fun z => r2 [] (Y2 y) z.val = lit 2 T2 z)
        (hz2 (Y2 y) T2 hn2.symm)
    filter_upwards [Lp.coeFn_add (tau0.compLpL 2 flat (r0 [] (Y0 y)))
      (tau2.compLpL 2 flat (r2 [] (Y2 y))),tau0.coeFn_compLpL (r0 [] (Y0 y)),
      tau2.coeFn_compLpL (r2 [] (Y2 y)),h0Flat,h2Flat] with z hadd h0 h2 hr0 hr2
    obtain ⟨hzOff,hr0⟩ := hr0
    obtain ⟨_,hr2⟩ := hr2
    refine ⟨hzOff,?_⟩
    change (tau0.compLpL 2 flat (r0 [] (Y0 y)) + tau2.compLpL 2 flat (r2 [] (Y2 y))) z = _
    change (tau0.compLpL 2 flat (r0 [] (Y0 y)) + tau2.compLpL 2 flat (r2 [] (Y2 y))) z = _ at hadd
    change (tau0.compLpL 2 flat (r0 [] (Y0 y))) z = tau0 (r0 [] (Y0 y) z) at h0
    change (tau2.compLpL 2 flat (r2 [] (Y2 y))) z = tau2 (r2 [] (Y2 y) z) at h2
    rw [hadd]
    change (tau0.compLpL 2 flat (r0 [] (Y0 y))) z +
      (tau2.compLpL 2 flat (r2 [] (Y2 y))) z = _
    rw [h0,h2,hr0,hr2]
  exact ⟨J0,JD,R,hCore,hWeak,hOut⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisCompletedReadSlots
