import KnotHolonomy.ProofExecution20261113.OriginalShiftedReferenceResidualHasItsActualSmoothAxisLift
import KnotHolonomy.ProofExecution20261113.OriginalASDSameLocalCokernelRepresentativesGlueAcrossTheActualAtlas
import KnotHolonomy.ProofExecution20261113.OriginalASDActualInhomogeneousWeakEquationEntersItsNormalizedRegularChart
import KnotHolonomy.ProofExecution20261113.OriginalASDSameReferenceCokernelHasEveryActualOrdinaryLocalSection
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarOperatorPreservesTheActualPhysicalSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularLocalFunctionRestoresItsActualCompactCores
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredReciprocalLocalEquationHasEveryOrderedWeakJet
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakDensityHasItsUniqueSmoothPhysicalLocalRepresentative
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFoundation
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceInhomogeneousWeakEquationEntersEveryActualFullAxisCover
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientEndPlateauLocalization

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

open private primal primal_zero_off_support weightedOn restrict_weightedOn RankZeroIndex localColor localColor_inv_coord reciprocal_density_smul from KnotHolonomy.ProofExecution20261113.OriginalASDSameReferenceCokernelHasEveryActualOrdinaryLocalSection

namespace KnotHolonomy.ProofExecution20261113.OriginalShiftedReferenceResidualHasItsActualGlobalScalar

universe u

theorem the_same_shifted_reference_residual_has_a_global_smooth_orbifold_scalar :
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
    ∃ w : T,
      CovariantSobolev.SmoothTensor ad w ∧ ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 w ∧
      (∀ᵐ p : P ∂μ, coef w p = zeroY v p)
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
  obtain ⟨v₀,hCFC,hAxis⟩ :=
    OriginalShiftedReferenceResidualHasItsActualSmoothAxisLift.the_same_shifted_reference_residual_has_an_actual_smooth_local_lift_at_every_axis_point
      S hGeom hAdj hTan Y hY y hTest
  have hNative : coef v₀ = fun p : P => zeroY y p := funext hCFC
  let jet (v : Tensor) (j : ℕ) :=
    CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) v j
  have hZ (v : Tensor) (q : P) : jet v 0 q = coef v q := by
    change CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) v 0 q = _
    rw [original_zero_weighted_jet_eq_weighted_tensor E J g Aref Dref v]
    apply PiLp.ext
    intro idx
    exact one_mul _
  let jetTrace := scalarSecondJetTrace ASDDomains.coefficientDimension
  have hDelta (a : Core) : MemLp (coef (Δref a.val.val)) 2 μ := by
    have h2 : MemLp (jet a.val.val 2) 2 μ := a.val.property.2 (2 : Fin 3)
    let j₂ := h2.toLp _
    refine (memLp_congr_ae ?_).mp (Lp.memLp (jetTrace.compLpL 2 μ j₂))
    filter_upwards [jetTrace.coeFn_compLpL j₂,h2.coeFn_toLp] with q hq hq'
    have h₂ : j₂ q = jet a.val.val 2 q := hq'
    rw [hq]
    change jetTrace (j₂ q) = coef (Δref a.val.val) q
    rw [h₂,← hZ]
    change scalarSecondJetTrace ASDDomains.coefficientDimension
      (CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) a.val.val 2 q) =
      CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) (Δref a.val.val) 0 q
    rw [original_zero_weighted_jet_eq_weighted_tensor]
    exact original_scalar_delta_core_trace_readout E J g Aref Dref a.val.val a.val.property.1 q
  have hGreen (a : Core) (ha : ∃ Kc : Set M, IsCompact Kc ∧
        ∀ p : P, p.val ∉ Kc → a.val.val p = 0) :
      MemLp (coef a.val.val) 2 μ ∧ MemLp (coef (Δref a.val.val)) 2 μ ∧
      (∫ p : P, inner ℝ (coef v₀ p) (coef (Δref a.val.val) p) ∂μ) =
        ∫ p : P, inner ℝ (coef (-v₀) p) (coef a.val.val p) ∂μ := by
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
    have heq : coef (-v₀) = fun q : P => -(zeroY y q) := by
      funext q
      exact (map_neg (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b)
        (v₀ q)).trans (congrArg Neg.neg (hCFC q))
    rw [hNative,heq]
    simp only [inner_neg_left]
    refine (eq_neg_of_add_eq_zero_left hZero).trans ?_
    symm
    apply MeasureTheory.integral_neg
  let Aux : ASDSetup.Raw.{u} disk ν omega := { S with weight := fun _ => 1 }
  have hAux : Aux.GeometryConditions :=
    ⟨hGeom.order_admissible,hGeom.metric,hGeom.volume,hGeom.ambient_smooth,hGeom.ambient_su2,
     hGeom.parallelReduction,hGeom.angular,hGeom.normalReference,hGeom.ends,hGeom.atlasReduction,
     hGeom.coverConnection⟩
  have hWeightSmooth : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ Aux.weight := contMDiff_const
  have hPos (q : P) : 0 < Aux.weight q := Real.zero_lt_one
  have hv₀ : MemLp (coef v₀) 2 μ := by
    rw [hNative]
    exact Lp.memLp (zeroY y)
  have hn₀ : MemLp (coef (-v₀)) 2 μ := by
    have hv : coef (-v₀) = fun q : P => -(coef v₀ q) := by
      funext q
      exact map_neg (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b) (v₀ q)
    rw [hv]
    exact hv₀.neg
  have hΩGreen (Ω : Set P) (T : Tensor) (hSmooth : CovariantSobolev.SmoothTensor ad T)
      (H : Set P) (hH : IsCompact H) (hSub : H ⊆ Ω) (hTZero : ∀ q : P, q ∉ H → T q = 0) :
      MemLp (coef T) 2 μ ∧ MemLp (coef (Δref T)) 2 μ ∧
      (∫ p : P, inner ℝ (coef v₀ p) (coef (Δref T) p) ∂(μ.restrict Ω)) =
        ∫ p : P, inner ℝ (coef (-v₀) p) (coef T p) ∂(μ.restrict Ω) := by
    let Kamb : Set (Completion.Ambient disk) := Subtype.val '' H
    have hKamb : IsCompact Kamb := hH.image continuous_subtype_val
    have hAmb (p : P) (hp : p.val ∉ Kamb) : T p = 0 :=
      hTZero p (fun h => hp ⟨p,h,rfl⟩)
    have hOrb : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 T := by
      have hAxis : ∀ x ∈ range (Completion.surfaceMap disk), x ∉ Kamb := by
        intro x hx hx'
        obtain ⟨q,_,rfl⟩ := hx'
        exact q.property hx
      intro s
      let C := S.atlas.charts s
      let cover := ASDGeometry.uniformizingMap G ν C.chart
      let Uc := ASDGeometry.uniformizingSource G ν C.chart
      let F := originalActualOffAxisCoverTensor E J C 0 T
      have hUc : IsOpen Uc := ASDGeometry.uniformizingSource_isOpen G ν C.chart
      have hCover : ContinuousOn cover Uc :=
        C.chart.chart.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
          (fun _ hz => hz)
      have hReadF := original_actual_off_axis_cover_tensor_full_value E J C 0 T
      have hOff := original_actual_off_axis_cover_tensor_is_smooth E J (Nat.ne_of_gt C.positive_order) C 0 T hSmooth
      refine original_smooth_native_tensor_lift_is_orbifold E C 0 T F ?_ hReadF
      intro z hz
      by_cases ho : z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart
      · exact ((hOff z ho).contDiffAt (C.offAxis_open.mem_nhds ho)).contDiffWithinAt
      · have hzAxis : cover z ∈ range (Completion.surfaceMap disk) := by
          by_contra h
          exact ho ⟨hz,h⟩
        have hlocal : ∀ᶠ y in 𝓝 z, cover y ∉ Kamb :=
          (hCover.continuousAt (hUc.mem_nhds hz)).tendsto.eventually
            (hKamb.isClosed.isOpen_compl.mem_nhds (hAxis _ hzAxis))
        have hFzero : F =ᶠ[𝓝 z] (fun _ => 0) := by
          filter_upwards [hlocal] with y hy
          by_cases hyOff : y ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart
          · let y' : ASDAdjoint.OffAxisSource (G := G) ν C.chart := ⟨y,hyOff⟩
            let q := ASDAdjoint.coverPoint ν C.chart y'
            have hq : q ∉ H := fun h => hy ⟨q,h,rfl⟩
            apply ContinuousMultilinearMap.ext
            intro v
            calc
              F y v = C.fiberIsometry y' (T q (fun i => ASDAdjoint.coverTangent ν C.chart y' (v i))) :=
                hReadF y' v
              _ = (0 : OriginalCoverTensorSpace 0) v := by rw [hTZero q hq]; simp
          · change originalActualOffAxisCoverTensor E J C 0 T y = 0
            simp [originalActualOffAxisCoverTensor,hyOff]
        exact (contDiffAt_const.congr_of_eventuallyEq hFzero).contDiffWithinAt
    obtain ⟨a,ha⟩ :=
      OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore.the_same_full_axis_ambient_compact_scalar_is_an_actual_core_value
        S hGeom hAdj hTan T Kamb hKamb hAmb hSmooth hOrb
    have hs : ∀ q : P, q ∉ H → a.val.val q = 0 := by rw [ha]; exact hTZero
    obtain ⟨hW,hΔ,hI⟩ := hGreen a ⟨Kamb,hKamb,by rw [ha]; exact hAmb⟩
    rw [ha] at hW hΔ hI
    have hLocal := (OriginalASDNativeScalarOperatorPreservesTheActualPhysicalSupport.same_normalized_native_scalar_operator_preserves_support_of_the_actual_closed_core_limit
      Aux H hH.isClosed).1 a hs
    have hΔZero (p : P) (hp : p ∉ Ω) : Δref T p = 0 := by
      have hh := hLocal p (fun h => hp (hSub h))
      change (1 : ℝ)⁻¹ • Δref (fun q => (1 : ℝ) • a.val.val q) p = 0 at hh
      simpa only [inv_one,one_smul,ha] using hh
    have hLeft (p : P) (hp : p ∉ Ω) : inner ℝ (coef v₀ p) (coef (Δref T) p) = 0 := by
      have hh : coef (Δref T) p = 0 := by
        dsimp only [coef]
        rw [hΔZero p hp, map_zero]
      rw [hh,inner_zero_right]
    have hRight (p : P) (hp : p ∉ Ω) : inner ℝ (coef (-v₀) p) (coef T p) = 0 := by
      have hh : coef T p = 0 := by
        dsimp only [coef]
        rw [hTZero p (fun h => hp (hSub h)), map_zero]
      rw [hh,inner_zero_right]
    exact ⟨hW,hΔ,(setIntegral_eq_integral_of_forall_compl_eq_zero hLeft).trans
      (hI.trans (setIntegral_eq_integral_of_forall_compl_eq_zero hRight).symm)⟩
  let sec := fun (F : Tensor) (q : P) =>
    (⟨q,F q 0⟩ : TotalSpace ad (ASDAdjoint.Fiber E))
  have hOrd : ∀ q : P, ∃ (U : Set P) (vU : Tensor), IsOpen U ∧ q ∈ U ∧
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞ (sec vU) U ∧
      (∀ᵐ p : P ∂(μ.restrict U), vU p 0 = v₀ p 0) := by
    intro a
    let V := Model 4
    obtain ⟨L,R,Uhat,hUhat,hU0,hCompact,hInside,hDensityS,hDensityP,hLocalWeightS,hLocalWeightP,
        hNativeMap,gram,lower,zBase,hGramS,hGramP,hGram0,hLower,hBaseZero,hNativeOp,hΩ,hTransport⟩ :=
      OriginalASDActualInhomogeneousWeakEquationEntersItsNormalizedRegularChart.the_same_original_scalar_solution_and_its_source_enter_the_actual_normalized_regular_chart
        Aux hAux hWeightSmooth hPos hAdj hTan S.reference S.nativeAdjoint a
    let c := extChartAt (𝓡 4) a
    let Uchart := AdjointTensorChartReadout.chartDomain E J a
    let bF := stdOrthonormalBasis ℝ ad
    let read0 := AdjointTensorChartReadout.localReadout E J (p := 0) g a bF
    let r := Fintype.card RankZeroIndex
    let A := EuclideanSpace ℝ (Fin r)
    let vol := (volume : Measure V)
    let coord := fun x : V => c a + L x
    let back := fun z : V => L.symm (z - c a)
    let cp := fun x : V => c.symm (coord x)
    let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|
    let ρ := fun x : V => jac * AdjointCoordinateDensity.density G g a (coord x)
    let phat := fun _ : V => (1 : ℝ)
    let zero := fun z => zBase z + ContinuousLinearMap.id ℝ A
    have hZero : ContDiffOn ℝ ∞ zero Uhat := hBaseZero.add contDiffOn_const
    let phys := weightedOn vol Uhat ρ
    let box : Set V := {z | ∀ i : Fin 4, z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi}
    let Pcover := primal gram lower zero
    have hSmallBox : Uhat ⊆ box := fun _ hx => (hInside (subset_closure hx)).2
    have hOrdinary : MapsTo coord Uhat Uchart := fun _ hx => (hInside (subset_closure hx)).1
    have hUTarget : Uchart ⊆ c.target := fun _ hz => hz.1
    have hCoordS : ContDiff ℝ ∞ coord := contDiff_const.add L.toContinuousLinearMap.contDiff
    have hBackS : ContDiff ℝ ∞ back :=
      L.symm.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)
    have hBack (x : V) : back (coord x) = x := by
      dsimp [back,coord]
      rw [add_sub_cancel_left, ContinuousLinearEquiv.symm_apply_apply]
    have hCoord (z : V) : coord (back z) = z := by
      dsimp [back,coord]
      rw [ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
    let coordH : V ≃ₜ V :=
      { toEquiv := ⟨coord,back,hBack,hCoord⟩
        continuous_toFun := hCoordS.continuous
        continuous_invFun := hBackS.continuous }
    let tr := trivializationAt ad Adj a
    have hFrameRead (F : Tensor) (z : V) :
        localColor (read0 F z) = tr.continuousLinearMapAt ℝ (c.symm z) (F (c.symm z) 0) := by
      apply localColor.symm.injective
      rw [localColor.symm_apply_apply]
      apply PiLp.ext
      intro i
      have hValue := AdjointTensorChartReadout.localReadout_full_value E J (p := 0) g a bF
      have he := congrArg (fun f : Tensor → V → EuclideanSpace ℝ RankZeroIndex => f F z i) hValue
      have hArg : (fun j : Fin 0 => ChartSmoothMetricFrame.nativeFrame g a z (i.1 j)) = 0 :=
        Subsingleton.elim _ _
      change read0 F z i = inner ℝ
        (tr.continuousLinearMapAt ℝ (c.symm z)
          (F (c.symm z) (fun j : Fin 0 => ChartSmoothMetricFrame.nativeFrame g a z (i.1 j))))
        (bF i.2) at he
      rw [hArg] at he
      exact he.trans (localColor_inv_coord _ _).symm
    let Ω := c.source ∩ c ⁻¹' (coord '' Uhat)
    obtain ⟨uG,fG,hRead,hReadF,_,_,hWeak₀⟩ := hTransport v₀ (-v₀) hv₀ hn₀ (by
      rintro T ⟨hS,H,hH,hSub,hT⟩
      have hI := hΩGreen Ω T hS H hH hSub hT
      have hu : (fun p : P => (1 : ℝ) • Δref (fun q => (1 : ℝ)⁻¹ • T q) p) =
          Δref T := by simp only [inv_one,one_smul]; rfl
      change MemLp (coef T) 2 μ ∧
        MemLp (coef (fun p : P => (1 : ℝ) • Δref (fun q => (1 : ℝ)⁻¹ • T q) p)) 2 μ ∧
        (∫ p : P, inner ℝ (coef v₀ p)
          (coef (fun z : P => (1 : ℝ) • Δref (fun q => (1 : ℝ)⁻¹ • T q) z) p) ∂(μ.restrict Ω)) =
          ∫ p : P, inner ℝ (coef (-v₀) p) (coef T p) ∂(μ.restrict Ω)
      rw [hu]
      exact hI)
    have hNegative : (fun x : V => fG x) =ᵐ[phys] fun x => -(uG x) := by
      filter_upwards [hRead,hReadF] with x hx hy
      have hneg : read0 (-v₀) (coord x) = -(read0 v₀ (coord x)) := by
        exact congrFun (map_neg read0 v₀) (coord x)
      change uG x = R (read0 v₀ (coord x)) at hx
      change fG x = R (read0 (-v₀) (coord x)) at hy
      rw [hy,hx,hneg,map_neg]
    have hWeak (f : V → A) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
        (hfu : tsupport f ⊆ Uhat) :
        (∫ x : V, inner ℝ (uG x) (Pcover f x) ∂phys) = 0 := by
      obtain ⟨hi,hj,he⟩ := hWeak₀ f hf hfc hfu
      let primal₀ := primal gram lower zBase
      change Integrable (fun x : V => inner ℝ (uG x) (primal₀ f x)) phys at hi
      change Integrable (fun x : V => inner ℝ (fG x) (f x)) phys at hj
      change (∫ x : V, inner ℝ (uG x) (primal₀ f x) ∂phys) =
        ∫ x : V, inner ℝ (fG x) (f x) ∂phys at he
      have heq : (fun x : V => inner ℝ (uG x) (Pcover f x)) =ᵐ[phys]
          (fun x => inner ℝ (uG x) (primal₀ f x) - inner ℝ (fG x) (f x)) := by
        filter_upwards [hNegative] with x hx
        have he' : Pcover f x = primal₀ f x + f x := by
          simp only [Pcover,primal₀,primal,zero,ContinuousLinearMap.add_apply,
            ContinuousLinearMap.id_apply,add_assoc]
          rfl
        rw [he',hx,inner_add_right,inner_neg_left,sub_neg_eq_add]
      rw [integral_congr_ae heq, integral_sub hi hj,he,sub_self]
    obtain ⟨outerMax,hMax,hMaxU,allOuter⟩ :=
      OriginalASDMeasuredReciprocalLocalEquationHasEveryOrderedWeakJet.the_same_measured_reciprocal_equation_supplies_all_weak_orders_on_one_physical_ball
        r Uhat (0 : V) hUhat hU0 hSmallBox gram lower zero ρ
          hGramS hGramP hGram0 hLower hZero hDensityS hDensityP
    let radius := outerMax / 2
    have hRadius : 0 < radius := half_pos hMax
    have hRadiusMax : radius < outerMax := half_lt_self hMax
    let outer := Metric.ball (0 : V) radius
    let innerBall := Metric.ball (0 : V) (radius / 2)
    have hOuter : outer ⊆ Uhat :=
      (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall hRadiusMax.le)).trans hMaxU
    have hInnerOuter : innerBall ⊆ outer := Metric.ball_subset_ball (half_lt_self hRadius).le
    have hInner : innerBall ⊆ Uhat := hInnerOuter.trans hOuter
    let physOuter := weightedOn vol outer ρ
    let flatInner := vol.restrict innerBall
    have hOuterMeasure : phys.restrict outer = physOuter :=
      restrict_weightedOn vol ρ Metric.isOpen_ball.measurableSet hOuter
    have huOuter : MemLp (fun x : V => uG x) 2 physOuter := by
      rw [← hOuterMeasure]
      exact (Lp.memLp uG).restrict _
    let uOuter := huOuter.toLp (fun x : V => uG x)
    have huOuterEq : (fun x : V => uOuter x) =ᵐ[physOuter] fun x => uG x := huOuter.coeFn_toLp
    have hOuterWeak (f : V → A)
        (hf : ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ outer) :
        (∫ x : V, inner ℝ (uOuter x) (Pcover f x) ∂physOuter) = 0 := by
      have hAgree : (fun x : V => inner ℝ (uOuter x) (Pcover f x)) =ᵐ[physOuter]
          fun x => inner ℝ (uG x) (Pcover f x) :=
        huOuterEq.mono (fun x hx => congrArg (fun a : A => inner ℝ a (Pcover f x)) hx)
      have hRest : (∫ x : V, inner ℝ (uG x) (Pcover f x) ∂physOuter) = 0 := by
        rw [← hOuterMeasure]
        have hVanish (x : V) (hx : x ∉ outer) : inner ℝ (uG x) (Pcover f x) = 0 := by
          have he : Pcover f x = 0 :=
            primal_zero_off_support gram lower zero (fun h => hx (hf.2.2 h))
          rw [he, inner_zero_right]
        exact (setIntegral_eq_integral_of_forall_compl_eq_zero hVanish).trans
          (hWeak f hf.1 hf.2.1 (hf.2.2.trans hOuter))
      exact (integral_congr_ae hAgree).trans hRest
    obtain ⟨W,hW,_,hJets⟩ := allOuter radius hRadius hRadiusMax uOuter hOuterWeak
    let Rphys : A ≃ₗᵢ[ℝ] ad := R.symm.trans localColor
    obtain ⟨s,hsS,hsRead,_,_⟩ :=
      OriginalASDWeakDensityHasItsUniqueSmoothPhysicalLocalRepresentative.the_actual_weak_density_and_native_weight_recover_the_unique_smooth_physical_local_value
        r Rphys innerBall Metric.isOpen_ball W hJets ρ phat
          (hDensityS.mono hInner) (fun x hx => hDensityP x (hInner hx))
          (hLocalWeightS.mono hInner) (fun x hx => hLocalWeightP x (hInner hx))
    let χ : ContDiffBump (0 : V) := ⟨radius / 4,radius * 3 / 8,by positivity,by linarith⟩
    let small := Metric.ball (0 : V) (radius / 4)
    let thick := Metric.closedBall (0 : V) χ.rOut
    have hThick : thick ⊆ innerBall := Metric.closedBall_subset_ball (by dsimp [thick,χ]; linarith)
    have hSmallThick : small ⊆ thick :=
      Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by dsimp [χ]; linarith))
    have hSmallInner : small ⊆ innerBall := hSmallThick.trans hThick
    have hSmallOuter : small ⊆ outer := hSmallInner.trans hInnerOuter
    have hSmallHat : small ⊆ Uhat := hSmallInner.trans hInner
    have hχSupp : tsupport (χ : V → ℝ) = thick := χ.tsupport_eq
    let cut : V → ad := fun x => χ x • s x
    have hCut : ContDiff ℝ ∞ cut := by
      rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hx : x ∈ innerBall
      · exact χ.contDiff.contDiffAt.smul (hsS.contDiffAt (Metric.isOpen_ball.mem_nhds hx))
      · have hNot : x ∉ tsupport (χ : V → ℝ) := fun h => hx (hThick (hχSupp ▸ h))
        apply (contDiffAt_const (c := (0 : ad))).congr_of_eventuallyEq
        filter_upwards [((isClosed_tsupport (χ : V → ℝ)).isOpen_compl.mem_nhds hNot)] with z hz
        simp [cut, image_eq_zero_of_notMem_tsupport hz]
    have hPlateau (x : V) (hx : x ∈ small) : χ x = 1 :=
      χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
    let colorTest := fun z : V => localColor.symm (cut (back z))
    have hColorTest : ContDiff ℝ ∞ colorTest :=
      localColor.symm.toContinuousLinearMap.contDiff.comp (hCut.comp hBackS)
    let Q := coord '' thick
    have hQC : IsCompact Q := (isCompact_closedBall _ _).image hCoordS.continuous
    have hQU : Q ⊆ Uchart := by
      rintro z ⟨x,hx,rfl⟩
      exact hOrdinary (hInner (hThick hx))
    have hTestSupp : tsupport colorTest ⊆ Q := by
      apply hQC.isClosed.closure_subset_iff.mpr
      intro z hz
      by_contra h
      have hOut : back z ∉ tsupport (χ : V → ℝ) := fun hw => h ⟨back z,hχSupp ▸ hw,hCoord z⟩
      exact (mem_support.mp hz) (by simp [colorTest,cut,image_eq_zero_of_notMem_tsupport hOut])
    obtain ⟨T,_,_,hLocalRead,_,_,_⟩ :=
      OriginalASDRegularLocalFunctionRestoresItsActualCompactCores.the_same_regular_local_function_zero_extends_to_the_actual_two_native_cores
        S hGeom a Q hQC hQU colorTest hColorTest hTestSupp
    let U := c.source ∩ c ⁻¹' (coord '' small)
    let oldU := c.source ∩ c ⁻¹' (coord '' Uhat)
    have hUopen : IsOpen U :=
      (continuousOn_extChartAt (I := 𝓡 4) a).isOpen_inter_preimage
        (isOpen_extChartAt_source a) (coordH.isOpenMap _ Metric.isOpen_ball)
    have hSource : a ∈ c.source := mem_extChartAt_source a
    have hZeroSmall : (0 : V) ∈ small := Metric.mem_ball_self (by positivity)
    have haU : a ∈ U := ⟨hSource,⟨0,hZeroSmall,by simp [coord]⟩⟩
    have hUold : U ⊆ oldU := fun _ h => ⟨h.1, Set.image_mono hSmallHat h.2⟩
    have hUp (p : P) (hp : p ∈ U) : c p ∈ Uchart := by
      obtain ⟨x,hx,hcp⟩ := hp.2
      rw [← hcp]
      exact hOrdinary (hSmallHat hx)
    have hBase (p : P) (hp : p ∈ U) : p ∈ tr.baseSet := by
      have hall : c.symm (c p) ∈ tr.baseSet := (hUp p hp).2
      rwa [c.left_inv hp.1] at hall
    have hSec : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞ (sec T) U := by
      intro p hp
      apply ContMDiffAt.contMDiffWithinAt
      apply (Bundle.Trivialization.contMDiffAt_section_iff (IB := 𝓡 4) (n := ∞) tr (hBase p hp)).2
      have hs0 : ContMDiffAt (𝓡 4) 𝓘(ℝ,ad) ∞ (localColor ∘ colorTest ∘ c) p :=
        localColor.toContinuousLinearMap.contDiff.contDiffAt.contMDiffAt.comp p
          (hColorTest.contDiffAt.contMDiffAt.comp p
            (contMDiffAt_extChartAt' (I := 𝓡 4) (by simpa only [c, extChartAt_source] using hp.1)))
      apply hs0.congr_of_eventuallyEq
      filter_upwards [hUopen.mem_nhds hp] with w hw
      have hReadAt := hFrameRead T (c w)
      rw [c.left_inv hw.1] at hReadAt
      have he : read0 T (c w) = colorTest (c w) := hLocalRead (hUp w hw)
      change (tr ⟨w,T w 0⟩).2 = localColor (colorTest (c w))
      exact ((tr.continuousLinearMapAt_apply_of_mem ℝ (hBase w hw) (T w 0)).symm.trans hReadAt.symm).trans
        (congrArg localColor he)
    let physSmall := phys.restrict small
    have hSmallMeasure : physSmall = weightedOn vol small ρ :=
      restrict_weightedOn vol ρ Metric.isOpen_ball.measurableSet hSmallHat
    have hSmallMeasure' : physOuter.restrict small = physSmall :=
      (restrict_weightedOn vol ρ Metric.isOpen_ball.measurableSet hSmallOuter).trans hSmallMeasure.symm
    have hSmallFlat : physSmall ≪ flatInner := by
      rw [hSmallMeasure]
      exact (withDensity_absolutelyContinuous _ _).trans
        (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hSmallInner le_rfl))
    have hSmallAE : ∀ᵐ x ∂physSmall, x ∈ small := by
      rw [hSmallMeasure]
      exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem Metric.isOpen_ball.measurableSet)
    have hWsmall : (fun x : V => W x) =ᵐ[physSmall] fun x => ρ x • uOuter x :=
      hSmallFlat.ae_eq hW
    have hsSmall : s =ᵐ[physSmall] (fun x => (ρ x * phat x)⁻¹ • Rphys (W x)) :=
      hSmallFlat.ae_eq hsRead
    have huSmall : (fun x : V => uOuter x) =ᵐ[physSmall] fun x => uG x :=
      hSmallMeasure' ▸ ae_restrict_of_ae huOuterEq
    have hReadSmall : (fun x : V => uG x) =ᵐ[physSmall] (fun x => R (read0 v₀ (coord x))) :=
      ae_restrict_of_ae hRead
    have hPair : ∀ᵐ x ∂physSmall, T (cp x) 0 = v₀ (cp x) 0 := by
      filter_upwards [hSmallAE,hWsmall,hsSmall,huSmall,hReadSmall] with x hx hw hsm hu hr
      have hxH := hSmallHat hx
      have hz := hOrdinary hxH
      have hb : cp x ∈ tr.baseSet := hz.2
      let color := tr.continuousLinearMapAt ℝ (cp x)
      have hColorInj : Function.Injective color := by
        rw [show color = tr.continuousLinearMapAt ℝ (cp x) from rfl,
          ← Bundle.Trivialization.coe_continuousLinearEquivAt_eq' tr hb]
        exact (tr.continuousLinearEquivAt ℝ (cp x) hb).injective
      apply hColorInj
      have hT : color (T (cp x) 0) = s x := by
        have he : read0 T (coord x) = colorTest (coord x) := hLocalRead hz
        have hf := hFrameRead T (coord x)
        rw [he] at hf
        calc
          color (T (cp x) 0) = localColor (colorTest (coord x)) := hf.symm
          _ = s x := by simp [colorTest, cut, hBack x, hPlateau x hx]
      have hScalar : v₀ (cp x) 0 = (phat x)⁻¹ • v₀ (cp x) 0 := by
        simp only [phat,inv_one,one_smul]
      calc
        color (T (cp x) 0) = s x := hT
        _ = (ρ x * phat x)⁻¹ • Rphys (W x) := hsm
        _ = (ρ x * phat x)⁻¹ • (ρ x • Rphys (uOuter x)) := by rw [hw, map_smul]
        _ = (phat x)⁻¹ • Rphys (uOuter x) :=
          reciprocal_density_smul _ _ (hDensityP x hxH) (hLocalWeightP x hxH) _
        _ = (phat x)⁻¹ • localColor (read0 v₀ (coord x)) := by
          rw [hu,hr]
          change (phat x)⁻¹ • localColor (R.symm (R (read0 v₀ (coord x)))) = _
          rw [R.symm_apply_apply]
        _ = color (v₀ (cp x) 0) := by rw [hScalar, map_smul, hFrameRead]
    have hPhysAE : ∀ᵐ x ∂phys, x ∈ Uhat :=
      (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hUhat.measurableSet)
    have hcpAM : AEMeasurable cp phys := by
      have hcS : ContinuousOn cp Uhat :=
        (continuousOn_extChartAt_symm (I := 𝓡 4) a).comp hCoordS.continuous.continuousOn
          (fun _ hx => hUTarget (hOrdinary hx))
      exact (hcS.aemeasurable hUhat.measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)
    have hPre : cp ⁻¹' U =ᵐ[phys] small := by
      filter_upwards [hPhysAE] with x hx
      have hz := hUTarget (hOrdinary hx)
      have hs := c.map_target hz
      have hcx : c (cp x) = coord x := c.right_inv hz
      change (cp x ∈ U) = (x ∈ small)
      apply propext
      constructor
      · intro h
        have hh := h.2
        change c (cp x) ∈ coord '' small at hh
        rw [hcx] at hh
        obtain ⟨y,hy,he⟩ := hh
        have hyx : y = x := coordH.injective he
        exact hyx ▸ hy
      · intro h
        exact ⟨hs,⟨x,h,hcx.symm⟩⟩
    have hPhysical : Measure.map cp physSmall = μ.restrict U := by
      change Measure.map cp (phys.restrict small) = _
      rw [← Measure.restrict_congr_set hPre, ← Measure.restrict_map_of_aemeasurable hcpAM hUopen.measurableSet]
      change (Measure.map cp phys).restrict U = _
      rw [show Measure.map cp phys = μ.restrict oldU from hNativeMap,
        Measure.restrict_restrict_of_subset hUold]
    let bc := back ∘ c
    have hbcAM : AEMeasurable bc (μ.restrict U) :=
      (hBackS.continuous.comp_continuousOn
        ((continuousOn_extChartAt (I := 𝓡 4) a).mono inter_subset_left)).aemeasurable hUopen.measurableSet
    have hMapBack : Measure.map bc (μ.restrict U) = physSmall := by
      have hbcAM' : AEMeasurable bc (Measure.map cp physSmall) := hPhysical.symm ▸ hbcAM
      rw [← hPhysical, AEMeasurable.map_map_of_aemeasurable hbcAM' (hcpAM.mono_measure Measure.restrict_le_self)]
      have hId : bc ∘ cp =ᵐ[physSmall] id := by
        filter_upwards [hSmallAE] with x hx
        have hz := hUTarget (hOrdinary (hSmallHat hx))
        have hh : c (cp x) = coord x := c.right_inv hz
        change back (c (cp x)) = x
        rw [hh, hBack]
      exact (Measure.map_congr hId).trans Measure.map_id
    have hPhysicalAE : ∀ᵐ p ∂μ.restrict U, T (cp (bc p)) 0 = v₀ (cp (bc p)) 0 := by
      have hMeasured : ∀ᵐ x ∂Measure.map bc (μ.restrict U), T (cp x) 0 = v₀ (cp x) 0 :=
        hMapBack.symm ▸ hPair
      exact ae_of_ae_map hbcAM hMeasured
    refine ⟨U,T,hUopen,haU,hSec,?_⟩
    filter_upwards [hPhysicalAE, ae_restrict_mem hUopen.measurableSet] with p hp hpu
    have hcpbc : cp (bc p) = p := by
      change c.symm (coord (back (c p))) = p
      rw [hCoord, c.left_inv hpu.1]
    exact Eq.mp (congrArg (fun q : P => T q 0 = v₀ q 0) hcpbc) hp
  obtain ⟨w,hw,ho,hvw,_⟩ :=
    OriginalASDSameLocalCokernelRepresentativesGlueAcrossTheActualAtlas.the_actual_local_smooth_representatives_glue_to_one_native_full_axis_scalar
      S hGeom v₀ hOrd hAxis
  refine ⟨w,hw,ho,?_⟩
  filter_upwards [hvw] with p hp
  have ht : w p = v₀ p := by
    apply ContinuousMultilinearMap.ext
    intro i
    rw [show i = 0 from Subsingleton.elim _ _]
    exact hp
  change (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g p b) (w p) = _
  rw [ht]
  exact hCFC p

end KnotHolonomy.ProofExecution20261113.OriginalShiftedReferenceResidualHasItsActualGlobalScalar
