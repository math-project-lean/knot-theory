import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyAndEndSlotsAssembleTheSameNativeParametrix
import KnotHolonomy.ProofExecution20261113.OriginalASDOrderZeroScalarCompletionReadsTheEntireActualCoefficientL2
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeCovariantJetSupportIsDeterminedByItsZeroRead
import KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFoundation

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open ASDSectors
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open CovariantSobolev
open KnotHolonomy.Dots.Development.GaugeGeometry
open PhysicalTangentMetric PhysicalTangentMetric.PhysicalTangent
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 26000000
set_option synthInstance.maxHeartbeats 560000

local instance (priority := high) actualScalarBodyBorel120
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    MeasurableSpace ↥G.complementOpen := borel (ASDGeometry.Complement G)
namespace KnotHolonomy.ProofExecution20261113.OriginalTrueEndsScalarBodyHasItsActualCompactError
universe u
open private closed_original_ambient_tail from KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives

theorem the_actual_scalar_body_has_the_same_native_reference_and_a_compact_defect :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} disk ν omega),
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
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q))) →
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  let μ := S.measure;
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let T := ASDAdjoint.CovariantTensor E 0;
  let coef := fun (v : T) (q : P) =>
    (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b (v q) : Z);
  let φ := S.weight;
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
  let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2;
  let Native := fun k => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
  let Jet := fun k => ASDDomains.JetSpace μ 0 k;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  ∀ (X : Submodule ℝ (Jet 2)) (Y : Submodule ℝ (Jet 0)),
    (X : Set (Jet 2)) = Native 2 → (Y : Set (Jet 0)) = Native 0 →
  let Δref := scalarNativeDeltaCore E J g Aref Dref;
  let JY : Y →L[ℝ] Lp Z 2 μ := originalJetComponent μ Y.subtypeL (0 : Fin 1);
  ∀ R : X →L[ℝ] Lp Z 2 μ,
    (∀ (a : Core) (x : X), x.val = coreJet a → ∀ᵐ q : P ∂μ,
      R x q = (φ q)⁻¹ • coef (Δref (fun p => φ p • a.val.val p)) q) →
  let em := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let F₂ := fun e => em e '' {z : UnitS3 × Completion.PositiveTime | (2 : ℝ) ≤ z.2.val};
  let Tail : Set P := Subtype.val ⁻¹' (F₂ false ∪ F₂ true);
  let tailMass := fun (x : X) => ∑ j : Fin 3, ∫ p in Tail, ‖x.val.ofLp j p‖^2 ∂μ;
  let U : Set P := Tailᶜ;
  ∃ (N₀ : X →L[ℝ] Y) (Q : X →L[ℝ] X) (T : Y →L[ℝ] X) (Err : X →L[ℝ] X),
    JY.comp N₀ = R ∧ (∀ y : Y, ‖JY y‖ = ‖y‖) ∧
    Q = T.comp N₀ + Err ∧ IsCompactOperator Err ∧ IsOpen U ∧
    (∀ (x : X) (j : Fin 3), (fun p : P => (Q x).val.ofLp j p) =ᵐ[μ.restrict U]
      (fun p : P => x.val.ofLp j p)) ∧
    ∀ x : X, ‖x‖^2 ≤ 2 * ‖T‖^2 * ‖R x‖^2 + 2 * ‖Err x‖^2 + tailMass x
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
  intro E J g Aref Dref b ad hGeom Adj Tan AdjMap hAdj TanMap hTan μ Z Tensor coef φ Core2 jet2 Native Jet hRegular X Y hX hY
  intro Δref JY Nref hReadR em F₂ Tail tailMass U
  letI : BorelSpace P := ⟨rfl⟩
  have hReg :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun _ => True) hRegular
  have hW : S.EndWeightConditions (fun _ => True) := hReg.1
  have hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ := hW.1.1
  have hφinv : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : P => (φ q)⁻¹) :=
    hφ.inv₀ (fun q => (hW.1.2.1 q).1.ne')
  have hz (V : Tensor) (p : P) :
      CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) V 0 p = coef V p := by
    rw [original_zero_weighted_jet_eq_weighted_tensor E J g Aref Dref V]
    apply PiLp.ext
    intro i
    exact one_mul _
  let t0 := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 0
  let j0 := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 0
  let W0 := ASDDomains.Sobolev E J S.atlas g μ Aref Dref 0 0
  let encY : Y ≃ₜ W0 := Homeomorph.setCongr hY
  let encX : X ≃ₜ ASDDomains.Sobolev E J S.atlas g μ Aref Dref 0 2 := Homeomorph.setCongr hX
  obtain ⟨hbij,hnorm,_⟩ :=
    OriginalASDOrderZeroScalarCompletionReadsTheEntireActualCoefficientL2.the_actual_normalized_scalar_zero_jet_is_bijective_on_the_original_measured_target
      S hGeom hAdj hTan
  let I₀ : Y →ₗᵢ[ℝ] Lp Z 2 μ := ⟨JY.toLinearMap, fun y => hnorm (encY y)⟩
  have honto : Function.Surjective I₀ := by
    intro z
    obtain ⟨v,hv⟩ := hbij.surjective z
    exact ⟨encY.symm v,hv⟩
  let I : Y ≃ₗᵢ[ℝ] Lp Z 2 μ := LinearIsometryEquiv.ofSurjective I₀ honto
  let N0 : X →L[ℝ] Y := I.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp Nref
  have hnormN (x : X) : ‖N0 x‖ = ‖Nref x‖ := I.symm.norm_map _
  have hInv : ASDDomains.OrbifoldScalar E S.atlas (fun q => (φ q)⁻¹) :=
    same_full_positive_lift_supplies_the_same_inverse_weight S (fun s => by
      obtain ⟨f,hf,hfr,hfd,hfp,_⟩ := hReg.2.2.2 s
      exact ⟨f,hf,hfr,hfd,hfp⟩)
  let J₀ (V : Tensor) := CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) V 0
  have hJ (V : Tensor) (m : P → ℝ) (q : P) :
      J₀ (fun p => m p • V p) q = m q • J₀ V q := by
    dsimp only [J₀]
    rw [original_zero_weighted_jet_eq_weighted_tensor E J g Aref Dref,
        original_zero_weighted_jet_eq_weighted_tensor E J g Aref Dref]
    exact original_tensor_variable_scalar_readout E J g m 0 V q
  have hRead (a : t0) :
      (fun p => (j0 a).ofLp 0 p) =ᵐ[μ] J₀ a.val.val :=
    (a.val.property.2 (0 : Fin 1)).coeFn_toLp
  have hNative (a : Core2) :
      ∃ v : t0,
        v.val.val = (fun q => (φ q)⁻¹ • Δref (fun p => φ p • a.val.val p) q) ∧
        ∀ x : X, x.val = jet2 a → (N0 x).val = j0 v := by
    let V : Tensor := fun p => φ p • a.val.val p
    let D : Tensor := Δref V
    let U : Tensor := fun p => (φ p)⁻¹ • D p
    have hV := original_smooth_scalar_mul_tensor E J φ hφ 0 a.val.val a.val.property.1
    have hVo := original_orbifold_scalar_mul_tensor E S.atlas φ hW.2 0 a.val.val a.property
    obtain ⟨hD,hDo⟩ := same_original_raw_literal_scalar_delta_orbifold S hGeom V hV hVo
    have hU := original_smooth_scalar_mul_tensor E J _ hφinv 0 D hD
    have hUo := original_orbifold_scalar_mul_tensor E S.atlas _ hInv 0 D hDo
    have he (x : X) (hx : x.val = jet2 a) :
        (fun p => Nref x p) =ᵐ[μ] J₀ U := by
      filter_upwards [hReadR a x hx] with p hp
      exact hp.trans (((hJ D (fun q => (φ q)⁻¹) p).trans
        (congrArg (fun z : Z => (φ p)⁻¹ • z) (hz D p))).symm)
    let xₐ : X := encX.symm (ASDDomains.ofCore E J S.atlas g μ Aref Dref 0 2 a)
    have hmem : MemLp (J₀ U) 2 μ := (memLp_congr_ae (he xₐ rfl)).mp (Lp.memLp (Nref xₐ))
    let v : t0 := ⟨⟨U,hU,fun j => by rw [Fin.eq_zero j]; exact hmem⟩,hUo⟩
    refine ⟨v,rfl,?_⟩
    intro x hx
    apply PiLp.ext
    intro j
    rw [Fin.eq_zero j]
    change I (I.symm (Nref x)) = (j0 v).ofLp 0
    rw [I.apply_symm_apply]
    exact Lp.ext ((he x hx).trans (hRead v).symm)
  have atlas :=
    OriginalASDPhysicalBodyAndEndSlotsAssembleTheSameNativeParametrix.the_same_actual_body_atlas_and_two_end_defects_supply_the_native_parametrix
      S hGeom (fun _ => True) hRegular (1/32) (by norm_num) (by norm_num)
      (fun _ => Set.univ) (fun _ => ⟨isOpen_univ,Set.mem_univ _⟩)
      hAdj hTan X Y hX hY N0 hNative
  obtain ⟨Ureg,hActual,hEndConditions,hWeightSmooth,hWeightBounds,weightLift,hWeightLift,hAngles⟩ := atlas
  obtain ⟨hSin,hCos,hSinBounds,hCosBounds,hLow,hHigh,hSinSupport,hDerivSupport,hDerivCompact,
    endWeight,bodyWeight,hWeights⟩ := hAngles
  obtain ⟨hEndSmooth,hBodySmooth,hBodyCompact,hEndBounds,hBodyBounds,hEndValues,hOutsideEnds,
    hWeightSquares,hBodySupport,hEndSupport,hAxisJets,hFinite⟩ := hWeights
  obtain ⟨n,center,plates,bumps,wides,sites,smallQs,seeds,hCover,hAtoms,
    hChiSmooth,hChiSupport,hSquares,hAllLifts,hAxisCuts,
    B,CutX,EX,CutY,EY,hBody,hBodyX,hBodyY,_⟩ := hFinite
  let Q : X →L[ℝ] X := ∑ i, CutX i
  let T : Y →L[ℝ] X := ∑ i, B i
  let Err : X →L[ℝ] X := ∑ i, EX i
  have hE : IsCompactOperator Err := by
    change (∑ i, EX i) ∈ compactOperator (RingHom.id ℝ) X X
    exact (compactOperator (RingHom.id ℝ) X X).sum_mem (fun i _ => (hBody i).2.2.1)
  have hDef : Q - T.comp N0 = Err := by
    dsimp only [Q,T,Err]
    rw [ContinuousLinearMap.finsetSum_comp,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => (hBody i).1)
  have hF (e : Bool) : IsClosed (F₂ e) := closed_original_ambient_tail e 2 (by norm_num)
  have hU : IsOpen U :=
    (((hF false).union (hF true)).preimage continuous_subtype_val).isOpen_compl
  have hLocal := (OriginalASDNativeCovariantJetSupportIsDeterminedByItsZeroRead.native_covariant_jets_agree_on_each_open_set_where_their_actual_zero_reads_agree
    S hGeom 2 X hX).1 U hU
  let χ (i : Fin n) (p : P) :=
    bodyWeight p.val * bumps i p.val / Real.sqrt (∑ i : Fin n, (bumps i p.val)^2)
  have hPart (p : P) (hp : p ∈ U) : (∑ i, (χ i p)^2) = 1 := by
    have hbodyOn (e : Bool) (he : p.val ∈ Set.range (em e)) : bodyWeight p.val = 1 := by
      obtain ⟨z,hz⟩ := he
      have ht : z.2.val < 2 := by
        apply lt_of_not_ge
        intro ht
        apply hp
        have hpm : p.val ∈ F₂ e := ⟨z,ht,hz⟩
        cases e
        · exact Or.inl hpm
        · exact Or.inr hpm
      rw [← hz,(hEndValues e z).2.2]
      exact (hLow _ ht.le).2
    have hbodyOne : bodyWeight p.val = 1 := by
      by_cases hr : p.val ∈ Set.range (em false) ∪ Set.range (em true)
      · exact hr.elim (hbodyOn false) (hbodyOn true)
      · exact (hOutsideEnds p.val hr).1
    have hs : (∑ i, (χ i p)^2) + (endWeight false p.val)^2 +
        (endWeight true p.val)^2 = 1 := hSquares p
    have ht := hWeightSquares p.val
    rw [hbodyOne] at ht
    linarith only [hs,ht]
  let Z₀ : X →L[ℝ] Lp Z 2 μ := originalJetComponent μ X.subtypeL (0 : Fin 3)
  let d₀ : X →L[ℝ] Lp Z 2 μ := Z₀.comp Q - Z₀
  have hZeroCore (a : Core2) (x : X) (hx : x.val = jet2 a) :
      ∀ᵐ p ∂μ, p ∈ U → d₀ x p = 0 := by
    have h0 (i : Fin n) : ∀ᵐ p : P ∂μ, (Z₀ (CutX i x)) p = (χ i p)^2 • Z₀ x p := by
      obtain ⟨v,hv,hvj⟩ := hBodyX i a x hx
      have h1 : (fun p => Z₀ (CutX i x) p) =ᵐ[μ] J₀ v.val.val := by
        change (fun p => (CutX i x).val.ofLp 0 p) =ᵐ[μ] _
        rw [hvj]
        exact (v.val.property.2 (0 : Fin 3)).coeFn_toLp
      have h2 : (fun p => Z₀ x p) =ᵐ[μ] J₀ a.val.val := by
        change (fun p => x.val.ofLp 0 p) =ᵐ[μ] _
        rw [hx]
        exact (a.val.property.2 (0 : Fin 3)).coeFn_toLp
      filter_upwards [h1,h2] with p hp hp'
      rw [hp,hp',hv]
      exact hJ a.val.val (fun p => (χ i p)^2) p
    have hsum : Z₀ (Q x) = ∑ i, Z₀ (CutX i x) := by
      simp only [Q,ContinuousLinearMap.sum_apply,map_sum]; rfl
    have hall : ∀ᵐ p : P ∂μ, ∀ i, Z₀ (CutX i x) p = (χ i p)^2 • Z₀ x p := ae_all_iff.mpr h0
    filter_upwards [hall,Lp.coeFn_sub (Z₀ (Q x)) (Z₀ x),
      Lp.coeFn_finsetSum Finset.univ (fun i => Z₀ (CutX i x))] with p ha hsub hsum' hp
    change (Z₀ (Q x) - Z₀ x) p = 0
    rw [hsub]
    apply sub_eq_zero.mpr
    rw [hsum]
    exact hsum'.trans (by simp only [Finset.sum_apply,ha,← Finset.sum_smul,hPart p hp,one_smul])
  have hdense := original_core_dense_in_carrier E J S.atlas g μ Aref Dref 0 2 X encX
  have hAgree (x : X) : ∀ j : Fin 3,
      (fun p : P => (Q x).val.ofLp j p) =ᵐ[μ.restrict U] (fun p : P => x.val.ofLp j p) := by
    apply hLocal
    have hi : MemLp (U.indicator (fun p => d₀ x p)) 2 μ :=
      (Lp.memLp (d₀ x)).indicator hU.measurableSet
    let w : Lp Z 2 μ := hi.toLp _
    have hw : (fun p => w p) =ᵐ[μ] U.indicator (fun p => d₀ x p) := hi.coeFn_toLp
    have hw' : inner ℝ (d₀ x) w = 0 := by
      have hc : IsClosed {y : X | inner ℝ (d₀ y) w = 0} :=
        isClosed_eq (d₀.continuous.inner continuous_const) continuous_const
      refine closure_minimal ?_ hc (hdense x)
      rintro _ ⟨a,rfl⟩
      let y : X := encX.symm (ASDDomains.ofCore E J S.atlas g μ Aref Dref 0 2 a)
      change inner ℝ (d₀ y) w = 0
      rw [L2.inner_def]
      apply integral_eq_zero_of_ae
      filter_upwards [hZeroCore a y rfl,hw] with p hp hwp
      by_cases hpU : p ∈ U
      · rw [hp hpU,inner_zero_left]; rfl
      · rw [hwp,Set.indicator_of_notMem hpU,inner_zero_right]; rfl
    have hw0 : w = 0 := by
      apply norm_eq_zero.mp
      apply sq_eq_zero_iff.mp
      rw [← real_inner_self_eq_norm_sq,← hw',L2.inner_def,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hw] with p hp
      by_cases hpU : p ∈ U
      · rw [hp,Set.indicator_of_mem hpU]
      · rw [hp,Set.indicator_of_notMem hpU,inner_zero_right,inner_zero_right]
    filter_upwards [ae_restrict_mem hU.measurableSet,ae_restrict_of_ae hw,
      ae_restrict_of_ae (Lp.coeFn_zero Z 2 μ),
      ae_restrict_of_ae (Lp.coeFn_sub (Z₀ (Q x)) (Z₀ x))] with p hp hwp hp0 hpD
    rw [hw0,hp0,Set.indicator_of_mem hp] at hwp
    change (0 : Z) = (Z₀ (Q x) - Z₀ x) p at hwp
    exact sub_eq_zero.mp (hpD.symm.trans hwp.symm)
  have hSplit (x : X) :
      ‖x‖^2 ≤ ‖Q x‖^2 + tailMass x := by
    change ‖x.val‖^2 ≤ ‖(Q x).val‖^2 + ∑ j : Fin 3, ∫ p in Tail, ‖x.val.ofLp j p‖^2 ∂μ
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    have hN (v : X) : ‖v.val.ofLp j‖^2 = ∫ p, ‖v.val.ofLp j p‖^2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      simp_rw [real_inner_self_eq_norm_sq]
    have hI (v : X) : Integrable (fun p => ‖v.val.ofLp j p‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm (Lp.memLp (v.val.ofLp j)).aestronglyMeasurable).mp
        (Lp.memLp _)
    rw [hN x,hN (Q x),← integral_add_compl hU.measurableSet (hI x)]
    apply add_le_add
    · have he : (∫ p in U, ‖x.val.ofLp j p‖^2 ∂μ) =
          ∫ p in U, ‖(Q x).val.ofLp j p‖^2 ∂μ := by
        apply integral_congr_ae
        filter_upwards [hAgree x j] with p hp
        exact congrArg (fun z => ‖z‖^2) hp.symm
      rw [he]
      exact integral_mono_measure Measure.restrict_le_self (Eventually.of_forall fun _ => sq_nonneg _) (hI _)
    · rw [show Uᶜ = Tail from compl_compl Tail]
  have hBoundQ (x : X) :
      ‖Q x‖^2 ≤ 2 * ‖T‖^2 * ‖Nref x‖^2 + 2 * ‖Err x‖^2 := by
    have hv : Q x = T (N0 x) + Err x := by
      have he : Q x - T (N0 x) = Err x := DFunLike.congr_fun hDef x
      exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)
    have hh : ‖Q x‖ ≤ ‖T‖ * ‖Nref x‖ + ‖Err x‖ := by
      rw [hv,← hnormN x]
      exact (norm_add_le _ _).trans (add_le_add (T.le_opNorm _) le_rfl)
    have hs := pow_le_pow_left₀ (norm_nonneg _) hh 2
    nlinarith only [hs,sq_nonneg (‖T‖ * ‖Nref x‖ - ‖Err x‖)]

  have he : JY.comp N0 = Nref := by
    apply ContinuousLinearMap.ext
    intro x
    change I (I.symm (Nref x)) = Nref x
    exact I.apply_symm_apply _
  refine ⟨N0,Q,T,Err,he,fun y => I₀.norm_map y,(sub_eq_iff_eq_add.mp hDef).trans (add_comm _ _),hE,hU,hAgree,?_⟩
  intro x
  exact (hSplit x).trans (add_le_add (hBoundQ x) le_rfl)

end KnotHolonomy.ProofExecution20261113.OriginalTrueEndsScalarBodyHasItsActualCompactError

end

attribute [local instance high] actualScalarBodyBorel120
