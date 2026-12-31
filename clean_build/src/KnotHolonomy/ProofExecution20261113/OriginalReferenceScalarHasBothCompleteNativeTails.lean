import KnotHolonomy.ProofExecution20261113.OriginalReferenceScalarHasItsActualLowAxisH2
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceWeakPairMovesToTheSameEndChart
import KnotHolonomy.ProofExecution20261113.OriginalASDTransportedEndReferenceWeakPairHasItsActualOrdinaryHighChart
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeakHighSolutionReturnsItsActualNativePatch
import KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndShiftSendsTheSupportedNativePatchForward
import KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryProfilesGiveTheSameHighNativeEndReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDTranslatedEndStripsHaveTheirSameNativeJetEnergyBound
import KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeCovariantJetSupportIsDeterminedByItsZeroRead
import KnotHolonomy.ProofExecution20261113.OriginalASDEndAnalyticWindowsCarryTheirActualFiniteCutoffCover

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 560000

local instance (priority := high) fullTailBorel
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    MeasurableSpace ↥G.complementOpen := borel (ASDGeometry.Complement G)

namespace KnotHolonomy.ProofExecution20261113.OriginalReferenceScalarHasBothCompleteNativeTails
universe u

open private strip_overlap restrict_strip_slots l2_energy from KnotHolonomy.ProofExecution20261113.OriginalASDTranslatedEndStripsHaveTheirSameNativeJetEnergyBound
open private exists_constant_val_model_vector read_apply_const_measurable_indicator from KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceWeakPairMovesToTheSameEndChart
open private smooth_coordinate_extension from KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryProfilesGiveTheSameHighNativeEndReturn

theorem restrictEnergy {P Z : Type*} [MeasurableSpace P] [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] {μ : Measure P} (x : Lp Z 2 μ) :
    Integrable (fun p => ‖x p‖^2) μ :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable x)).mp (Lp.memLp x)

theorem localBound {P Z : Type*} [MeasurableSpace P] [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] {μ : Measure P} {V : Set P} (x y : Lp Z 2 μ)
    (h : (fun p => x p) =ᵐ[μ.restrict V] fun p => y p) :
    (∫ p in V, ‖x p‖^2 ∂μ) ≤ ‖y‖^2 := by
  rw [l2_energy y]
  refine le_trans (b := ∫ p in V, ‖y p‖^2 ∂μ) (le_of_eq ?_)
    (integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall fun p => sq_nonneg _) (restrictEnergy y))
  exact integral_congr_ae (h.mono (fun _ hp => congrArg (fun a : Z => ‖a‖^2) hp))

theorem stripEnergy {P F : Type*} [MeasurableSpace P] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {μ : Measure P} (U : Bool → Set P) (r : Bool → P → ℝ)
    (hd : Disjoint (U false) (U true))
    (strip : Bool × ℕ → Set P) (hs : ∀ i, MeasurableSet (strip i))
    (hi : ∀ i q, q ∈ strip i → q ∈ U i.1 ∧ r i.1 q ∈ Ioo ((5/4 : ℝ) + i.2) (13/4 + i.2))
    (x : Lp F 2 μ) (I : Finset (Bool × ℕ)) :
    (∑ i ∈ I, ∫ p in strip i, ‖x p‖^2 ∂μ) ≤ 2 * ‖x‖^2 := by
  obtain ⟨slots,hslot,hfin,_⟩ := restrict_strip_slots μ strip hs
    (fun q J h => strip_overlap U r hd q J (fun i hji => hi i q (h i hji))) x
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (hfin I)
  intro i _
  rw [l2_energy]
  exact integral_congr_ae ((hslot i).symm.mono fun _ h => congrArg (fun a : F => ‖a‖^2) h)

theorem coverBound {P F Z : Type*} [MeasurableSpace P]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] {μ : Measure P}
    (U : Bool → Set P) (r : Bool → P → ℝ) (hd : Disjoint (U false) (U true))
    (strip small : Bool × ℕ → Set P) (hs : ∀ i, MeasurableSet (strip i))
    (ht : ∀ i, MeasurableSet (small i))
    (hi : ∀ i q, q ∈ strip i → q ∈ U i.1 ∧ r i.1 q ∈ Ioo ((5/4 : ℝ) + i.2) (13/4 + i.2))
    (Tail : Set P) (hcover : Tail ⊆ ⋃ i, small i)
    (x y : Lp F 2 μ) (f : Lp Z 2 μ) (D : ℝ) (hD : 0 ≤ D)
    (h : ∀ i, (∫ q in small i, ‖f q‖^2 ∂μ) ≤
      D * ((∫ q in strip i, ‖x q‖^2 ∂μ) + (∫ q in strip i, ‖y q‖^2 ∂μ))) :
    (∫ q in Tail, ‖f q‖^2 ∂μ) ≤ 2*D*(‖x‖^2+‖y‖^2) := by
  classical
  let V := fun I : Finset (Bool × ℕ) => ⋃ i ∈ I, small i
  have hV : Monotone V := by
    intro A B hAB
    intro q hq
    obtain ⟨i,hi,hqi⟩ := mem_iUnion₂.mp hq
    exact mem_iUnion₂.mpr ⟨i,hAB hi,hqi⟩
  have hm (I) : MeasurableSet (V I) := I.measurableSet_biUnion (fun i _ => ht i)
  have hc : Tail ⊆ ⋃ I, V I := by
    intro q hq
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover hq)
    exact mem_iUnion.mpr ⟨{i},mem_iUnion₂.mpr ⟨i,by simp,hi⟩⟩
  let g : P → ℝ := fun p => ‖f p‖^2
  have hn (p) : 0 ≤ g p := sq_nonneg _
  have hg : Integrable g μ := restrictEnergy f
  refine le_trans (integral_mono_measure (Measure.restrict_mono hc le_rfl)
    (Eventually.of_forall hn) hg.integrableOn) ?_
  apply le_of_tendsto (tendsto_setIntegral_of_monotone hm hV hg.integrableOn)
  exact Eventually.of_forall fun I => by
    have hpt (q : P) : (V I).indicator g q ≤ ∑ i ∈ I, (small i).indicator g q := by
      by_cases hq : q ∈ V I
      · rw [indicator_of_mem hq]
        obtain ⟨i,hi,hqi⟩ := mem_iUnion₂.mp hq
        exact le_trans (by rw [indicator_of_mem hqi]) (Finset.single_le_sum
          (f := fun i => (small i).indicator g q)
          (fun i _ => indicator_nonneg (fun p _ => hn p) _) hi)
      · rw [indicator_of_notMem hq]
        exact Finset.sum_nonneg fun _ _ => indicator_nonneg (fun p _ => hn p) _
    have ha := integral_mono (hg.indicator (hm I))
      (integrable_finsetSum I (fun i _ => hg.indicator (ht i))) hpt
    rw [integral_indicator (hm I),integral_finsetSum I (fun i _ => hg.indicator (ht i))] at ha
    refine ha.trans (le_trans (b := ∑ i ∈ I, D * ((∫ q in strip i, ‖x q‖^2 ∂μ) + (∫ q in strip i, ‖y q‖^2 ∂μ))) (Finset.sum_le_sum fun i _ => ?_) ?_)
    · rw [integral_indicator (ht i)]
      exact h i
    · rw [← Finset.mul_sum,Finset.sum_add_distrib]
      exact (mul_le_mul_of_nonneg_left
        (add_le_add (stripEnergy U r hd strip hs hi x I) (stripEnergy U r hd strip hs hi y I)) hD).trans
          (le_of_eq (by ring))

theorem affineVol (a : Model 4) (L : Model 4 ≃L[ℝ] Model 4) :
    let v := (volume : Measure (Model 4))
    let j := |LinearMap.det L.toLinearEquiv.toLinearMap|
    0 < j ∧ Measure.map (fun x => a + L x) v = ENNReal.ofReal j⁻¹ • v := by
  intro v j
  have hdet : LinearMap.det L.toLinearEquiv.toLinearMap ≠ 0 :=
    L.toLinearEquiv.isUnit_det'.ne_zero
  refine ⟨abs_pos.mpr hdet,?_⟩
  have hvol : Measure.map L v = ENNReal.ofReal j⁻¹ • v := by
    change Measure.map L.toLinearEquiv.toLinearMap v =
      ENNReal.ofReal (|LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹) • v
    rw [← abs_inv]
    exact Measure.map_linearMap_addHaar_eq_smul_addHaar v hdet
  have hp := measurePreserving_add_left v a
  change Measure.map ((fun y => a + y) ∘ L) v = _
  rw [← Measure.map_map hp.measurable L.continuous.measurable, hvol,
    Measure.map_smul _ hp.measurable.aemeasurable, hp.map_eq]

theorem flatZero {Z F : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : Z ≃ₗᵢ[ℝ] F)
    {O U : Set (Model 4)} (hO : IsOpen O) (hr : IsCompact (closure O))
    (hOU : closure O ⊆ U) (ρ : Model 4 → ℝ) (hρ : ContinuousOn ρ U) (hp : ∀ z ∈ U, 0 < ρ z) :
    let v := (volume : Measure (Model 4))
    let phys := (v.restrict U).withDensity (fun z => ENNReal.ofReal (ρ z))
    let flat := v.restrict O
    flat ≪ phys ∧ ∃ R : Lp Z 2 phys →L[ℝ] Lp F 2 flat,
      ∀ f : Lp Z 2 phys, (fun z => R f z) =ᵐ[flat] (fun z => A (f z)) := by
  classical
  intro v phys flat
  obtain ⟨b,hb,hmin⟩ : ∃ b : ℝ, 0 < b ∧ ∀ z ∈ closure O, b ≤ ρ z := by
    by_cases ht : (closure O).Nonempty
    · obtain ⟨x,hx,hi⟩ := hr.exists_isMinOn ht (hρ.mono hOU)
      exact ⟨ρ x,hp x (hOU hx),hi⟩
    · exact ⟨1,zero_lt_one,fun x hx => False.elim (ht ⟨x,hx⟩)⟩
  have hle : ENNReal.ofReal b • flat ≤ phys := by
    refine le_trans (b := phys.restrict O) ?_ Measure.restrict_le_self
    dsimp only [phys]
    rw [restrict_withDensity hO.measurableSet,Measure.restrict_restrict_of_subset
      (show O ⊆ U from subset_closure.trans hOU), ← withDensity_const]
    exact withDensity_mono ((ae_restrict_mem hO.measurableSet).mono fun z hz =>
      ENNReal.ofReal_le_ofReal (hmin z (subset_closure hz)))
  have hn := (ENNReal.ofReal_pos.mpr hb).ne'
  have hc := ENNReal.inv_ne_top.mpr hn
  have hflat : flat ≤ (ENNReal.ofReal b)⁻¹ • phys := by
    calc
      flat = (ENNReal.ofReal b)⁻¹ • (ENNReal.ofReal b • flat) := by
        rw [smul_smul, ENNReal.inv_mul_cancel hn ENNReal.ofReal_ne_top,one_smul]
      _ ≤ _ := by
        intro s
        simp only [Measure.smul_apply,smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (hle s) bot_le
  let G : Lp Z 2 phys →L[ℝ] Lp Z 2 flat := Lp.LpToLpOfMeasureLeSMul hc hflat
  refine ⟨Measure.absolutelyContinuous_of_le_smul hflat,
    (A.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 flat).comp G,?_⟩
  intro f
  exact (A.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL (p := 2) (μ := flat) (G f)).trans
    ((Lp.coeFn_LpToLpOfMeasureLeSMul hc hflat f).mono fun _ h => congrArg A h)

theorem readMem {P Z H : Type*} [MeasurableSpace P] [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {μ : Measure P}
    (R : P → Z →L[ℝ] H) (v : P → Z) (u : Lp H 2 μ)
    (hR : ∀ᵐ q ∂μ, Isometry (R q))
    (hm : ∀ z, AEStronglyMeasurable (fun q => R q z) μ)
    (h : (fun q => R q (v q)) =ᵐ[μ] (fun q => u q)) : MemLp v 2 μ := by
  classical
  let b := stdOrthonormalBasis ℝ Z
  let a := fun (j : Fin (Module.finrank ℝ Z)) (q : P) =>
    inner ℝ (R q (b j)) (u q) • b j
  have ha (j) : AEStronglyMeasurable (a j) μ :=
    ((hm (b j)).inner (Lp.aestronglyMeasurable u)).smul aestronglyMeasurable_const
  have hs := Finset.aestronglyMeasurable_sum Finset.univ (fun j _ => ha j)
  refine (Lp.memLp u).congr_norm (hs.congr ?_) ?_
  · filter_upwards [hR,h] with q hq hr
    have hn (z : Z) : ‖R q z‖ = ‖z‖ := by
      simpa only [dist_zero_right,map_zero] using hq.dist_eq z 0
    let B : Z →ₗᵢ[ℝ] H := { toLinearMap := (R q).toLinearMap, norm_map' := hn }
    rw [Finset.sum_apply]
    refine Eq.trans ?_ (b.sum_repr' (v q))
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [a]
    rw [← hr]
    exact congrArg (fun t : ℝ => t • b i) (B.inner_map_map (b i) (v q))
  · filter_upwards [hR,h] with q hq hr
    rw [← hr]
    simpa only [dist_zero_right,map_zero] using hq.dist_eq (v q) 0

theorem wordChange (n m : ℕ) (h : n = m) (B : Set (Model 4)) :
    let A := fun i => EuclideanSpace ℝ (Fin i)
    let v := (volume : Measure (Model 4)).restrict B
    let u := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
    let W := fun i (f : List (Fin 4) → Lp (A i) 2 v) =>
      ∀ (w : List (Fin 4)) (a : Fin 4), w.length < 2 →
        ∀ g : Model 4 → A i, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ B →
          (∫ x, inner ℝ (f (a::w) x) (g x) ∂v) =
            -(∫ x, inner ℝ (f w x) (fderiv ℝ g x (u a)) ∂v)
    ∃ R : A n ≃ₗᵢ[ℝ] A m, ∀ f, W n f → ∃ g, W m g ∧
      (∀ w, ‖g w‖ = ‖f w‖) ∧ (fun x => g [] x) =ᵐ[v] fun x => R (f [] x) := by
  subst m
  intro A v u W
  exact ⟨LinearIsometryEquiv.refl ℝ _,fun f hf =>
    ⟨f,hf,fun _ => rfl,EventuallyEq.rfl⟩⟩

theorem sumEstimate {X : Type*} [NormedAddCommGroup X] {n : ℕ}
    (p : Fin n → X) (E : ℝ) (C : Fin n → ℝ) (hC : ∀ i, ‖p i‖^2 ≤ C i * E) :
    ‖∑ i, p i‖^2 ≤ (n:ℝ) * (∑ i, C i) * E := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1:ℝ)) (fun i => ‖p i‖)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at h
  refine h.trans ?_
  rw [mul_assoc,Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hC i)) (Nat.cast_nonneg _)

theorem sumAfterShift {P Z X : Type*} [MeasurableSpace P] [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {μ : Measure P} {n : ℕ} (z : X →L[ℝ] Lp Z 2 μ)
    (x : X) (y : Fin n → X) (χ : Fin n → P → ℝ)
    (U V A B : Set P) (hU : MeasurableSet U) (hV : MeasurableSet V)
    (f g : P → P) (hBA : MeasurePreserving g (μ.restrict B) (μ.restrict A))
    (hVB : V ⊆ B)
    (hg : ∀ q ∈ V, g q ∈ U ∧ f (g q) = q ∧ ∑ i, χ i (g q) = 1)
    (hloc : ∀ i, (fun q => z (y i) (f q)) =ᵐ[μ.restrict U]
      fun q => χ i q • z x (f q)) :
    (fun q => z (∑ i, y i) q) =ᵐ[μ.restrict V] fun q => z x q := by
  have ha : ∀ᵐ q ∂μ, q ∈ U → ∀ i, z (y i) (f q) = χ i q • z x (f q) :=
    (ae_restrict_iff' hU).mp (ae_all_iff.mpr hloc)
  have hb := hBA.quasiMeasurePreserving.ae (ae_restrict_of_ae ha)
  filter_upwards [ae_restrict_mem hV,ae_restrict_of_ae_restrict_of_subset hVB hb,
    ae_restrict_of_ae (Lp.coeFn_finsetSum Finset.univ (fun i => z (y i)))] with q hq hgi hs
  obtain ⟨hgU,he,hχ⟩ := hg q hq
  have ht : ∀ i, z (y i) (f (g q)) = χ i (g q) • z x (f (g q)) := hgi hgU
  rw [he] at ht
  rw [map_sum,hs,Finset.sum_apply]
  calc
    _ = ∑ i, χ i (g q) • z x q := Finset.sum_congr rfl fun i _ => ht i
    _ = _ := by rw [← Finset.sum_smul,hχ,one_smul]

theorem compactSubstrip :
    IsCompact {z : UnitS3 × Completion.PositiveTime | z.2.val ∈ Icc (27/16:ℝ) (45/16)} := by
  let T := Icc (27/16:ℝ) (45/16)
  letI : CompactSpace T := isCompact_iff_compactSpace.mp isCompact_Icc
  let f : UnitS3 × T → UnitS3 × Completion.PositiveTime := fun z =>
    (z.1,⟨z.2.val,lt_of_lt_of_le (by norm_num : (0:ℝ)<27/16) z.2.property.1⟩)
  have hf : Continuous f := continuous_fst.prodMk
    ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  convert isCompact_range hf using 1
  ext z
  exact ⟨fun hz => ⟨(z.1,⟨z.2.val,hz⟩),rfl⟩,by rintro ⟨w,rfl⟩; exact w.2.property⟩

theorem actualShifts :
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
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  S.GeometryConditions →
  0 < ν →
  let reducible : Bool → Prop := fun _ => True;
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
      let V := Model 4;
      let k := 2;
      let Z := CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 0 0;
      let b := ASDDomains.coefficientBasis;
      let H := SU2HilbertTrace.HilbertSU2;
      let I := AdjointModelIdentification.modelIdentification.val;
      let Tensor := ASDAdjoint.CovariantTensor E 0;
      let native0 := fun (T : Tensor) (q : P) =>
        CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0) ad g q b (T q);
      let Jet := ASDDomains.JetSpace μ 0;
      let Native := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0;
  ∀ (X : Submodule ℝ (Jet 2)), (X : Set (Jet 2)) = Native 2 →
            let cyl := UnitS3 × Completion.PositiveTime;
            let em := endMap;
            let off := fun e (z : cyl) => em e z ∉ Set.range (Completion.surfaceMap disk);
            let r := readTime;
            let tail := fun e m => {q : P | q ∈ region e ∧ 1+(m : ℝ) < r e q};
            let ShiftData := fun (f : Bool → ℕ → OpenPartialHomeomorph P P) =>
              ∀ e m, (f e m).source = region e ∧ (f e m).target = tail e m ∧
                ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f e m) (f e m).source ∧
                ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f e m).symm (f e m).target ∧
                (∀ q ∈ region e, r e (f e m q) = r e q + m) ∧
                (∀ q ∈ region e, ∀ v w : TangentSpace (𝓡 4) q,
                  g.tensor q v w = g.tensor (f e m q)
                    (mfderiv (𝓡 4) (𝓡 4) (f e m) q v) (mfderiv (𝓡 4) (𝓡 4) (f e m) q w)) ∧
                (∀ (z : cyl) (ht : 1 < z.2.val) (hz : off e z),
                  let hShift : 0 ≤ (m : ℝ) := Nat.cast_nonneg m;
                  f e m (ASDGeometry.endPoint S.completion e z hz) =
                    ASDGeometry.endPoint S.completion e (originalCylinderTimeShift (m : ℝ) hShift z)
                      (original_actual_end_time_shift_preserves_complement S.completion e z hz (m : ℝ) hShift)) ∧
                let push : P → P := by classical exact (region e).piecewise (f e m) id;
                MeasurePreserving push (μ.restrict (region e)) (μ.restrict (tail e m));
  ∀ (p₀ : Bool → cyl), (∀ e, off e (p₀ e)) →
    ∃ f : Bool → ℕ → OpenPartialHomeomorph P P, ShiftData f ∧
      (∀ e (m : ℕ), let pull : P → P := by classical exact (tail e m).piecewise (f e m).symm id;
         MeasurePreserving pull (μ.restrict (tail e m)) (μ.restrict (region e))) ∧
      ∀ e m, ∃ Read : P → Z →L[ℝ] H,
        (∀ q ∈ region e, Function.Injective (Read q)) ∧
        (∀ q ∈ region e, ∀ v : Tensor,
          Read q (native0 v q) = I (originalActualAdjointEndCoefficient E e q (v q 0))) ∧
        ∀ Q : Set P, IsCompact Q → Q ⊆ region e →
          ∀ y : X, (∀ᵐ q ∂μ, q ∉ Q → y.val.ofLp 0 q = 0) →
          ∃ z : X, ‖z‖ = ‖y‖ ∧
            ((fun q : P => Read (f e m q) (z.val.ofLp 0 (f e m q))) =ᵐ[μ.restrict (region e)]
                fun q => Read q (y.val.ofLp 0 q)) := by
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
  intro E J g Aref Dref μ ad endMap hGeom hν reducible hRegular
    Adj AdjV Tan AdjMap TanMap preferredAdj fixedAdj preferredTan fixedTan hFrames
  letI : BorelSpace P := ⟨rfl⟩
  intro region readTime hOpen hRegion hTime V k Z b H I Tensor native0 Jet Native X hX
    cyl em off r tail ShiftData p₀ hp
  obtain ⟨cyl',hPoint,_,_,hAll⟩ :=
    OriginalASDActualRegularEndShiftSendsTheSupportedNativePatchForward.the_actual_end_shift_transports_the_same_compact_regular_native_jet_in_both_directions
      S hGeom (fun a => (hFrames a).1) (fun a => (hFrames a).2.2.2)
      reducible
      (KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets S hGeom reducible hRegular).1
      region readTime hOpen hRegion hTime
  choose f hf using fun e (m : ℕ) => hAll e m (Nat.cast_nonneg m) (p₀ e) (hp e)
  refine ⟨f,?_,?_,?_⟩
  · intro e m
    obtain ⟨hs,ht,hf₁,hf₂,hMe,hShift,hval,hPush,_⟩ := hf e m
    refine ⟨hs,ht,hf₁,hf₂,fun q hq => (hval q hq).1,hMe,?_,hPush⟩
    let a := (m:ℝ)
    have ha : 0 ≤ a := Nat.cast_nonneg m
    let Cyl := fun i => KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) i) × ↥(Ioi (1:ℝ))
    let native (z : Cyl e) : UnitS3 × Completion.PositiveTime :=
      (z.1.val, ⟨z.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) z.2.property⟩)
    let shift (z : Cyl e) : Cyl e :=
      (z.1, ⟨z.2.val + a, lt_of_lt_of_le z.2.property (le_add_of_nonneg_right ha)⟩)
    have hEndInj : Function.Injective (endMap e) := by
      cases e
      · exact G.innerOpenEnd_openEmbedding.injective
      · exact G.outerOpenEnd_openEmbedding.injective
    have hForward (z : UnitS3 × Completion.PositiveTime) (ht : 1 < z.2.val)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)) :
        f e m (ASDGeometry.endPoint G e z hz) =
          ASDGeometry.endPoint G e (originalCylinderTimeShift a ha z)
            (original_actual_end_time_shift_preserves_complement G e z hz a ha) := by
      have hq : ASDGeometry.endPoint G e z hz ∈ region e := (hRegion e _).mpr ⟨z, hz, ht, rfl⟩
      let cz := (cyl' e).symm ⟨ASDGeometry.endPoint G e z hz, hq⟩
      have hc : (cyl' e cz).val = ASDGeometry.endPoint G e z hz :=
        congrArg Subtype.val ((cyl' e).apply_symm_apply ⟨_, hq⟩)
      have hn : native cz = z := hEndInj ((hPoint e cz).symm.trans (congrArg Subtype.val hc))
      calc
        f e m (ASDGeometry.endPoint G e z hz) = f e m (cyl' e cz).val := congrArg (fun q => f e m q) hc.symm
        _ = (cyl' e (shift cz)).val := hShift cz
        _ = _ := by
          apply Subtype.ext
          refine (hPoint e (shift cz)).trans ?_
          exact congrArg (fun w => endMap e (originalCylinderTimeShift a ha w)) hn
    exact hForward
  · intro e m
    obtain ⟨_,_,_,_,_,_,_,_,hPull,_⟩ := hf e m
    exact hPull
  · intro e m
    obtain ⟨_,_,_,_,_,_,_,_,_,_,Read,hInj,hRead,hh⟩ := hf e m
    refine ⟨Read,hInj,hRead,?_⟩
    intro Q hQ hQU y hy
    obtain ⟨Y,XQ,_,hx,back,forward,_,_,hfw,_⟩ := hh 2 X hX Q hQ hQU
    have hmem : y ∈ XQ := by
      change y ∈ (XQ : Set X)
      rw [hx]
      exact hy
    have he := hfw ⟨y,hmem⟩
    exact ⟨(forward ⟨y,hmem⟩).val,he.1,he.2.1⟩

theorem recover :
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
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  S.GeometryConditions →
  0 < ν →
  let reducible : Bool → Prop := fun _ => True;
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
      let Z := CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 0 0;
      let b := ASDDomains.coefficientBasis;
      let H := SU2HilbertTrace.HilbertSU2;
      let I := AdjointModelIdentification.modelIdentification.val;
      let Tensor := ASDAdjoint.CovariantTensor E 0;
      let native0 := fun (T : Tensor) (q : P) =>
        CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0) ad g q b (T q);

    ∀ e : Bool, ∀ Read : P → Z →L[ℝ] H,
      (∀ q ∈ region e, Isometry (Read q)) →
      (∀ q ∈ region e, ∀ v : Tensor, Read q (native0 v q) =
        I (originalActualAdjointEndCoefficient E e q (v q 0))) →
      (∀ q, ∀ v : Z, ∃ T : Tensor, native0 T q = v) ∧
      ∀ (U : Set P), IsOpen U → U ⊆ region e →
        ∀ u : Lp H 2 (μ.restrict U),
          ∃ T : Tensor, MemLp (native0 T) 2 μ ∧
            ∀ q ∈ U, Read q (native0 T q) = u q := by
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
  intro E J g Aref Dref μ ad endMap hGeom hν reducible hRegular
    Adj AdjV Tan AdjMap TanMap preferredAdj fixedAdj preferredTan fixedTan hFrames
  letI : BorelSpace P := ⟨rfl⟩
  intro region readTime hOpen hRegion hTime Z b H I Tensor native0 e Read his hR
  have inv (q : P) (v : Z) : ∃ T : Tensor, native0 T q = v := by
    obtain ⟨t,ht⟩ := exists_constant_val_model_vector E J g v
    exact ⟨fun y => ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace (𝓡 4) y)
      ((trivializationAt ad AdjV y).symmL ℝ y t),ht q⟩
  refine ⟨inv,?_⟩
  intro U hU hUr u
  have hi (q : P) (hq : q ∈ U) : ∃ z : Z, Read q z = u q := by
    obtain ⟨w,hw,_,hwq⟩ := (hRegion e q).mp (hUr hq)
    have hv : ∃ D : AdjV q ≃ₗᵢ[ℝ] ad,
        ∀ x, originalActualAdjointEndCoefficient E e q x = D x := by
      obtain ⟨D,hD⟩ := original_actual_adjoint_end_coefficient_is_same_unitary_value E e w hw
      exact hwq ▸ ⟨D,hD⟩
    obtain ⟨D,hD⟩ := hv
    let t := D.symm (I.symm (u q))
    let T : Tensor := fun p => if h : q = p then
      ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace (𝓡 4) p)
        (h ▸ t) else 0
    have ht : T q 0 = t := by simp [T]
    refine ⟨native0 T q,?_⟩
    rw [hR q (hUr hq),ht,hD]
    exact (congrArg I (D.apply_symm_apply _)).trans (I.apply_symm_apply _)
  let v : P → Z := fun q => if h : q ∈ U then (hi q h).choose else 0
  have hv (q) (h : q ∈ U) : Read q (v q) = u q := by
    rw [show v q = (hi q h).choose by simp only [v,dif_pos h]]
    exact (hi q h).choose_spec
  have hreads (x : Z) : AEStronglyMeasurable (fun q => Read q x) (μ.restrict U) := by
    letI : MeasurableSpace H := borel H
    letI : BorelSpace H := ⟨rfl⟩
    have hm := read_apply_const_measurable_indicator E J (fun a => (hFrames a).2.1)
      g e (region e) (hOpen e) (hRegion e) Read hR x
    exact hm.stronglyMeasurable.aestronglyMeasurable.congr
      ((ae_restrict_mem hU.measurableSet).mono fun q hq => indicator_of_mem (hUr hq) _)
  have hMem := readMem Read v u
    ((ae_restrict_mem hU.measurableSet).mono fun q hq => his q (hUr hq)) hreads
    ((ae_restrict_mem hU.measurableSet).mono fun q hq => hv q hq)
  choose V hV using fun q => inv q (v q)
  let T : Tensor := fun q => V q q
  have hTv : native0 T = v := funext hV
  refine ⟨T,?_,fun q hq => by rw [hTv]; exact hv q hq⟩
  have hInd : U.indicator v = v := by
    funext q
    by_cases hq : q ∈ U
    · rw [indicator_of_mem hq]
    · simp [indicator_of_notMem hq, v, hq]
  rw [hTv,← hInd]
  exact (memLp_indicator_iff_restrict hU.measurableSet).mpr hMem

theorem ordinary :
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
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  S.GeometryConditions →
  0 < ν →
  let reducible : Bool → Prop := fun _ => True;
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
      let V := Model 4;
      let M := Completion.Ambient disk;
      let k := 2;
      let Z := CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 0 0;
      let b := ASDDomains.coefficientBasis;
      let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ ad));
      let lith : ad ≃ₗᵢ[ℝ] F := (stdOrthonormalBasis ℝ ad).repr;
      let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
      let δ := fun (i : Fin 4) (v : V → F) x => fderiv ℝ v x (dir i);
      let vol := (volume : Measure V);
      let H := SU2HilbertTrace.HilbertSU2;
      let I := AdjointModelIdentification.modelIdentification.val;
      let Tensor := ASDAdjoint.CovariantTensor E 0;
      let native0 := fun (T : Tensor) (q : P) =>
        CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0) ad g q b (T q);
      let Jet := ASDDomains.JetSpace μ 0;
      let Native := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0;
      let Core2 := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
      let jet2 := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2;
      let Δref := scalarNativeDeltaCore E J g Aref Dref;
      let AdjTest := fun (v : Tensor) (q : P) => S.weight q • Δref (fun p => (S.weight p)⁻¹ • v p) q;
      let Test := fun (K : Set P) (v : Tensor) =>
        CovariantSobolev.SmoothTensor ad v ∧
        ∃ Kc : Set P, IsCompact Kc ∧ Kc ⊆ K ∧ ∀ q : P, q ∉ Kc → v q = 0;
      let φ := S.weight;
  ∀ (X : Submodule ℝ (Jet 2)), (X : Set (Jet 2)) = Native 2 →
    ∀ Nref : X →L[ℝ] Lp Z 2 μ,
          (∀ (K : Set P), IsOpen K → ∀ (v : Tensor), Test K v →
            ∀ (u : Core2) (x : X), x.val = jet2 u →
              (∫ q : P, inner ℝ (x.val.ofLp 0 q) (native0 (AdjTest v) q) ∂(μ.restrict K)) =
              ∫ q : P, inner ℝ (Nref x q) (native0 v q) ∂(μ.restrict K)) →
            let cyl := UnitS3 × Completion.PositiveTime;
            let em := endMap;
            let off := fun e (z : cyl) => em e z ∉ Set.range (Completion.surfaceMap disk);
            let r := readTime;
            let Am := fun e m => em e '' {z : cyl | z.2.val ∈ Icc ((3/2 : ℝ)+m) (3+m)};
            let strip := fun e m => {q : P | q ∈ region e ∧ r e q ∈ Ioo ((5/4 : ℝ)+m) (13/4+m)};
            let small := fun e m => {q : P | q ∈ region e ∧ r e q ∈ Ioo ((23/16 : ℝ)+m) (49/16+m)};
            let tail := fun e m => {q : P | q ∈ region e ∧ 1+(m : ℝ) < r e q};
            let mode := fun m : ℕ => if m = 0 then (0 : Fin 3) else if m = 1 then 1 else 2;
            let Energy := fun (e : Bool) (m : ℕ) (x : X) =>
              (∫ q in strip e m, ‖x.val.ofLp 0 q‖^2 ∂μ) +
              (∫ q in strip e m, ‖Nref x q‖^2 ∂μ);
            let ShiftData := fun (f : Bool → ℕ → OpenPartialHomeomorph P P) =>
              ∀ e m, (f e m).source = region e ∧ (f e m).target = tail e m ∧
                ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f e m) (f e m).source ∧
                ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f e m).symm (f e m).target ∧
                (∀ q ∈ region e, r e (f e m q) = r e q + m) ∧
                (∀ q ∈ region e, ∀ v w : TangentSpace (𝓡 4) q,
                  g.tensor q v w = g.tensor (f e m q)
                    (mfderiv (𝓡 4) (𝓡 4) (f e m) q v) (mfderiv (𝓡 4) (𝓡 4) (f e m) q w)) ∧
                (∀ (z : cyl) (ht : 1 < z.2.val) (hz : off e z),
                  let hShift : 0 ≤ (m : ℝ) := Nat.cast_nonneg m;
                  f e m (ASDGeometry.endPoint S.completion e z hz) =
                    ASDGeometry.endPoint S.completion e (originalCylinderTimeShift (m : ℝ) hShift z)
                      (original_actual_end_time_shift_preserves_complement S.completion e z hz (m : ℝ) hShift)) ∧
                let push : P → P := by classical exact (region e).piecewise (f e m) id;
                MeasurePreserving push (μ.restrict (region e)) (μ.restrict (tail e m));
  ∀ f : Bool → ℕ → OpenPartialHomeomorph P P, ShiftData f →
  (      ∀ e m, ∃ Read : P → Z →L[ℝ] H,
        (∀ q ∈ region e, Function.Injective (Read q)) ∧
        (∀ q ∈ region e, ∀ v : Tensor,
          Read q (native0 v q) = I (originalActualAdjointEndCoefficient E e q (v q 0))) ∧
        ∀ Q : Set P, IsCompact Q → Q ⊆ region e →
          ∀ y : X, (∀ᵐ q ∂μ, q ∉ Q → y.val.ofLp 0 q = 0) →
          ∃ z : X, ‖z‖ = ‖y‖ ∧
            ((fun q : P => Read (f e m q) (z.val.ofLp 0 (f e m q))) =ᵐ[μ.restrict (region e)]
                fun q => Read q (y.val.ofLp 0 q))) →
  ∀ e : Bool, ∀ p₀ : cyl, off e p₀ →
  ∀ U : Set P, IsOpen U → U ⊆ region e →
    (∀ q ∈ U, r e q ∈ Ioo (23/16 : ℝ) (49/16)) →
    let patch := fun (β : P → ℝ) =>
      ∃ D > (0:ℝ), ∀ (m : ℕ) (u : Core2) (x : X), x.val = jet2 u →
        ∃ y : X, ((fun q => y.val.ofLp 0 (f e m q)) =ᵐ[μ.restrict U]
          fun q => β q • x.val.ofLp 0 (f e m q)) ∧ ‖y‖^2 ≤ D * Energy e m x;
    ∀ a : P, a ∈ U → ∃ (L : V ≃L[ℝ] V) (rOrd : ℝ), 0 < rOrd ∧
    ∀ (β : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ β → HasCompactSupport β →
      let c := extChartAt (𝓡 4) a;
      tsupport β ⊆ (fun z : V => c.symm (c a + L z)) '' Metric.ball (0 : V) rOrd →
      patch β := by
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
  intro E J g Aref Dref μ ad endMap hGeom hν reducible hRegular
    Adj AdjV Tan AdjMap TanMap preferredAdj fixedAdj preferredTan fixedTan hFrames
  letI : BorelSpace P := ⟨rfl⟩
  intro region readTime hOpen hRegion hTime
    V M k Z b F lith dir δ vol H I Tensor native0 Jet Native Core2 jet2 Δref AdjTest Test φ
    X hX Nref hWeak cyl em off r Am strip small tail mode Energy
  intro ShiftData f hShift hFor e p₀ hp₀ U hU hUr hUt patch a ha
  have cap := OriginalASDWeightedReferenceWeakPairMovesToTheSameEndChart.the_same_original_reference_weak_pair_pulls_back_to_each_actual_end_chart
    S hGeom reducible hRegular hFrames region readTime hOpen hRegion hTime e
  obtain ⟨_,Read,_,_,_,his,hRead,_⟩ := cap 0 le_rfl p₀ hp₀
  obtain ⟨hOnto,hRecover⟩ := recover S hGeom hν hRegular hFrames region readTime
    hOpen hRegion hTime e Read his hRead
  have hReadUnique (q) (hq : q ∈ region e) (B : Z →L[ℝ] H)
      (h : ∀ v, B (native0 v q) = I (originalActualAdjointEndCoefficient E e q (v q 0))) :
      B = Read q := by
    apply ContinuousLinearMap.ext
    intro z
    obtain ⟨T,rfl⟩ := hOnto q z
    exact (h T).trans (hRead q hq T).symm
  obtain ⟨L,R,Uhat,st⟩ :=
    OriginalASDTransportedEndReferenceWeakPairHasItsActualOrdinaryHighChart.the_same_transported_original_end_pair_has_the_regular_chart_and_the_exact_higher_return
      S hGeom reducible hRegular hFrames region readTime hOpen hRegion hTime
      e a U hU ha hUr Read his hRead S.reference rfl
  let c := extChartAt (𝓡 4) a
  let coord := fun z : V => c a + L z
  let Qm := fun z : V => c.symm (coord z)
  let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|
  let ρ := fun z : V => jac * AdjointCoordinateDensity.density G g a (coord z)
  let phys := (vol.restrict Uhat).withDensity (fun z => ENNReal.ofReal (ρ z))
  let Cell := c.source ∩ c ⁻¹' (coord '' Uhat)
  obtain ⟨ho,_,_,hInside,_,hCell,hρ,hρp,hMap,_,_,_,Dread,_,_,_,_,_,_,_,hDread,_,
    b₀,η,hb,hη,hη1,hsub,D,hD,hget⟩ := st
  let O := Metric.ball (0:V) b₀
  let B := Metric.ball (0:V) (η*b₀)
  have he := mul_pos hη hb
  have hs : η*b₀ < b₀ := mul_lt_of_lt_one_left hb hη1
  have hBO : B ⊆ O := Metric.ball_subset_ball hs.le
  have hOU : closure O ⊆ Uhat :=
    (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall).trans hsub
  have hcomp : IsCompact (closure O) :=
    (isCompact_closedBall (0:V) b₀).of_isClosed_subset isClosed_closure
      (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)
  have hQ (z : V) (hz : z ∈ Uhat) : Qm z ∈ Cell := by
    have htz : coord z ∈ c.target := (hInside (subset_closure hz)).1.1
    exact ⟨c.map_target htz,z,hz,(c.right_inv htz).symm⟩
  have hOU' : O ⊆ Uhat := Metric.ball_subset_closedBall.trans hsub
  obtain ⟨hflat,Tf,hTf⟩ := flatZero lith (O := O) Metric.isOpen_ball hcomp hOU ρ
    hρ.continuousOn hρp
  have hbflat : vol.restrict B ≪ phys :=
    (Measure.restrict_mono_set vol hBO).absolutelyContinuous.trans hflat
  refine ⟨L,η*b₀,he,?_⟩
  intro β hβ hβc cβ hβQ
  have hw := OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
    S hGeom reducible hRegular
  have hp (q : P) : 0 < φ q := (hw.2.2.1 q).1
  let β' := fun q => β q * (φ q)⁻¹
  have hb' : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ β' :=
    hβ.mul (hw.2.1.inv₀ (fun p => (hp p).ne'))
  have hsp : tsupport β' ⊆ tsupport β := by
    apply closure_mono
    intro q hq hz
    exact hq (by simp only [β',show β q = 0 from hz,zero_mul])
  have hcl : HasCompactSupport β' := hβc.of_isClosed_subset (isClosed_tsupport _) hsp
  have hFull : Metric.closedBall (0:V) (η*b₀) ⊆ Uhat :=
    (Metric.closedBall_subset_closedBall hs.le).trans hsub
  have hTarget (z) (hz : z ∈ B) : coord z ∈ c.target :=
    (hInside (subset_closure (hOU' (hBO hz)))).1.1
  obtain ⟨Q,χ,hQc,hQB,hβ0,hχ,hχQ,hχβ⟩ :=
    smooth_coordinate_extension a L B Metric.isOpen_ball β' hb' hcl hTarget (hsp.trans hβQ)
  have hc : ContDiff ℝ ∞ coord := contDiff_const.add L.toContinuousLinearMap.contDiff
  have hqS : ContMDiffOn 𝓘(ℝ,V) (𝓡 4) ∞ Qm B :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 4) a).comp hc.contMDiff.contMDiffOn hTarget
  have hws : ContDiffOn ℝ ∞ (fun z => φ (Qm z)) B :=
    (hw.2.1.comp_contMDiffOn hqS).contDiffOn
  let I0 := TensorHSReadout.Index 4 ASDDomains.coefficientDimension 0
  let ind : Fin ASDDomains.coefficientDimension ≃ I0 :=
    { toFun := fun j => (Fin.elim0,j)
      invFun := Prod.snd
      left_inv := fun _ => rfl
      right_inv := fun _ => Prod.ext (Subsingleton.elim _ _) rfl }
  have hdim : Module.finrank ℝ ad = Fintype.card I0 := by
    rw [← Fintype.card_congr ind,Fintype.card_fin]
  obtain ⟨Vtrans,htrans⟩ := wordChange _ _ hdim B
  have haff := affineVol (c a) L
  obtain ⟨Q',hq',_,hQ'B,D₁,hD₁,hout⟩ :=
    OriginalASDRegularWeakHighSolutionReturnsItsActualNativePatch.the_same_cutoff_regular_high_scalar_solution_returns_its_actual_native_patch
      S hGeom (fun z => (hFrames z).1) (fun z => (hFrames z).2.2.2)
      a L (R.trans (lith.trans Vtrans)) (η*b₀) he haff.1 haff.2
      (fun z hz => (hInside (subset_closure (hFull hz))).2)
      (by rintro _ ⟨z,hz,rfl⟩; exact (hInside (subset_closure (hFull hz))).1)
      hws Q hQc hQB β' χ hb'.continuous.measurable
      (by intro q hq; apply hβ0; rintro ⟨z,hz,rfl⟩; exact hq ⟨coord z,⟨z,hz,rfl⟩,rfl⟩)
      hχ hχQ hχβ 2 X hX
  let W := c.symm '' (coord '' Q')
  have hWC : IsCompact W :=
    (hq'.image hc.continuous).image_of_continuousOn
      ((continuousOn_extChartAt_symm (I := 𝓡 4) a).mono (by
        rintro _ ⟨z,hz,rfl⟩; exact hTarget z (hQ'B hz)))
  have hWU : W ⊆ U := by
    rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact hCell (hQ z (hOU' (hBO (hQ'B hz))))
  let n := ∑ j : Fin 3, ∑ _i : Fin j.val → Fin 4, (1 : ℝ)
  let d := D₁ * n * D 0
  let C := 1 + ‖Tf‖
  have hC : 0 < C := by dsimp [C]; positivity
  have hn : 0 ≤ n := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => zero_le_one)
  have hd : 0 ≤ d := mul_nonneg (mul_nonneg hD₁.le hn) (hD 0).le
  have hD0 : 0 ≤ d^2*(1+C ^ 2) :=
    mul_nonneg (sq_nonneg d) (add_nonneg zero_le_one (sq_nonneg C))
  refine ⟨1+d^2*(1+C ^ 2),add_pos_of_pos_of_nonneg zero_lt_one hD0,?_⟩
  intro m u x hx
  obtain ⟨f',Read',hs',ht',hf',_,hR',hPair⟩ := cap m (Nat.cast_nonneg m) p₀ hp₀
  have hsame (q : P) (hq : q ∈ region e) : f' q = f e m q := by
    obtain ⟨z,hz,hu,rfl⟩ := (hRegion e q).mp hq
    exact (hf' z hu hz).trans ((hShift e m).2.2.2.2.2.2.1 z hu hz).symm
  have hsameR (q : P) (hq : q ∈ region e) : Read' q = Read q :=
    hReadUnique q hq _ (hR' q hq)
  let U' := {q : P | q ∈ tail e m ∧ f'.symm q ∈ U}
  have hU'o : IsOpen U' := by
    have htgt : f'.target = tail e m := ht'
    change IsOpen (tail e m ∩ f'.symm ⁻¹' U)
    rw [← htgt]
    exact f'.symm.isOpen_inter_preimage hU
  have hU's : U' ⊆ strip e m := by
    intro q hq
    have hq' := hUt _ hq.2
    have heq : f e m (f'.symm q) = q :=
      (hsame _ (hUr hq.2)).symm.trans (f'.right_inv (ht'.symm ▸ hq.1))
    have hq'' := (hShift e m).2.2.2.2.1 _ (hUr hq.2)
    rw [heq] at hq''
    exact ⟨hq.1.1,by linarith [hq'.1],by linarith [hq'.2]⟩
  obtain ⟨_,_,_,hweak⟩ := hPair U hU hUr
  obtain ⟨u₀,F₀,hU₀,_,hU₀N,hF₀N,hWF⟩ := hweak (x.val.ofLp 0) (Nref x)
    (fun v hv => hWeak U' hU'o v hv u x hx)
  have hWF' : ∀ v : Tensor, Test U v →
      (∫ q : P, inner ℝ (u₀ q) (Read q (native0 (AdjTest v) q)) ∂(μ.restrict U)) =
        ∫ q : P, inner ℝ (F₀ q) (Read q (native0 v q)) ∂(μ.restrict U) := by
    intro v hv
    refine Eq.trans ?_ ((hWF v hv).trans ?_)
    · apply integral_congr_ae
      filter_upwards [ae_restrict_mem hU.measurableSet] with q hq
      rw [hsameR q (hUr hq)]
    · apply integral_congr_ae
      filter_upwards [ae_restrict_mem hU.measurableSet] with q hq
      rw [hsameR q (hUr hq)]
  obtain ⟨uG,fG,hread,_,hnu,hnf,_,hjets⟩ := hget u₀ F₀ hWF'
  have hnU : ‖uG‖^2 ≤ ∫ q in strip e m, ‖x.val.ofLp 0 q‖^2 ∂μ := by
    refine le_trans (b := ‖u₀‖^2) ?_ ?_
    · rw [hnu,l2_energy u₀]
      exact integral_mono_measure (Measure.restrict_mono_set μ hCell)
        (Eventually.of_forall fun _ => sq_nonneg _) (restrictEnergy u₀)
    · rw [hU₀N]
      exact integral_mono_measure (Measure.restrict_mono_set μ hU's)
        (Eventually.of_forall fun _ => sq_nonneg _) (restrictEnergy _).integrableOn
  have hnF : ‖fG‖^2 ≤ ∫ q in strip e m, ‖Nref x q‖^2 ∂μ := by
    refine le_trans (b := ‖F₀‖^2) ?_ ?_
    · rw [hnf,l2_energy F₀]
      exact integral_mono_measure (Measure.restrict_mono_set μ hCell)
        (Eventually.of_forall fun _ => sq_nonneg _) (restrictEnergy F₀)
    · rw [hF₀N]
      exact integral_mono_measure (Measure.restrict_mono_set μ hU's)
        (Eventually.of_forall fun _ => sq_nonneg _) (restrictEnergy _).integrableOn
  let src : List (Fin 4) → Lp F 2 (vol.restrict O) := fun _ => Tf fG
  obtain ⟨jets,hj₀,hjet,hjb⟩ := hjets 0 src (hTf fG)
    (by intro w i hi; exact False.elim (Nat.not_lt_zero _ hi))
  obtain ⟨newJets,hj,hJnorm,hJread⟩ := htrans jets hjet
  obtain ⟨T,hT,hTu⟩ := hRecover U hU hUr u₀
  have hLoc : (fun z => newJets [] z) =ᵐ[vol.restrict B]
      (fun z => Vtrans (lith (R (AdjointTensorChartReadout.localReadout E J (p := 0)
        g a (stdOrthonormalBasis ℝ ad) T (coord z))))) := by
    filter_upwards [hJread,hj₀,hbflat.ae_eq hread,ae_restrict_mem (show MeasurableSet B from Metric.isOpen_ball.measurableSet)] with z h1 h2 h3 hz
    have hu := hOU' (hBO hz)
    have hv := hTu _ (hCell (hQ z hu))
    exact h1.trans (congrArg Vtrans (h2.trans (congrArg lith
      (h3.trans ((congrArg (Dread z) hv.symm).trans (hDread z hu T))))))
  obtain ⟨out,_,_,hOutN,hOutSupp,hOutVal⟩ := hout T hT newJets hLoc hj
  obtain ⟨R',hinj,hR'',hff⟩ := hFor e m
  obtain ⟨y,hy,hY⟩ := hff W hWC (hWU.trans hUr) out (hOutSupp 0)
  refine ⟨y,?_,?_⟩
  · filter_upwards [ae_restrict_mem hU.measurableSet,hU₀,ae_restrict_of_ae hOutVal,
      ae_restrict_of_ae_restrict_of_subset hUr hY] with q hq hu hv hyq
    have hqr := hUr hq
    have hfqr : f e m q ∈ region e :=
      (show f e m q ∈ tail e m from (hShift e m).2.1 ▸
        (f e m).map_source ((hShift e m).1.symm ▸ hqr)).1
    have heq (p) (h : p ∈ region e) : R' p = Read p :=
      hReadUnique p h _ (hR'' p h)
    apply hinj (f e m q) hfqr
    have hβφ : β' q * φ q = β q := by
      rw [show β' q = β q * (φ q)⁻¹ from rfl,mul_assoc,inv_mul_cancel₀ (hp q).ne',mul_one]
    have hv' : out.val.ofLp 0 q = β q • native0 T q := by
      refine hv.trans ?_
      change CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0)
        ad g q b ((β' q * φ q) • T q) = _
      rw [hβφ]
      exact map_smul (CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0) ad g q b) (β q) (T q)
    rw [hyq,hv',heq q hqr,map_smul,hTu q hq,hu,hsame q hqr,
      hsameR _ hfqr,heq _ hfqr,map_smul]
  · rw [hy]
    have hsrc : (∑ j : Fin (0+1), ∑ i : Fin j.val → Fin 4, ‖src (List.ofFn i)‖) ≤
        ‖Tf‖ * ‖fG‖ := by
      change (∑ j : Fin 1, ∑ i : Fin j.val → Fin 4, ‖src (List.ofFn i)‖) ≤ _
      rw [Fin.sum_univ_one]
      change (∑ _i : Fin 0 → Fin 4, ‖Tf fG‖) ≤ _
      rw [Fintype.sum_unique]
      exact Tf.le_opNorm fG
    have hjb' (j : Fin 3) (i : Fin j.val → Fin 4) :
        ‖newJets (List.ofFn i)‖ ≤ (1:ℝ) * (D 0 * (‖uG‖+C*‖fG‖)) := by
      rw [hJnorm,one_mul]
      refine (hjb j.val i (Nat.le_of_lt_succ j.isLt)).trans (mul_le_mul_of_nonneg_left ?_ (hD 0).le)
      dsimp [C]
      linarith only [hsrc]
    have htotal : ‖out‖ ≤ d*(‖uG‖+C*‖fG‖) := by
      refine hOutN.trans (le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
        fun j _ => Finset.sum_le_sum fun i _ => hjb' j i) hD₁.le) ?_)
      rw [show d = D₁ * n * D 0 from rfl]
      simp only [← Finset.sum_mul, n]
      exact le_of_eq (by ring)
    have hen : ‖uG‖^2 + ‖fG‖^2 ≤ Energy e m x := add_le_add hnU hnF
    have hen₀ : 0 ≤ Energy e m x :=
      le_trans (add_nonneg (sq_nonneg _) (sq_nonneg _)) hen
    calc
      ‖out‖^2 ≤ (d*(‖uG‖+C*‖fG‖))^2 := pow_le_pow_left₀ (norm_nonneg _) htotal 2
      _ ≤ d^2 * ((1+C ^ 2)*(‖uG‖^2+‖fG‖^2)) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (C*‖uG‖-‖fG‖)]) (sq_nonneg _)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul (le_add_of_nonneg_left zero_le_one) hen
          (add_nonneg (sq_nonneg _) (sq_nonneg _)) (add_nonneg zero_le_one hD0)

def ExpectedBothCompleteNativeTails : Prop :=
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
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  S.GeometryConditions →
  0 < ν →
  let reducible : Bool → Prop := fun _ => True;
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
      let Z := CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 0 0;
      let b := ASDDomains.coefficientBasis;
      let Tensor := ASDAdjoint.CovariantTensor E 0;
      let native0 := fun (T : Tensor) (q : P) =>
        CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0) ad g q b (T q);
      let Jet := ASDDomains.JetSpace μ 0;
      let Native := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0;
      let Core2 := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
      let jet2 := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2;
      let Δref := scalarNativeDeltaCore E J g Aref Dref;
      let φ := S.weight;
  ∀ (X : Submodule ℝ (Jet 2)) (Y : Submodule ℝ (Jet 0)),
    (X : Set (Jet 2)) = Native 2 → (Y : Set (Jet 0)) = Native 0 →
  let zeroY := fun (y : Y) => y.val.ofLp 0;
  ∀ (β : ASDAdjoint.CovariantTensor E 1),
  let A := ASDAdjoint.addToConnection E Aref β;
  ∀ (DA : ASDAdjoint.NativeAdjointConnection E J A)
    (aH : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order),
  ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 S.order φ aH β →
  let Δ := scalarNativeDeltaCore E J g A DA;
  ∀ L : X →L[ℝ] Y,
    (∀ (a : Core2) (x : X), x.val = jet2 a → ∀ᵐ q : P ∂μ,
      zeroY (L x) q = (φ q)⁻¹ • native0 (Δ (fun p => φ p • a.val.val p)) q) →
  let JY : Y →L[ℝ] Lp Z 2 μ := originalJetComponent μ Y.subtypeL (0 : Fin 1);
  let F₂ := fun e => endMap e '' {z : UnitS3 × Completion.PositiveTime | (2:ℝ) ≤ z.2.val};
  let Tail := (Subtype.val : P → Completion.Ambient disk) ⁻¹' (F₂ false ∪ F₂ true);
  ∃ Nref Kc : X →L[ℝ] Lp Z 2 μ, JY.comp L = Nref + Kc ∧ IsCompactOperator Kc ∧
    (∀ (a : Core2) (x : X), x.val = jet2 a → ∀ᵐ q : P ∂μ,
      Nref x q = (φ q)⁻¹ • native0 (Δref (fun p => φ p • a.val.val p)) q) ∧
    ∃ W > (0 : ℝ), ∀ (u : Core2) (x : X), x.val = jet2 u →
      ∑ j : Fin 3, (∫ q in Tail, ‖x.val.ofLp j q‖^2 ∂μ) ≤ W*(‖x.val.ofLp 0‖^2 + ‖Nref x‖^2)

theorem the_same_actual_scalar_reference_controls_every_native_slot_on_both_full_tails : ExpectedBothCompleteNativeTails.{u} := by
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
  intro E J g Aref Dref μ ad endMap hGeom hν reducible hRegular
    Adj AdjV Tan AdjMap TanMap preferredAdj fixedAdj preferredTan fixedTan hFrames
  letI : BorelSpace P := ⟨rfl⟩
  intro Z b Tensor native0 Jet Native Core2 jet2 Δref φ X Y hX hY zeroY β A DA aH hAW Δ L hL JY F₂ Tail

  obtain ⟨region,r,p₀,_,hd,ho,hreg,_,hm,hr,hp,_⟩ :=
    OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder.the_original_two_open_ends_supply_the_literal_region_time_origins_and_product_measure S hGeom
  let q₀ := ASDGeometry.endPoint G false (p₀ false) (hp false).1
  obtain ⟨Nref,Kc,hLref,hCK,hRead,hWeak,hRet⟩ :=
    OriginalReferenceScalarHasItsActualLowAxisH2.the_same_low_reference_test_controls_the_actual_translated_axis_second_jet
      S hGeom hν hRegular hFrames region r ho hreg hr X Y hX hY β DA aH hAW L hL q₀
  refine ⟨Nref,Kc,hLref,hCK,hRead,?_⟩
  let V := Model 4
  let M := Completion.Ambient disk
  let cyl := UnitS3 × Completion.PositiveTime
  let off := fun e (z : cyl) => endMap e z ∉ Set.range (Completion.surfaceMap disk)
  let Am := fun e => endMap e '' {z : cyl | z.2.val ∈ Icc (3/2 : ℝ) 3}
  let strip := fun e (m : ℕ) => {q : P | q ∈ region e ∧ r e q ∈ Ioo ((5/4 : ℝ)+m) (13/4+m)}
  let small := fun e (m : ℕ) => {q : P | q ∈ region e ∧ r e q ∈ Ioo ((27/16 : ℝ)+m) (45/16+m)}
  let tail := fun e (m : ℕ) => {q : P | q ∈ region e ∧ 1+(m : ℝ) < r e q}
  let Energy := fun (e : Bool) (m : ℕ) (x : X) =>
    (∫ q in strip e m, ‖x.val.ofLp 0 q‖^2 ∂μ) + (∫ q in strip e m, ‖Nref x q‖^2 ∂μ)
  have hEn (e m x) : 0 ≤ Energy e m x :=
    add_nonneg (integral_nonneg (fun _ => sq_nonneg _)) (integral_nonneg (fun _ => sq_nonneg _))
  obtain ⟨f,hShift,hPull,hFor⟩ :=
    actualShifts S hGeom hν hRegular hFrames region r ho hreg hr X hX p₀ (fun e => (hp e).1)
  let Ω (e) := endMap e '' {z : cyl | z.2.val ∈ Ioo (25/16:ℝ) (47/16)}
  let U (e) := (Subtype.val : P → M) ⁻¹' Ω e
  let slab (e) := endMap e '' {z : cyl | z.2.val ∈ Icc (27/16:ℝ) (45/16)}
  have emb (e) : Topology.IsOpenEmbedding (endMap e) := by
    cases e
    · exact G.innerOpenEnd_openEmbedding
    · exact G.outerOpenEnd_openEmbedding
  have hΩ (e) : IsOpen (Ω e) :=
    (emb e).isOpenMap _ (isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_snd))
  have hU (e) : IsOpen (U e) := (hΩ e).preimage continuous_subtype_val
  have hSlab (e) : IsCompact (slab e) := compactSubstrip.image (emb e).continuous
  have hSU (e) : slab e ⊆ Ω e := image_mono (by
    intro z hz
    change z.2.val ∈ Icc _ _ at hz
    exact ⟨lt_of_lt_of_le (by norm_num) hz.1,lt_of_le_of_lt hz.2 (by norm_num)⟩)
  have hUAm (e) : Ω e ⊆ Am e := image_mono (by
    intro z hz
    change z.2.val ∈ Ioo _ _ at hz
    exact ⟨le_trans (by norm_num) hz.1.le,le_trans hz.2.le (by norm_num)⟩)
  have hj (e) (q : P) (z : cyl) (he : endMap e z = q.val) (ht : 1 < z.2.val) :
      q ∈ region e ∧ r e q = z.2.val := by
    have hz : off e z := fun h => q.property (he ▸ h)
    have hq : ASDGeometry.endPoint G e z hz = q := Subtype.ext he
    exact ⟨(hreg e q).mpr ⟨z,hz,ht,hq⟩,hq ▸ hr e z hz ht⟩
  have htU (e) (q : P) (h : q.val ∈ Ω e) :
      q ∈ region e ∧ r e q ∈ Ioo (23/16 : ℝ) (49/16) := by
    obtain ⟨z,hz,he⟩ := h
    change z.2.val ∈ Ioo _ _ at hz
    obtain ⟨h₁,h₂⟩ := hj e q z he (lt_trans (by norm_num) hz.1)
    rw [h₂]
    exact ⟨h₁,lt_trans (by norm_num) hz.1,lt_trans hz.2 (by norm_num)⟩
  have hur (e) : U e ⊆ region e := fun q h => (htU e q h).1
  obtain ⟨rAxis,hra,hAxis⟩ := hRet Ω hΩ htU (fun e=>⟨p₀ e,(hp e).1⟩)
  have hs (e m) : IsOpen (strip e m) := (ho e).inter (isOpen_Ioo.preimage (hm e).1)
  have ht (e m) : IsOpen (small e m) := (ho e).inter (isOpen_Ioo.preimage (hm e).1)
  have hv (e m) : small e m ⊆ tail e m := by
    rintro q ⟨hq,hq',_⟩
    exact ⟨hq,lt_trans (by linarith) hq'⟩
  letI : BorelSpace ↥G.complementOpen := ⟨rfl⟩
  have hlocal := (OriginalASDNativeCovariantJetSupportIsDeterminedByItsZeroRead.native_covariant_jets_agree_on_each_open_set_where_their_actual_zero_reads_agree S hGeom 2 X hX).1
  have hside (e : Bool) :
      ∃ D > (0 : ℝ), ∀ (m : ℕ) (u : Core2) (x : X), x.val = jet2 u →
        ∀ j : Fin 3, (∫ q in small e m, ‖x.val.ofLp j q‖^2 ∂μ) ≤ D * Energy e m x := by
    have hOrd := ordinary S hGeom hν hRegular hFrames region r ho hreg hr X hX Nref hWeak
      f hShift hFor e (p₀ e) (hp e).1 (U e) (hU e) (hur e) (fun q h => (htU e q h).2)
    letI : Nonempty (V ≃L[ℝ] V) := ⟨ContinuousLinearEquiv.refl ℝ V⟩
    choose! LOrd rOrd hro hreturn using hOrd
    obtain ⟨n,W,hW,_,ρ,hρ,hSum,_⟩ :=
      OriginalASDEndAnalyticWindowsCarryTheirActualFiniteCutoffCover.the_actual_ordinary_and_axis_windows_cover_the_same_compact_strip_with_original_profiles
        S hν hGeom (slab e) (Ω e) (hSlab e) (hΩ e) (hSU e) LOrd rOrd (rAxis e)
          (fun a ha => hro a ha) (hra e)
    have patches (i : Fin n) :
        ∃ D > (0:ℝ), ∀ (m : ℕ) (u : Core2) (x : X), x.val = jet2 u →
          ∃ y : X, ((fun q => y.val.ofLp 0 (f e m q)) =ᵐ[μ.restrict (U e)]
            fun q => ρ i q.val • x.val.ofLp 0 (f e m q)) ∧ ‖y‖^2 ≤ D * Energy e m x := by
      obtain ⟨hw,hcl,hw'⟩ := hW i
      obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hρ i
      rcases hw' with ⟨a,b',ha,_,hbr,_,_,_,_,htr⟩ | hax
      · obtain ⟨hb,hc,hts⟩ := htr (ρ i) h₁ h₂ h₃
        exact hreturn a ha (fun q => ρ i q.val) hb hc
          (hts.trans (image_mono (Metric.ball_subset_ball hbr.le)))
      · have ha : tsupport (ρ i) ⊆ Am e := h₃.trans (subset_closure.trans (hcl.trans (hUAm e)))
        obtain ⟨D,hD,hp'⟩ := hAxis e (W i) hw hcl hax (fun _ => ρ i)
          (fun _ => ⟨h₁,h₂,h₃,by simpa [Am] using ha,h₅,h₄⟩)
        refine ⟨D,hD,?_⟩
        intro m u x hx
        obtain ⟨hγ,hp''⟩ := hp' f hShift m
        obtain ⟨patch,heq,_,hb⟩ := hp'' u x hx
        have hpushed := (hShift e m).2.2.2.2.2.2.2
        have hcomp := hpushed.quasiMeasurePreserving.ae (ae_restrict_of_ae heq)
        refine ⟨patch,?_,hb⟩
        filter_upwards [ae_restrict_mem (hU e).measurableSet,
          ae_restrict_of_ae_restrict_of_subset (hur e) hcomp] with q hq he
        have hqr := hur e hq
        let γ := (tail e m).piecewise (fun p => ρ i ((f e m).symm p).val) (0 : P → ℝ)
        let push := (region e).piecewise (f e m) id
        have he' : patch.val.ofLp 0 (push q) = γ (push q) • x.val.ofLp 0 (push q) := he
        have hu : push q = f e m q := Set.piecewise_eq_of_mem _ _ _ hqr
        have hg : γ (f e m q) = ρ i q.val := hγ q hqr
        rw [hu,hg] at he'
        exact he'
    choose D hD hy using patches
    refine ⟨1+(n:ℝ)*(∑ i, D i),add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg (fun i _ => (hD i).le))),?_⟩
    intro m u x hx j
    choose y hloc hn using fun i => hy i m u x hx
    let pull := (tail e m).piecewise (f e m).symm id
    let z : X →L[ℝ] Lp Z 2 μ := originalJetComponent μ X.subtypeL (0 : Fin 3)
    have hh := sumAfterShift z x y (fun i q => ρ i q.val) (U e) (small e m)
      (region e) (tail e m) (hU e).measurableSet (ht e m).measurableSet (f e m)
      pull (hPull e m) (hv e m) (by
        intro q hq
        have hqt := hv e m hq
        dsimp only [pull]
        rw [Set.piecewise_eq_of_mem _ _ _ hqt]
        have hw : q ∈ (f e m).target := (hShift e m).2.1.symm ▸ hqt
        have hqr : (f e m).symm q ∈ region e := (hShift e m).1 ▸ (f e m).map_target hw
        have he := (f e m).right_inv hw
        have htime := (hShift e m).2.2.2.2.1 _ hqr
        rw [he] at htime
        obtain ⟨w,hw',hwtime,hmatch⟩ := (hreg e _).mp hqr
        have htm := hr e w hw' hwtime
        rw [hmatch] at htm
        have hsl : ((f e m).symm q).val ∈ slab e := by
          obtain ⟨_,hw1,hw2⟩ := hq
          exact ⟨w,⟨by linarith,by linarith⟩,congrArg Subtype.val hmatch⟩
        exact ⟨hSU e hsl,he,hSum _ hsl⟩) hloc
    have hslots := hlocal _ (ht e m) (∑ i, y i) x hh j
    refine (localBound _ _ hslots.symm).trans ?_
    exact (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (∑ i, y i).val j) 2).trans
      ((sumEstimate y (Energy e m x) D hn).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left zero_le_one) (hEn e m x)))
  choose D hD hsideD using hside
  let B := max (D false) (D true)
  have hB : 0 < B := lt_of_lt_of_le (hD false) (le_max_left _ _)
  have hle (e) : D e ≤ B := by cases e; exact le_max_left _ _; exact le_max_right _ _
  have hcover : Tail ⊆ ⋃ i : Bool × ℕ, small i.1 i.2 := by
    have hf (e) (q : P) (hq : q.val ∈ F₂ e) : q ∈ ⋃ i : Bool × ℕ, small i.1 i.2 := by
      obtain ⟨w,hw,he⟩ := hq
      change (2:ℝ) ≤ w.2.val at hw
      obtain ⟨h₁,h₂⟩ := hj e q w he (lt_of_lt_of_le (by norm_num) hw)
      let m := ⌊w.2.val-7/4⌋₊
      have hm₁ : (m:ℝ) ≤ w.2.val-7/4 := Nat.floor_le (by linarith)
      have hm₂ : w.2.val-7/4 < (m:ℝ)+1 := Nat.lt_floor_add_one _
      exact mem_iUnion.mpr ⟨(e,m),h₁,by dsimp; linarith,by dsimp; linarith⟩
    intro q hq
    exact Or.elim hq (hf false q) (hf true q)
  refine ⟨6*B,by positivity,?_⟩
  intro u x hx
  have hj' (j : Fin 3) : (∫ q in Tail, ‖x.val.ofLp j q‖^2 ∂μ) ≤
      2*B*(‖x.val.ofLp 0‖^2+‖Nref x‖^2) :=
    coverBound region r hd (fun i => strip i.1 i.2) (fun i => small i.1 i.2)
      (fun i => (hs i.1 i.2).measurableSet) (fun i => (ht i.1 i.2).measurableSet)
      (fun _ _ h => h) Tail hcover (x.val.ofLp 0) (Nref x) (x.val.ofLp j) B hB.le
        (fun i => (hsideD i.1 i.2 u x hx j).trans
          (mul_le_mul_of_nonneg_right (hle i.1) (hEn i.1 i.2 x)))
  refine (Finset.sum_le_sum (fun j _ => hj' j)).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

open Lean in
run_cmd do
  let env ← getEnv
  let rows : List (Name × List (Name × Nat)) := [
    (``KnotHolonomy.ProofExecution20261113.OriginalReferenceScalarHasBothCompleteNativeTails.localBound, [(``l2_energy, 6)]),
    (``KnotHolonomy.ProofExecution20261113.OriginalReferenceScalarHasBothCompleteNativeTails.stripEnergy, [(``restrict_strip_slots, 10),
      (``strip_overlap, 6)]),
    (``KnotHolonomy.ProofExecution20261113.OriginalReferenceScalarHasBothCompleteNativeTails.coverBound, [(``KnotHolonomy.ProofExecution20261113.OriginalReferenceScalarHasBothCompleteNativeTails.stripEnergy, 14)]),
    (``KnotHolonomy.ProofExecution20261113.OriginalReferenceScalarHasBothCompleteNativeTails.actualShifts, [(``KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndShiftSendsTheSupportedNativePatchForward.the_actual_end_shift_transports_the_same_compact_regular_native_jet_in_both_directions, 15),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets, 8)]),
    (``KnotHolonomy.ProofExecution20261113.OriginalReferenceScalarHasBothCompleteNativeTails.recover, [(``exists_constant_val_model_vector, 7),
      (``read_apply_const_measurable_indicator, 13),
      (``KnotHolonomy.ProofExecution20261113.OriginalReferenceScalarHasBothCompleteNativeTails.readMem, 12)]),
    (``KnotHolonomy.ProofExecution20261113.OriginalReferenceScalarHasBothCompleteNativeTails.ordinary, [(``KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceWeakPairMovesToTheSameEndChart.the_same_original_reference_weak_pair_pulls_back_to_each_actual_end_chart, 15),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDTransportedEndReferenceWeakPairHasItsActualOrdinaryHighChart.the_same_transported_original_end_pair_has_the_regular_chart_and_the_exact_higher_return, 25),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets, 8),
      (``smooth_coordinate_extension, 12),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeakHighSolutionReturnsItsActualNativePatch.the_same_cutoff_regular_high_scalar_solution_returns_its_actual_native_patch, 30),
      (``KnotHolonomy.ProofExecution20261113.OriginalReferenceScalarHasBothCompleteNativeTails.recover, 17),
      (``KnotHolonomy.ProofExecution20261113.OriginalReferenceScalarHasBothCompleteNativeTails.affineVol, 2),
      (``KnotHolonomy.ProofExecution20261113.OriginalReferenceScalarHasBothCompleteNativeTails.flatZero, 13),
      (``KnotHolonomy.ProofExecution20261113.OriginalReferenceScalarHasBothCompleteNativeTails.wordChange, 4)]),
    (``KnotHolonomy.ProofExecution20261113.OriginalReferenceScalarHasBothCompleteNativeTails.the_same_actual_scalar_reference_controls_every_native_slot_on_both_full_tails, [(``KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder.the_original_two_open_ends_supply_the_literal_region_time_origins_and_product_measure, 6),
      (``KnotHolonomy.ProofExecution20261113.OriginalReferenceScalarHasItsActualLowAxisH2.the_same_low_reference_test_controls_the_actual_translated_axis_second_jet, 25),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDEndAnalyticWindowsCarryTheirActualFiniteCutoffCover.the_actual_ordinary_and_axis_windows_cover_the_same_compact_strip_with_original_profiles, 17),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDNativeCovariantJetSupportIsDeterminedByItsZeroRead.native_covariant_jets_agree_on_each_open_set_where_their_actual_zero_reads_agree, 9),
      (``KnotHolonomy.ProofExecution20261113.OriginalReferenceScalarHasBothCompleteNativeTails.actualShifts, 17),
      (``KnotHolonomy.ProofExecution20261113.OriginalReferenceScalarHasBothCompleteNativeTails.ordinary, 26),
      (``KnotHolonomy.ProofExecution20261113.OriginalReferenceScalarHasBothCompleteNativeTails.sumAfterShift, 20),
      (``KnotHolonomy.ProofExecution20261113.OriginalReferenceScalarHasBothCompleteNativeTails.localBound, 8),
      (``KnotHolonomy.ProofExecution20261113.OriginalReferenceScalarHasBothCompleteNativeTails.sumEstimate, 6),
      (``KnotHolonomy.ProofExecution20261113.OriginalReferenceScalarHasBothCompleteNativeTails.coverBound, 20)])]
  for (decl,edges) in rows do
    let some (.thmInfo info) := env.find? decl | throwError "B3123 missing theorem {decl}"
    for (head, minimum) in edges do
      let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
        throwError "B3123 missing applied proof head {decl} {head} {minimum}"
      logInfo m!"B3123_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
    let axs ← Lean.collectAxioms decl
    unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
      throwError "B3123 unexpected axioms {decl} {axs}"
    logInfo m!"B3123_STD3 {decl} {axs}"

#print axioms the_same_actual_scalar_reference_controls_every_native_slot_on_both_full_tails
end KnotHolonomy.ProofExecution20261113.OriginalReferenceScalarHasBothCompleteNativeTails
