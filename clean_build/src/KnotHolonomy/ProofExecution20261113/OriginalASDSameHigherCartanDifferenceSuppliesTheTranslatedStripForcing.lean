import KnotHolonomy.ProofExecution20261113.OriginalASDHigherExtendedScalarActionHasTheSameLiteralLowOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDSameTranslatedReferenceCartanForcingRetainsItsTwoStripEnergy
import KnotHolonomy.ProofExecution20261113.OriginalASDTranslatedEndStripsHaveTheirSameNativeJetEnergyBound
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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameHigherCartanDifferenceSuppliesTheTranslatedStripForcing

open private substrip_energy_le_same_slot from KnotHolonomy.ProofExecution20261113.OriginalASDSameTranslatedReferenceCartanForcingRetainsItsTwoStripEnergy

universe u

set_option linter.style.haveILetI false in
theorem the_same_cartan_difference_has_its_translated_weak_jets_with_summable_native_strip_energy :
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
  let μ := S.measure;
  let cyl := UnitS3 × Completion.PositiveTime;
  let em := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let off := fun e z => em e z ∉ Set.range (Completion.surfaceMap disk);
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
    (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
    (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    (∀ e q, readTime e q = actualCompletedHeight disk q.val) →
    (∀ e, Continuous (readTime e)) →
    let strip := fun s : Bool × ℕ => {q : P | q ∈ region s.1 ∧
      readTime s.1 q ∈ Set.Ioo ((5/4 : ℝ) + s.2) (13/4 + s.2)};
    let E := S.bundle;
    let ad := ASDAdjoint.AdjointModel;
    let Jet := fun k : ℕ => ASDDomains.JetSpace μ 0 k;
    let Native := fun k : ℕ =>
      ASDDomains.SobolevJetSet E S.adjoint S.atlas S.metricData.metric μ S.reference.val.val S.nativeAdjoint 0 k;
    let k := S.order+1;
    let h := S.order-1;
    let Z := fun j : ℕ => CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 j;
    ∀ (X : (m : ℕ) → Submodule ℝ (Jet m)),
      (∀ m, (X m : Set (Jet m)) = Native m) →
      ∀ (loX : X k →L[ℝ] X 2) (loY : X h →L[ℝ] X 0),
        (∀ y, (loY y).val.ofLp 0 = y.val.ofLp 0) →
        ∀ (L₀ : X 2 →L[ℝ] X 0) (gR gRef : ℝ →L[ℝ] X 0)
          (Rlow : WithLp 2 (X 2 × ℝ) ≃L[ℝ] X 0)
          (Ghigh : WithLp 2 (X k × ℝ) →L[ℝ] X h) (GrefHigh : ℝ →L[ℝ] X h),
          (∀ d, Rlow d = L₀ (WithLp.ofLp d).1 + gR (WithLp.ofLp d).2) →
          (∀ d, loY (Ghigh d) = Rlow (WithLp.toLp 2 (loX (WithLp.ofLp d).1,(WithLp.ofLp d).2))) →
          loY.comp GrefHigh = gRef →
          let highDiff := ContinuousLinearMap.toSpanSingleton ℝ (Ghigh (WithLp.toLp 2 ((0 : X k),1))) - GrefHigh;
          loY.comp highDiff = gR - gRef ∧
          ∀ c : ℝ,
            ∃ slots : ∀ (j : Fin (h+1)) (idx : Bool × ℕ), Lp (Z j.val) 2 (μ.restrict (strip idx)),
              (∀ j idx, (fun q : P => slots j idx q) =ᵐ[μ.restrict (strip idx)]
                fun q => (highDiff c).val.ofLp j q) ∧
              Summable (fun idx => ∑ j, ‖slots j idx‖^2) ∧
              (∑' idx, ∑ j, ‖slots j idx‖^2) ≤ 2 * ‖highDiff c‖^2 ∧
              let V := Model 4;
              let vol := (volume : Measure V);
              let rank := Module.finrank ℝ ad;
              let F := EuclideanSpace ℝ (Fin rank);
              let Coord := EuclideanSpace ℝ (TensorHSReadout.Index 4 rank 0);
              let lith := (stdOrthonormalBasis ℝ ad).repr;
              let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
              let Weak := fun (W : Set V) (A : Type) [NormedAddCommGroup A] [InnerProductSpace ℝ A]
                (jets : List (Fin 4) → Lp A 2 (vol.restrict W)) =>
                ∀ (word : List (Fin 4)) (i : Fin 4), word.length < h →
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
                  ∀ (R₀ : Off → Z 0 →L[ℝ] ad) (G₀ : Lp (Z 0) 2 μ →L[ℝ] Lp ad 2 phys)
                    (change₀ : Off → Z 0 →L[ℝ] Coord) (Dread : ℝ),
                    0 < Dread →
                    (∀ z : Off, z.val ∈ W → ∀ y : Z 0,
                      change₀ z y = (WithLp.toLp 2 (fun i : TensorHSReadout.Index 4 rank 0 =>
                        lith (R₀ z y) i.2) : Coord)) →
                    (∀ b : Lp (Z 0) 2 μ,
                      (fun z : Off => G₀ b z.val) =ᵐ[mZ] fun z => R₀ z (b (f (pc z)))) →
                    ∀ (read : List (Fin 4) → X h →L[ℝ] Lp Coord 2 flat),
                      (∀ x : X h, (fun z : Off => read [] x z.val) =ᵐ[mZ]
                        fun z => change₀ z (x.val.ofLp 0 (f (pc z)))) →
                      (∀ x : X h, Weak W Coord (fun word => read word x)) →
                      (∀ word, word.length ≤ h → ∀ x : X h, ‖read word x‖ ^ 2 ≤
                        Dread * ∑ j : Fin (h+1), ∫ q in target, ‖x.val.ofLp j q‖ ^ 2 ∂μ) →
                      ∃ jets : List (Fin 4) → Lp F 2 flat,
                        Weak W F jets ∧
                        ((fun z : Off => jets [] z.val) =ᵐ[mZ] fun z =>
                          lith (G₀ (((gR-gRef) c).val.ofLp 0) z.val)) ∧
                        ∀ word, word.length ≤ h → ‖jets word‖^2 ≤ Dread * ∑ j, ‖slots j index‖^2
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


  intro μ cyl em off region readTime hOpen hDisjoint hRegion hHeight hCont strip
    E ad Jet Native k h Z X hX loX loY hLoY L₀ gR gRef Rlow Ghigh GrefHigh hLowSplit hHighSquare hRefDown highDiff
  have hAtOne : loY (Ghigh (WithLp.toLp 2 ((0 : X k),1))) = gR 1 := by
    rw [hHighSquare,hLowSplit]
    change L₀ (loX (0 : X k)) + gR 1 = gR 1
    simp only [map_zero,zero_add]
  have hDown : loY.comp highDiff = gR - gRef := by
    apply ContinuousLinearMap.ext_ring
    change loY ((ContinuousLinearMap.toSpanSingleton ℝ (Ghigh (WithLp.toLp 2 ((0 : X k),1))) - GrefHigh) 1) = _
    rw [sub_apply,ContinuousLinearMap.toSpanSingleton_apply_one,map_sub,hAtOne,sub_apply]
    exact congrArg (fun z : X 0 => gR 1 - z) (DFunLike.congr_fun hRefDown 1)
  refine ⟨hDown,?_⟩
  intro c
  obtain ⟨_,_,restrictJet⟩ :=
    OriginalASDTranslatedEndStripsHaveTheirSameNativeJetEnergyBound.the_actual_two_end_strips_have_overlap_two_and_square_summable_native_jet_reads
      S region readTime hOpen hDisjoint hRegion hHeight hCont
  let v : Jet h := (highDiff c).val
  have each (j : Fin (h+1)) :
      ∃ r : (idx : Bool × ℕ) → Lp (Z j.val) 2 (μ.restrict (strip idx)),
        (∀ idx, (fun q : P => r idx q) =ᵐ[μ.restrict (strip idx)] fun q => v.ofLp j q) ∧
        (∀ I : Finset (Bool × ℕ), ∑ idx ∈ I, ‖r idx‖^2 ≤ 2 * ‖v.ofLp j‖^2) := by
    obtain ⟨r,hRead,hUpper,_,_⟩ := restrictJet 0 h j (v.ofLp j)
    exact ⟨r,hRead,hUpper⟩
  choose slots hSlot hSlotBound using each
  have hFinite (I : Finset (Bool × ℕ)) : (∑ idx ∈ I, ∑ j, ‖slots j idx‖^2) ≤ 2 * ‖highDiff c‖^2 := calc
    _ = ∑ j, ∑ idx ∈ I, ‖slots j idx‖^2 := Finset.sum_comm
    _ ≤ ∑ j, 2 * ‖v.ofLp j‖^2 := Finset.sum_le_sum fun j _ => hSlotBound j I
    _ = 2 * ‖highDiff c‖^2 := by change _ = 2 * ‖v‖^2; rw [← Finset.mul_sum, ← PiLp.norm_sq_eq_of_L2 _ v]
  have hSum : Summable (fun idx => ∑ j, ‖slots j idx‖^2) :=
    summable_of_sum_le (fun idx => Finset.sum_nonneg fun j _ => sq_nonneg ‖slots j idx‖) hFinite
  refine ⟨slots,hSlot,hSum,hSum.tsum_le_of_sum_le hFinite,?_⟩
  intro V vol rank F Coord lith d Weak s C Off inc pc ρ W hW flat phys mZ f target index hTarget
    R₀ G₀ change₀ Dread hDread hScalar hG read hRead hWeak hReadBound
  have hNativeBound : (∑ j : Fin (h+1), ∫ q in target, ‖(highDiff c).val.ofLp j q‖^2 ∂μ) ≤
      ∑ j, ‖slots j index‖^2 := by
    apply Finset.sum_le_sum
    intro j _
    exact substrip_energy_le_same_slot hTarget (v.ofLp j) (slots j index) (hSlot j index)
  obtain ⟨take,hTake,_,hWeakTake⟩ :=
    OriginalASDFixedTensorCoordinateSlicesPreserveTheSameOrderedWeakJets.the_actual_tensor_coordinate_slices_preserve_ordered_weak_jets_and_local_l2_energy
      rank
  let empty : Fin 0 → Fin 4 := fun i => Fin.elim0 i
  let jets := fun word => (take 0 empty).compLp (read word (highDiff c))
  have hOut := hWeakTake 0 empty W h (fun word => read word (highDiff c))
    (fun word i hi v hv => hWeak (highDiff c) word i hi v hv.1 hv.2.1 hv.2.2)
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
  have hLow : loY (highDiff c) = (gR - gRef) c :=
    congrArg (fun L : ℝ →L[ℝ] X 0 => L c) hDown
  have hLowValue : (highDiff c).val.ofLp 0 = ((gR - gRef) c).val.ofLp 0 :=
    (hLoY (highDiff c)).symm.trans (congrArg (fun y : X 0 => y.val.ofLp 0) hLow)
  refine ⟨jets,?_,?_,?_⟩
  · intro word i hi v hv hc hs
    exact hOut.1 word i hi v ⟨hv,hc,hs⟩
  · have hOutRead := hIncQ.ae_eq_comp (hOut.2.1 [])
    filter_upwards [hOW,hOutRead,hRead (highDiff c),hG (((gR-gRef) c).val.ofLp 0)] with z hz hOutAt hReadAt hGAt
    change jets [] z.val = take 0 empty (read [] (highDiff c) z.val) at hOutAt
    rw [hOutAt,hReadAt,hLowValue]
    let value : Z 0 := ((gR-gRef) c).val.ofLp 0 (f (pc z))
    change take 0 empty (change₀ z value) = lith (G₀ (((gR-gRef) c).val.ofLp 0) z.val)
    calc
      _ = take 0 empty (WithLp.toLp 2 (fun i : TensorHSReadout.Index 4 rank 0 =>
          lith (R₀ z value) i.2) : Coord) := congrArg (take 0 empty) (hScalar z hz value)
      _ = lith (R₀ z value) := by
        apply PiLp.ext
        intro i
        exact hTake 0 empty _ i
      _ = _ := (congrArg (fun a : ad => lith a) hGAt).symm
  · intro word hw
    calc
      _ ≤ ‖read word (highDiff c)‖^2 :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hOut.2.2.1 word)
      _ ≤ Dread * (∑ j : Fin (h+1), ∫ q in target, ‖(highDiff c).val.ofLp j q‖^2 ∂μ) :=
        hReadBound word hw (highDiff c)
      _ ≤ _ := mul_le_mul_of_nonneg_left hNativeBound hDread.le

end KnotHolonomy.ProofExecution20261113.OriginalASDSameHigherCartanDifferenceSuppliesTheTranslatedStripForcing
