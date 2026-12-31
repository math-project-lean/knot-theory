import KnotHolonomy.ProofExecution20261113.OriginalASDSameActualEndTimeShiftRescalesTheNativeConnection
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredOrderedJetsMultiplyByTheActualSmoothScalar

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8000000

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

open KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis
open scoped Matrix.Norms.Elementwise InnerProductSpace


namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameTranslatedNormalizedConnectionGivesItsWeightedWeakArrays

universe u

set_option linter.style.haveILetI false in
theorem the_same_translated_connection_has_its_literal_weighted_four_weak_coefficient_arrays :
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
    ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e z (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
        readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      let V := Model 4;
      let rank := Module.finrank ℝ ad;
      let F := EuclideanSpace ℝ (Fin rank);
      let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
      let vol := (volume : Measure V);
      let lith := (stdOrthonormalBasis ℝ ad).repr;
      let Weak := fun (W : Set V) (k : ℕ) (jets : List (Fin 4) → Lp F 2 (vol.restrict W)) =>
        ∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
          ∀ v : V → F, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ W →
            (∫ z : V, inner ℝ (jets (i :: word) z) (v z) ∂(vol.restrict W)) =
              -(∫ z : V, inner ℝ (jets word z) (fderiv ℝ v z (d i)) ∂(vol.restrict W));
      ∀ (e : Bool) (s : Completion.Surface disk),
        let C := S.atlas.charts s;
        let U := ASDGeometry.uniformizingSource G ν C.chart;
        let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
        let inc : Off → V := Subtype.val;
        let pc := fun z : Off => ASDAdjoint.coverPoint ν C.chart z;
        let ρ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s);
        ∀ (x₀ : V) (radius : ℝ), IsOpen U → 0 < radius → Metric.closedBall x₀ radius ⊆ U →
          let W := Metric.ball x₀ radius;
          (∀ z : Off, z.val ∈ W → pc z ∈ region e) →
          ∀ w : V → ℝ, ContDiffOn ℝ ∞ w U → (∀ z : Off, w z.val = S.weight (pc z)) →
            let flat := vol.restrict W;
            let mZ := ((vol.comap inc).withDensity (fun z => ENNReal.ofReal (ρ z.val))).restrict (inc ⁻¹' W);
            let k := S.order;
            let dscalar := fun (i : Fin 4) (h : V → ℝ) (z : V) => fderiv ℝ h z (d i);
            let deriv := fun (word : List (Fin 4)) => word.foldr dscalar w;
            let splits := fun (word : List (Fin 4)) =>
              word.foldr (fun i (s : List (List (Fin 4) × List (Fin 4))) =>
                (s.map fun p => (i :: p.1, p.2)) ++ (s.map fun p => (p.1, i :: p.2))) [([], [])];
            ∃ Cbound > (0 : ℝ),
              ∀ (a : ℝ) (ha : 0 ≤ a) (f : OpenPartialHomeomorph P P),
                (∀ (z : UnitS3 × Completion.PositiveTime) (ht : 1 < z.2.val)
                  (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
                  f (ASDGeometry.endPoint G e z hz) =
                    ASDGeometry.endPoint G e (originalCylinderTimeShift a ha z)
                      (original_actual_end_time_shift_preserves_complement G e z hz a ha)) →
                let κ := @ite ℝ (reducible e) (Classical.propDecidable _) (-(S.delta e)) 0;
                let factor := Real.exp (κ * a);
                ∀ (A : ASDAdjoint.CovariantTensor E 1)
                  (ajet : Fin 4 → List (Fin 4) → Lp F 2 flat),
                  (∀ i, Weak W k (ajet i)) →
                  (∀ i, (fun z : Off => ajet i [] z.val) =ᵐ[mZ] fun z =>
                    ((S.weight (f (pc z)))⁻¹) • lith (C.fiberIsometry z
                      (originalActualAdjointTensorPullback E J e f A (pc z)
                        (fun _ => ASDAdjoint.coverTangent ν C.chart z (d i))))) →
                  ∃ actual : Fin 4 → List (Fin 4) → Lp F 2 flat,
                    (∀ i, Weak W k (actual i)) ∧
                    (∀ i, (fun z : Off => actual i [] z.val) =ᵐ[mZ] fun z =>
                      lith (C.fiberIsometry z (originalActualAdjointTensorPullback E J e f A (pc z)
                        (fun _ => ASDAdjoint.coverTangent ν C.chart z (d i))))) ∧
                    (∀ i word, word.length ≤ k → (fun z : V => actual i word z) =ᵐ[flat] fun z =>
                      factor • ((splits word).map (fun p => (deriv p.1 z) • ajet i p.2 z)).sum) ∧
                    ∀ (i : Fin 4) (m : ℕ) (b : Fin m → Fin 4), m ≤ k →
                      ‖actual i (List.ofFn b)‖ ≤ Cbound *
                        ∑ j : Fin (k+1), ∑ b : Fin j.val → Fin 4, ‖ajet i (List.ofFn b)‖ := by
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





  intro E J g Dref μ ad endMap hGeom reducible hRegular region readTime hRegion hTime
    V rank F d vol lith Weak e s C U Off inc pc ρ x₀ radius hU hR hRU W hSupport
    w hw hWR flat mZ k dscalar deriv splits
  obtain ⟨Cbound, hCbound, hMultiplier⟩ :=
    OriginalASDMeasuredOrderedJetsMultiplyByTheActualSmoothScalar.the_actual_local_scalar_multiplier_has_all_ordered_weak_jets_and_a_fixed_bound
      rank U x₀ radius hU hR hRU w hw k
  refine ⟨Cbound, hCbound, ?_⟩
  intro a ha f hForward κ factor A ajet hWeak hZero
  obtain ⟨hPos, hFactor, _, hWeight⟩ :=
    OriginalASDSameActualEndTimeShiftRescalesTheNativeConnection.the_same_original_end_shift_rescales_the_actual_pulled_back_normalized_connection
      S hGeom reducible hRegular region readTime hRegion hTime e a ha f hForward
  have hbase (i : Fin 4) := hMultiplier (ajet i)
    (fun word j hword v hv => hWeak i word j hword v hv.1 hv.2.1 hv.2.2)
  choose base hBaseRead hBaseWeak hBaseNorm using hbase
  let actual (i : Fin 4) (word : List (Fin 4)) := factor • base i word
  have hActRead (i : Fin 4) (word : List (Fin 4)) (hword : word.length ≤ k) :
      (fun z : V => actual i word z) =ᵐ[flat] fun z =>
        factor • ((splits word).map (fun p => (deriv p.1 z) • ajet i p.2 z)).sum := by
    filter_upwards [Lp.coeFn_smul factor (base i word), hBaseRead i word hword] with z hz hz'
    change actual i word z = factor • base i word z at hz
    rw [hz, hz']
  have hInt (u : Lp F 2 flat) (v : V → F) :
      (∫ z : V, inner ℝ ((factor • u) z) (v z) ∂flat) =
        factor * (∫ z : V, inner ℝ (u z) (v z) ∂flat) := calc
    _ = ∫ z : V, factor * inner ℝ (u z) (v z) ∂flat := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul factor u] with z hz
      rw [show (factor • u) z = factor • u z from hz, real_inner_smul_left]
    _ = _ := integral_const_mul factor _
  have hOff : IsOpen Off := original_off_axis_source_isOpen G ν C.chart
  have hInc : MeasurableEmbedding inc := MeasurableEmbedding.subtype_coe hOff.measurableSet
  have hW : MeasurableSet W := Metric.isOpen_ball.measurableSet
  have hOW : ∀ᵐ z ∂mZ, z.val ∈ W := ae_restrict_mem (hW.preimage hInc.measurable)
  have hIncQ : Measure.QuasiMeasurePreserving inc mZ flat := by
    have hEq : mZ = (flat.comap inc).withDensity (fun z => ENNReal.ofReal (ρ z.val)) := by
      dsimp only [mZ, flat]
      rw [restrict_withDensity (hW.preimage hInc.measurable), hInc.comap_restrict]
    have hAC : mZ ≪ flat.comap inc := by
      rw [hEq]
      exact withDensity_absolutelyContinuous _ _
    have hBase : Measure.QuasiMeasurePreserving inc (flat.comap inc) flat := by
      refine ⟨hInc.measurable, ?_⟩
      rw [map_comap_subtype_coe hOff.measurableSet]
      exact Measure.restrict_le_self.absolutelyContinuous
    exact hBase.mono_left hAC
  refine ⟨actual, ?_, ?_, hActRead, ?_⟩
  · intro i word j hword v hv hc hs
    change (∫ z : V, inner ℝ ((factor • base i (j :: word)) z) (v z) ∂flat) =
      -(∫ z : V, inner ℝ ((factor • base i word) z) (fderiv ℝ v z (d j)) ∂flat)
    rw [hInt, hInt, hBaseWeak i word j hword v ⟨hv,hc,hs⟩]
    ring
  · intro i
    have hS := hIncQ.ae_eq_comp (hActRead i [] (Nat.zero_le k))
    filter_upwards [hOW,hS,hZero i] with z hz hActAt hZeroAt
    obtain ⟨hWpos,_,hWeightEq,_⟩ := hWeight s w hWR z (hSupport z hz)
    have hAt : actual i [] z.val = factor • (w z.val • ajet i [] z.val) := by
      simpa only [Function.comp_apply,inc,splits,deriv,List.foldr_nil,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,add_zero] using hActAt
    have hWF : S.weight (f (pc z)) ≠ 0 := by rw [hWeightEq]; exact hWpos.ne'
    rw [hAt, hZeroAt, smul_smul, smul_smul, ← hWeightEq, mul_inv_cancel₀ hWF, one_smul]
  · intro i m b hm
    change ‖factor • base i (List.ofFn b)‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hPos]
    exact (mul_le_mul_of_nonneg_right hFactor (norm_nonneg _)).trans (by
      rw [one_mul]
      exact hBaseNorm i m b hm)

end KnotHolonomy.ProofExecution20261113.OriginalASDSameTranslatedNormalizedConnectionGivesItsWeightedWeakArrays
