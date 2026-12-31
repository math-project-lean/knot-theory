import KnotHolonomy.ProofExecution20261113.OriginalASDSameTranslatedNormalizedConnectionGivesItsWeightedWeakArrays
import KnotHolonomy.ProofExecution20261113.OriginalASDActualHessianDifferenceUsesItsSmoothRealCoordinateCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedConnectionDifferenceHasAllItsActualWeakProductJets

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

open KnotHolonomy.ProofExecution20261113
namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameTranslatedConnectionSuppliesTheEntireWeightedHessianPerturbation

universe u

theorem the_original_translated_connection_gives_the_full_weighted_hessian_perturbation_weak_arrays :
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
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight → 4 ≤ S.order →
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
        let openBox : Set V := {x | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
        let Mat := Matrix (Fin 4) (Fin 4) ℝ;
        let I := ContinuousLinearMap.id ℝ ad;
        ∃ (B : V → V →L[ℝ] ad →L[ℝ] ad) (gc : SmoothMetric (n := 4) V),
          ASDAdjoint.CoverConnectionCondition E C J Aref Dref B ∧
          (∀ z : Off, ∀ v w : V,
            gc.tensor z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm w) =
            g.tensor (pc z) (ASDAdjoint.coverTangent ν C.chart z v)
              (ASDAdjoint.coverTangent ν C.chart z w)) ∧
          let gram := fun x : V => (fun i j : Fin 4 =>
            gc.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (d i))
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (d j)) : Mat);
          let Γ := fun (i j k : Fin 4) (x : V) =>
            (originalCoverChristoffelLinear gc x (d i) (d j)).ofLp k;
          (ContDiffOn ℝ ∞ gram U ∧ (∀ x ∈ U, Matrix.PosDef (gram x))) ∧
          ∀ (x₀ : V) (R r₁ r₂ : ℝ),
            0 < r₂ → r₂ < r₁ → r₁ < R → Metric.closedBall x₀ R ⊆ U ∩ openBox →
            let W := Metric.ball x₀ R;
            let Wsmall := Metric.ball x₀ r₂;
            (∀ z : Off, z.val ∈ W → pc z ∈ region e) →
            ∀ w : V → ℝ, ContDiffOn ℝ ∞ w U → (∀ x ∈ U, 0 < w x) →
              (∀ z : Off, w z.val = S.weight (pc z)) →
              let flat := vol.restrict W;
              let flatsmall := vol.restrict Wsmall;
              let mZ := ((vol.comap inc).withDensity (fun z => ENNReal.ofReal (ρ z.val))).restrict (inc ⁻¹' W);
              let k := S.order;
              let δw := fun (i : Fin 4) (h : V → ℝ) (z : V) => fderiv ℝ h z (d i);
              let deriv := fun (word : List (Fin 4)) => word.foldr δw w;
              let splits := fun (word : List (Fin 4)) =>
                word.foldr (fun i (s : List (List (Fin 4) × List (Fin 4))) =>
                  (s.map fun p => (i :: p.1, p.2)) ++ (s.map fun p => (p.1, i :: p.2))) [([], [])];
              let Bφ := fun (i : Fin 4) (x : V) =>
                B x (d i) + ((w x)⁻¹ * fderiv ℝ w x (d i)) • I;
              let ginv := fun (i j : Fin 4) (x : V) => (@Inv.inv Mat Matrix.inv (gram x)) i j;
              let BF := fun (i : Fin 4) (x : V) =>
                lith.toContinuousLinearMap.comp ((Bφ i x).comp lith.symm.toContinuousLinearMap);
              let End := F →L[ℝ] F;
              let Fields := List (Fin 4) → V → F;
              let dEnd := fun (i : Fin 4) (f : V → End) (x : V) => fderiv ℝ f x (d i);
              let iter := fun (word : List (Fin 4)) (f : V → End) => word.foldr dEnd f;
              let Mmul := fun (M : V → End) (f : Fields) (word : List (Fin 4)) (x : V) =>
                ((splits word).map (fun p => iter p.1 M x (f p.2 x))).sum;
              let shift := fun (i : Fin 4) (f : Fields) (word : List (Fin 4)) => f (word ++ [i]);
              let smulM := fun (c : V → ℝ) (x : V) => c x • ContinuousLinearMap.id ℝ F;
              let mass := fun (O : Set V) (n : ℕ) (jets : List (Fin 4) → Lp F 2 (vol.restrict O)) =>
                ∑ j : Fin (n + 1), ∑ a : Fin j.val → Fin 4, ‖jets (List.ofFn a)‖;
              (∀ i j, ContDiffOn ℝ ∞ (ginv i j) U) ∧
              (∀ i j m, ContDiffOn ℝ ∞ (Γ i j m) U) ∧
              (∀ i, ContDiffOn ℝ ∞ (BF i) U) ∧
              ∃ H : F →L[ℝ] F →L[ℝ] F,
                (∀ a b : ad, H (lith a) (lith b) = lith (originalModelCommutatorBilinear a b)) ∧
                let bracket := fun (f h : Fields) (word : List (Fin 4)) (x : V) =>
                  ((splits word).map (fun p => H (f p.1 x) (h p.2 x))).sum;
                ∀ m : ℕ, m + 1 ≤ k →
                  ∃ (Cbound D : ℝ), 0 < Cbound ∧ 0 < D ∧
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
                          (∀ (i : Fin 4) (m : ℕ) (b : Fin m → Fin 4), m ≤ k →
                            ‖actual i (List.ofFn b)‖ ≤ Cbound *
                              mass W k (ajet i)) ∧
                          ∀ (u : List (Fin 4) → Lp F 2 flat), Weak W (m+1) u →
                            let af := fun (i : Fin 4) (word : List (Fin 4)) (x : V) => actual i word x;
                            let uf := fun (word : List (Fin 4)) (x : V) => u word x;
                            let terms := fun (i j : Fin 4) (word : List (Fin 4)) (x : V) =>
                              bracket (af i) (shift j uf) word x + bracket (af j) (shift i uf) word x +
                              bracket (shift i (af j)) uf word x +
                              Mmul (BF i) (bracket (af j) uf) word x +
                              bracket (af i) (Mmul (BF j) uf) word x +
                              bracket (af i) (bracket (af j) uf) word x -
                              ∑ k : Fin 4, Mmul (smulM (Γ i j k)) (bracket (af k) uf) word x;
                            let val := fun (word : List (Fin 4)) (x : V) =>
                              -(∑ i : Fin 4, ∑ j : Fin 4, Mmul (smulM (ginv i j)) (terms i j) word x);
                            ∃ out : List (Fin 4) → Lp F 2 flatsmall,
                              Weak Wsmall m out ∧
                              (∀ word, word.length ≤ m → (fun x : V => out word x) =ᵐ[flatsmall] val word) ∧
                              ∀ (j : ℕ) (i : Fin j → Fin 4), j ≤ m →
                                let massA := ∑ j : Fin 4, mass W k (actual j);
                                ‖out (List.ofFn i)‖ ≤ D * (massA + massA^2) * mass W (m + 1) u
:= by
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






  intro E J g Aref Dref μ ad endMap hGeom hWeight hk reducible hRegular region readTime hRegion hTime
    V rank F d vol lith Weak e s C U Off inc pc ρ box Mat I
  obtain ⟨B,gc,hB,hMetric,hGeometry⟩ :=
    OriginalASDActualHessianDifferenceUsesItsSmoothRealCoordinateCoefficients.the_same_original_hessian_difference_is_the_literal_real_coordinate_formula_with_smooth_fixed_coefficients
      S hGeom hWeight s
  refine ⟨B,gc,hB,hMetric,?_⟩
  intro gram Γ
  refine ⟨hGeometry.1,?_⟩
  intro x₀ R r₁ r₂ hr₂ hr₂₁ hr₁R hClosed W Wsmall hSupport
    w hw hwPos hwRead flat flatsmall mZ k δw deriv splits Bφ ginv BF End Fields dEnd iter Mmul shift smulM mass
  have hU : IsOpen U := C.uniformizing_open
  have hR : 0 < R := hr₂.trans (hr₂₁.trans hr₁R)
  have hCloseU : Metric.closedBall x₀ R ⊆ U := hClosed.trans inter_subset_left
  obtain ⟨hg,hΓ,hBF,H,hH,_⟩ := hGeometry.2 w hw hwPos hwRead
  refine ⟨hg,hΓ,hBF,H,hH,?_⟩
  intro bracket m hm
  obtain ⟨Cbound,hCbound,hCoefficient⟩ :=
    OriginalASDSameTranslatedNormalizedConnectionGivesItsWeightedWeakArrays.the_same_translated_connection_has_its_literal_weighted_four_weak_coefficient_arrays
      S hGeom reducible hRegular region readTime hRegion hTime e s x₀ R hU hR hCloseU
      hSupport w hw hwRead
  obtain ⟨D,hD,hProduct⟩ :=
    OriginalASDWeightedConnectionDifferenceHasAllItsActualWeakProductJets.the_same_two_first_order_and_all_lower_connection_terms_have_their_ordered_weak_jets
      rank U x₀ R r₁ r₂ hU hr₂ hr₂₁ hr₁R hClosed ginv BF Γ hg hBF hΓ H k m hk hm
  refine ⟨Cbound,D,hCbound,hD,?_⟩
  intro a ha f hForward κ factor A ajet hWeak hZero
  obtain ⟨actual,hAWeak,hAZero,hProductSlots,hSize⟩ := hCoefficient a ha f hForward A ajet hWeak hZero
  refine ⟨actual,hAWeak,hAZero,hProductSlots,hSize,?_⟩
  intro u hu af uf terms val
  obtain ⟨out,hOutWeak,hOutRead,hOutSize⟩ := hProduct actual u
    (fun i word j hword v hv => hAWeak i word j hword v hv.1 hv.2.1 hv.2.2)
    (fun word j hword v hv => hu word j hword v hv.1 hv.2.1 hv.2.2)
  exact ⟨out,fun word j hword v hv hc hs => hOutWeak word j hword v ⟨hv,hc,hs⟩,
    hOutRead,hOutSize⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDSameTranslatedConnectionSuppliesTheEntireWeightedHessianPerturbation
