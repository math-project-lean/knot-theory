import KnotHolonomy.ProofExecution20261113.OriginalSelectedScalarGraphCoreHasItsActualSignedEndRows
import KnotHolonomy.ProofExecution20261113.OriginalScalarKernelHasItsActualCoverHodgeDistributionalClosure

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 20000000

open OriginalScalarHodgeHasItsActualCompactRestriction
open OriginalScalarActualCoverHodgeSurvivesItsWeakGraphLimit
open OriginalSelectedScalarGraphCoreHasItsActualSignedEndRows
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalPerturbationGradientBochnerBridge

namespace KnotHolonomy.ProofExecution20261113.OriginalSelectedScalarKernelHasItsActualSignedEndSlices

universe u


private theorem end_slice_isometric_read {Q : Type*} [MeasurableSpace Q]
    [MeasurableSpace.CountablyGenerated Q] (m : Measure ℝ) (μ : Measure Q)
    [SFinite m] [SFinite μ] :
    ∃ R : Lp ℝ 2 (m.prod μ) → Lp (Lp ℝ 2 μ) 2 m,
      Continuous R ∧
      ∀ g, ∀ᵐ t ∂m, (fun y => R g t y) =ᵐ[μ] fun y => g (t,y) := by
  classical
  have hMake (g : Lp ℝ 2 (m.prod μ)) :
      ∃ a : Lp (Lp ℝ 2 μ) 2 m, ∀ᵐ t ∂m,
        (fun y => a t y) =ᵐ[μ] fun y => g (t,y) := by
    obtain ⟨s,_,hRead,hMem,_⟩ :=
      square_product_read_has_measurable_spatial_l2_slices (Lp.memLp g)
    refine ⟨hMem.toLp s, ?_⟩
    filter_upwards [hMem.coeFn_toLp,hRead] with t ht hGood
    change hMem.toLp s t = s t at ht
    rw [ht]
    exact hGood
  choose R hR using hMake
  have hIso : Isometry R := by
    intro a b
    have hSub : (fun v : ℝ × Q => (a - b) v) =ᵐ[m.prod μ] fun v => a v - b v :=
      Lp.coeFn_sub a b
    have hDist : ‖a - b‖ₑ = eLpNorm (fun v : ℝ × Q => a v - b v) 2 (m.prod μ) := by
      rw [Lp.enorm_def]
      exact eLpNorm_congr_ae hSub
    calc
      edist (R a) (R b) = ‖R a - R b‖ₑ := edist_eq_enorm_sub _ _
      _ = eLpNorm (fun v : ℝ × Q => a v - b v) 2 (m.prod μ) :=
        same_measured_spatial_slice_rows_preserve_their_product_l2_distance
          (Lp.memLp a) (Lp.memLp b) (R a) (R b) (hR a) (hR b)
      _ = ‖a - b‖ₑ := hDist.symm
      _ = edist a b := (edist_eq_enorm_sub a b).symm
  exact ⟨R,hIso.continuous,hR⟩

private theorem end_slice_read_congr {Q : Type*} [MeasurableSpace Q]
    (m : Measure ℝ) (μ : Measure Q) [SFinite μ]
    {f g : ℝ × Q → ℝ} (h : f =ᵐ[m.prod μ] g)
    (v : Lp (Lp ℝ 2 μ) 2 m)
    (hv : ∀ᵐ t ∂m, (fun y => v t y) =ᵐ[μ] fun y => f (t,y)) :
    ∀ᵐ t ∂m, (fun y => v t y) =ᵐ[μ] fun y => g (t,y) := by
  filter_upwards [hv,Measure.ae_ae_eq_curry_of_prod h] with t ht hfg
  exact ht.trans hfg

/-- Read the very same closed graph and both original smooth approximant sequences
on the actual signed cylinders, using physical measure and spatial slices. -/
theorem the_same_selected_scalar_kernel_has_its_actual_signed_end_slices :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := Completion.Ambient disk;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let V₂ := EuclideanSpace ℝ (Fin 6);
  let V₃ := EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4);
  let V₁ := EuclideanSpace ℝ (Fin 4);
  let H₂ := Lp V₂ 2 μ;
  let H₃ := Lp V₃ 2 μ;
  let H₁ := Lp V₁ 2 μ;
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let _ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap;
  let hodge := fun (β : F) (q : P) => ASDGeometry.hodgeAt G g q (β q);
  let readZero := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂);
  let readOne := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2]) : V₃);
  let Core := {β : F //
    (∀ q, hodge β q = β q) ∧
    CovariantSobolev.SmoothTensor ℝ (tensor β) ∧
    (∃ Q : Set M, IsCompact Q ∧ ∀ q : P, q.val ∉ Q → β q = 0) ∧
    (∀ s : Completion.Surface disk,
      let chart := (S.atlas.charts s).chart;
      let U := ASDGeometry.uniformizingSource G ν chart;
      ∃ lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
        ContDiffOn ℝ ∞ lift U ∧
        (∀ z : ASDAdjoint.OffAxisSource ν chart, ∀ v : Fin 2 → Model 4,
          lift z.val v = β (ASDAdjoint.coverPoint ν chart z)
            (fun i => ASDAdjoint.coverTangent ν chart z (v i))) ∧
        ∀ (a : ℤ) (z : Model 4), z ∈ U → ∀ v : Fin 2 → Model 4,
          lift (ASDAdjoint.deckCoordinates ν a z)
            (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν a) z (v i)) = lift z v) ∧
    MemLp (readZero β) 2 μ ∧ MemLp (readOne β) 2 μ};
  let graph := fun β : Core => (WithLp.toLp 2
    (β.property.2.2.2.2.1.toLp (readZero β.val), β.property.2.2.2.2.2.toLp (readOne β.val)) :
      WithLp 2 (H₂ × H₃));
  let X := (Submodule.span ℝ (range graph)).topologicalClosure;
  let A := fun x : X => (WithLp.ofLp x.val).2;
  let Z := fun x : X => (WithLp.ofLp x.val).1;
  let _expand := fun (v : V₂) (i j : Fin 4) => ∑ k : Fin 6,
    ((if i = ASDGeometry.pairFirst k ∧ j = ASDGeometry.pairSecond k then (1 : ℝ) else 0) -
     (if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then (1 : ℝ) else 0)) * v k;
  let a₃ := (![1,0,0,0] : Fin 4 → Fin 4);
  let b₃ := (![2,3,1,2] : Fin 4 → Fin 4);
  let c₃ := (![3,2,3,1] : Fin 4 → Fin 4);
  let _W := fun (v : V₃) (i : Fin 4) =>
    v (a₃ i,b₃ i,c₃ i) + v (b₃ i,c₃ i,a₃ i) + v (c₃ i,a₃ i,b₃ i);
  let signedCycle := fun (a : Fin 6 → Fin 4 → ℝ) (r : Fin 4) =>
    (![a 3 1 + a 4 2 + a 5 3, -a 3 0 - a 1 3 + a 2 2,
      -a 4 0 - a 2 1 + a 0 3, -a 5 0 - a 0 2 + a 1 1] : Fin 4 → ℝ) r;
  ∀ (_hFrames : OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S),
    ∃ (star : H₂ ≃ₗᵢ[ℝ] H₂),
      let Self := LinearMap.ker (star.toLinearEquiv.toLinearMap - LinearMap.id);
      ∃ (Jnative : X →L[ℝ] Self) (δ d : X →L[ℝ] H₁),
        (∀ x, (Jnative x).val = Z x) ∧
        (∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ x q i = -(∑ j : Fin 4, A x q (j,j,i))) ∧
        (∀ x, d x = 0 ↔ δ x = 0) ∧
        ∀ (hG : S.GeometryConditions),
          let timeVol := (volume : Measure ℝ).restrict (Ioi (1 : ℝ));
          let spaceVol := endBaseVolume K ν;
          let Slice := fun side => Lp (Lp ℝ 2 (spaceVol side)) 2 timeVol;
          ∃ (c : ∀ side : Bool, NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion G side))
            (frame : ∀ (side : Bool) (q : nativeEndRegion G side),
              Fin 4 → TangentSpace (𝓡 4) q.val)
            (P₀ : ∀ side : Bool, Fin 4 → Fin 4 → H₂ → Lp ℝ 2 (timeVol.prod (spaceVol side)))
            (P₁ : ∀ side : Bool, Fin 4 → Fin 4 → Fin 4 → H₃ → Lp ℝ 2 (timeVol.prod (spaceVol side)))
            (L₀ : ∀ side : Bool, Fin 4 → Fin 4 → H₂ → Slice side)
            (L₁ : ∀ side : Bool, Fin 4 → Fin 4 → Fin 4 → H₃ → Slice side),
            let z := fun (side : Bool) (x : ℝ × EndBase K side) => c side (endTimeCylinder K side x);
            let endRead := fun side x => (z side x).val;
            (∀ side, ActualUncutEndRead S side (c side)) ∧
            (∀ side, MeasurePreserving (endRead side) (timeVol.prod (spaceVol side))
              (μ.restrict (nativeEndRegion G side))) ∧
            (∀ side (w : NativeEndCylinder K side),
              let p : UnitS3 × Completion.PositiveTime :=
                (w.1.val,⟨w.2.val,lt_trans (by norm_num : (0 : ℝ) < 1) w.2.property⟩);
              ∃ hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk),
                ASDGeometry.endPoint G side p hp = (c side w).val ∧
                ∀ i : Fin 4,
                  let Kb := ASDGeometry.endKnot (K := K) side;
                  let b := ASDGeometry.endBoundaryPoint G side p hp;
                  let spatial := fun l : Fin 3 =>
                    mfderiv (𝓡 3) (𝓡 3) (Subtype.val : EndBase K side → UnitS3) b
                      (KnotHolonomy.Dots.Development.SphereIntegration.patchedConeFrame Kb (ν : ℝ) 1 b l);
                  let v : Fin 4 → TangentSpace Completion.ambientEndModel p :=
                    Fin.cons (0,ASDGeometry.endTimeSign side) (fun l => (spatial l,0));
                  HEq (frame side (c side w) i) (ASDGeometry.endVector G side p hp (v i))) ∧
            (∀ (side : Bool) (i k : Fin 4) (a : H₂),
              ∀ᵐ t ∂timeVol, ∀ᵐ yb ∂(spaceVol side),
                L₀ side i k a t yb = P₀ side i k a (t,yb)) ∧
            (∀ (side : Bool) (i k l : Fin 4) (v : H₃),
              ∀ᵐ t ∂timeVol, ∀ᵐ yb ∂(spaceVol side),
                L₁ side i k l v t yb = P₁ side i k l v (t,yb)) ∧
            ∀ (s : Completion.Surface disk),
              let C := (S.atlas.charts s).chart;
              let U := ASDGeometry.uniformizingSource G ν C;
              let D := ASDAdjoint.OffAxisSource (G := G) ν C;
              let φ := ASDAdjoint.coverPoint ν C;
              let j := ASDAdjoint.coverTangent ν C;
              let coverMap := ASDGeometry.uniformizingMap G ν C;
              let ρ := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
                (S.metricData.normalConnections s);
              let μc := chartMeasure U ρ;
              let V := (volume : Measure (Model 4));
              let b := EuclideanSpace.basisFun (Fin 4) ℝ;
              ∀ (T : ℝ) (N₀ : Set M), IsOpen N₀ → Completion.surfaceMap disk s ∈ N₀ →
                N₀ ⊆ originalCompletionCompactBody disk T →
                  ∃ W₀ : Set M, IsOpen W₀ ∧ Completion.surfaceMap disk s ∈ W₀ ∧
                    W₀ ⊆ C.chart.target ∩ N₀ ∧
                    ∃ (O Q : Set M) (χ : M → ℝ) (Cut : X →L[ℝ] X),
                      let L := U ∩ coverMap ⁻¹' Q;
                      IsOpen O ∧ Completion.surfaceMap disk s ∈ O ∧ O ⊆ Q ∧
                      IsCompact Q ∧ Q ⊆ W₀ ∧ IsCompact L ∧ L ⊆ U ∧ EqOn χ (fun _ => 1) O ∧
                      (∀ x : X, (fun q : P => Z (Cut x) q) =ᵐ[μ] fun q => χ q.val • Z x q) ∧
                      ∃ (R : Fin 6 → X →L[ℝ] Lp ℝ 2 μc)
                        (E0 : Fin 6 → X →L[ℝ] Lp ℝ 2 V)
                        (E1 : Fin 6 → Fin 4 → X →L[ℝ] Lp ℝ 2 V),
                        (∀ (x : X) (i : Fin 6), (fun z => R i x z) =ᵐ[μc] fun z => E0 i x z) ∧
                        (∀ (x : X) (i : Fin 6) (k : Fin 4) (ψ : Model 4 → ℝ),
                          ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
                          Integrable (fun z => ψ z * E1 i k x z) V ∧
                          Integrable (fun z => fderiv ℝ ψ z (b k) * E0 i x z) V ∧
                          (∫ z, ψ z * E1 i k x z ∂V) = -(∫ z, fderiv ℝ ψ z (b k) * E0 i x z ∂V)) ∧
                        let gc := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
                          (S.metricData.normalConnections s) (hG.metric.2.1.2.1 s);
                        let gram := CovariantSobolev.metricGram gc;
                        ∃ σ : Model 4 → ℝ,
                          ContDiffOn ℝ ∞ σ U ∧
                          (∀ z ∈ U, σ z = 1 ∨ σ z = -1) ∧
                          (∀ z : D, σ z.val =
                            if 0 < ASDGeometry.orientationForm G (φ z) (fun i => j z (b i))
                              then (1 : ℝ) else -1) ∧
                          (∀ z : Model 4, (gram z).PosDef) ∧
                          ∀ x : X, δ x = 0 →
                            (∀ᵐ q ∂μ, q.val ∈ O → ∀ i : Fin 4, d (Cut x) q i = 0) ∧
                            ∃ (β γ : ℕ → Core) (y : ℕ → X)
                              (f : ℕ → Fin 6 → Model 4 → ℝ),
                              (∀ n, (y n).val = graph (β n) ∧
                                (Cut (y n)).val = graph (γ n) ∧
                                ∀ q : P, (γ n).val q = χ q.val • (β n).val q) ∧
                              Tendsto y atTop (𝓝 x) ∧
                              Tendsto (fun n => d (y n)) atTop (𝓝 0) ∧
                              Tendsto (fun n => d (Cut (y n))) atTop (𝓝 (d (Cut x))) ∧
                              (∀ (n : ℕ) (i : Fin 6), ContDiff ℝ ∞ (f n i) ∧
                                tsupport (f n i) ⊆ L ∧
                                ((fun z => R i (y n) z) =ᵐ[μc] f n i) ∧
                                ((fun z => E0 i (y n) z) =ᵐ[V] f n i) ∧
                                (∀ k : Fin 4, (fun z => E1 i k (y n) z) =ᵐ[V]
                                  fun z => fderiv ℝ (f n i) z (b k))) ∧
                              (∀ (n : ℕ),
                                ∃ lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
                                  ContDiffOn ℝ ∞ lift U ∧
                                  (∀ z : D, ∀ v : Fin 2 → Model 4,
                                    lift z.val v = (γ n).val (φ z) (fun i => j z (v i))) ∧

                                    (∀ i : Fin 6, EqOn (f n i)
                                      (fun z => lift z ![b (ASDGeometry.pairFirst i), b (ASDGeometry.pairSecond i)]) U) ∧
                                    ∀ z ∈ U, ∀ r : Fin 4,
                                      extDeriv lift z ![b (a₃ r), b (b₃ r), b (c₃ r)] =
                                        signedCycle (fun i k => fderiv ℝ (f n i) z (b k)) r) ∧
                              let W := U ∩ coverMap ⁻¹' O;
                              V (W ∩ {z | ASDGeometry.normalProjection z = 0}) = 0 ∧
                              (∀ᵐ z ∂V, z ∈ W → ∀ r : Fin 4,
                                signedCycle (fun i k => E1 i k x z) r = 0) ∧
                              (∀ (r : Fin 4) (ψ : Model 4 → ℝ), tsupport ψ ⊆ W →
                                (∫ z, ψ z * signedCycle (fun i k => E1 i k x z) r ∂V) = 0) ∧
                              let a := fun (i : Fin 6) z => E0 i x z;
                              let aStar := fun (i : Fin 6) z => actualCoverStar σ gram a i z;
                              (∀ (n : ℕ) (z : Model 4) (i : Fin 6),
                                f n i z = actualCoverStar σ gram (f n) i z) ∧
                              (∀ᵐ z ∂V, ∀ i : Fin 6, z ∉ L → a i z = 0) ∧
                              (∀ᵐ z ∂V, ∀ i : Fin 6, a i z = aStar i z) ∧
                              (∀ (i : Fin 6) (k : Fin 4) (ψ : Model 4 → ℝ),
                                ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
                                Integrable (fun z => fderiv ℝ ψ z (b k) * aStar i z) V ∧
                                (∫ z, ψ z * E1 i k x z ∂V) =
                                  -(∫ z, fderiv ℝ ψ z (b k) * aStar i z ∂V)) ∧
                              (∀ (r : Fin 4) (ψ : Model 4 → ℝ),
                                ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ W →
                                Integrable (fun z => signedCycle (fun i k => fderiv ℝ ψ z (b k) * a i z) r) V ∧
                                (∫ z, signedCycle (fun i k => fderiv ℝ ψ z (b k) * a i z) r ∂V) = 0 ∧
                                Integrable (fun z => signedCycle (fun i k => fderiv ℝ ψ z (b k) * aStar i z) r) V ∧
                                (∫ z, signedCycle (fun i k => fderiv ℝ ψ z (b k) * aStar i z) r ∂V) = 0) ∧
                              let ys := fun (cut : Bool) n => if cut then Cut (y n) else y n;
                              let xs := fun (cut : Bool) => if cut then Cut x else x;
                              let βs := fun (cut : Bool) n => if cut then γ n else β n;
                              (∀ (cut side : Bool) (i k : Fin 4),
                                Tendsto (fun n => L₀ side i k (Z (ys cut n))) atTop
                                  (𝓝 (L₀ side i k (Z (xs cut))))) ∧
                              (∀ (cut side : Bool) (i k l : Fin 4),
                                Tendsto (fun n => L₁ side i k l (A (ys cut n))) atTop
                                  (𝓝 (L₁ side i k l (A (xs cut))))) ∧
                              (∀ (cut : Bool) (n : ℕ) (side : Bool) (i k : Fin 4),
                                ∀ᵐ t ∂timeVol, ∀ᵐ yb ∂(spaceVol side),
                                  L₀ side i k (Z (ys cut n)) t yb =
                                    (βs cut n).val (endRead side (t,yb))
                                      ![frame side (z side (t,yb)) i,frame side (z side (t,yb)) k]) ∧
                              ∀ (cut : Bool) (n : ℕ) (side : Bool) (i k l : Fin 4),
                                ∀ᵐ t ∂timeVol, ∀ᵐ yb ∂(spaceVol side),
                                  L₁ side i k l (A (ys cut n)) t yb =
                                    CovariantSobolev.jetAt ℝ g Dref (tensor (βs cut n).val) 1
                                      (endRead side (t,yb))
                                        ![frame side (z side (t,yb)) i,frame side (z side (t,yb)) k,
                                          frame side (z side (t,yb)) l] := by
  classical
  intro K disk ν omega S G M P
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ F _ε e Dref tensor hodge readZero readOne Core graph X A Z
    _expand _a₃ _b₃ _c₃ _W signedCycle hFrames
  obtain ⟨star,Jnative,δ,d,hJnative,hδ,hKernel,makeLocal⟩ :=
    OriginalScalarKernelHasItsActualCoverHodgeDistributionalClosure.the_same_original_scalar_kernel_is_distributionally_closed_with_its_actual_cover_hodge
      S hFrames
  refine ⟨star,Jnative,δ,d,hJnative,hδ,hKernel,?_⟩
  intro hG timeVol spaceVol Slice
  obtain ⟨c,frame,hActual,hMP,_,_,_,hFrame,_coeff,B,J,_,_,_,_,_,_,_,hB,hJ⟩ :=
    the_same_selected_scalar_graph_core_has_its_actual_signed_end_rows S hFrames hG
  let z := fun (side : Bool) (x : ℝ × EndBase K side) => c side (endTimeCylinder K side x)
  let j := fun side x => (z side x).val
  have hSFinite (side : Bool) : SFinite (spaceVol side) := by
    dsimp [spaceVol,endBaseVolume]
    infer_instance
  let _ : SFinite timeVol := by dsimp [timeVol]; infer_instance
  have hFubini (side : Bool) :
      ∃ R : Lp ℝ 2 (timeVol.prod (spaceVol side)) → Slice side,
        Continuous R ∧ ∀ f, ∀ᵐ t ∂timeVol,
          (fun y => R f t y) =ᵐ[spaceVol side] fun y => f (t,y) := by
    let _ : SFinite (spaceVol side) := hSFinite side
    exact end_slice_isometric_read timeVol (spaceVol side)
  choose R hRc hR using hFubini
  let L₀ (side : Bool) (i k : Fin 4) (v : H₂) : Slice side := R side (B side i k v)
  let L₁ (side : Bool) (i k l : Fin 4) (v : H₃) : Slice side := R side (J side i k l v)
  refine ⟨c,frame,(fun side i k v => B side i k v),(fun side i k l v => J side i k l v),
    L₀,L₁,hActual,?_,hFrame,?_,?_,?_⟩
  · intro side
    exact hMP side
  · intro side i k a
    exact hR side (B side i k a)
  · intro side i k l a
    exact hR side (J side i k l a)
  intro s C U D φ jat coverMap ρ μc V b T N₀ hN₀ hsN₀ hNBody
  obtain ⟨W₀,hW₀,hsW₀,hWSub,O,Q,χ,Cut,hO,hsO,hOQ,hQ,hQW,hL,hLU,
    hOne,hValue,Rc,E0,E1,hJoint,hWeak,σ,hσ,hSign,hOrient,hGram,hxData⟩ :=
      makeLocal hG s T N₀ hN₀ hsN₀ hNBody
  refine ⟨W₀,hW₀,hsW₀,hWSub,O,Q,χ,Cut,hO,hsO,hOQ,hQ,hQW,hL,hLU,hOne,
    hValue,Rc,E0,E1,hJoint,hWeak,σ,hσ,hSign,hOrient,hGram,?_⟩
  intro x hx
  obtain ⟨hPhys,β,γ,y,f,hSeq,hy,hdy,hdc,hf,hLift,hNull,hCyclic,hClosed,
    hFn,hSupport,hFixed,hWeakHodge,hWeakExterior⟩ := hxData x hx
  refine ⟨hPhys,β,γ,y,f,hSeq,hy,hdy,hdc,hf,hLift,hNull,hCyclic,hClosed,
    hFn,hSupport,hFixed,hWeakHodge,hWeakExterior,?_⟩
  intro ys xs βs
  have hSame (cut : Bool) (n : ℕ) : (ys cut n).val = graph (βs cut n) := by
    cases cut
    · exact (hSeq n).1
    · exact (hSeq n).2.1
  have hT (cut : Bool) : Tendsto (ys cut) atTop (𝓝 (xs cut)) := by
    cases cut
    · simpa [ys,xs] using hy
    · have hC : Tendsto (fun z : X => Cut z) (𝓝 x) (𝓝 (Cut x)) :=
        Cut.continuous.tendsto x
      change Tendsto ((fun z : X => Cut z) ∘ y) atTop (𝓝 (Cut x))
      exact hC.comp hy
  have hZ : Continuous Z :=
    ((WithLp.fstL 2 ℝ H₂ H₃).continuous.comp continuous_subtype_val)
  have hA : Continuous A :=
    ((WithLp.sndL 2 ℝ H₂ H₃).continuous.comp continuous_subtype_val)
  refine ⟨?_,?_,?_,?_⟩
  · intro cut side i k
    exact ((hRc side).tendsto _).comp
      (((B side i k).continuous.tendsto _).comp ((hZ.tendsto _).comp (hT cut)))
  · intro cut side i k l
    exact ((hRc side).tendsto _).comp
      (((J side i k l).continuous.tendsto _).comp ((hA.tendsto _).comp (hT cut)))
  · intro cut n side i k
    let b₀ := βs cut n
    let hb₀ := b₀.property.2.2.2.2.1
    have hz : Z (ys cut n) = hb₀.toLp (readZero b₀.val) :=
      congrArg (fun v : WithLp 2 (H₂ × H₃) => (WithLp.ofLp v).1) (hSame cut n)
    rw [hz]
    let _ : SFinite (spaceVol side) := hSFinite side
    exact end_slice_read_congr timeVol (spaceVol side)
      (hB b₀.val hb₀ side i k) _ (hR side (B side i k (hb₀.toLp (readZero b₀.val))))
  · intro cut n side i k l
    let b₁ := βs cut n
    have hSmooth : CovariantSobolev.SmoothTensor ℝ (tensor b₁.val) := b₁.property.2.1
    let hb₁ := b₁.property.2.2.2.2.2
    have hz : A (ys cut n) = hb₁.toLp (readOne b₁.val) :=
      congrArg (fun v : WithLp 2 (H₂ × H₃) => (WithLp.ofLp v).2) (hSame cut n)
    rw [hz]
    let _ : SFinite (spaceVol side) := hSFinite side
    exact end_slice_read_congr timeVol (spaceVol side)
      (hJ b₁.val hSmooth hb₁ side i k l) _ (hR side (J side i k l (hb₁.toLp (readOne b₁.val))))


end KnotHolonomy.ProofExecution20261113.OriginalSelectedScalarKernelHasItsActualSignedEndSlices
