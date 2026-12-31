import KnotHolonomy.ProofExecution20261113.OriginalGraphCoreSequencesAdmitSimultaneousLiftedWedgeCuts
import KnotHolonomy.ProofExecution20261113.OriginalTraceFreeGraphSuppliesSpatiallyCompactFiniteCutApproximations


noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 16000000

open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise InnerProductSpace Matrix

open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalScalarMixedEndHasItsActualWeakTimeCells
open OriginalEndGraphPrimitiveRecoversItsPhysicalCurl (closedGraph)
open OriginalEndGraphPrimitiveRecoversItsPhysicalCurl (valueRead jetRead)
open OriginalBothClosedEndProfilesPreserveTheirActualSquareIntegrals
open OriginalTwoCutEndsPreserveTheActualSelfDualPairing
open OriginalTwoUncutEndsGlueToTheirActualBody

open KnotHolonomy.Dots.Development
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative

namespace KnotHolonomy.ProofExecution20261113.OriginalTraceFreeGraphRealizesItsCutLimitsByOneLiftedSequence

universe u

theorem trace_free_graph_realizes_its_cut_limits_by_one_lifted_sequence :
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
  let _H₁ := Lp V₁ 2 μ;
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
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
  let τ := fun q : P => if 0 < ASDGeometry.orientationForm G q (e q) then (1 : ℝ) else -1;
  let perm := Function.Involutive.toPerm ASDGeometry.complementaryPair (by intro i; fin_cases i <;> rfl);
  let J : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm;
  let W := fun (v : V₃) (i : Fin 4) =>
    let a := (![1,0,0,0] : Fin 4 → Fin 4) i;
    let b := (![2,3,1,2] : Fin 4 → Fin 4) i;
    let c := (![3,2,3,1] : Fin 4 → Fin 4) i;
    v (a,b,c) + v (b,c,a) + v (c,a,b);
  let ε := fun (q : P) (i : Fin 4) => if i = 0 then τ q else 1;
  let e' := fun (q : P) (i : Fin 4) => ε q i • e q i;
  let readPositive := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e' q (ASDGeometry.pairFirst i),
      e' q (ASDGeometry.pairSecond i)]) : V₂);
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  S.GeometryConditions →
  ∀ x₀ : X, (∀ᵐ q ∂μ, ∀ i : Fin 4, (∑ k : Fin 4, A x₀ q (k,k,i)) = 0) →
  0 < ν ∧ ∃ hn : (ν : ℝ) ≠ 0,
    let timeVol := (volume : Measure ℝ).restrict (Ioi (1 : ℝ))
    let spaceVol := endBaseVolume K ν
    let ρ := fun side => timeVol.prod (spaceVol side)
    let R := nativeEndRegion G
    ∃ (c : ∀ side : Bool, NativeEndCylinder K side ≃ₜ ↥(R side))
      (frame : ∀ (side : Bool) (q : R side), Fin 4 → TangentSpace (𝓡 4) q.val)
      (β : ℕ → Core),
      let z := fun side (x : ℝ × EndBase K side) => c side (endTimeCylinder K side x)
      let endRead := fun side x => (z side x).val
      (∀ side, MeasurePreserving (endRead side) (ρ side) (μ.restrict (R side))) ∧
      (∀ side, SameSignedEndFrame S side (c side) (frame side)) ∧
      let V := EuclideanSpace ℝ (Fin 3)
      ∃ v : ℕ → Lp V₂ 2 μ,
        (∀ n, ∀ᵐ q ∂μ, v n q = readPositive (β n).val q) ∧
        (∀ n, ∀ᵐ q ∂μ, J (v n q) = v n q) ∧
        ∃ δ : ℕ → Lp V₁ 2 μ,
          Tendsto δ atTop (𝓝 0) ∧
          (∀ n, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ n q i = W (readOne (β n).val q) i) ∧
          ∃ χ χ' : ℝ → ℝ,
            ContDiff ℝ ∞ χ ∧ (∀ t, HasDerivAt χ (χ' t) t) ∧ Continuous χ' ∧
            (∀ t, χ t ∈ Icc (0 : ℝ) 1) ∧
            (∀ t ≤ (5 : ℝ) / 4, χ t = 0 ∧ χ' t = 0) ∧
            (∀ t ≥ (7 : ℝ) / 4, χ t = 1 ∧ χ' t = 0) ∧
              let six : V → V → V₂ := fun u v =>
                WithLp.toLp 2 ![u 0, u 1, u 2, v 0, v 1, v 2]
              let d := fun t => 1 - χ t
              let C := nativeCore G
              ∃ h : P → V₂,
                MemLp h 2 μ ∧
                ∃ (m : Bool → ℕ → ℕ)
                  (b : ∀ side n, Fin (m side n) →
                    OriginalEndGraphPrimitiveRecoversItsPhysicalCurl.Core
                      (ASDGeometry.endKnot (K := K) side) ν hn)
                  (w : ∀ side n, Fin (m side n) → ℝ → ℝ),
                  (∀ side n i, ContDiff ℝ ∞ (w side n i) ∧ HasCompactSupport (w side n i) ∧
                    tsupport (w side n i) ⊆ Ioi 1) ∧
                  (∀ side n i, IsCompact (closure {q : EndBase K side |
                    (b side n i).val q ≠ 0})) ∧
                  let row := fun side n (x : ℝ × EndBase K side) =>
                    (WithLp.toLp 2 (fun i : Fin 3 => (β n).val (endRead side x)
                      ![frame side (z side x) 0,frame side (z side x) i.succ]) : V)
                  let value := fun side n (x : ℝ × EndBase K side) =>
                    ∑ i, w side n i x.1 •
                      valueRead (ASDGeometry.endKnot (K := K) side) ν (b side n i).val x.2
                  let curl := fun side n (x : ℝ × EndBase K side) =>
                    ∑ i, w side n i x.1 •
                      (let T := jetRead (ASDGeometry.endKnot (K := K) side) ν hn (b side n i).val x.2
                       (WithLp.toLp 2 ![T (1,2) - T (2,1), T (2,0) - T (0,2),
                         T (0,1) - T (1,0)] : V))
                  let f := fun e n (x : ℝ × EndBase K e) =>
                    six (d x.1 • row e n x - (ASDGeometry.endTimeSign e * χ' x.1) • value e n x)
                      (d x.1 • row e n x)
                  let E := fun e n (x : ℝ × EndBase K e) => χ' x.1 • (row e n x - curl e n x)
                  (∀ e n, MemLp (f e n) 2 (ρ e)) ∧
                  (∀ e n, MemLp (E e n) 2 (ρ e)) ∧
                  (∀ e, Tendsto (fun n => ∫ x, ‖E e n x‖ ^ 2 ∂ρ e) atTop (𝓝 0)) ∧
                  ∃ (u : ℕ → P → V₂) (D : ℕ → P → ℝ),
                    (∀ n, MemLp (u n) 2 μ) ∧
                    (∀ n, ∀ q ∈ C, u n q = v n q) ∧
                    (∀ n e, ∀ᵐ x ∂ρ e, u n (endRead e x) = f e n x) ∧
                    (∀ n, Integrable (D n) μ) ∧
                    (∀ n q, 0 ≤ D n q) ∧
                    Tendsto (fun n => ∫ q, D n q ∂μ) atTop (𝓝 0) ∧
                    (∀ n, ∀ q ∈ C, D n q = 2 * ‖δ n q‖ ^ 2) ∧
                    (∀ n e, ∀ᵐ x ∂ρ e, D n (endRead e x) =
                      2 * ((1 - χ x.1) ^ 2 * ‖δ n (endRead e x)‖ ^ 2 + ‖E e n x‖ ^ 2)) ∧
                    Tendsto (fun n => ∫ q, ‖u n q - h q‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
                    Tendsto (fun n => ∫ q, inner ℝ (u n q) (J (u n q)) ∂μ) atTop (𝓝 (‖Z x₀‖ ^ 2)) ∧
                    (∀ᵐ q ∂μ, ∀ n, q ∈ C →
                      u n q = readPositive (β n).val q ∧
                      J (u n q) = u n q ∧
                      D n q = 2 * ‖δ n q‖ ^ 2 ∧
                      ∀ i : Fin 4, δ n q i = W (readOne (β n).val q) i) ∧
                    (∀ side, ∀ᵐ x ∂ρ side, ∀ n,
                      u n (endRead side x) = f side n x ∧
                      D n (endRead side x) = 2 * (d x.1 ^ 2 * ‖δ n (endRead side x)‖ ^ 2 +
                        ‖E side n x‖ ^ 2) ∧
                      ∀ i : Fin 4, δ n (endRead side x) i =
                        W (readOne (β n).val (endRead side x)) i) ∧
                    let H := actualCompletedHeight disk
                    let ℓ := fun y : M => 1 - χ (H y)
                    let primitive := fun side n (t : ℝ) (p : EndBase K side) =>
                      ∑ i, w side n i t • (b side n i).val p
                    let velocity := fun (side : Bool) (a : NativeEndCylinder K side)
                        (v : TangentSpace (𝓡 3) a.1) (r : ℝ) =>
                      let p : UnitS3 × Completion.PositiveTime :=
                        (a.1.val,⟨a.2.val,lt_trans (zero_lt_one : (0 : ℝ) < 1) (show (1 : ℝ) < a.2.val from a.2.property)⟩)
                      (mfderiv Completion.ambientEndModel (𝓡 4) (ASDGeometry.openEndMap (d := disk) side) p
                        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : EndBase K side → UnitS3) a.1 v,r) : Model 4)
                    ∃ (B : ℕ → F)
                      (liftΓ : ℕ → Completion.Surface disk → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
                      let Γ : ℕ → F := fun n q => ℓ q.val • (β n).val q + B n q
                      (∀ n, CovariantSobolev.SmoothTensor ℝ (tensor (Γ n))) ∧
                      (∀ n s, ContDiffOn ℝ ∞ (liftΓ n s)
                        (ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart)) ∧
                      (∀ n s, let C := (S.atlas.charts s).chart
                        ∀ y : ASDAdjoint.OffAxisSource ν C, ∀ v : Fin 2 → Model 4,
                          liftΓ n s y.val v = Γ n (ASDAdjoint.coverPoint ν C y)
                            (fun j => ASDAdjoint.coverTangent ν C y (v j))) ∧
                      (∀ n (q : P), 7 / 4 < H q.val → Γ n q = 0) ∧
                      (∀ n s, let C := (S.atlas.charts s).chart
                        ∀ z ∈ ASDGeometry.uniformizingSource G ν C,
                          7 / 4 < H (ASDGeometry.uniformizingMap G ν C z) → liftΓ n s z = 0) ∧
                      (∀ n (q : P), q ∈ nativeCore G → ∀ᶠ p in 𝓝 q, Γ n p = (β n).val p) ∧
                      (∀ n (q : P), H q.val ≤ 1 → ∀ᶠ p in 𝓝 q, Γ n p = (β n).val p) ∧
                      (∀ q : P, H q.val ≤ 1 →
                        let t := extChartAt (𝓡 4) q
                        let z := chartAt (Model 4) q q
                        let L : ∀ y : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (t.symm y) :=
                          fun y => mfderivWithin (𝓡 4) (𝓡 4) t.symm (Set.range (⇑(𝓡 4))) y
                        let coord := fun (α : F) (y : Model 4) =>
                          (Complex.ofRealCLM.compContinuousAlternatingMap (α (t.symm y))).compContinuousLinearMap
                            (L y)
                        ∀ᶠ y in 𝓝 z, ∀ n,
                          coord (Γ n) y = coord (β n).val y ∧
                          extDeriv (coord (Γ n)) y = extDeriv (coord (β n).val) y) ∧
                      (∀ n side (a : NativeEndCylinder K side),
                        ∀ (v u : TangentSpace (𝓡 3) a.1) (r t : ℝ),
                          B n (c side a).val ![velocity side a v r,velocity side a u t] =
                            -χ' a.2.val * (r * primitive side n a.2.val a.1 u -
                              t * primitive side n a.2.val a.1 v)) ∧
                      ∀ τ : M → ℝ, (∀ x, 7 / 4 < τ x → 7 / 4 < H x) →
                        (∀ n (q : P), 7 / 4 < τ q.val → Γ n q = 0) ∧
                        ∀ n s, let C := (S.atlas.charts s).chart
                          ∀ z ∈ ASDGeometry.uniformizingSource G ν C,
                            7 / 4 < τ (ASDGeometry.uniformizingMap G ν C z) → liftΓ n s z = 0 := by
  classical
  intro K disk ν omega S G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ _H₁ F e Dref tensor hodge readZero readOne
    Core graph X A Z τ perm J W ε e' readPositive hFrames hG x₀ htrace
  obtain ⟨hν, hn, hData⟩ :=
    OriginalTraceFreeGraphSuppliesSpatiallyCompactFiniteCutApproximations.trace_free_graph_supplies_spatially_compact_finite_cut_approximations
      S hFrames hG x₀ htrace
  refine ⟨hν, hn, ?_⟩
  intro timeVol spaceVol ρ R
  obtain ⟨c, frame, β, _, _, hRows⟩ := hData
  refine ⟨c, frame, β, ?_⟩
  intro z endRead
  obtain ⟨_, hPres, hFrame, _, _, _, _, hPair⟩ := hRows
  refine ⟨hPres, hFrame, ?_⟩
  intro V
  obtain ⟨_, _, _, _, _, hRead⟩ := hPair
  obtain ⟨_, _, hApproximations⟩ := hRead
  obtain ⟨_, _, _, _, _,
    v, hvread, _, hvfixed, _, _, _, δ, hδ, hδread,
    χ, χ', hχ, hd, hcont, hrange, hlo, hhi, _, _, htail⟩ := hApproximations
  refine ⟨v, hvread, hvfixed, δ, hδ, hδread,
    χ, χ', hχ, hd, hcont, hrange, hlo, hhi, ?_⟩
  intro six d C
  obtain ⟨_, hglobal⟩ := htail
  obtain ⟨h, hh, _, _, _, _, _, _, _, _, _, _, _, _, happrox⟩ := hglobal
  obtain ⟨m, b, w, hw, hb, hfinite⟩ := happrox
  refine ⟨h, hh, m, b, w, hw, hb, ?_⟩
  intro row value curl f E
  obtain ⟨hf, hE, hElim, u, D, hu, huC, huend, hDi, hDpos, hDlim, hDC, _,
    hDend, _, hulim, hJlim⟩ := hfinite
  refine ⟨hf, hE, hElim, u, D, hu, huC, huend, hDi, hDpos, hDlim, hDC,
    hDend, hulim, hJlim, ?_, ?_, ?_⟩
  · -- Use one exceptional set for the entire sequence on the body.
    apply ae_all_iff.mpr
    intro n
    filter_upwards [hvread n, hvfixed n, hδread n] with q hq hJ hjet
    intro hbody
    have hval : u n q = v n q := huC n q hbody
    refine ⟨hval.trans hq, ?_, hDC n q hbody, hjet⟩
    exact (congrArg J hval).trans (hJ.trans hval.symm)
  · intro side
    apply ae_all_iff.mpr
    intro n
    have hrest : ∀ᵐ q ∂μ.restrict (R side), ∀ i : Fin 4,
        δ n q i = W (readOne (β n).val q) i :=
      ae_restrict_of_ae (hδread n)
    have hj : ∀ᵐ x ∂ρ side, ∀ i : Fin 4,
        δ n (endRead side x) i = W (readOne (β n).val (endRead side x)) i :=
      (hPres side).quasiMeasurePreserving.ae hrest
    filter_upwards [huend n side, hDend n side, hj] with x hx hDx hjet
    exact ⟨hx, hDx, hjet⟩
  · -- Use the witnesses producing the defect bound, preserving the
    -- index n in all three finite sums, on both ends.
    exact OriginalGraphCoreSequencesAdmitSimultaneousLiftedWedgeCuts.graph_core_sequences_admit_simultaneous_lifted_wedge_cuts
      S hG hn c frame hFrame β χ χ' hχ hd hcont hrange hlo hhi m b w hw hb

private theorem checkedExpected :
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
  let _H₁ := Lp V₁ 2 μ;
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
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
  let τ := fun q : P => if 0 < ASDGeometry.orientationForm G q (e q) then (1 : ℝ) else -1;
  let perm := Function.Involutive.toPerm ASDGeometry.complementaryPair (by intro i; fin_cases i <;> rfl);
  let J : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm;
  let W := fun (v : V₃) (i : Fin 4) =>
    let a := (![1,0,0,0] : Fin 4 → Fin 4) i;
    let b := (![2,3,1,2] : Fin 4 → Fin 4) i;
    let c := (![3,2,3,1] : Fin 4 → Fin 4) i;
    v (a,b,c) + v (b,c,a) + v (c,a,b);
  let ε := fun (q : P) (i : Fin 4) => if i = 0 then τ q else 1;
  let e' := fun (q : P) (i : Fin 4) => ε q i • e q i;
  let readPositive := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e' q (ASDGeometry.pairFirst i),
      e' q (ASDGeometry.pairSecond i)]) : V₂);
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  S.GeometryConditions →
  ∀ x₀ : X, (∀ᵐ q ∂μ, ∀ i : Fin 4, (∑ k : Fin 4, A x₀ q (k,k,i)) = 0) →
  0 < ν ∧ ∃ hn : (ν : ℝ) ≠ 0,
    let timeVol := (volume : Measure ℝ).restrict (Ioi (1 : ℝ))
    let spaceVol := endBaseVolume K ν
    let ρ := fun side => timeVol.prod (spaceVol side)
    let R := nativeEndRegion G
    ∃ (c : ∀ side : Bool, NativeEndCylinder K side ≃ₜ ↥(R side))
      (frame : ∀ (side : Bool) (q : R side), Fin 4 → TangentSpace (𝓡 4) q.val)
      (β : ℕ → Core),
      let z := fun side (x : ℝ × EndBase K side) => c side (endTimeCylinder K side x)
      let endRead := fun side x => (z side x).val
      (∀ side, MeasurePreserving (endRead side) (ρ side) (μ.restrict (R side))) ∧
      (∀ side, SameSignedEndFrame S side (c side) (frame side)) ∧
      let V := EuclideanSpace ℝ (Fin 3)
      ∃ v : ℕ → Lp V₂ 2 μ,
        (∀ n, ∀ᵐ q ∂μ, v n q = readPositive (β n).val q) ∧
        (∀ n, ∀ᵐ q ∂μ, J (v n q) = v n q) ∧
        ∃ δ : ℕ → Lp V₁ 2 μ,
          Tendsto δ atTop (𝓝 0) ∧
          (∀ n, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ n q i = W (readOne (β n).val q) i) ∧
          ∃ χ χ' : ℝ → ℝ,
            ContDiff ℝ ∞ χ ∧ (∀ t, HasDerivAt χ (χ' t) t) ∧ Continuous χ' ∧
            (∀ t, χ t ∈ Icc (0 : ℝ) 1) ∧
            (∀ t ≤ (5 : ℝ) / 4, χ t = 0 ∧ χ' t = 0) ∧
            (∀ t ≥ (7 : ℝ) / 4, χ t = 1 ∧ χ' t = 0) ∧
              let six : V → V → V₂ := fun u v =>
                WithLp.toLp 2 ![u 0, u 1, u 2, v 0, v 1, v 2]
              let d := fun t => 1 - χ t
              let C := nativeCore G
              ∃ h : P → V₂,
                MemLp h 2 μ ∧
                ∃ (m : Bool → ℕ → ℕ)
                  (b : ∀ side n, Fin (m side n) →
                    OriginalEndGraphPrimitiveRecoversItsPhysicalCurl.Core
                      (ASDGeometry.endKnot (K := K) side) ν hn)
                  (w : ∀ side n, Fin (m side n) → ℝ → ℝ),
                  (∀ side n i, ContDiff ℝ ∞ (w side n i) ∧ HasCompactSupport (w side n i) ∧
                    tsupport (w side n i) ⊆ Ioi 1) ∧
                  (∀ side n i, IsCompact (closure {q : EndBase K side |
                    (b side n i).val q ≠ 0})) ∧
                  let row := fun side n (x : ℝ × EndBase K side) =>
                    (WithLp.toLp 2 (fun i : Fin 3 => (β n).val (endRead side x)
                      ![frame side (z side x) 0,frame side (z side x) i.succ]) : V)
                  let value := fun side n (x : ℝ × EndBase K side) =>
                    ∑ i, w side n i x.1 •
                      valueRead (ASDGeometry.endKnot (K := K) side) ν (b side n i).val x.2
                  let curl := fun side n (x : ℝ × EndBase K side) =>
                    ∑ i, w side n i x.1 •
                      (let T := jetRead (ASDGeometry.endKnot (K := K) side) ν hn (b side n i).val x.2
                       (WithLp.toLp 2 ![T (1,2) - T (2,1), T (2,0) - T (0,2),
                         T (0,1) - T (1,0)] : V))
                  let f := fun e n (x : ℝ × EndBase K e) =>
                    six (d x.1 • row e n x - (ASDGeometry.endTimeSign e * χ' x.1) • value e n x)
                      (d x.1 • row e n x)
                  let E := fun e n (x : ℝ × EndBase K e) => χ' x.1 • (row e n x - curl e n x)
                  (∀ e n, MemLp (f e n) 2 (ρ e)) ∧
                  (∀ e n, MemLp (E e n) 2 (ρ e)) ∧
                  (∀ e, Tendsto (fun n => ∫ x, ‖E e n x‖ ^ 2 ∂ρ e) atTop (𝓝 0)) ∧
                  ∃ (u : ℕ → P → V₂) (D : ℕ → P → ℝ),
                    (∀ n, MemLp (u n) 2 μ) ∧
                    (∀ n, ∀ q ∈ C, u n q = v n q) ∧
                    (∀ n e, ∀ᵐ x ∂ρ e, u n (endRead e x) = f e n x) ∧
                    (∀ n, Integrable (D n) μ) ∧
                    (∀ n q, 0 ≤ D n q) ∧
                    Tendsto (fun n => ∫ q, D n q ∂μ) atTop (𝓝 0) ∧
                    (∀ n, ∀ q ∈ C, D n q = 2 * ‖δ n q‖ ^ 2) ∧
                    (∀ n e, ∀ᵐ x ∂ρ e, D n (endRead e x) =
                      2 * ((1 - χ x.1) ^ 2 * ‖δ n (endRead e x)‖ ^ 2 + ‖E e n x‖ ^ 2)) ∧
                    Tendsto (fun n => ∫ q, ‖u n q - h q‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
                    Tendsto (fun n => ∫ q, inner ℝ (u n q) (J (u n q)) ∂μ) atTop (𝓝 (‖Z x₀‖ ^ 2)) ∧
                    (∀ᵐ q ∂μ, ∀ n, q ∈ C →
                      u n q = readPositive (β n).val q ∧
                      J (u n q) = u n q ∧
                      D n q = 2 * ‖δ n q‖ ^ 2 ∧
                      ∀ i : Fin 4, δ n q i = W (readOne (β n).val q) i) ∧
                    (∀ side, ∀ᵐ x ∂ρ side, ∀ n,
                      u n (endRead side x) = f side n x ∧
                      D n (endRead side x) = 2 * (d x.1 ^ 2 * ‖δ n (endRead side x)‖ ^ 2 +
                        ‖E side n x‖ ^ 2) ∧
                      ∀ i : Fin 4, δ n (endRead side x) i =
                        W (readOne (β n).val (endRead side x)) i) ∧
                    let H := actualCompletedHeight disk
                    let ℓ := fun y : M => 1 - χ (H y)
                    let primitive := fun side n (t : ℝ) (p : EndBase K side) =>
                      ∑ i, w side n i t • (b side n i).val p
                    let velocity := fun (side : Bool) (a : NativeEndCylinder K side)
                        (v : TangentSpace (𝓡 3) a.1) (r : ℝ) =>
                      let p : UnitS3 × Completion.PositiveTime :=
                        (a.1.val,⟨a.2.val,lt_trans (zero_lt_one : (0 : ℝ) < 1) (show (1 : ℝ) < a.2.val from a.2.property)⟩)
                      (mfderiv Completion.ambientEndModel (𝓡 4) (ASDGeometry.openEndMap (d := disk) side) p
                        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : EndBase K side → UnitS3) a.1 v,r) : Model 4)
                    ∃ (B : ℕ → F)
                      (liftΓ : ℕ → Completion.Surface disk → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
                      let Γ : ℕ → F := fun n q => ℓ q.val • (β n).val q + B n q
                      (∀ n, CovariantSobolev.SmoothTensor ℝ (tensor (Γ n))) ∧
                      (∀ n s, ContDiffOn ℝ ∞ (liftΓ n s)
                        (ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart)) ∧
                      (∀ n s, let C := (S.atlas.charts s).chart
                        ∀ y : ASDAdjoint.OffAxisSource ν C, ∀ v : Fin 2 → Model 4,
                          liftΓ n s y.val v = Γ n (ASDAdjoint.coverPoint ν C y)
                            (fun j => ASDAdjoint.coverTangent ν C y (v j))) ∧
                      (∀ n (q : P), 7 / 4 < H q.val → Γ n q = 0) ∧
                      (∀ n s, let C := (S.atlas.charts s).chart
                        ∀ z ∈ ASDGeometry.uniformizingSource G ν C,
                          7 / 4 < H (ASDGeometry.uniformizingMap G ν C z) → liftΓ n s z = 0) ∧
                      (∀ n (q : P), q ∈ nativeCore G → ∀ᶠ p in 𝓝 q, Γ n p = (β n).val p) ∧
                      (∀ n (q : P), H q.val ≤ 1 → ∀ᶠ p in 𝓝 q, Γ n p = (β n).val p) ∧
                      (∀ q : P, H q.val ≤ 1 →
                        let t := extChartAt (𝓡 4) q
                        let z := chartAt (Model 4) q q
                        let L : ∀ y : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (t.symm y) :=
                          fun y => mfderivWithin (𝓡 4) (𝓡 4) t.symm (Set.range (⇑(𝓡 4))) y
                        let coord := fun (α : F) (y : Model 4) =>
                          (Complex.ofRealCLM.compContinuousAlternatingMap (α (t.symm y))).compContinuousLinearMap
                            (L y)
                        ∀ᶠ y in 𝓝 z, ∀ n,
                          coord (Γ n) y = coord (β n).val y ∧
                          extDeriv (coord (Γ n)) y = extDeriv (coord (β n).val) y) ∧
                      (∀ n side (a : NativeEndCylinder K side),
                        ∀ (v u : TangentSpace (𝓡 3) a.1) (r t : ℝ),
                          B n (c side a).val ![velocity side a v r,velocity side a u t] =
                            -χ' a.2.val * (r * primitive side n a.2.val a.1 u -
                              t * primitive side n a.2.val a.1 v)) ∧
                      ∀ τ : M → ℝ, (∀ x, 7 / 4 < τ x → 7 / 4 < H x) →
                        (∀ n (q : P), 7 / 4 < τ q.val → Γ n q = 0) ∧
                        ∀ n s, let C := (S.atlas.charts s).chart
                          ∀ z ∈ ASDGeometry.uniformizingSource G ν C,
                            7 / 4 < τ (ASDGeometry.uniformizingMap G ν C z) → liftΓ n s z = 0 := trace_free_graph_realizes_its_cut_limits_by_one_lifted_sequence.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTraceFreeGraphRealizesItsCutLimitsByOneLiftedSequence
