import KnotHolonomy.ProofExecution20261113.OriginalTraceFreeGraphSuppliesItsUncutPrimitiveRows
import KnotHolonomy.ProofExecution20261113.OriginalTraceFreeGraphCutsUseSpatiallyCompactFiniteEndSums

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTraceFreeGraphSuppliesSpatiallyCompactFiniteCutApproximations

universe u

theorem trace_free_graph_supplies_spatially_compact_finite_cut_approximations :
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
    let Slice := fun side => Lp (Lp ℝ 2 (spaceVol side)) 2 timeVol
    let R := nativeEndRegion G
    ∃ (c : ∀ side : Bool, NativeEndCylinder K side ≃ₜ ↥(R side))
      (frame : ∀ (side : Bool) (q : R side), Fin 4 → TangentSpace (𝓡 4) q.val)
      (β : ℕ → Core) (y : ℕ → X)
      (L₀ : ∀ side, Fin 4 → Fin 4 → H₂ → Slice side),
      let z := fun side (x : ℝ × EndBase K side) => c side (endTimeCylinder K side x)
      let endRead := fun side x => (z side x).val
      let L := fun side (i : Fin 3) => L₀ side 0 i.succ (Z x₀)
      let Ln := fun side n (i : Fin 3) => L₀ side 0 i.succ (Z (y n))
      (∀ side, ActualUncutEndRead S side (c side)) ∧
      (∀ side, MeasurePreserving (endRead side) (ρ side) (μ.restrict (R side))) ∧
      (∀ side, SameSignedEndFrame S side (c side) (frame side)) ∧
      (∀ n, (y n).val = graph (β n)) ∧
      Tendsto y atTop (𝓝 x₀) ∧
      (∀ side i, Tendsto (fun n => Ln side n i) atTop (𝓝 (L side i))) ∧
      (∀ side n i, ∀ᵐ t ∂timeVol, ∀ᵐ p ∂(spaceVol side),
        Ln side n i t p = (β n).val (endRead side (t,p))
          ![frame side (z side (t,p)) 0,frame side (z side (t,p)) i.succ]) ∧
      let Xend := fun side => ↥(closedGraph (ASDGeometry.endKnot (K := K) side) ν hn)
      ∃ a γ : ∀ side, ℝ → Xend side,
        (∀ side, MemLp (a side) 2 timeVol) ∧
        (∀ side, MemLp (γ side) 2 timeVol) ∧
        (∀ side t, γ side t - γ side 1 = ASDGeometry.endTimeSign side •
          ∫ r in Ioc 1 t, a side r ∂timeVol) ∧
        let U := fun side t => (WithLp.ofLp (a side t).val).1
        (∀ side, ∀ᵐ t ∂timeVol, ∀ᵐ p ∂(spaceVol side),
          ∀ i : Fin 3, U side t p i = L side i t p) ∧
        (∀ side, ∀ᵐ t ∂timeVol, ∀ᵐ p ∂(spaceVol side),
          let D := (WithLp.ofLp (γ side t).val).2 p
          D (1,2) - D (2,1) = L side 0 t p ∧
          D (2,0) - D (0,2) = L side 1 t p ∧
          D (0,1) - D (1,0) = L side 2 t p) ∧
        let Wend := fun side t => (WithLp.ofLp (γ side t).val).1
        let V := EuclideanSpace ℝ (Fin 3)
        ∃ Zpos : Lp V₂ 2 μ,
          (∀ᵐ q ∂μ, ∀ i : Fin 6,
            Zpos q i = (if i.val < 3 then τ q else 1) * Z x₀ q i) ∧
          (∀ᵐ q ∂μ, J (Zpos q) = Zpos q) ∧
          ‖Zpos‖ = ‖Z x₀‖ ∧ (Z x₀ = 0 ↔ Zpos = 0) ∧
          ∃ v : ℕ → Lp V₂ 2 μ,
            (∀ n, ∀ᵐ q ∂μ, v n q = readPositive (β n).val q) ∧
            (∀ n, ∀ᵐ q ∂μ, ∀ i : Fin 6,
              v n q i = (if i.val < 3 then τ q else 1) * Z (y n) q i) ∧
            (∀ n, ∀ᵐ q ∂μ, J (v n q) = v n q) ∧
            (∀ n, dist (v n) Zpos = dist (Z (y n)) (Z x₀)) ∧
            Tendsto v atTop (𝓝 Zpos) ∧
            Tendsto (fun n => ∫ q, ‖v n q - Zpos q‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
            ∃ δ : ℕ → Lp V₁ 2 μ,
              Tendsto δ atTop (𝓝 0) ∧
              (∀ n, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ n q i = W (readOne (β n).val q) i) ∧
              ∃ χ χ' : ℝ → ℝ,
                ContDiff ℝ ∞ χ ∧ (∀ t, HasDerivAt χ (χ' t) t) ∧ Continuous χ' ∧
                (∀ t, χ t ∈ Icc (0 : ℝ) 1) ∧
                (∀ t ≤ (5 : ℝ) / 4, χ t = 0 ∧ χ' t = 0) ∧
                (∀ t ≥ (7 : ℝ) / 4, χ t = 1 ∧ χ' t = 0) ∧
                ∃ A B₀ : ∀ side, ℝ × EndBase K side → V,
                  let six : V → V → V₂ := fun u v =>
                    WithLp.toLp 2 ![u 0, u 1, u 2, v 0, v 1, v 2]
                  let d := fun t => 1 - χ t
                  let old := fun side x => six (A side x) (A side x)
                  let η := fun side (x : ℝ × EndBase K side) =>
                    six (d x.1 • A side x - (ASDGeometry.endTimeSign side * χ' x.1) • B₀ side x)
                      (d x.1 • A side x)
                  let Q := fun side x => inner ℝ (η side x) (J (η side x))
                  (∀ side,
                    let total := ∫ q in R side, ‖Z x₀ q‖ ^ 2 ∂μ
                    ActualUncutEndRead S side (c side) ∧
                    StronglyMeasurable (A side) ∧ MemLp (A side) 2 (ρ side) ∧
                    StronglyMeasurable (B₀ side) ∧ MemLp (B₀ side) 2 (ρ side) ∧
                    (∀ᵐ t ∂timeVol, ∀ᵐ p ∂(spaceVol side),
                      A side (t,p) = U side t p ∧ B₀ side (t,p) = Wend side t p) ∧
                    (∀ᵐ t ∂timeVol, ∀ᵐ p ∂(spaceVol side),
                      ∀ i : Fin 3, A side (t,p) i = L side i t p) ∧
                    MemLp (old side) 2 (ρ side) ∧ MemLp (η side) 2 (ρ side) ∧
                    (∀ x, x.1 ≤ (5 : ℝ) / 4 → η side x = old side x) ∧
                    (∀ x, (7 : ℝ) / 4 ≤ x.1 → η side x = 0) ∧
                    Integrable (Q side) (ρ side) ∧
                    Integrable (fun x => ‖old side x‖ ^ 2) (ρ side) ∧
                    total = 2 * ∑ i : Fin 3, ‖L side i‖ ^ 2 ∧
                    ((∀ᵐ q ∂(μ.restrict (R side)), Z x₀ q = 0) ↔ L side = 0) ∧
                    (∫ x, ‖old side x‖ ^ 2 ∂ρ side) = total ∧
                    (∫ x, Q side x ∂ρ side) = total ∧
                    (∀ T ≥ (7 : ℝ) / 4,
                      (∫ x, Q side x ∂((timeVol.restrict (Ioc 1 T)).prod (spaceVol side))) = total)) ∧
                  let C := nativeCore G
                  let j := fun side (w : NativeEndCylinder K side) => (c side w).val
                  ∃ h : P → V₂,
                    MemLp h 2 μ ∧
                    (∀ q ∈ C, h q = Zpos q) ∧
                    (∀ e w, h (j e w) = η e (endTimeProduct K e w)) ∧
                    (∀ e, MeasurePreserving (endRead e) (ρ e) (μ.restrict (R e))) ∧
                    (∀ e, ∀ᵐ x ∂ρ e, h (endRead e x) = η e x) ∧
                    (∀ a : P → V₂, MemLp a 2 μ → Integrable (fun q => inner ℝ (h q) (J (a q))) μ) ∧
                    (∀ a : P → V₂, Integrable (fun q => inner ℝ (h q) (J (a q))) μ →
                      let body := fun q => inner ℝ (Zpos q) (J (a q))
                      let tail := fun e (x : ℝ × EndBase K e) => inner ℝ (η e x) (J (a (endRead e x)))
                      Integrable body (μ.restrict C) ∧
                      (∀ e, Integrable (tail e) (ρ e)) ∧
                      (∫ q, inner ℝ (h q) (J (a q)) ∂μ) =
                        (∫ q in C, body q ∂μ) +
                          ((∫ x, tail false x ∂ρ false) + (∫ x, tail true x ∂ρ true))) ∧
                    (∀ e (w : NativeEndCylinder K e), w.2.val ≤ (5 : ℝ) / 4 →
                      h (j e w) = old e (endTimeProduct K e w)) ∧
                    (∀ e (w : NativeEndCylinder K e), (7 : ℝ) / 4 ≤ w.2.val → h (j e w) = 0) ∧
                    (∀ e, (∫ q in R e, inner ℝ (h q) (J (h q)) ∂μ) =
                      ∫ q in R e, ‖Z x₀ q‖ ^ 2 ∂μ) ∧
                    Integrable (fun q => inner ℝ (h q) (J (h q))) μ ∧
                    (∫ q, inner ℝ (h q) (J (h q)) ∂μ) = ‖Z x₀‖ ^ 2 ∧
                    ((∫ q, inner ℝ (h q) (J (h q)) ∂μ) = 0 ↔ Z x₀ = 0) ∧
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
                        (∀ n e (w : NativeEndCylinder K e), (7 : ℝ) / 4 ≤ w.2.val →
                          u n (j e w) = 0 ∧ D n (j e w) = 0) ∧
                        (∀ n e, ∀ᵐ x ∂ρ e, D n (endRead e x) =
                          2 * ((1 - χ x.1) ^ 2 * ‖δ n (endRead e x)‖ ^ 2 + ‖E e n x‖ ^ 2)) ∧
                        (∀ n, (∫ q, D n q ∂μ) ≤ 2 * ‖δ n‖ ^ 2 +
                          (2 * (∫ x, ‖E false n x‖ ^ 2 ∂ρ false) +
                           2 * (∫ x, ‖E true n x‖ ^ 2 ∂ρ true))) ∧
                        Tendsto (fun n => ∫ q, ‖u n q - h q‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
                        Tendsto (fun n => ∫ q, inner ℝ (u n q) (J (u n q)) ∂μ) atTop (𝓝 (‖Z x₀‖ ^ 2)) := by
  classical
  intro K disk ν omega S G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ _H₁ F e Dref tensor hodge readZero readOne
    Core graph X A Z τ perm J W ε e' readPositive hFrames hG x₀ htrace
  obtain ⟨hν, hn, hData⟩ :=
    OriginalTraceFreeGraphSuppliesItsUncutPrimitiveRows.trace_free_graph_supplies_its_uncut_primitive_rows
      S hFrames hG x₀ htrace
  refine ⟨hν, hn, ?_⟩
  intro timeVol spaceVol ρ Slice R
  obtain ⟨c, frame, β, y, L₀, hRows⟩ := hData
  refine ⟨c, frame, β, y, L₀, ?_⟩
  intro z endRead L Ln
  obtain ⟨hc, hPres, hFrame, hy, ht, hL, hLn, hPair⟩ := hRows
  refine ⟨hc, hPres, hFrame, hy, ht, hL, hLn, ?_⟩
  intro Xend
  obtain ⟨a, γ, ha, hγ, hstep, hRead⟩ := hPair
  refine ⟨a, γ, ha, hγ, hstep, ?_⟩
  intro U
  obtain ⟨hU, hD⟩ := hRead
  refine ⟨hU, hD, ?_⟩
  intro Wend V
  -- At a fixed n the two ends now supply (fun side => b side n)
  -- and (fun side => w side n) together with both support proofs.
  exact OriginalTraceFreeGraphCutsUseSpatiallyCompactFiniteEndSums.trace_free_graph_cuts_use_spatially_compact_finite_end_sums
    S hFrames hG c hc x₀ htrace β y hy ht hν hn frame hPres hFrame
    L Ln hL hLn a γ ha hγ hstep hU hD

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
    let Slice := fun side => Lp (Lp ℝ 2 (spaceVol side)) 2 timeVol
    let R := nativeEndRegion G
    ∃ (c : ∀ side : Bool, NativeEndCylinder K side ≃ₜ ↥(R side))
      (frame : ∀ (side : Bool) (q : R side), Fin 4 → TangentSpace (𝓡 4) q.val)
      (β : ℕ → Core) (y : ℕ → X)
      (L₀ : ∀ side, Fin 4 → Fin 4 → H₂ → Slice side),
      let z := fun side (x : ℝ × EndBase K side) => c side (endTimeCylinder K side x)
      let endRead := fun side x => (z side x).val
      let L := fun side (i : Fin 3) => L₀ side 0 i.succ (Z x₀)
      let Ln := fun side n (i : Fin 3) => L₀ side 0 i.succ (Z (y n))
      (∀ side, ActualUncutEndRead S side (c side)) ∧
      (∀ side, MeasurePreserving (endRead side) (ρ side) (μ.restrict (R side))) ∧
      (∀ side, SameSignedEndFrame S side (c side) (frame side)) ∧
      (∀ n, (y n).val = graph (β n)) ∧
      Tendsto y atTop (𝓝 x₀) ∧
      (∀ side i, Tendsto (fun n => Ln side n i) atTop (𝓝 (L side i))) ∧
      (∀ side n i, ∀ᵐ t ∂timeVol, ∀ᵐ p ∂(spaceVol side),
        Ln side n i t p = (β n).val (endRead side (t,p))
          ![frame side (z side (t,p)) 0,frame side (z side (t,p)) i.succ]) ∧
      let Xend := fun side => ↥(closedGraph (ASDGeometry.endKnot (K := K) side) ν hn)
      ∃ a γ : ∀ side, ℝ → Xend side,
        (∀ side, MemLp (a side) 2 timeVol) ∧
        (∀ side, MemLp (γ side) 2 timeVol) ∧
        (∀ side t, γ side t - γ side 1 = ASDGeometry.endTimeSign side •
          ∫ r in Ioc 1 t, a side r ∂timeVol) ∧
        let U := fun side t => (WithLp.ofLp (a side t).val).1
        (∀ side, ∀ᵐ t ∂timeVol, ∀ᵐ p ∂(spaceVol side),
          ∀ i : Fin 3, U side t p i = L side i t p) ∧
        (∀ side, ∀ᵐ t ∂timeVol, ∀ᵐ p ∂(spaceVol side),
          let D := (WithLp.ofLp (γ side t).val).2 p
          D (1,2) - D (2,1) = L side 0 t p ∧
          D (2,0) - D (0,2) = L side 1 t p ∧
          D (0,1) - D (1,0) = L side 2 t p) ∧
        let Wend := fun side t => (WithLp.ofLp (γ side t).val).1
        let V := EuclideanSpace ℝ (Fin 3)
        ∃ Zpos : Lp V₂ 2 μ,
          (∀ᵐ q ∂μ, ∀ i : Fin 6,
            Zpos q i = (if i.val < 3 then τ q else 1) * Z x₀ q i) ∧
          (∀ᵐ q ∂μ, J (Zpos q) = Zpos q) ∧
          ‖Zpos‖ = ‖Z x₀‖ ∧ (Z x₀ = 0 ↔ Zpos = 0) ∧
          ∃ v : ℕ → Lp V₂ 2 μ,
            (∀ n, ∀ᵐ q ∂μ, v n q = readPositive (β n).val q) ∧
            (∀ n, ∀ᵐ q ∂μ, ∀ i : Fin 6,
              v n q i = (if i.val < 3 then τ q else 1) * Z (y n) q i) ∧
            (∀ n, ∀ᵐ q ∂μ, J (v n q) = v n q) ∧
            (∀ n, dist (v n) Zpos = dist (Z (y n)) (Z x₀)) ∧
            Tendsto v atTop (𝓝 Zpos) ∧
            Tendsto (fun n => ∫ q, ‖v n q - Zpos q‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
            ∃ δ : ℕ → Lp V₁ 2 μ,
              Tendsto δ atTop (𝓝 0) ∧
              (∀ n, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ n q i = W (readOne (β n).val q) i) ∧
              ∃ χ χ' : ℝ → ℝ,
                ContDiff ℝ ∞ χ ∧ (∀ t, HasDerivAt χ (χ' t) t) ∧ Continuous χ' ∧
                (∀ t, χ t ∈ Icc (0 : ℝ) 1) ∧
                (∀ t ≤ (5 : ℝ) / 4, χ t = 0 ∧ χ' t = 0) ∧
                (∀ t ≥ (7 : ℝ) / 4, χ t = 1 ∧ χ' t = 0) ∧
                ∃ A B₀ : ∀ side, ℝ × EndBase K side → V,
                  let six : V → V → V₂ := fun u v =>
                    WithLp.toLp 2 ![u 0, u 1, u 2, v 0, v 1, v 2]
                  let d := fun t => 1 - χ t
                  let old := fun side x => six (A side x) (A side x)
                  let η := fun side (x : ℝ × EndBase K side) =>
                    six (d x.1 • A side x - (ASDGeometry.endTimeSign side * χ' x.1) • B₀ side x)
                      (d x.1 • A side x)
                  let Q := fun side x => inner ℝ (η side x) (J (η side x))
                  (∀ side,
                    let total := ∫ q in R side, ‖Z x₀ q‖ ^ 2 ∂μ
                    ActualUncutEndRead S side (c side) ∧
                    StronglyMeasurable (A side) ∧ MemLp (A side) 2 (ρ side) ∧
                    StronglyMeasurable (B₀ side) ∧ MemLp (B₀ side) 2 (ρ side) ∧
                    (∀ᵐ t ∂timeVol, ∀ᵐ p ∂(spaceVol side),
                      A side (t,p) = U side t p ∧ B₀ side (t,p) = Wend side t p) ∧
                    (∀ᵐ t ∂timeVol, ∀ᵐ p ∂(spaceVol side),
                      ∀ i : Fin 3, A side (t,p) i = L side i t p) ∧
                    MemLp (old side) 2 (ρ side) ∧ MemLp (η side) 2 (ρ side) ∧
                    (∀ x, x.1 ≤ (5 : ℝ) / 4 → η side x = old side x) ∧
                    (∀ x, (7 : ℝ) / 4 ≤ x.1 → η side x = 0) ∧
                    Integrable (Q side) (ρ side) ∧
                    Integrable (fun x => ‖old side x‖ ^ 2) (ρ side) ∧
                    total = 2 * ∑ i : Fin 3, ‖L side i‖ ^ 2 ∧
                    ((∀ᵐ q ∂(μ.restrict (R side)), Z x₀ q = 0) ↔ L side = 0) ∧
                    (∫ x, ‖old side x‖ ^ 2 ∂ρ side) = total ∧
                    (∫ x, Q side x ∂ρ side) = total ∧
                    (∀ T ≥ (7 : ℝ) / 4,
                      (∫ x, Q side x ∂((timeVol.restrict (Ioc 1 T)).prod (spaceVol side))) = total)) ∧
                  let C := nativeCore G
                  let j := fun side (w : NativeEndCylinder K side) => (c side w).val
                  ∃ h : P → V₂,
                    MemLp h 2 μ ∧
                    (∀ q ∈ C, h q = Zpos q) ∧
                    (∀ e w, h (j e w) = η e (endTimeProduct K e w)) ∧
                    (∀ e, MeasurePreserving (endRead e) (ρ e) (μ.restrict (R e))) ∧
                    (∀ e, ∀ᵐ x ∂ρ e, h (endRead e x) = η e x) ∧
                    (∀ a : P → V₂, MemLp a 2 μ → Integrable (fun q => inner ℝ (h q) (J (a q))) μ) ∧
                    (∀ a : P → V₂, Integrable (fun q => inner ℝ (h q) (J (a q))) μ →
                      let body := fun q => inner ℝ (Zpos q) (J (a q))
                      let tail := fun e (x : ℝ × EndBase K e) => inner ℝ (η e x) (J (a (endRead e x)))
                      Integrable body (μ.restrict C) ∧
                      (∀ e, Integrable (tail e) (ρ e)) ∧
                      (∫ q, inner ℝ (h q) (J (a q)) ∂μ) =
                        (∫ q in C, body q ∂μ) +
                          ((∫ x, tail false x ∂ρ false) + (∫ x, tail true x ∂ρ true))) ∧
                    (∀ e (w : NativeEndCylinder K e), w.2.val ≤ (5 : ℝ) / 4 →
                      h (j e w) = old e (endTimeProduct K e w)) ∧
                    (∀ e (w : NativeEndCylinder K e), (7 : ℝ) / 4 ≤ w.2.val → h (j e w) = 0) ∧
                    (∀ e, (∫ q in R e, inner ℝ (h q) (J (h q)) ∂μ) =
                      ∫ q in R e, ‖Z x₀ q‖ ^ 2 ∂μ) ∧
                    Integrable (fun q => inner ℝ (h q) (J (h q))) μ ∧
                    (∫ q, inner ℝ (h q) (J (h q)) ∂μ) = ‖Z x₀‖ ^ 2 ∧
                    ((∫ q, inner ℝ (h q) (J (h q)) ∂μ) = 0 ↔ Z x₀ = 0) ∧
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
                        (∀ n e (w : NativeEndCylinder K e), (7 : ℝ) / 4 ≤ w.2.val →
                          u n (j e w) = 0 ∧ D n (j e w) = 0) ∧
                        (∀ n e, ∀ᵐ x ∂ρ e, D n (endRead e x) =
                          2 * ((1 - χ x.1) ^ 2 * ‖δ n (endRead e x)‖ ^ 2 + ‖E e n x‖ ^ 2)) ∧
                        (∀ n, (∫ q, D n q ∂μ) ≤ 2 * ‖δ n‖ ^ 2 +
                          (2 * (∫ x, ‖E false n x‖ ^ 2 ∂ρ false) +
                           2 * (∫ x, ‖E true n x‖ ^ 2 ∂ρ true))) ∧
                        Tendsto (fun n => ∫ q, ‖u n q - h q‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
                        Tendsto (fun n => ∫ q, inner ℝ (u n q) (J (u n q)) ∂μ) atTop (𝓝 (‖Z x₀‖ ^ 2)) := trace_free_graph_supplies_spatially_compact_finite_cut_approximations.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTraceFreeGraphSuppliesSpatiallyCompactFiniteCutApproximations
