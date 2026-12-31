import KnotHolonomy.ProofExecution20261113.OriginalSelectedScalarKernelHasItsActualWeakTimeEndCells
import KnotHolonomy.ProofExecution20261113.OriginalScalarActualWeakTimeKillsItsEndMode

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.GaugeGeometry
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
open OriginalScalarHodgeHasItsActualCompactRestriction
open OriginalScalarActualCoverHodgeSurvivesItsWeakGraphLimit
open OriginalSelectedScalarGraphCoreHasItsActualSignedEndRows
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalPerturbationGradientBochnerBridge
open OriginalScalarMixedEndHasItsActualWeakTimeCells
open OriginalScalarActualWeakTimeKillsItsEndMode

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSelectedScalarKernelHasItsActualEndModesRemoved

universe u

theorem the_same_selected_scalar_kernel_annihilates_its_actual_end_modes :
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
  ∀ (_hFrames : OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S),
    ∃ (star : H₂ ≃ₗᵢ[ℝ] H₂),
      let Self := LinearMap.ker (star.toLinearEquiv.toLinearMap - LinearMap.id);
      ∃ (Jnative : X →L[ℝ] Self) (δ d : X →L[ℝ] H₁),
        (∀ x, (Jnative x).val = Z x) ∧
        (∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ x q i = -(∑ j : Fin 4, A x q (j,j,i))) ∧
        (∀ x, d x = 0 ↔ δ x = 0) ∧
        ∀ (_hG : S.GeometryConditions),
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
            (∀ side, SameSignedEndFrame S side (c side) (frame side)) ∧
            (∀ (side : Bool) (i k : Fin 4) (a : H₂),
              ∀ᵐ t ∂timeVol, ∀ᵐ yb ∂(spaceVol side),
                L₀ side i k a t yb = P₀ side i k a (t,yb)) ∧
            (∀ (side : Bool) (i k l : Fin 4) (v : H₃),
              ∀ᵐ t ∂timeVol, ∀ᵐ yb ∂(spaceVol side),
                L₁ side i k l v t yb = P₁ side i k l v (t,yb)) ∧
            ∀ (s : Completion.Surface disk),
              let C := (S.atlas.charts s).chart;
              let U := ASDGeometry.uniformizingSource G ν C;
              let coverMap := ASDGeometry.uniformizingMap G ν C;
              ∀ (T : ℝ) (N₀ : Set (Completion.Ambient disk)), IsOpen N₀ →
                Completion.surfaceMap disk s ∈ N₀ → N₀ ⊆ originalCompletionCompactBody disk T →
                  ∃ W₀ : Set (Completion.Ambient disk), IsOpen W₀ ∧
                    Completion.surfaceMap disk s ∈ W₀ ∧ W₀ ⊆ C.chart.target ∩ N₀ ∧
                    ∃ (O Q : Set (Completion.Ambient disk))
                      (χ : Completion.Ambient disk → ℝ) (Cut : X →L[ℝ] X),
                      let L := U ∩ coverMap ⁻¹' Q;
                      IsOpen O ∧ Completion.surfaceMap disk s ∈ O ∧ O ⊆ Q ∧
                      IsCompact Q ∧ Q ⊆ W₀ ∧ IsCompact L ∧ L ⊆ U ∧ EqOn χ (fun _ => 1) O ∧
                      (∀ x : X, (fun q : P => Z (Cut x) q) =ᵐ[μ] fun q => χ q.val • Z x q) ∧
                      ∀ x : X, δ x = 0 →
                        (∀ᵐ q ∂μ, q.val ∈ O → ∀ i : Fin 4, d (Cut x) q i = 0) ∧
                        ∃ (β γ : ℕ → Core) (y : ℕ → X),
                          (∀ n, (y n).val = graph (β n) ∧ (Cut (y n)).val = graph (γ n) ∧
                            ∀ q : P, (γ n).val q = χ q.val • (β n).val q) ∧
                          Tendsto y atTop (𝓝 x) ∧
                          Tendsto (fun n => d (y n)) atTop (𝓝 0) ∧
                          Tendsto (fun n => d (Cut (y n))) atTop (𝓝 (d (Cut x))) ∧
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
                          (∀ (cut : Bool) (n : ℕ) (side : Bool) (i k l : Fin 4),
                            ∀ᵐ t ∂timeVol, ∀ᵐ yb ∂(spaceVol side),
                              L₁ side i k l (A (ys cut n)) t yb =
                                CovariantSobolev.jetAt ℝ g Dref (tensor (βs cut n).val) 1
                                  (endRead side (t,yb))
                                    ![frame side (z side (t,yb)) i,frame side (z side (t,yb)) k,
                                      frame side (z side (t,yb)) l]) ∧
                              let Cδ := fun (side : Bool) (v : X) (i : Fin 4) =>
                                -(∑ j : Fin 4, L₁ side j j i (A v));
                              let Y := fun (side : Bool) (v : X) (j i : Fin 3) =>
                                L₁ side j.succ 0 i.succ (A v);
                              let curl := fun (side : Bool) (v : X) =>
                                (![Y side v 1 2 - Y side v 2 1, Y side v 2 0 - Y side v 0 2,
                                  Y side v 0 1 - Y side v 1 0] : Fin 3 → Slice side);
                              let div := fun (side : Bool) (v : X) => -(∑ i : Fin 3, Y side v i i);
                              let defect := fun (side : Bool) (v : X) (i : Fin 3) =>
                                L₁ side 0 0 i.succ (A v) - curl side v i;
                          (∀ (cut side : Bool) (i : Fin 4),
                            ‖Cδ side (xs cut) i‖ₑ ≤ ‖δ (xs cut)‖ₑ) ∧
                          (∀ (cut side : Bool),
                            Cδ side (xs cut) 0 = -div side (xs cut) ∧
                            ∀ i : Fin 3, Cδ side (xs cut) i.succ = -defect side (xs cut) i) ∧
                          (∀ side : Bool, div side x = 0 ∧ ∀ i : Fin 3, defect side x i = 0) ∧
                          (∀ (cut side : Bool) (i : Fin 3) (l r : ℝ), 1 < l → l ≤ r →
                            HasActualWeakTimeOnCell l r (ASDGeometry.endTimeSign side)
                              (L₀ side 0 i.succ (Z (xs cut)))
                              (L₁ side 0 0 i.succ (A (xs cut)))) ∧
                          (∀ (side : Bool) (i : Fin 3) (l r : ℝ), 1 < l → l ≤ r →
                            HasActualWeakTimeOnCell l r (ASDGeometry.endTimeSign side)
                              (L₀ side 0 i.succ (Z x)) (curl side x i)) ∧
                          (∀ (side : Bool) (i : Fin 3) (l r : ℝ), 1 < l → l ≤ r →
                            HasActualWeakTimeOnCell l r (ASDGeometry.endTimeSign side)
                              (L₀ side 0 i.succ (Z (Cut x)))
                              (curl side (Cut x) i - Cδ side (Cut x) i.succ)) ∧
                          let axialRhs := fun (cut side : Bool) (v : X) (i : Fin 3) =>
                            if cut then curl side v i - Cδ side v i.succ else curl side v i;
                          ∀ (cut side : Bool) (b : Fin 3 → Lp ℝ 2 (spaceVol side)),
                            ((∀ᵐ t ∂timeVol,
                                (∑ i, inner ℝ (axialRhs cut side (xs cut) i t) (b i)) = 0) ∨
                              (∀ n, ∀ᵐ t ∂timeVol,
                                (∑ i, inner ℝ (axialRhs cut side (ys cut n) i t) (b i)) = 0)) →
                            ∀ᵐ t ∂timeVol,
                              (∑ i, inner ℝ (L₀ side 0 i.succ (Z (xs cut)) t) (b i)) = 0 := by
  classical
  intro K disk ν omega S G M P
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ F e Dref tensor hodge readZero readOne Core graph X A Z hFrames
  obtain ⟨star,Jnative,δ,d,hGlobal⟩ :=
    OriginalSelectedScalarKernelHasItsActualWeakTimeEndCells.the_same_selected_scalar_kernel_has_its_actual_weak_time_end_cells
      S hFrames
  refine ⟨star,Jnative,δ,d,?_⟩
  obtain ⟨hJnative,hδ,hKernel,endData⟩ := hGlobal
  refine ⟨hJnative,hδ,hKernel,?_⟩
  intro hG timeVol spaceVol Slice
  obtain ⟨c,frame,P₀,P₁,L₀,L₁,hEnds⟩ := endData hG
  refine ⟨c,frame,P₀,P₁,L₀,L₁,?_⟩
  intro z endRead
  obtain ⟨hActual,hMP,hFrame,hL₀,hL₁,makeLocal⟩ := hEnds
  refine ⟨hActual,hMP,hFrame,hL₀,hL₁,?_⟩
  intro s C U coverMap T N₀ hN₀ hsN₀ hNBody
  obtain ⟨W₀,hW₀,hsW₀,hWSub,hCutData⟩ := makeLocal s T N₀ hN₀ hsN₀ hNBody
  refine ⟨W₀,hW₀,hsW₀,hWSub,?_⟩
  obtain ⟨O,Q,χ,Cut,hCutRows⟩ := hCutData
  refine ⟨O,Q,χ,Cut,?_⟩
  intro L
  obtain ⟨hO,hsO,hOQ,hQ,hQW,hL,hLU,hOne,hValue,hxData⟩ := hCutRows
  refine ⟨hO,hsO,hOQ,hQ,hQW,hL,hLU,hOne,hValue,?_⟩
  intro x hx
  obtain ⟨hPhys,hSequences⟩ := hxData x hx
  refine ⟨hPhys,?_⟩
  obtain ⟨β,γ,y,hApprox⟩ := hSequences
  refine ⟨β,γ,y,?_⟩
  obtain ⟨hSeq,hy,hdy,hdc,hEndRows⟩ := hApprox
  refine ⟨hSeq,hy,hdy,hdc,?_⟩
  intro ys xs βs
  obtain ⟨hZlimit,hAlimit,hBread,hJread,hEndLaw⟩ := hEndRows
  refine ⟨hZlimit,hAlimit,hBread,hJread,?_⟩
  intro Cδ Y curl div defect
  obtain ⟨hMajorant,hDefect,hUncut,hTime,hWeakUncut,hWeakCut⟩ := hEndLaw
  refine ⟨hMajorant,hDefect,hUncut,hTime,hWeakUncut,hWeakCut,?_⟩
  intro axialRhs cut side b hMode
  have hWeakRhs (i : Fin 3) (l r : ℝ) (hl : 1 < l) (hlr : l ≤ r) :
      HasActualWeakTimeOnCell l r (ASDGeometry.endTimeSign side)
        (L₀ side 0 i.succ (Z (xs cut))) (axialRhs cut side (xs cut) i) := by
    cases cut
    · exact hWeakUncut side i l r hl hlr
    · exact hWeakCut side i l r hl hlr
  rcases hMode with hLimit | hSamples
  · exact actual_end_modes_vanish_from_their_spatial_annihilation.1 hWeakRhs b hLimit
  · have hWeakSamples (n : ℕ) (i : Fin 3) (l r : ℝ) (hl : 1 < l) (hlr : l ≤ r) :
        HasActualWeakTimeOnCell l r (ASDGeometry.endTimeSign side)
          (L₀ side 0 i.succ (Z (ys cut n))) (L₁ side 0 0 i.succ (A (ys cut n))) := by
      let a := Z (ys cut n)
      let v := A (ys cut n)
      exact the_same_signed_smooth_graph_has_its_actual_weak_time_on_every_cell
        S hG side (c side) (frame side) (βs cut n).val
        (βs cut n).property.2.1 (βs cut n).property.1 (hFrame side) i
        (L₀ side 0 i.succ a) (L₁ side 0 0 i.succ v)
        (P₀ side 0 i.succ a) (P₁ side 0 0 i.succ v)
        (hL₀ side 0 i.succ a) (hL₁ side 0 0 i.succ v)
        (hBread cut n side 0 i.succ) (hJread cut n side 0 0 i.succ)
        l r hl hlr
    have hCurlLimit (i : Fin 3) :
        Tendsto (fun n => curl side (ys cut n) i) atTop (𝓝 (curl side (xs cut) i)) := by
      have hY (j k : Fin 3) :
          Tendsto (fun n => Y side (ys cut n) j k) atTop (𝓝 (Y side (xs cut) j k)) :=
        hAlimit cut side j.succ 0 k.succ
      fin_cases i
      · change Tendsto (fun n => Y side (ys cut n) 1 2 - Y side (ys cut n) 2 1) atTop
          (𝓝 (Y side (xs cut) 1 2 - Y side (xs cut) 2 1))
        exact (hY 1 2).sub (hY 2 1)
      · change Tendsto (fun n => Y side (ys cut n) 2 0 - Y side (ys cut n) 0 2) atTop
          (𝓝 (Y side (xs cut) 2 0 - Y side (xs cut) 0 2))
        exact (hY 2 0).sub (hY 0 2)
      · change Tendsto (fun n => Y side (ys cut n) 0 1 - Y side (ys cut n) 1 0) atTop
          (𝓝 (Y side (xs cut) 0 1 - Y side (xs cut) 1 0))
        exact (hY 0 1).sub (hY 1 0)
    have hDeltaLimit (i : Fin 4) :
        Tendsto (fun n => Cδ side (ys cut n) i) atTop (𝓝 (Cδ side (xs cut) i)) := by
      simpa only [Cδ] using (tendsto_finsetSum Finset.univ
        (fun j _ => hAlimit cut side j j i)).neg
    have hRhsLimit (i : Fin 3) :
        Tendsto (fun n => axialRhs cut side (ys cut n) i) atTop
          (𝓝 (axialRhs cut side (xs cut) i)) := by
      cases cut
      · simpa [axialRhs] using hCurlLimit i
      · simpa [axialRhs] using (hCurlLimit i).sub (hDeltaLimit i.succ)
    have hSameLimit (i : Fin 3) :
        L₁ side 0 0 i.succ (A (xs cut)) = axialRhs cut side (xs cut) i := by
      cases cut
      · exact sub_eq_zero.mp ((hUncut side).2 i)
      · have hδCut : Cδ side (Cut x) i.succ = -defect side (Cut x) i :=
          (hDefect true side).2 i
        change L₁ side 0 0 i.succ (A (Cut x)) =
          curl side (Cut x) i - Cδ side (Cut x) i.succ
        rw [hδCut]
        change L₁ side 0 0 i.succ (A (Cut x)) =
          curl side (Cut x) i - (-(L₁ side 0 0 i.succ (A (Cut x)) - curl side (Cut x) i))
        abel
    have hTimeLimit (i : Fin 3) :
        Tendsto (fun n => L₁ side 0 0 i.succ (A (ys cut n))) atTop
          (𝓝 (axialRhs cut side (xs cut) i)) := by
      rw [← hSameLimit i]
      exact hAlimit cut side 0 0 i.succ
    have hν : 0 < (ν : ℝ) := by exact_mod_cast hG.metric.1
    let _ : IsFiniteMeasure (endBaseVolume K ν side) :=
      KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure_isFinite
        (ASDGeometry.endKnot (K := K) side) hν
    exact actual_end_modes_vanish_from_their_spatial_annihilation.2
      (fun i => hZlimit cut side 0 i.succ) hTimeLimit hRhsLimit hWeakSamples b hSamples

end KnotHolonomy.ProofExecution20261113.OriginalSelectedScalarKernelHasItsActualEndModesRemoved
