import KnotHolonomy.ProofExecution20261113.OriginalSelectedEndPrimitiveHasItsSamePhysicalCurl

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise InnerProductSpace Matrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 500000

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
open OriginalASDDataToCoulombQuotient (originalCompletionCompactBody)
open OriginalEndGraphPrimitiveRecoversItsPhysicalCurl (ValueRow)

namespace KnotHolonomy.ProofExecution20261113.OriginalTraceFreeGraphSuppliesItsUncutPrimitiveRows

universe u

/-- The attaching time descends because both representatives of the seam
have time zero. A strict sublevel gives an open bounded neighbourhood. -/
private theorem bounded_neighbourhood {K : Representative} (disk : ImmersedDisk K)
    (s : Completion.Surface disk) :
    ∃ (T : ℝ) (N₀ : Set (Completion.Ambient disk)), IsOpen N₀ ∧
      Completion.surfaceMap disk s ∈ N₀ ∧ N₀ ⊆ originalCompletionCompactBody disk T := by
  let B := Completion.AmbientBoundary disk
  let time : Completion.Pieces _ B → ℝ :=
    Sum.elim (fun _ => 0) (fun p => p.2.val)
  let height : Completion.Ambient disk → ℝ := Quotient.lift time (by
    intro x y h
    change Relation.EqvGen (Completion.seam B) x y at h
    induction h with
    | rel x y h =>
      obtain ⟨a, rfl, rfl⟩ := h
      rfl
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂)
  have hc : Continuous height := by
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    exact continuous_sum_dom.mpr ⟨continuous_const, continuous_subtype_val.comp continuous_snd⟩
  let T := height (Completion.surfaceMap disk s) + 1
  refine ⟨T, height ⁻¹' Iio T, isOpen_Iio.preimage hc, ?_, ?_⟩
  · change height (Completion.surfaceMap disk s) < height (Completion.surfaceMap disk s) + 1
    exact lt_add_one _
  · unfold originalCompletionCompactBody
    intro x
    refine Quotient.inductionOn x ?_
    intro v hv
    rcases v with m | ⟨a,t⟩
    · exact Or.inl ⟨m,rfl⟩
    · change t.val < T at hv
      exact Or.inr ⟨(a,t), ⟨mem_univ _,hv.le⟩, rfl⟩

/-- Choose the centre on the outer seam independently of the graph element. -/
private theorem surface_window {K : Representative} (disk : ImmersedDisk K) :
    ∃ (s : Completion.Surface disk) (T : ℝ) (N₀ : Set (Completion.Ambient disk)),
      IsOpen N₀ ∧ Completion.surfaceMap disk s ∈ N₀ ∧
        N₀ ⊆ originalCompletionCompactBody disk T := by
  let t : Completion.SeamTime disk := ⟨0, by
    change -globalCollarWidth disk < 0
    linarith [(globalCollarWidth_properties disk).1]⟩
  let s : Completion.Surface disk := Completion.outerSurfaceSeam disk (1,t)
  exact ⟨s, bounded_neighbourhood disk s⟩

/-- The contraction vanishes in L² before we select any sequence. -/
private theorem zero_contraction {P : Type u} [MeasurableSpace P] (μ : Measure P)
    (v : Lp (EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4)) 2 μ)
    (δ : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ)
    (hδ : ∀ᵐ q ∂μ, ∀ i : Fin 4, δ q i = -(∑ k : Fin 4, v q (k,k,i)))
    (htrace : ∀ᵐ q ∂μ, ∀ i : Fin 4, (∑ k : Fin 4, v q (k,k,i)) = 0) :
    δ = 0 := by
  apply Lp.ext
  filter_upwards [hδ, htrace, Lp.coeFn_zero (EuclideanSpace ℝ (Fin 4)) 2 μ] with q hd ht hz
  rw [hz]
  apply PiLp.ext
  intro i
  change δ q i = 0
  rw [hd i, ht i, neg_zero]

/-- Select the graph representatives jointly on the two sides. Each pair
of representatives is selected together with its increment and its curl. -/
private theorem paired_primitives (K : Representative) (ν : ℕ) (hn : (ν : ℝ) ≠ 0) :
    let timeVol := (volume : Measure ℝ).restrict (Ioi (1 : ℝ))
    let spaceVol := endBaseVolume K ν
    let Slice := fun side => Lp (Lp ℝ 2 (spaceVol side)) 2 timeVol
    ∀ L : ∀ side, Fin 3 → Slice side,
    let Xend := fun side => ↥(closedGraph (ASDGeometry.endKnot (K := K) side) ν hn)
    (∀ side : Bool,
      ∃ a γ : ℝ → Xend side, MemLp a 2 timeVol ∧ MemLp γ 2 timeVol ∧
        (∀ t, γ t - γ 1 = ASDGeometry.endTimeSign side •
          ∫ r in Ioc 1 t, a r ∂timeVol) ∧
        (∀ᵐ t ∂timeVol, ∀ᵐ p ∂(spaceVol side),
          ∀ i : Fin 3, (WithLp.ofLp (a t).val).1 p i = L side i t p) ∧
        (∀ᵐ t ∂timeVol, ∀ᵐ p ∂(spaceVol side),
          let D := (WithLp.ofLp (γ t).val).2 p
          D (1,2) - D (2,1) = L side 0 t p ∧
          D (2,0) - D (0,2) = L side 1 t p ∧
          D (0,1) - D (1,0) = L side 2 t p)) →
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
        D (0,1) - D (1,0) = L side 2 t p) := by
  classical
  intro timeVol spaceVol Slice L Xend hPair
  choose a γ h using hPair
  refine ⟨a, γ, fun side => (h side).1, fun side => (h side).2.1,
    fun side => (h side).2.2.1, ?_⟩
  intro U
  exact ⟨fun side => (h side).2.2.2.1, fun side => (h side).2.2.2.2⟩

/-- The trace equation supplies a common graph approximation and signed
end primitives whose physical curls recover its limiting time rows. -/
theorem trace_free_graph_supplies_its_uncut_primitive_rows :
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
  let H₂ := Lp V₂ 2 μ;
  let H₃ := Lp V₃ 2 μ;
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
          D (0,1) - D (1,0) = L side 2 t p) := by
  classical
  intro K disk ν omega S G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ H₂ H₃ F e Dref tensor hodge readZero readOne
    Core graph X A Z hFrames hG x₀ htrace
  have hν : 0 < ν := hG.metric.1
  have hn : (ν : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hν)
  refine ⟨hν, hn, ?_⟩
  intro timeVol spaceVol ρ Slice R
  obtain ⟨star, Jnative, δ, d, hGlobal⟩ :=
    OriginalSelectedEndPrimitiveHasItsSamePhysicalCurl.the_selected_uncut_primitive_has_the_same_physical_rows
      S hFrames
  obtain ⟨_, hδ, _, endData⟩ := hGlobal
  have hx : δ x₀ = 0 := zero_contraction μ (A x₀) (δ x₀) (hδ x₀) htrace
  obtain ⟨c, frame, P₀, P₁, L₀, L₁, hEnds⟩ := endData hG
  obtain ⟨hc, hPres, hFrame, _, _, makeLocal⟩ := hEnds

  -- The local theorem supplies the original and localized sequences
  -- jointly. Only its original branch will be used below.
  obtain ⟨s, T, N₀, hN, hs, hSub⟩ := surface_window disk
  obtain ⟨W₀, _, _, _, hCutData⟩ := makeLocal s T N₀ hN hs hSub
  obtain ⟨O, Q, χ, Cut, hCutRows⟩ := hCutData
  obtain ⟨_, _, _, _, _, _, _, _, _, hxData⟩ := hCutRows
  obtain ⟨_, β, βcut, y, hApprox⟩ := hxData x₀ hx
  obtain ⟨hSeq, hy, _, _, hEndRows⟩ := hApprox
  obtain ⟨hZlimit, _, hBread, _, hEndLaw⟩ := hEndRows
  obtain ⟨_, _, _, _, _, _, hEndRemain⟩ := hEndLaw

  -- The flag selects the original sequence simultaneously on both ends.
  refine ⟨c, frame, β, y, L₀, ?_⟩
  intro z endRead L Ln
  have hgraph (n : ℕ) : (y n).val = graph (β n) := (hSeq n).1
  refine ⟨hc, hPres, hFrame, hgraph, hy, ?_, ?_, ?_⟩
  · intro side i
    exact hZlimit false side 0 i.succ
  · intro side n i
    exact hBread false n side 0 i.succ
  · refine paired_primitives K ν hn L ?_
    intro side
    -- Project the selected graph directly, keeping its side-dependent
    -- measure and graph norm attached to the original witnesses.
    refine Exists.elim (hEndRemain side).1 fun a hQ => ?_
    refine Exists.elim hQ fun _Q hD => ?_
    refine Exists.elim hD fun _D hgap => ?_
    refine Exists.elim hgap fun _gap hJoint => ?_
    have hRows := hJoint.2.2.2.2.2.2.1
    refine Exists.elim hJoint.2.2.2.2.2.2.2.2 fun γ hγ => ?_
    refine ⟨a, γ, hJoint.1, hγ.1, hγ.2.2.1, ?_, ?_⟩
    · exact hRows.mono fun _ ht => ht.mono fun _ hp => hp.1
    · exact hγ.2.2.2.mono fun _ ht => ht.mono fun _ hp => ⟨hp.1, hp.2.1, hp.2.2.1⟩

end KnotHolonomy.ProofExecution20261113.OriginalTraceFreeGraphSuppliesItsUncutPrimitiveRows
