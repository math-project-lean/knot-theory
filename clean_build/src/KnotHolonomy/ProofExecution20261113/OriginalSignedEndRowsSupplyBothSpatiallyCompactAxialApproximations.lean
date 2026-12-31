import KnotHolonomy.ProofExecution20261113.OriginalActualSignedEndRowsAreSquareIntegrable
import KnotHolonomy.ProofExecution20261113.OriginalSpatiallyCompactAxialCutsReadTheSameValuesAndCurls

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
open private joint_equality weighted_limit from
  KnotHolonomy.ProofExecution20261113.OriginalAxialScalarApproximantsControlTheCutCurlError

namespace KnotHolonomy.ProofExecution20261113.OriginalSignedEndRowsSupplyBothSpatiallyCompactAxialApproximations

universe u

private theorem scalar_representatives
    {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [SFinite μ]
    (f : Fin 3 → ℝ × Y → ℝ)
    (hf : ∀ i, MemLp (f i) 2 (Axial.prod μ))
    (L : Fin 3 → Lp (Lp ℝ 2 μ) 2 Axial)
    (hL : ∀ i, ∀ᵐ t ∂Axial, ∀ᵐ q ∂μ, L i t q = f i (t,q)) :
    let P := fun i => (hf i).toLp (f i)
    (∀ i, ∀ᵐ t ∂Axial, ∀ᵐ q ∂μ, L i t q = P i (t,q)) ∧
    (∀ᵐ x ∂(Axial.prod μ),
      (WithLp.toLp 2 (fun i => P i x) : EuclideanSpace ℝ (Fin 3)) =
        WithLp.toLp 2 (fun i => f i x)) := by
  intro P
  have hp (i : Fin 3) : P i =ᵐ[Axial.prod μ] f i := (hf i).coeFn_toLp
  constructor
  · intro i
    filter_upwards [hL i, Measure.ae_ae_of_ae_prod (hp i)] with t ht hpt
    filter_upwards [ht, hpt] with q hq hpq
    exact hq.trans hpq.symm
  · have h : ∀ᵐ x ∂(Axial.prod μ), ∀ i, P i x = f i x := ae_all_iff.mpr hp
    filter_upwards [h] with x hx
    exact congrArg (WithLp.toLp 2) (funext hx)

/-- The physical sums agree with the patched readings only on the cell.
    Multiplying first makes the two representatives agree everywhere
    outside it, even at times where a slice identity was never specified. -/
private theorem localize_reading
    {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [SFinite μ]
    (χ' : ℝ → ℝ) (hd : Continuous χ')
    (hl : ∀ t ≤ (5 : ℝ) / 4, χ' t = 0)
    (hr : ∀ t ≥ (7 : ℝ) / 4, χ' t = 0)
    (f g : ℝ × Y → EuclideanSpace ℝ (Fin 3))
    (hf : AEStronglyMeasurable f (Axial.prod μ))
    (hg : AEStronglyMeasurable g (Axial.prod μ))
    (h : ∀ᵐ t ∂Axial, ∀ᵐ q ∂μ, t ∈ Icc ((5 : ℝ) / 4) (7 / 4) →
      f (t,q) = g (t,q)) :
    ∀ᵐ x ∂(Axial.prod μ), χ' x.1 • f x = χ' x.1 • g x := by
  have hs : AEStronglyMeasurable (fun x : ℝ × Y => χ' x.1) (Axial.prod μ) :=
    (hd.measurable.comp measurable_fst).aestronglyMeasurable
  refine joint_equality (μ := μ) 3 _ _ (hs.smul hf) (hs.smul hg) ?_
  filter_upwards [h] with t ht
  filter_upwards [ht] with q hq
  by_cases h₁ : t ≤ (5 : ℝ) / 4
  · rw [hl t h₁, zero_smul, zero_smul]
  by_cases h₂ : (7 : ℝ) / 4 ≤ t
  · rw [hr t h₂, zero_smul, zero_smul]
  rw [hq ⟨(lt_of_not_ge h₁).le, (lt_of_not_ge h₂).le⟩]

-- A single cell identity supplies both cutoff-weighted equalities.
-- Neither raw sum needs to have been extended by the limiting field
-- away from the cell, where the derivative vanishes.
private theorem localize_pair
    {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [SFinite μ]
    (χ' : ℝ → ℝ) (hd : Continuous χ')
    (hl : ∀ t ≤ (5 : ℝ) / 4, χ' t = 0)
    (hr : ∀ t ≥ (7 : ℝ) / 4, χ' t = 0)
    (B C v u : ℝ × Y → EuclideanSpace ℝ (Fin 3))
    (hB : MemLp B 2 (Axial.prod μ)) (hC : MemLp C 2 (Axial.prod μ))
    (hraw : AEStronglyMeasurable v (Axial.prod μ) ∧
      AEStronglyMeasurable u (Axial.prod μ))
    (hcell : ∀ᵐ t ∂Axial, ∀ᵐ q ∂μ, t ∈ Icc ((5 : ℝ) / 4) (7 / 4) →
      B (t,q) = v (t,q) ∧ C (t,q) = u (t,q)) :
    ∀ᵐ x ∂(Axial.prod μ),
      χ' x.1 • B x = χ' x.1 • v x ∧ χ' x.1 • C x = χ' x.1 • u x := by
  have hlocal := localize_reading μ χ' hd hl hr
  refine Eventually.and ?_ ?_
  · refine hlocal B v hB.aestronglyMeasurable hraw.1 ?_
    filter_upwards [hcell] with t ht
    filter_upwards [ht] with p hp
    exact fun h => (hp h).1
  · refine hlocal C u hC.aestronglyMeasurable hraw.2 ?_
    filter_upwards [hcell] with t ht
    filter_upwards [ht] with p hp
    exact fun h => (hp h).2

private theorem common_limit
    {Y : Type} [MeasurableSpace Y] (μ : Measure (ℝ × Y))
    (f g : ℕ → ℝ × Y → EuclideanSpace ℝ (Fin 3))
    (a : ℝ × Y → EuclideanSpace ℝ (Fin 3))
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : ∀ n, MemLp (g n) 2 μ)
    (ha : MemLp a 2 μ)
    (hf₀ : Tendsto (fun n => ∫ x, ‖f n x - a x‖ ^ 2 ∂μ) atTop (𝓝 0))
    (hg₀ : Tendsto (fun n => ∫ x, ‖g n x - a x‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ‖f n x - g n x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have hm (n : ℕ) : MemLp (fun x => (1 : ℝ) • (f n x - g n x)) 2 μ := by
    simp only [one_smul]
    exact (hf n).sub (hg n)
  simpa only [one_smul] using
    weighted_limit f g a (fun _ => 1) 1 (fun _ => by simp) hf hg ha hm hf₀ hg₀

theorem signed_end_rows_supply_both_spatially_compact_axial_approximations :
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
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  S.GeometryConditions →
  ∀ (c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    (∀ e, ActualUncutEndRead S e (c e)) →
  ∀ β : ℕ → Core,
    0 < ν → ∀ hn : (ν : ℝ) ≠ 0,
    let timeVol := (volume : Measure ℝ).restrict (Ioi (1 : ℝ))
    let spaceVol := endBaseVolume K ν
    let ρ := fun side => timeVol.prod (spaceVol side)
    let Slice := fun side => Lp (Lp ℝ 2 (spaceVol side)) 2 timeVol
    let R := nativeEndRegion G
    ∀ (frame : ∀ (side : Bool) (q : R side), Fin 4 → TangentSpace (𝓡 4) q.val),
    let z := fun side (x : ℝ × EndBase K side) => c side (endTimeCylinder K side x)
    let endRead := fun side x => (z side x).val
    (∀ side, SameSignedEndFrame S side (c side) (frame side)) →
    let V := EuclideanSpace ℝ (Fin 3)
    ∀ (L : ∀ side, Fin 3 → Slice side) (Ln : ∀ side, ℕ → Fin 3 → Slice side),
    (∀ side i, Tendsto (fun n => Ln side n i) atTop (𝓝 (L side i))) →
    (∀ side n i, ∀ᵐ t ∂timeVol, ∀ᵐ p ∂(spaceVol side),
      Ln side n i t p = (β n).val (endRead side (t,p))
        ![frame side (z side (t,p)) 0,frame side (z side (t,p)) i.succ]) →
    let Xend := fun side => ↥(closedGraph (ASDGeometry.endKnot (K := K) side) ν hn)
    ∀ a γ : ∀ side, ℝ → Xend side,
    (∀ side, MemLp (a side) 2 timeVol) →
    (∀ side, MemLp (γ side) 2 timeVol) →
    (∀ side t, γ side t - γ side 1 = ASDGeometry.endTimeSign side •
      ∫ r in Ioc 1 t, a side r ∂timeVol) →
    let U := fun side t => (WithLp.ofLp (a side t).val).1
    let Wend := fun side t => (WithLp.ofLp (γ side t).val).1
    (∀ side, ∀ᵐ t ∂timeVol, ∀ᵐ p ∂(spaceVol side),
      let D := (WithLp.ofLp (γ side t).val).2 p
      D (1,2) - D (2,1) = L side 0 t p ∧
      D (2,0) - D (0,2) = L side 1 t p ∧
      D (0,1) - D (1,0) = L side 2 t p) →
    ∀ χ χ' : ℝ → ℝ, Continuous χ → Continuous χ' →
    (∀ t, χ t ∈ Icc (0 : ℝ) 1) →
    (∀ t ≤ (5 : ℝ) / 4, χ t = 0 ∧ χ' t = 0) →
    (∀ t ≥ (7 : ℝ) / 4, χ t = 1 ∧ χ' t = 0) →
    ∀ A B₀ : ∀ side, ℝ × EndBase K side → V,
    (∀ side, MemLp (A side) 2 (ρ side)) →
    (∀ side, MemLp (B₀ side) 2 (ρ side)) →
    (∀ side, ∀ᵐ t ∂timeVol, ∀ᵐ p ∂(spaceVol side),
      A side (t,p) = U side t p ∧ B₀ side (t,p) = Wend side t p) →
    (∀ side, ∀ᵐ t ∂timeVol, ∀ᵐ p ∂(spaceVol side),
      ∀ i : Fin 3, A side (t,p) i = L side i t p) →
    ∀ side : Bool,
      ∃ (m : ℕ → ℕ)
        (b : ∀ n, Fin (m n) → OriginalEndGraphPrimitiveRecoversItsPhysicalCurl.Core
          (ASDGeometry.endKnot (K := K) side) ν hn)
        (w : ∀ n, Fin (m n) → ℝ → ℝ)
        (An Bn Cn : ℕ → ℝ × EndBase K side → V),
        (∀ n i, ContDiff ℝ ∞ (w n i) ∧ HasCompactSupport (w n i) ∧
          tsupport (w n i) ⊆ Ioi 1) ∧
        (∀ n i, IsCompact (closure {q : EndBase K side | (b n i).val q ≠ 0})) ∧
        (∀ n, MemLp (An n) 2 (ρ side)) ∧
        (∀ n, MemLp (Bn n) 2 (ρ side)) ∧
        (∀ n, MemLp (Cn n) 2 (ρ side)) ∧
        Tendsto (fun n => ∫ x, ‖An n x - Cn n x‖ ^ 2 ∂ρ side) atTop (𝓝 0) ∧
        Tendsto (fun n => ∫ x, ‖An n x - A side x‖ ^ 2 ∂ρ side) atTop (𝓝 0) ∧
        Tendsto (fun n => ∫ x, ‖Bn n x - B₀ side x‖ ^ 2 ∂ρ side) atTop (𝓝 0) ∧
        ∀ n, ∀ᵐ x ∂ρ side,
          An n x = (WithLp.toLp 2 (fun i : Fin 3 => (β n).val (endRead side x)
            ![frame side (z side x) 0,frame side (z side x) i.succ]) : V) ∧
          χ' x.1 • Bn n x = χ' x.1 •
            (∑ i, w n i x.1 • valueRead (ASDGeometry.endKnot (K := K) side) ν (b n i).val x.2) ∧
          χ' x.1 • Cn n x = χ' x.1 •
            (∑ i, w n i x.1 •
              (let J := jetRead (ASDGeometry.endKnot (K := K) side) ν hn (b n i).val x.2
               (WithLp.toLp 2 ![J (1,2) - J (2,1), J (2,0) - J (0,2),
                 J (0,1) - J (1,0)] : V))) := by
  classical
  intro K disk ν omega S G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ F e Dref tensor hodge readZero readOne Core hFrames hG c hc
    β hν hn timeVol spaceVol ρ Slice R frame z endRead hFrame V L Ln hLn hRead
    Xend a γ ha hγ hstep U Wend hD χ χ' hχ hd hrange hlo hhi A B₀ hA hB hAB hcoords side

  let k := ASDGeometry.endKnot (K := K) side
  have hν' : 0 < (ν : ℝ) := by exact_mod_cast hν
  let _ : IsFiniteMeasure (spaceVol side) := patchedConeMeasure_isFinite k hν'
  let row := fun (n : ℕ) (i : Fin 3) (x : ℝ × EndBase K side) =>
    (β n).val (endRead side x) ![frame side (z side x) 0,frame side (z side x) i.succ]
  have hrows :=
    OriginalActualSignedEndRowsAreSquareIntegrable.the_actual_signed_end_rows_are_square_integrable
      S hFrames hG side (c side) (frame side) (hc side) (hFrame side)
  have hm (n : ℕ) (i : Fin 3) : MemLp (row n i) 2 (ρ side) :=
    hrows.2.2.2.2.2.1 (β n).val (β n).property.2.2.2.2.1 0 i.succ
  let Pn := fun n i => (hm n i).toLp (row n i)
  have hrep (n : ℕ) :=
    scalar_representatives (spaceVol side) (row n) (hm n) (Ln side n) (hRead side n)
  have hp (n : ℕ) (i : Fin 3) :
      ∀ᵐ t ∂timeVol, ∀ᵐ p ∂(spaceVol side), Ln side n i t p = Pn n i (t,p) :=
    (hrep n).1 i

  have hcurl : ∀ᵐ t ∂timeVol, ∀ᵐ p ∂(spaceVol side),
      let J := (WithLp.ofLp (γ side t).val).2 p
      J (1,2) - J (2,1) = A side (t,p) 0 ∧
      J (2,0) - J (0,2) = A side (t,p) 1 ∧
      J (0,1) - J (1,0) = A side (t,p) 2 := by
    filter_upwards [hD side, hcoords side] with t ht hct
    filter_upwards [ht, hct] with p hp' hcp
    exact ⟨hp'.1.trans (hcp 0).symm, hp'.2.1.trans (hcp 1).symm,
      hp'.2.2.trans (hcp 2).symm⟩

  obtain ⟨_, _, m, b, w, hw, hb, _, _, _, _, Bn, Cn, hBC, hcell, hBlim, hClim,
      hAn, _, _, hAlim, _, _, _, _, _, _, _, hraw, _⟩ :=
    OriginalSpatiallyCompactAxialCutsReadTheSameValuesAndCurls.spatially_compact_axial_cuts_read_the_same_values_and_curls
      k ν hν hn (a side) (γ side) (ASDGeometry.endTimeSign side)
      (ha side) (hγ side) (hstep side) (A side) (B₀ side)
      (hA side) (hB side) (hAB side) hcurl
      (L side) (Ln side) Pn (hLn side) hp (hcoords side) χ χ' hχ hd hrange hlo hhi
  let An := fun n (x : ℝ × EndBase K side) => (WithLp.toLp 2 (fun i => Pn n i x) : V)
  have ma (n : ℕ) : MemLp (An n) 2 (ρ side) := (hAn n).2
  have mb (n : ℕ) : MemLp (Bn n) 2 (ρ side) := (hBC n).2.1
  have mc (n : ℕ) : MemLp (Cn n) 2 (ρ side) := (hBC n).2.2.2
  refine ⟨m, b, w, An, Bn, Cn, hw, hb, ma, mb, mc,
    common_limit (ρ side) An Cn (A side) ma mc (hA side) hAlim hClim, hAlim, hBlim, ?_⟩
  intro n
  let v := fun x : ℝ × EndBase K side =>
    ∑ i, w n i x.1 • valueRead k ν (b n i).val x.2
  let u := fun x : ℝ × EndBase K side =>
    ∑ i, w n i x.1 •
      (let J := jetRead k ν hn (b n i).val x.2
       (WithLp.toLp 2 ![J (1,2) - J (2,1), J (2,0) - J (0,2),
         J (0,1) - J (1,0)] : V))
  refine (hrep n).2.and ?_
  refine localize_pair (spaceVol side) χ' hd
    (fun t ht => (hlo t ht).2) (fun t ht => (hhi t ht).2)
    (Bn n) (Cn n) v u (mb n) (mc n) (hraw n) ?_
  filter_upwards [hcell n] with t ht
  filter_upwards [ht] with p hp'
  exact hp'.1

end KnotHolonomy.ProofExecution20261113.OriginalSignedEndRowsSupplyBothSpatiallyCompactAxialApproximations
