import KnotHolonomy.ProofExecution20261113.OriginalCommonSignedEndFramesReadTheEntireScalarCore
import KnotHolonomy.ProofExecution20261113.OriginalScalarCutGraphHasItsUncutEnergiesAndInitialVanishing

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalScalarMixedEndHasItsActualWeakTimeCells
open OriginalTheScalarProductReadGivesEveryOpenTimeSlice (AxialLength)
open OriginalASDLinearizationToNativeFredholm (actualFarAmbient actualFarAmbient_iff_end_coordinates)
open ASDSectors
set_option maxHeartbeats 48000000

open OriginalASDSelectedSourceUsesItsActualFrames (ActualSourceFrameReads)

namespace KnotHolonomy.ProofExecution20261113.OriginalBothCutGraphsSupplyTheirActualSignedProductRows

universe u

/-- The complement of the initial strip carries the whole L² value mass.
This conclusion is invariant under a change of the chosen representative. -/
private theorem strip_complement_mass {Ω : Type*} [MeasurableSpace Ω]
    {ρ : Measure Ω} (s : Set Ω) (hs : MeasurableSet s)
    (v : Lp ℝ 2 ρ) (f : Ω → ℝ)
    (hv : ∀ᵐ w ∂ρ, v w = f w)
    (hf : ∀ w ∈ s, f w = 0) :
    (∀ᵐ w ∂ρ.restrict s, v w = 0) ∧
    (∫ w in s, v w ^ 2 ∂ρ) = 0 ∧
    (∫ w in sᶜ, v w ^ 2 ∂ρ) = ‖v‖ ^ 2 := by
  have hzero : ∀ᵐ w ∂ρ.restrict s, v w = 0 := by
    filter_upwards [ae_restrict_of_ae hv, ae_restrict_mem hs] with w hw hw'
    exact hw.trans (hf w hw')
  have hnorm : (fun w => v w ^ 2) = (fun w => ‖v w‖ ^ 2) := by
    funext w
    rw [Real.norm_eq_abs, sq_abs]
  have hi : Integrable (fun w => v w ^ 2) ρ := by
    rw [hnorm]
    exact (Lp.memLp v).integrable_norm_pow (by norm_num)
  have htotal : (∫ w, v w ^ 2 ∂ρ) = ‖v‖ ^ 2 := by
    calc
      (∫ w, v w ^ 2 ∂ρ) = ∫ w, ‖v w‖ ^ 2 ∂ρ := by rw [hnorm]
      _ = ∫ w, inner ℝ (v w) (v w) ∂ρ := by simp only [real_inner_self_eq_norm_sq]
      _ = inner ℝ v v := (L2.inner_def v v).symm
      _ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
  have hz : (∫ w in s, v w ^ 2 ∂ρ) = 0 := by
    calc
      (∫ w in s, v w ^ 2 ∂ρ) = ∫ _w in s, (0 : ℝ) ∂ρ := by
        apply integral_congr_ae
        filter_upwards [hzero] with w hw
        simp [hw]
      _ = 0 := by simp
  have hpartition := integral_add_compl hs hi
  rw [hz, zero_add] at hpartition
  exact ⟨hzero, hz, hpartition.trans htotal⟩

/-- Transfer both inequalities with the same constants. Keeping the factor
on the left avoids dividing by the gap in the degenerate case. -/
private theorem transfer_graph_bounds {Ω : Type*} [MeasurableSpace Ω]
    {ρ : Measure Ω} (z a b : Ω → ℝ) (Z A B X : ℝ)
    (hz : Integrable z ρ) (ha : Integrable a ρ)
    (ez : (∫ w, z w ∂ρ) = Z) (ea : (∫ w, a w ∂ρ) = A)
    (eb : (∫ w, b w ∂ρ) = B) (ex : (∫ w, z w + a w ∂ρ) = X)
    (gap L : ℝ) (hg : 0 ≤ gap)
    (hlow : gap * (∫ w, z w ∂ρ) ≤ ∫ w, b w ∂ρ)
    (hhigh : (∫ w, a w ∂ρ) ≤ L * (∫ w, b w ∂ρ)) :
    gap * Z ≤ B ∧ A ≤ L * B ∧ gap * X ≤ (1 + gap * L) * B := by
  have hsum : X = Z + A := by
    calc
      X = ∫ w, z w + a w ∂ρ := ex.symm
      _ = (∫ w, z w ∂ρ) + ∫ w, a w ∂ρ := integral_add hz ha
      _ = _ := congrArg₂ (· + ·) ez ea
  rw [ez, eb] at hlow
  rw [ea, eb] at hhigh
  refine ⟨hlow, hhigh, ?_⟩
  calc
    gap * X = gap * Z + gap * A := by rw [hsum, mul_add]
    _ ≤ B + gap * (L * B) := add_le_add hlow (mul_le_mul_of_nonneg_left hhigh hg)
    _ = (1 + gap * L) * B := by rw [add_mul, one_mul, mul_assoc]

theorem both_cut_graphs_supply_their_actual_signed_product_rows :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), ActualSourceFrameReads S → S.GeometryConditions →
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
  ∃ (c : ∀ side : Bool, NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion G side))
    (frame : ∀ (side : Bool) (p : nativeEndRegion G side),
      Fin 4 → TangentSpace (𝓡 4) p.val),
    (∀ side, ActualUncutEndRead S side (c side)) ∧
    (∀ side, SameSignedEndFrame S side (c side) (frame side)) ∧
    (∀ side,
      let q := fun w : ℝ × EndBase K side => (c side (endTimeCylinder K side w)).val;
      let ρ := AxialLength.prod (endBaseVolume K ν side);
      MeasurePreserving q ρ (μ.restrict (nativeEndRegion G side))) ∧
    (∀ side i, Continuous (fun p : nativeEndRegion G side =>
      (⟨p.val,frame side p i⟩ : TangentBundle (𝓡 4) P))) ∧
    (∀ side (p : nativeEndRegion G side) (i k : Fin 4),
      g.tensor p.val (frame side p i) (frame side p k) = if i = k then 1 else 0) ∧
    (∀ side (p : nativeEndRegion G side), 0 < ASDGeometry.orientationForm G p.val (frame side p)) ∧
    ∀ δ : X →L[ℝ] H₁,
      (∀ x : X, ∀ᵐ p ∂μ, ∀ i : Fin 4, δ x p i = -(∑ j : Fin 4, A x p (j,j,i))) →
    ∀ (body : M → ℝ) (ends : Bool → M → ℝ) (Cut : Fin 3 → X →L[ℝ] X),
      let χ : Fin 3 → M → ℝ := ![body, ends false, ends true];
      let χP := fun (i : Fin 3) (p : P) => χ i p.val;
      let dχ := fun (i : Fin 3) (p : P) (j : Fin 4) => mvfderiv (𝓡 4) (χP i) p (e p j);
      let angle := fun t : ℝ => (Real.pi / 2) * Real.smoothTransition (t - 2);
      (∀ side, tsupport (ends side) ⊆ actualFarAmbient disk side 2) →
      (∀ side (p : UnitS3 × Completion.PositiveTime),
        ends side (ASDGeometry.openEndMap (d := disk) side p) = Real.sin (angle p.2.val)) →
      (∀ (j : Fin 3) (β : Core) (x : X), x.val = graph β →
        ∃ βcut : Core, (∀ p : P, βcut.val p = χP j p • β.val p) ∧
          (Cut j x).val = graph βcut) →
      (∀ (j : Fin 3) (x : X), ∀ᵐ p ∂μ, χP j p = 0 →
        (∀ k : Fin 4, dχ j p k = 0) → Z (Cut j x) p = 0 ∧ A (Cut j x) p = 0) →
      ∀ (side : Bool) (β : Core) (x : X), x.val = graph β →
      let i : Fin 3 := if side then 2 else 1;
      let q := fun w : ℝ × EndBase K side => (c side (endTimeCylinder K side w)).val;
      let ρ := AxialLength.prod (endBaseVolume K ν side);
      let b := Cut i x;
      ∃ βcut : Core,
        (∀ p : P, βcut.val p = ends side p.val • β.val p) ∧
        b.val = graph βcut ∧
        (∀ᵐ p ∂μ, p ∉ nativeEndRegion G side → Z b p = 0 ∧ A b p = 0) ∧
        (∀ t : ℝ, 1 < t → t ≤ 2 → ∀ y : EndBase K side, βcut.val (q (t,y)) = 0) ∧
        (∀ t : ℝ, 1 < t → ∀ y : EndBase K side,
          βcut.val (q (t,y)) = Real.sin (angle t) • β.val (q (t,y))) ∧
        (∀ t : ℝ, 3 ≤ t → ∀ y : EndBase K side,
          βcut.val (q (t,y)) = β.val (q (t,y))) ∧
        let δstock := fun (p : P) (i : Fin 4) => -(∑ j : Fin 4, readOne βcut.val p (j,j,i));
        let z := fun w => ‖readZero βcut.val (q w)‖ ^ 2;
        let a := fun w => ‖readOne βcut.val (q w)‖ ^ 2;
        let b₀ := fun w => ∑ i : Fin 4, (δstock (q w) i) ^ 2;
        Integrable z ρ ∧ Integrable a ρ ∧ Integrable b₀ ρ ∧
        (∫ w, z w ∂ρ) = ‖Z b‖ ^ 2 ∧
        (∫ w, a w ∂ρ) = ‖A b‖ ^ 2 ∧
        (∫ w, b₀ w ∂ρ) = ‖δ b‖ ^ 2 ∧
        Integrable (fun w => z w + a w) ρ ∧
        (∫ w, z w + a w ∂ρ) = ‖b‖ ^ 2 ∧
        (∀ gap L : ℝ, 0 ≤ gap →
          gap * (∫ w, z w ∂ρ) ≤ (∫ w, b₀ w ∂ρ) →
          (∫ w, a w ∂ρ) ≤ L * (∫ w, b₀ w ∂ρ) →
          gap * ‖Z b‖ ^ 2 ≤ ‖δ b‖ ^ 2 ∧ ‖A b‖ ^ 2 ≤ L * ‖δ b‖ ^ 2 ∧
          gap * ‖b‖ ^ 2 ≤ (1 + gap * L) * ‖δ b‖ ^ 2) ∧
        let point := fun w : ℝ × EndBase K side => c side (endTimeCylinder K side w);
        let f := fun (i : Fin 3) t y =>
          βcut.val (point (t,y)).val ![frame side (point (t,y)) 0,frame side (point (t,y)) i.succ];
        let j := fun (i : Fin 3) t y =>
          jetAt ℝ g Dref (tensor βcut.val) 1 (point (t,y)).val
            ![frame side (point (t,y)) 0,frame side (point (t,y)) 0,
              frame side (point (t,y)) i.succ];
        let d := fun (k i : Fin 3) t y =>
          jetAt ℝ g Dref (tensor βcut.val) 1 (point (t,y)).val
            ![frame side (point (t,y)) k.succ,frame side (point (t,y)) 0,
              frame side (point (t,y)) i.succ];
        ∃ (P₀ P₁ : Fin 3 → Lp ℝ 2 ρ) (PY : Fin 3 → Fin 3 → Lp ℝ 2 ρ),
          (∀ i, ∀ᵐ w ∂ρ, P₀ i w = f i w.1 w.2) ∧
          (∀ i, ∀ᵐ w ∂ρ, P₁ i w = j i w.1 w.2) ∧
          (∀ k i, ∀ᵐ w ∂ρ, PY k i w = d k i w.1 w.2) ∧
          let strip := {w : ℝ × EndBase K side | 1 < w.1 ∧ w.1 ≤ 2};
          (∀ i, ∀ᵐ w ∂ρ.restrict strip, P₀ i w = 0) ∧
          (∀ i, (∫ w in strip, P₀ i w ^ 2 ∂ρ) = 0) ∧
          (∀ i, (∫ w in stripᶜ, P₀ i w ^ 2 ∂ρ) = ‖P₀ i‖ ^ 2) ∧
          (∀ (Q₀ Q₁ : Fin 3 → Lp ℝ 2 ρ) (QY : Fin 3 → Fin 3 → Lp ℝ 2 ρ),
            (∀ i, ∀ᵐ w ∂ρ, Q₀ i w = f i w.1 w.2) →
            (∀ i, ∀ᵐ w ∂ρ, Q₁ i w = j i w.1 w.2) →
            (∀ k i, ∀ᵐ w ∂ρ, QY k i w = d k i w.1 w.2) →
            Q₀ = P₀ ∧ Q₁ = P₁ ∧ QY = PY) ∧
          let F₀ := fun w : ℝ × EndBase K side => ∑ i, f i w.1 w.2 ^ 2;
          let F₁ := fun w : ℝ × EndBase K side => ∑ i, j i w.1 w.2 ^ 2;
          let FY := fun w : ℝ × EndBase K side =>
            ∑ ki : Fin 3 × Fin 3, d ki.1 ki.2 w.1 w.2 ^ 2;
          Integrable F₀ ρ ∧ Integrable F₁ ρ ∧ Integrable FY ρ ∧
          (∫ w, F₀ w ∂ρ) = (∑ i, ‖P₀ i‖ ^ 2) ∧
          (∫ w, F₁ w ∂ρ) = (∑ i, ‖P₁ i‖ ^ 2) ∧
          (∫ w, FY w ∂ρ) = (∑ ki : Fin 3 × Fin 3, ‖PY ki.1 ki.2‖ ^ 2) ∧
          Integrable (fun w => F₁ w + FY w) ρ ∧
          (∫ w, F₁ w + FY w ∂ρ) =
            (∑ i, ‖P₁ i‖ ^ 2) + (∑ ki : Fin 3 × Fin 3, ‖PY ki.1 ki.2‖ ^ 2) ∧
          ∀ s : Set (ℝ × EndBase K side), MeasurableSet s →
            (∫ w in s, F₀ w ∂ρ) = (∑ i, ∫ w in s, P₀ i w ^ 2 ∂ρ) ∧
            (∫ w in s, F₀ w ∂ρ) ≤ (∑ i, ‖P₀ i‖ ^ 2) ∧
            (∫ w in s, F₁ w ∂ρ) = (∑ i, ∫ w in s, P₁ i w ^ 2 ∂ρ) ∧
            (∫ w in s, FY w ∂ρ) =
              (∑ ki : Fin 3 × Fin 3, ∫ w in s, PY ki.1 ki.2 w ^ 2 ∂ρ) ∧
            (∫ w in s, F₁ w + FY w ∂ρ) =
              (∫ w in s, F₁ w ∂ρ) + (∫ w in s, FY w ∂ρ) ∧
            (∫ w in s, F₁ w + FY w ∂ρ) + (∫ w in sᶜ, F₁ w + FY w ∂ρ) =
              (∑ i, ‖P₁ i‖ ^ 2) + (∑ ki : Fin 3 × Fin 3, ‖PY ki.1 ki.2‖ ^ 2) ∧
            (∫ w in s, F₁ w + FY w ∂ρ) ≤
              (∑ i, ‖P₁ i‖ ^ 2) + (∑ ki : Fin 3 × Fin 3, ‖PY ki.1 ki.2‖ ^ 2) := by
  intro K disk ν omega S hF hG G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ F e Dref tensor hodge readZero readOne
    Core graph X A Z
  obtain ⟨c, frame, hactual, hframe, hmeasure, hcont, horth, hpos, hrows⟩ :=
    OriginalCommonSignedEndFramesReadTheEntireScalarCore.common_signed_end_frames_read_the_entire_scalar_core
      S hF hG
  refine ⟨c, frame, hactual, hframe, hmeasure, hcont, horth, hpos, ?_⟩
  intro δ hδ body ends Cut χ χP dχ angle hsupp hprofile hcore hlocal
    side β x hx i q ρ b
  have hq : MeasurePreserving q ρ (μ.restrict (nativeEndRegion G side)) :=
    hmeasure side
  have hsign : SameSignedEndFrame S side (c side) (frame side) :=
    hframe side
  obtain ⟨βcut, hfield, hgraph, hoff, hzero, hformula, hterminal, henergy⟩ :=
    OriginalScalarCutGraphHasItsUncutEnergiesAndInitialVanishing.scalar_cut_graph_has_its_uncut_energies_and_initial_vanishing
      S hG side (c side) (frame side) hsign hq δ hδ body ends Cut
      (hsupp side) (hprofile side) hcore hlocal β x hx
  refine ⟨βcut, hfield, hgraph, hoff, hzero, hformula, hterminal, ?_⟩
  intro δstock z a b₀
  obtain ⟨hz, ha, hb, ez, ea, eb, hsum, esum, _hgap⟩ := henergy
  refine ⟨hz, ha, hb, ez, ea, eb, hsum, esum, ?_, ?_⟩
  · exact transfer_graph_bounds (ρ := ρ) z a b₀
      (‖Z b‖ ^ 2) (‖A b‖ ^ 2) (‖δ b‖ ^ 2) (‖b‖ ^ 2) hz ha ez ea eb esum
  intro point f j d
  -- Only now select the product rows. The support witness and all chart
  -- lifts remain in the very same subtype element used in the graph equality.
  obtain ⟨P₀, P₁, PY, p0, p1, py, hall, hunique, hnorms⟩ := hrows side βcut
  refine ⟨P₀, P₁, PY, p0, p1, py, ?_⟩
  intro strip
  have hs : MeasurableSet strip := by
    change MeasurableSet {w : ℝ × EndBase K side | w.1 ∈ Ioc (1 : ℝ) 2}
    exact measurable_fst measurableSet_Ioc
  have hf (l : Fin 3) (w : ℝ × EndBase K side) (hw : w ∈ strip) :
      f l w.1 w.2 = 0 := by
    have hz' : βcut.val (point (w.1,w.2)).val = 0 :=
      hzero w.1 hw.1 hw.2 w.2
    change βcut.val (point (w.1,w.2)).val
      ![frame side (point (w.1,w.2)) 0,frame side (point (w.1,w.2)) l.succ] = 0
    rw [hz']
    rfl
  have hvalue (l : Fin 3) : ∀ᵐ w ∂ρ, P₀ l w = f l w.1 w.2 :=
    hall.mono fun _ hw => hw.1 l
  have hmass (l : Fin 3) :=
    strip_complement_mass strip hs (P₀ l) (fun w => f l w.1 w.2) (hvalue l) (hf l)
  exact ⟨fun l => (hmass l).1, fun l => (hmass l).2.1,
    fun l => (hmass l).2.2, hunique, hnorms⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), ActualSourceFrameReads S → S.GeometryConditions →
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
  ∃ (c : ∀ side : Bool, NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion G side))
    (frame : ∀ (side : Bool) (p : nativeEndRegion G side),
      Fin 4 → TangentSpace (𝓡 4) p.val),
    (∀ side, ActualUncutEndRead S side (c side)) ∧
    (∀ side, SameSignedEndFrame S side (c side) (frame side)) ∧
    (∀ side,
      let q := fun w : ℝ × EndBase K side => (c side (endTimeCylinder K side w)).val;
      let ρ := AxialLength.prod (endBaseVolume K ν side);
      MeasurePreserving q ρ (μ.restrict (nativeEndRegion G side))) ∧
    (∀ side i, Continuous (fun p : nativeEndRegion G side =>
      (⟨p.val,frame side p i⟩ : TangentBundle (𝓡 4) P))) ∧
    (∀ side (p : nativeEndRegion G side) (i k : Fin 4),
      g.tensor p.val (frame side p i) (frame side p k) = if i = k then 1 else 0) ∧
    (∀ side (p : nativeEndRegion G side), 0 < ASDGeometry.orientationForm G p.val (frame side p)) ∧
    ∀ δ : X →L[ℝ] H₁,
      (∀ x : X, ∀ᵐ p ∂μ, ∀ i : Fin 4, δ x p i = -(∑ j : Fin 4, A x p (j,j,i))) →
    ∀ (body : M → ℝ) (ends : Bool → M → ℝ) (Cut : Fin 3 → X →L[ℝ] X),
      let χ : Fin 3 → M → ℝ := ![body, ends false, ends true];
      let χP := fun (i : Fin 3) (p : P) => χ i p.val;
      let dχ := fun (i : Fin 3) (p : P) (j : Fin 4) => mvfderiv (𝓡 4) (χP i) p (e p j);
      let angle := fun t : ℝ => (Real.pi / 2) * Real.smoothTransition (t - 2);
      (∀ side, tsupport (ends side) ⊆ actualFarAmbient disk side 2) →
      (∀ side (p : UnitS3 × Completion.PositiveTime),
        ends side (ASDGeometry.openEndMap (d := disk) side p) = Real.sin (angle p.2.val)) →
      (∀ (j : Fin 3) (β : Core) (x : X), x.val = graph β →
        ∃ βcut : Core, (∀ p : P, βcut.val p = χP j p • β.val p) ∧
          (Cut j x).val = graph βcut) →
      (∀ (j : Fin 3) (x : X), ∀ᵐ p ∂μ, χP j p = 0 →
        (∀ k : Fin 4, dχ j p k = 0) → Z (Cut j x) p = 0 ∧ A (Cut j x) p = 0) →
      ∀ (side : Bool) (β : Core) (x : X), x.val = graph β →
      let i : Fin 3 := if side then 2 else 1;
      let q := fun w : ℝ × EndBase K side => (c side (endTimeCylinder K side w)).val;
      let ρ := AxialLength.prod (endBaseVolume K ν side);
      let b := Cut i x;
      ∃ βcut : Core,
        (∀ p : P, βcut.val p = ends side p.val • β.val p) ∧
        b.val = graph βcut ∧
        (∀ᵐ p ∂μ, p ∉ nativeEndRegion G side → Z b p = 0 ∧ A b p = 0) ∧
        (∀ t : ℝ, 1 < t → t ≤ 2 → ∀ y : EndBase K side, βcut.val (q (t,y)) = 0) ∧
        (∀ t : ℝ, 1 < t → ∀ y : EndBase K side,
          βcut.val (q (t,y)) = Real.sin (angle t) • β.val (q (t,y))) ∧
        (∀ t : ℝ, 3 ≤ t → ∀ y : EndBase K side,
          βcut.val (q (t,y)) = β.val (q (t,y))) ∧
        let δstock := fun (p : P) (i : Fin 4) => -(∑ j : Fin 4, readOne βcut.val p (j,j,i));
        let z := fun w => ‖readZero βcut.val (q w)‖ ^ 2;
        let a := fun w => ‖readOne βcut.val (q w)‖ ^ 2;
        let b₀ := fun w => ∑ i : Fin 4, (δstock (q w) i) ^ 2;
        Integrable z ρ ∧ Integrable a ρ ∧ Integrable b₀ ρ ∧
        (∫ w, z w ∂ρ) = ‖Z b‖ ^ 2 ∧
        (∫ w, a w ∂ρ) = ‖A b‖ ^ 2 ∧
        (∫ w, b₀ w ∂ρ) = ‖δ b‖ ^ 2 ∧
        Integrable (fun w => z w + a w) ρ ∧
        (∫ w, z w + a w ∂ρ) = ‖b‖ ^ 2 ∧
        (∀ gap L : ℝ, 0 ≤ gap →
          gap * (∫ w, z w ∂ρ) ≤ (∫ w, b₀ w ∂ρ) →
          (∫ w, a w ∂ρ) ≤ L * (∫ w, b₀ w ∂ρ) →
          gap * ‖Z b‖ ^ 2 ≤ ‖δ b‖ ^ 2 ∧ ‖A b‖ ^ 2 ≤ L * ‖δ b‖ ^ 2 ∧
          gap * ‖b‖ ^ 2 ≤ (1 + gap * L) * ‖δ b‖ ^ 2) ∧
        let point := fun w : ℝ × EndBase K side => c side (endTimeCylinder K side w);
        let f := fun (i : Fin 3) t y =>
          βcut.val (point (t,y)).val ![frame side (point (t,y)) 0,frame side (point (t,y)) i.succ];
        let j := fun (i : Fin 3) t y =>
          jetAt ℝ g Dref (tensor βcut.val) 1 (point (t,y)).val
            ![frame side (point (t,y)) 0,frame side (point (t,y)) 0,
              frame side (point (t,y)) i.succ];
        let d := fun (k i : Fin 3) t y =>
          jetAt ℝ g Dref (tensor βcut.val) 1 (point (t,y)).val
            ![frame side (point (t,y)) k.succ,frame side (point (t,y)) 0,
              frame side (point (t,y)) i.succ];
        ∃ (P₀ P₁ : Fin 3 → Lp ℝ 2 ρ) (PY : Fin 3 → Fin 3 → Lp ℝ 2 ρ),
          (∀ i, ∀ᵐ w ∂ρ, P₀ i w = f i w.1 w.2) ∧
          (∀ i, ∀ᵐ w ∂ρ, P₁ i w = j i w.1 w.2) ∧
          (∀ k i, ∀ᵐ w ∂ρ, PY k i w = d k i w.1 w.2) ∧
          let strip := {w : ℝ × EndBase K side | 1 < w.1 ∧ w.1 ≤ 2};
          (∀ i, ∀ᵐ w ∂ρ.restrict strip, P₀ i w = 0) ∧
          (∀ i, (∫ w in strip, P₀ i w ^ 2 ∂ρ) = 0) ∧
          (∀ i, (∫ w in stripᶜ, P₀ i w ^ 2 ∂ρ) = ‖P₀ i‖ ^ 2) ∧
          (∀ (Q₀ Q₁ : Fin 3 → Lp ℝ 2 ρ) (QY : Fin 3 → Fin 3 → Lp ℝ 2 ρ),
            (∀ i, ∀ᵐ w ∂ρ, Q₀ i w = f i w.1 w.2) →
            (∀ i, ∀ᵐ w ∂ρ, Q₁ i w = j i w.1 w.2) →
            (∀ k i, ∀ᵐ w ∂ρ, QY k i w = d k i w.1 w.2) →
            Q₀ = P₀ ∧ Q₁ = P₁ ∧ QY = PY) ∧
          let F₀ := fun w : ℝ × EndBase K side => ∑ i, f i w.1 w.2 ^ 2;
          let F₁ := fun w : ℝ × EndBase K side => ∑ i, j i w.1 w.2 ^ 2;
          let FY := fun w : ℝ × EndBase K side =>
            ∑ ki : Fin 3 × Fin 3, d ki.1 ki.2 w.1 w.2 ^ 2;
          Integrable F₀ ρ ∧ Integrable F₁ ρ ∧ Integrable FY ρ ∧
          (∫ w, F₀ w ∂ρ) = (∑ i, ‖P₀ i‖ ^ 2) ∧
          (∫ w, F₁ w ∂ρ) = (∑ i, ‖P₁ i‖ ^ 2) ∧
          (∫ w, FY w ∂ρ) = (∑ ki : Fin 3 × Fin 3, ‖PY ki.1 ki.2‖ ^ 2) ∧
          Integrable (fun w => F₁ w + FY w) ρ ∧
          (∫ w, F₁ w + FY w ∂ρ) =
            (∑ i, ‖P₁ i‖ ^ 2) + (∑ ki : Fin 3 × Fin 3, ‖PY ki.1 ki.2‖ ^ 2) ∧
          ∀ s : Set (ℝ × EndBase K side), MeasurableSet s →
            (∫ w in s, F₀ w ∂ρ) = (∑ i, ∫ w in s, P₀ i w ^ 2 ∂ρ) ∧
            (∫ w in s, F₀ w ∂ρ) ≤ (∑ i, ‖P₀ i‖ ^ 2) ∧
            (∫ w in s, F₁ w ∂ρ) = (∑ i, ∫ w in s, P₁ i w ^ 2 ∂ρ) ∧
            (∫ w in s, FY w ∂ρ) =
              (∑ ki : Fin 3 × Fin 3, ∫ w in s, PY ki.1 ki.2 w ^ 2 ∂ρ) ∧
            (∫ w in s, F₁ w + FY w ∂ρ) =
              (∫ w in s, F₁ w ∂ρ) + (∫ w in s, FY w ∂ρ) ∧
            (∫ w in s, F₁ w + FY w ∂ρ) + (∫ w in sᶜ, F₁ w + FY w ∂ρ) =
              (∑ i, ‖P₁ i‖ ^ 2) + (∑ ki : Fin 3 × Fin 3, ‖PY ki.1 ki.2‖ ^ 2) ∧
            (∫ w in s, F₁ w + FY w ∂ρ) ≤
              (∑ i, ‖P₁ i‖ ^ 2) + (∑ ki : Fin 3 × Fin 3, ‖PY ki.1 ki.2‖ ^ 2) := both_cut_graphs_supply_their_actual_signed_product_rows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalBothCutGraphsSupplyTheirActualSignedProductRows
