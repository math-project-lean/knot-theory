import KnotHolonomy.ProofExecution20261113.OriginalScalarGraphEnergiesOnOneActualUncutEnd
import KnotHolonomy.Dots.Development.FlatCorrespondence.BundleConnection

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
set_option maxHeartbeats 32000000

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarCutGraphHasItsUncutEnergiesAndInitialVanishing

universe u

/-- The closed support condition gives a zero germ on the complement
of the uncut end, including points on its inner boundary. -/
private theorem zero_germ_off_native_end
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (side : Bool)
    (χ : Completion.Ambient disk → ℝ)
    (hsupp : tsupport χ ⊆ actualFarAmbient disk side 2)
    (p : ASDGeometry.Complement G)
    (hp : p ∉ nativeEndRegion G side) :
    (fun r : ASDGeometry.Complement G => χ r.val) =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
  have hfar : p.val ∉ actualFarAmbient disk side 2 := by
    intro h
    obtain ⟨z, hz, hzval⟩ :=
      (actualFarAmbient_iff_end_coordinates disk side 2 (by norm_num) p.val).mp h
    have ht : 1 < z.2.val := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) hz
    exact hp ⟨z, ht, hzval⟩
  have hout : p.val ∉ tsupport χ := fun h => hfar (hsupp h)
  have hzero : χ =ᶠ[𝓝 p.val] 0 := notMem_tsupport_iff_eventuallyEq.mp hout
  have hval : Tendsto (fun r : ASDGeometry.Complement G => r.val) (𝓝 p) (𝓝 p.val) :=
    continuous_subtype_val.continuousAt
  exact hzero.comp_tendsto hval

/-- Derivative vanishing is read in the same complement tangent bundle
and the same metric frame as the graph cutoff rule. -/
private theorem cutoff_rows_off_native_end
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (side : Bool)
    (χ : Completion.Ambient disk → ℝ)
    (hsupp : tsupport χ ⊆ actualFarAmbient disk side 2) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let f := fun p : P => χ p.val
    let e := CovariantSobolev.metricFrame S.metricData.metric
    ∀ p : P, p ∉ nativeEndRegion G side →
      f p = 0 ∧ ∀ j : Fin 4, mvfderiv (𝓡 4) f p (e p j) = 0 := by
  intro G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro f e p hp
  have hgerm : f =ᶠ[𝓝 p] fun _ => (0 : ℝ) :=
    zero_germ_off_native_end G side χ hsupp p hp
  have hderiv : mvfderiv (𝓡 4) f p = 0 := by
    rw [KnotHolonomy.Dots.Development.FlatCorrespondence.mvfderiv_eq_of_eventuallyEq
      (𝓡 4) hgerm, mvfderiv_const]
  refine ⟨hgerm.self_of_nhds, ?_⟩
  intro j
  simp only [hderiv, zero_apply]

/-- On strictly positive retained times the fallback branch of the
total real-time parametrization is never used. -/
private theorem actual_time_profile
    {K : Representative} {disk : ImmersedDisk K}
    (side : Bool) (χ : Completion.Ambient disk → ℝ)
    (hprofile : ∀ p : UnitS3 × Completion.PositiveTime,
      χ (ASDGeometry.openEndMap (d := disk) side p) =
        Real.sin ((Real.pi / 2) * Real.smoothTransition (p.2.val - 2)))
    (t : ℝ) (ht : 1 < t) (y : EndBase K side) :
    χ (canonicalEndPoint (disk := disk) side (endTimeCylinder K side (t,y))) =
      Real.sin ((Real.pi / 2) * Real.smoothTransition (t - 2)) := by
  let w := endTimeCylinder K side (t,y)
  have hw : w.2.val = t := by
    simp only [w, endTimeCylinder, dite_eq_left ht]
  let p : UnitS3 × Completion.PositiveTime :=
    (w.1.val, ⟨w.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) w.2.property⟩)
  calc
    χ (canonicalEndPoint (disk := disk) side w) =
        Real.sin ((Real.pi / 2) * Real.smoothTransition (p.2.val - 2)) :=
      hprofile p
    _ = Real.sin ((Real.pi / 2) * Real.smoothTransition (t - 2)) := by
      have hp : p.2.val = t := hw
      rw [hp]

/-- This formulation is pointwise, including the time-two slice. It
does not require the product measure to detect individual slices. -/
private theorem cutoff_initial_strip
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (side : Bool)
    (q : ℝ × EndBase K side → ASDGeometry.Complement G)
    (hcanonical : ∀ w,
      (q w).val = canonicalEndPoint (disk := disk) side (endTimeCylinder K side w))
    (χ : Completion.Ambient disk → ℝ)
    (hprofile : ∀ p : UnitS3 × Completion.PositiveTime,
      χ (ASDGeometry.openEndMap (d := disk) side p) =
        Real.sin ((Real.pi / 2) * Real.smoothTransition (p.2.val - 2))) :
    ∀ t : ℝ, 1 < t → t ≤ 2 → ∀ y : EndBase K side, χ (q (t,y)).val = 0 := by
  intro t ht htwo y
  have hnonpos : t - 2 ≤ 0 := sub_nonpos.mpr htwo
  have htransition : Real.smoothTransition (t - 2) = 0 :=
    Real.smoothTransition.zero_of_nonpos hnonpos
  calc
    χ (q (t,y)).val =
        χ (canonicalEndPoint (disk := disk) side (endTimeCylinder K side (t,y))) :=
      congrArg χ (hcanonical (t,y))
    _ = Real.sin ((Real.pi / 2) * Real.smoothTransition (t - 2)) :=
      actual_time_profile side χ hprofile t ht y
    _ = 0 := by rw [htransition, mul_zero, Real.sin_zero]

theorem scalar_cut_graph_has_its_uncut_energies_and_initial_vanishing :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    ∀ (side : Bool) (c : NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion S.completion side)),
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
  let q := fun w : ℝ × EndBase K side => (c (endTimeCylinder K side w)).val;
  let ρ := AxialLength.prod (endBaseVolume K ν side);
  ∀ (frame : ∀ p : nativeEndRegion G side, Fin 4 → TangentSpace (𝓡 4) p.val),
    SameSignedEndFrame S side c frame →
    MeasurePreserving q ρ (μ.restrict (nativeEndRegion G side)) →
    ∀ δ : X →L[ℝ] H₁,
      (∀ x : X, ∀ᵐ p ∂μ, ∀ i : Fin 4, δ x p i = -(∑ j : Fin 4, A x p (j,j,i))) →
    ∀ (body : M → ℝ) (ends : Bool → M → ℝ) (Cut : Fin 3 → X →L[ℝ] X),
      let χ : Fin 3 → M → ℝ := ![body, ends false, ends true];
      let χP := fun (i : Fin 3) (p : P) => χ i p.val;
      let dχ := fun (i : Fin 3) (p : P) (j : Fin 4) => mvfderiv (𝓡 4) (χP i) p (e p j);
      let angle := fun t : ℝ => (Real.pi / 2) * Real.smoothTransition (t - 2);
      let i : Fin 3 := if side then 2 else 1;
      tsupport (ends side) ⊆ actualFarAmbient disk side 2 →
      (∀ p : UnitS3 × Completion.PositiveTime,
        ends side (ASDGeometry.openEndMap (d := disk) side p) = Real.sin (angle p.2.val)) →
      (∀ (j : Fin 3) (β : Core) (x : X), x.val = graph β →
        ∃ βcut : Core, (∀ p : P, βcut.val p = χP j p • β.val p) ∧
          (Cut j x).val = graph βcut) →
      (∀ (j : Fin 3) (x : X), ∀ᵐ p ∂μ, χP j p = 0 →
        (∀ k : Fin 4, dχ j p k = 0) → Z (Cut j x) p = 0 ∧ A (Cut j x) p = 0) →
      ∀ (β : Core) (x : X), x.val = graph β →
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
        ∀ gap L : ℝ,
          Integrable (fun w => b₀ w - gap * z w) ρ ∧
          Integrable (fun w => L * b₀ w - a w) ρ ∧
          ((0 ≤ ∫ w, b₀ w - gap * z w ∂ρ) ↔ gap * ‖Z b‖ ^ 2 ≤ ‖δ b‖ ^ 2) ∧
          ((0 ≤ ∫ w, L * b₀ w - a w ∂ρ) ↔ ‖A b‖ ^ 2 ≤ L * ‖δ b‖ ^ 2) := by
  intro K disk ν omega S hG side c G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ F e Dref tensor hodge readZero readOne
    Core graph X A Z q ρ frame hFrame hq δ hδ body ends Cut χ χP dχ angle i
    hsupp hprofile hcore hlocal β x hx b
  have hselect : χ i = ends side := by
    change (![body, ends false, ends true] : Fin 3 → M → ℝ)
      (if side then 2 else 1) = ends side
    cases side <;> rfl
  have hside : χP i = (fun p : P => ends side p.val) := by
    funext p
    exact congrFun hselect p.val

  -- Pass the same graph element to the cutoff rule and to the rule
  -- asserting vanishing whenever the value and all four derivatives vanish.
  obtain ⟨βcut, hcut, hb⟩ := hcore i β x hx
  have hgraph : b.val = graph βcut := hb
  have hfield (p : P) : βcut.val p = ends side p.val • β.val p := by
    calc
      βcut.val p = χP i p • β.val p := hcut p
      _ = ends side p.val • β.val p := by rw [hside]

  have hsideRows (p : P) (hp : p ∉ nativeEndRegion G side) :
      χP i p = 0 ∧ ∀ k : Fin 4, dχ i p k = 0 := by
    have hrows := cutoff_rows_off_native_end S side (ends side) hsupp p hp
    have hvalue : χP i p = 0 :=
      (congrFun hside p).trans hrows.1
    refine ⟨hvalue, ?_⟩
    intro k
    change mvfderiv (𝓡 4) (χP i) p (e p k) = 0
    rw [hside]
    exact hrows.2 k

  have hoff :
      ∀ᵐ p ∂μ, p ∉ nativeEndRegion G side → Z b p = 0 ∧ A b p = 0 := by
    filter_upwards [hlocal i x] with p hp
    intro hout
    obtain ⟨hv, hd⟩ := hsideRows p hout
    exact hp hv hd

  obtain ⟨hcanonical, henergy⟩ :=
    OriginalScalarGraphEnergiesOnOneActualUncutEnd.scalar_graph_energies_on_one_actual_uncut_end
      S hG side c frame hFrame hq δ hδ βcut b hgraph hoff
  have hstrip : ∀ t : ℝ, 1 < t → t ≤ 2 → ∀ y : EndBase K side,
      ends side (q (t,y)).val = 0 :=
    cutoff_initial_strip G side q hcanonical (ends side) hprofile
  have hzero : ∀ t : ℝ, 1 < t → t ≤ 2 → ∀ y : EndBase K side,
      βcut.val (q (t,y)) = 0 := by
    intro t ht htwo y
    calc
      βcut.val (q (t,y)) =
          ends side (q (t,y)).val • β.val (q (t,y)) :=
        hfield (q (t,y))
      _ = 0 := by rw [hstrip t ht htwo y, zero_smul]
  -- The same representative recovers the original input on the entire
  -- terminal half-cylinder, with the exact transition on the intervening strip.
  have hformula : ∀ t : ℝ, 1 < t → ∀ y : EndBase K side,
      βcut.val (q (t,y)) = Real.sin (angle t) • β.val (q (t,y)) := by
    intro t ht y
    have hvalue : ends side (q (t,y)).val = Real.sin (angle t) := by
      rw [hcanonical (t,y)]
      exact actual_time_profile side (ends side) hprofile t ht y
    calc
      βcut.val (q (t,y)) =
          ends side (q (t,y)).val • β.val (q (t,y)) := hfield (q (t,y))
      _ = Real.sin (angle t) • β.val (q (t,y)) := by rw [hvalue]
  have hterminal : ∀ t : ℝ, 3 ≤ t → ∀ y : EndBase K side,
      βcut.val (q (t,y)) = β.val (q (t,y)) := by
    intro t ht y
    have htime : 1 < t := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) ht
    have hstep : Real.smoothTransition (t - 2) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    have hangle : angle t = Real.pi / 2 := by
      change (Real.pi / 2) * Real.smoothTransition (t - 2) = Real.pi / 2
      rw [hstep, mul_one]
    rw [hformula t htime y, hangle, Real.sin_pi_div_two, one_smul]
  exact ⟨βcut, hfield, hgraph, hoff, hzero, hformula, hterminal, henergy⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    ∀ (side : Bool) (c : NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion S.completion side)),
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
  let q := fun w : ℝ × EndBase K side => (c (endTimeCylinder K side w)).val;
  let ρ := AxialLength.prod (endBaseVolume K ν side);
  ∀ (frame : ∀ p : nativeEndRegion G side, Fin 4 → TangentSpace (𝓡 4) p.val),
    SameSignedEndFrame S side c frame →
    MeasurePreserving q ρ (μ.restrict (nativeEndRegion G side)) →
    ∀ δ : X →L[ℝ] H₁,
      (∀ x : X, ∀ᵐ p ∂μ, ∀ i : Fin 4, δ x p i = -(∑ j : Fin 4, A x p (j,j,i))) →
    ∀ (body : M → ℝ) (ends : Bool → M → ℝ) (Cut : Fin 3 → X →L[ℝ] X),
      let χ : Fin 3 → M → ℝ := ![body, ends false, ends true];
      let χP := fun (i : Fin 3) (p : P) => χ i p.val;
      let dχ := fun (i : Fin 3) (p : P) (j : Fin 4) => mvfderiv (𝓡 4) (χP i) p (e p j);
      let angle := fun t : ℝ => (Real.pi / 2) * Real.smoothTransition (t - 2);
      let i : Fin 3 := if side then 2 else 1;
      tsupport (ends side) ⊆ actualFarAmbient disk side 2 →
      (∀ p : UnitS3 × Completion.PositiveTime,
        ends side (ASDGeometry.openEndMap (d := disk) side p) = Real.sin (angle p.2.val)) →
      (∀ (j : Fin 3) (β : Core) (x : X), x.val = graph β →
        ∃ βcut : Core, (∀ p : P, βcut.val p = χP j p • β.val p) ∧
          (Cut j x).val = graph βcut) →
      (∀ (j : Fin 3) (x : X), ∀ᵐ p ∂μ, χP j p = 0 →
        (∀ k : Fin 4, dχ j p k = 0) → Z (Cut j x) p = 0 ∧ A (Cut j x) p = 0) →
      ∀ (β : Core) (x : X), x.val = graph β →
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
        ∀ gap L : ℝ,
          Integrable (fun w => b₀ w - gap * z w) ρ ∧
          Integrable (fun w => L * b₀ w - a w) ρ ∧
          ((0 ≤ ∫ w, b₀ w - gap * z w ∂ρ) ↔ gap * ‖Z b‖ ^ 2 ≤ ‖δ b‖ ^ 2) ∧
          ((0 ≤ ∫ w, L * b₀ w - a w ∂ρ) ↔ ‖A b‖ ^ 2 ≤ L * ‖δ b‖ ^ 2) := scalar_cut_graph_has_its_uncut_energies_and_initial_vanishing.{u}

end KnotHolonomy.ProofExecution20261113.OriginalScalarCutGraphHasItsUncutEnergiesAndInitialVanishing
