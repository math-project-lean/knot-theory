import Mathlib.Tactic.FinCases
import KnotHolonomy.ProofExecution20261113.OriginalTheSignedProductEndControlsBothPhysicalGraphEnergies
import KnotHolonomy.ProofExecution20261113.OriginalBothCutGraphsSupplyTheirActualSignedProductRows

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

open OriginalTheSignedProductEndControlsBothPhysicalGraphEnergies
open OriginalBothCutGraphsSupplyTheirActualSignedProductRows

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTwoActualEndCutsSupplyTheScalarCoreGapAndJetBounds

universe u

/-- Pass the end estimate to a concrete graph value. All geometry,
compactness, and equivariance data come from the same cut core element.
The three equalities for the physical energies are used separately,
without identifying the stock frame with the end frame. -/
private theorem physical_core_estimate :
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
  ∀ (side : Bool) (c : NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion G side))
    (frame : ∀ p : nativeEndRegion G side, Fin 4 → TangentSpace (𝓡 4) p.val),
    ∀ gap L₀ : ℝ,
    (∀ β : F, CovariantSobolev.SmoothTensor ℝ (tensor β) →
      (∀ q, ASDGeometry.hodgeAt G g q (β q) = β q) →
      (∃ Q : Set (Completion.Ambient disk), IsCompact Q ∧ ∀ q : P, q.val ∉ Q → β q = 0) →
      (∀ s : Completion.Surface disk,
        let chart := (S.atlas.charts s).chart
        let U := ASDGeometry.uniformizingSource S.completion ν chart
        ∃ lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
          ContDiffOn ℝ ∞ lift U ∧
          (∀ z : ASDAdjoint.OffAxisSource ν chart, ∀ v : Fin 2 → Model 4,
            lift z.val v = β (ASDAdjoint.coverPoint ν chart z)
              (fun i => ASDAdjoint.coverTangent ν chart z (v i))) ∧
          ∀ (k : ℤ) (z : Model 4), z ∈ U → ∀ v : Fin 2 → Model 4,
            lift (ASDAdjoint.deckCoordinates ν k z)
              (fun j => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z (v j)) = lift z v) →
      let μ := endBaseVolume K ν side
      let m := AxialLength.prod μ
      let p := fun w : ℝ × EndBase K side => c (endTimeCylinder K side w)
      let q := fun w => (p w).val
      let f := fun (i : Fin 3) t y =>
        β (q (t,y)) ![frame (p (t,y)) 0,frame (p (t,y)) i.succ]
      let L := fun w => CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 (q w)
      let j := fun (i : Fin 3) t y =>
        L (t,y) ![frame (p (t,y)) 0,frame (p (t,y)) 0,frame (p (t,y)) i.succ]
      let d := fun (k i : Fin 3) t y =>
        L (t,y) ![frame (p (t,y)) k.succ,frame (p (t,y)) 0,frame (p (t,y)) i.succ]
      (∀ t : ℝ, 1 < t → t ≤ 2 → ∀ y, β (q (t,y)) = 0) →
      let δstock := fun w (i : Fin 4) =>
        -(∑ k : Fin 4, L w ![e (q w) k,e (q w) k,e (q w) i])
      let z := fun w => ‖readZero β (q w)‖ ^ 2
      let a := fun w => ‖readOne β (q w)‖ ^ 2
      let b := fun w => ∑ i : Fin 4, (δstock w i) ^ 2
      ∀ (P₀ P₁ : Fin 3 → Lp ℝ 2 m)
        (PY : Fin 3 → Fin 3 → Lp ℝ 2 m),
        (∀ i, ∀ᵐ w ∂m, P₀ i w = f i w.1 w.2) →
        (∀ i, ∀ᵐ w ∂m, P₁ i w = j i w.1 w.2) →
        (∀ k i, ∀ᵐ w ∂m, PY k i w = d k i w.1 w.2) →
        Integrable z m → Integrable a m → Integrable b m →
        let Z := ∫ w, z w ∂m
        let A := ∫ w, a w ∂m
        let B := ∫ w, b w ∂m
        gap * Z ≤ B ∧
        A ≤ L₀ * B ∧
        2 * Z + A ≤ L₀ * B ∧
        Z + A ≤ L₀ * B ∧
        (∫ w, z w + a w ∂m) ≤ L₀ * B ∧
        (∫ w, 2 * z w + a w ∂m) ≤ L₀ * B ∧
        Real.sqrt (Z + A) ≤ Real.sqrt L₀ * Real.sqrt B ∧
        (B = 0 → Z = 0 ∧ A = 0) ∧
        Z = 2 * (∑ i, ‖P₀ i‖ ^ 2) ∧
        A = 4 * ((∑ i, ‖P₁ i‖ ^ 2) + ∑ ij : Fin 3 × Fin 3, ‖PY ij.1 ij.2‖ ^ 2) ∧
        4 * ((∑ i, ‖P₀ i‖ ^ 2) + (∑ i, ‖P₁ i‖ ^ 2) +
          ∑ ij : Fin 3 × Fin 3, ‖PY ij.1 ij.2‖ ^ 2) ≤ L₀ * B ∧
        (B = 0 → (∀ i, P₀ i = 0) ∧ (∀ i, P₁ i = 0) ∧ (∀ k i, PY k i = 0))) →
    ∀ (δ : X →L[ℝ] H₁) (b : X) (βcut : Core),
      let q := fun w : ℝ × EndBase K side => (c (endTimeCylinder K side w)).val;
      let ρ := AxialLength.prod (endBaseVolume K ν side);
      (∀ t : ℝ, 1 < t → t ≤ 2 → ∀ y : EndBase K side, βcut.val (q (t,y)) = 0) →
        let δstock := fun (p : P) (i : Fin 4) => -(∑ j : Fin 4, readOne βcut.val p (j,j,i));
        let z := fun w => ‖readZero βcut.val (q w)‖ ^ 2;
        let a := fun w => ‖readOne βcut.val (q w)‖ ^ 2;
        let b₀ := fun w => ∑ i : Fin 4, (δstock (q w) i) ^ 2;
        Integrable z ρ → Integrable a ρ → Integrable b₀ ρ →
        (∫ w, z w ∂ρ) = ‖Z b‖ ^ 2 →
        (∫ w, a w ∂ρ) = ‖A b‖ ^ 2 →
        (∫ w, b₀ w ∂ρ) = ‖δ b‖ ^ 2 →
        Integrable (fun w => z w + a w) ρ →
        (∫ w, z w + a w ∂ρ) = ‖b‖ ^ 2 →
        let point := fun w : ℝ × EndBase K side => c (endTimeCylinder K side w);
        let f := fun (i : Fin 3) t y =>
          βcut.val (point (t,y)).val ![frame (point (t,y)) 0,frame (point (t,y)) i.succ];
        let j := fun (i : Fin 3) t y =>
          jetAt ℝ g Dref (tensor βcut.val) 1 (point (t,y)).val
            ![frame (point (t,y)) 0,frame (point (t,y)) 0,
              frame (point (t,y)) i.succ];
        let d := fun (k i : Fin 3) t y =>
          jetAt ℝ g Dref (tensor βcut.val) 1 (point (t,y)).val
            ![frame (point (t,y)) k.succ,frame (point (t,y)) 0,
              frame (point (t,y)) i.succ];
        ∀ (P₀ P₁ : Fin 3 → Lp ℝ 2 ρ) (PY : Fin 3 → Fin 3 → Lp ℝ 2 ρ),
          (∀ i, ∀ᵐ w ∂ρ, P₀ i w = f i w.1 w.2) →
          (∀ i, ∀ᵐ w ∂ρ, P₁ i w = j i w.1 w.2) →
          (∀ k i, ∀ᵐ w ∂ρ, PY k i w = d k i w.1 w.2) →
          gap * ‖Z b‖ ^ 2 ≤ ‖δ b‖ ^ 2 ∧
          ‖A b‖ ^ 2 ≤ L₀ * ‖δ b‖ ^ 2 ∧
          2 * ‖Z b‖ ^ 2 + ‖A b‖ ^ 2 ≤ L₀ * ‖δ b‖ ^ 2 ∧
          ‖b‖ ^ 2 ≤ L₀ * ‖δ b‖ ^ 2 ∧
          (δ b = 0 → b = 0 ∧ (∀ i, P₀ i = 0) ∧
            (∀ i, P₁ i = 0) ∧ (∀ k i, PY k i = 0)) := by
  intro K disk ν omega S G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ F e Dref tensor hodge readZero readOne
    Core graph X A Z side c frame gap L₀ hphysical
    δ b βcut q ρ hzero δstock z a b₀ hz ha hb hZ hA hB _hpair hnorm
    point f j d P₀ P₁ PY hf hj hd
  have hself : ∀ p : P, ASDGeometry.hodgeAt G g p (βcut.val p) = βcut.val p :=
    βcut.property.1
  have hsmooth : SmoothTensor ℝ (tensor βcut.val) := βcut.property.2.1
  have hsupp : ∃ Q : Set M, IsCompact Q ∧ ∀ p : P, p.val ∉ Q → βcut.val p = 0 :=
    βcut.property.2.2.1
  have hlift := βcut.property.2.2.2.1
  -- In the stock coordinates the contracted jet is the diagonal
  -- trace of the first graph read, including its minus sign.
  have _hstock (w : ℝ × EndBase K side) (i : Fin 4) :
      δstock (q w) i =
        -(∑ k : Fin 4, jetAt ℝ g Dref (tensor βcut.val) 1 (q w)
          ![e (q w) k,e (q w) k,e (q w) i]) := by
    rfl
  let residual := fun w : ℝ × EndBase K side => ∑ i : Fin 4,
    (-(∑ k : Fin 4, jetAt ℝ g Dref (tensor βcut.val) 1 (q w)
      ![e (q w) k,e (q w) k,e (q w) i])) ^ 2
  have heq : b₀ = residual := by
    funext w
    dsimp only [b₀,residual]
  have hr : Integrable residual ρ := by
    rw [← heq]
    exact hb
  have hres : (∫ w, residual w ∂ρ) = ‖δ b‖ ^ 2 := by
    rw [← heq]
    exact hB
  obtain ⟨hvalue,hderiv,hweighted,_hsum,hfull,_hscaled,_hsqrt,
    _hvanish,_hzeroth,_hfirst,_hrows,hvanishRows⟩ :=
    hphysical βcut.val hsmooth hself hsupp hlift hzero
      P₀ P₁ PY hf hj hd hz ha hr
  have hv : gap * ‖Z b‖ ^ 2 ≤ ‖δ b‖ ^ 2 := by
    rw [← hZ,← hres]
    exact hvalue
  have hj' : ‖A b‖ ^ 2 ≤ L₀ * ‖δ b‖ ^ 2 := by
    rw [← hA,← hres]
    exact hderiv
  have hw : 2 * ‖Z b‖ ^ 2 + ‖A b‖ ^ 2 ≤ L₀ * ‖δ b‖ ^ 2 := by
    rw [← hZ,← hA,← hres]
    exact hweighted
  have htotal : ‖b‖ ^ 2 ≤ L₀ * ‖δ b‖ ^ 2 := by
    rw [← hnorm,← hres]
    exact hfull
  refine ⟨hv,hj',hw,htotal,?_⟩
  intro hδ
  have hr₀ : (∫ w, residual w ∂ρ) = 0 := by
    simp only [hres,hδ,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  have hb₀ : ‖b‖ ^ 2 ≤ 0 := by
    simpa only [hδ,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] using htotal
  exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hb₀ (sq_nonneg _))),
    hvanishRows hr₀⟩

/-- The zeroth cutoff belongs to the compact body. The two remaining
indices have different signed ends and can use different constants. -/
private theorem nonzero_cut_of_side (P : Fin 3 → Prop)
    (h : ∀ side : Bool, P (if side then 2 else 1)) :
    ∀ i : Fin 3, i ≠ 0 → P i := by
  intro i hi
  fin_cases i
  · exact (hi rfl).elim
  · exact h false
  · exact h true

/-- The premise needed on the dense graph core for the two end
cutoffs. The chart and frame are shared by all samples, and the
constants are selected before the input to the cutoff. -/
theorem the_two_actual_end_cuts_supply_the_scalar_core_gap_and_jet_bounds :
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
      ∀ i : Fin 3, i ≠ 0 → ∃ gap L : ℝ, 0 < gap ∧ 0 < L ∧
        ∀ (β : Core) (a : X), a.val = graph β →
          gap * ‖Z (Cut i a)‖ ^ 2 ≤ ‖δ (Cut i a)‖ ^ 2 ∧
          ‖A (Cut i a)‖ ^ 2 ≤ L * ‖δ (Cut i a)‖ ^ 2 := by
  intro K disk ν omega S hF hG G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ F e Dref tensor hodge readZero readOne
    Core graph X A Z δ hδ body ends Cut χ χP dχ angle hsupp hprofile hcore hlocal
  obtain ⟨c,frame,_hread,hframe,_hmeasure,_hcontinuous,_horthogonal,
    _hpositive,hcuts⟩ :=
    both_cut_graphs_supply_their_actual_signed_product_rows S hF hG
  have hdata := hcuts δ hδ body ends Cut hsupp hprofile hcore hlocal
  let estimate := fun i : Fin 3 =>
    ∃ gap L : ℝ, 0 < gap ∧ 0 < L ∧
      ∀ (β : Core) (a : X), a.val = graph β →
        gap * ‖Z (Cut i a)‖ ^ 2 ≤ ‖δ (Cut i a)‖ ^ 2 ∧
        ‖A (Cut i a)‖ ^ 2 ≤ L * ‖δ (Cut i a)‖ ^ 2
  apply nonzero_cut_of_side estimate
  intro side
  let i : Fin 3 := if side then 2 else 1
  obtain ⟨gap,L,hgap,hL,hphysical⟩ :=
    the_signed_product_end_controls_both_physical_graph_energies S hG side
  have hside := physical_core_estimate S side (c side) (frame side) gap L
    (hphysical (c side) (frame side) (hframe side))
  refine ⟨gap,L,hgap,hL,?_⟩
  intro β a ha
  obtain ⟨βcut,_hformula,_hgraph,_hoff,hzero,_htransition,_htail,
    hz,hj,hb,hZ,hA,hB,hpair,hnorm,_htransfer,
    P₀,P₁,PY,hf,hjRow,hd,_hrowIntegrals⟩ :=
    hdata side β a ha
  have hresult := hside δ (Cut i a) βcut hzero hz hj hb hZ hA hB hpair hnorm
    P₀ P₁ PY hf hjRow hd
  exact ⟨hresult.1,hresult.2.1⟩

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
      ∀ i : Fin 3, i ≠ 0 → ∃ gap L : ℝ, 0 < gap ∧ 0 < L ∧
        ∀ (β : Core) (a : X), a.val = graph β →
          gap * ‖Z (Cut i a)‖ ^ 2 ≤ ‖δ (Cut i a)‖ ^ 2 ∧
          ‖A (Cut i a)‖ ^ 2 ≤ L * ‖δ (Cut i a)‖ ^ 2 := the_two_actual_end_cuts_supply_the_scalar_core_gap_and_jet_bounds.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheTwoActualEndCutsSupplyTheScalarCoreGapAndJetBounds
