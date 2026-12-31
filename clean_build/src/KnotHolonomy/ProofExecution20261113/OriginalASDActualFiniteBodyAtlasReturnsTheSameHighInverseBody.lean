import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightAndFiniteBodyAtlasHaveTheSameNativeCutoffs
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularHighNativeReturnHasTheSameNormalizedCutoff
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeHighPatchesReturnTheSameGlobalScalarInverse
import KnotHolonomy.ProofExecution20261113.OriginalASDLocalizedEquivariantHighSolutionReturnsItsActualNativePatch

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 600000

open scoped InnerProductSpace
namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualFiniteBodyAtlasReturnsTheSameHighInverseBody

universe u




private theorem coe_jet_sum {P ι J : Type*} [MeasurableSpace P] {μ : Measure P}
    (F : J → Type*) [∀ j, NormedAddCommGroup (F j)]
    (s : Finset ι) (v : ι → PiLp 2 (fun j => Lp (F j) 2 μ)) (j : J) :
    (fun q => (∑ i ∈ s, v i).ofLp j q) =ᵐ[μ] fun q => ∑ i ∈ s, (v i).ofLp j q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, PiLp.zero_apply]
    filter_upwards [Lp.coeFn_zero (F j) (2 : ℝ≥0∞) μ] with q hq
    exact hq
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, PiLp.add_apply]
    filter_upwards [Lp.coeFn_add ((v i).ofLp j) ((∑ a ∈ s, v a).ofLp j), ih] with q hq hsum
    exact hq.trans (congrArg ((v i).ofLp j q + ·) hsum)

private theorem assemble_native_body :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let V := Model 4;
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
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
  let ad := ASDAdjoint.AdjointModel;
  let μ := S.measure;
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := V →L[ℝ] V;
  0 < ν →
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt V Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt V Tan q).symmL ℝ q))) →
  S.GeometryConditions →
  ∀ (n : ℕ) (β : P → ℝ) (χ : Fin n → P → ℝ) (endWeight : Bool → M → ℝ)
    (sites : Fin n → Option (Completion.Surface disk)) (center : Fin n → M),
    (∀ q : P, β q ^ 2 + (endWeight false q.val)^2 + (endWeight true q.val)^2 = 1) →
    (∀ q : P, (∑ i, (χ i q)^2) + (endWeight false q.val)^2 + (endWeight true q.val)^2 = 1) →
    (∀ i, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (χ i) ∧ ∀ p, 0 ≤ χ i p ∧ χ i p ≤ 1) →
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight →
    (∀ p : P, 0 < S.weight p ∧ S.weight p ≤ 1) →
  let Jet := fun k : ℕ => ASDDomains.JetSpace μ 0 k;
  let Native := fun k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
  let Tensor := ASDAdjoint.CovariantTensor E 0;
  let native0 := fun (T : Tensor) (q : P) =>
    CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0)
      ad g q ASDDomains.coefficientBasis (T q);
  let k := S.order+1;
  let h := S.order-1;
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 k;
  let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 k;
  ∀ (X : (k : ℕ) → Submodule ℝ (Jet k)),
    (∀ k, (X k : Set (Jet k)) = Native k) →
    ∀ (toLow : X h →L[ℝ] X 0) (Rlow : WithLp 2 (X 2 × ℝ) ≃L[ℝ] X 0)
      (T : X h → Tensor),
      let z := fun (y : X h) (q : P) => (WithLp.ofLp (Rlow.symm (toLow y))).1.val.ofLp 0 q;
      (∀ y, MemLp (native0 (T y)) 2 μ ∧ native0 (T y) =ᵐ[μ] z y) →
      (∀ i : Fin n,
        (∃ s : Completion.Surface disk,
          sites i = some s ∧
            let C := S.atlas.charts s;
            let U := ASDGeometry.uniformizingSource G ν C.chart;
            let phi := ASDGeometry.uniformizingMap G ν C.chart;
            let V := Model 4;
            let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
            let pc := fun z : Off => ASDAdjoint.coverPoint ν C.chart z;
            let nF := Module.finrank ℝ ad;
            let F := EuclideanSpace ℝ (Fin nF);
            let e : ad ≃ₗᵢ[ℝ] F := (stdOrthonormalBasis ℝ ad).repr;
            let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
            let δ := fun (i : Fin 4) (v : V → F) x => fderiv ℝ v x (dir i);
            let vol := (volume : Measure V);
            let box : Set V := {x | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
            let ρ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s);
            let Tensor := ASDAdjoint.CovariantTensor E 0;
            ∃ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) × (ad ≃ₗᵢ[ℝ] ad))) (finiteGamma : Fintype Gamma),
              letI := finiteGamma;
              let act := fun (h : Gamma) (f : V → ad) (x : V) => h.val.2 (f (h.val.1.symm x));
              let isDeck := fun (h : Gamma) (j : ℤ) =>
                (∀ x : V, h.val.1 x = ASDAdjoint.deckCoordinates ν j x) ∧
                (∀ v : ad, h.val.2 v = C.isotropy j v);
              (∀ h : Gamma, ∃ j : ℤ, isDeck h j) ∧ (∀ j : ℤ, ∃ h : Gamma, isDeck h j) ∧
              ∃ (q₀ : P) (x₀ : V) (R r : ℝ), 0 < r ∧ r < R ∧
                (∀ h : Gamma, h.val.1 x₀ = x₀) ∧
                let ec := originalComplementAdaptedChart G C.chart q₀;
                Metric.closedBall x₀ R ⊆ U ∧ Metric.closedBall (0 : V) R ⊆ box ∧
                (∀ z : Off, z.val ∈ Metric.closedBall x₀ R → pc z ∈ ec.target) ∧
                let W := Metric.ball x₀ R;
                let Q := Metric.closedBall x₀ r;
                let Phys := {q : P | q.val ∈ phi '' Q};
                Phys ⊆ ec.target ∧ (∀ z : Off, pc z ∈ Phys ↔ z.val ∈ Q) ∧
                let flat := vol.restrict W;
                let phys := flat.withDensity (fun x => ENNReal.ofReal (ρ x));
                let mZ := ((vol.comap (Subtype.val : Off → V)).withDensity
                  (fun z => ENNReal.ofReal (ρ z.val))).restrict ((Subtype.val : Off → V) ⁻¹' W);
              (∀ q ∉ Phys, χ i q = 0) ∧
              ∃ cut : V → ℝ, ContDiff ℝ ∞ cut ∧ tsupport cut ⊆ Q ∧
                (∀ h : Gamma, ∀ x : V, cut (h.val.1 x) = cut x) ∧
                (∀ z : Off, cut z.val = χ i (pc z)) ∧
                ∃ A > (0 : ℝ), ∀ y : X h,
                  ∃ (u : Lp ad 2 phys) (jets : List (Fin 4) → Lp F 2 flat),
                    (∀ h : Gamma, act h (fun x : V => u x) =ᵐ[phys] (fun x : V => u x)) ∧
                    ((fun z : Off => u z.val) =ᵐ[mZ] fun z => C.fiberIsometry z (T y (pc z) 0)) ∧
                    ((fun x : V => jets [] x) =ᵐ[flat] fun x => e (u x)) ∧
                    (∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
                      ∀ v : V → F, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ W →
                        (∫ x : V, inner ℝ (jets (i :: word) x) (v x) ∂flat) =
                          -(∫ x : V, inner ℝ (jets word x) (δ i v x) ∂flat)) ∧
                    (∑ j : Fin (k+1), ∑ a : Fin j.val → Fin 4, ‖jets (List.ofFn a)‖) ≤ A * ‖y‖) ∨
        (∃ a : P, sites i = none ∧ center i = a.val ∧
            let V := Model 4;
            let c := extChartAt (𝓡 4) a;
            let U := AdjointTensorChartReadout.chartDomain E J a;
            let I0 := TensorHSReadout.Index 4 ASDDomains.coefficientDimension 0;
            let W0 := EuclideanSpace ℝ I0;
            let bF := stdOrthonormalBasis ℝ ad;
            let read0 := AdjointTensorChartReadout.localReadout E J (p := 0) g a bF;
            let r := Fintype.card I0;
            let A := EuclideanSpace ℝ (Fin r);
            let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
            let vol := (volume : Measure V);
            let box : Set V := {z | ∀ i : Fin 4, z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
            let δ := fun (i : Fin 4) (f : V → A) x => fderiv ℝ f x (d i);
            let Tensor := ASDAdjoint.CovariantTensor E 0;
            let δ := fun (i : Fin 4) (f : V → A) x => fderiv ℝ f x (d i);
            let Tensor := ASDAdjoint.CovariantTensor E 0;
            let native0 := fun (T : Tensor) (q : P) =>
              CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0)
                ad g q ASDDomains.coefficientBasis (T q);
            ∃ (L : V ≃L[ℝ] V) (R : W0 ≃ₗᵢ[ℝ] A) (radius : ℝ), 0 < radius ∧
              let coord := fun z : V => c a + L z;
              let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|;
              0 < jac ∧ Measure.map coord vol = ENNReal.ofReal (jac⁻¹) • vol ∧
              let W := Metric.ball (0 : V) radius;
              Metric.closedBall (0 : V) radius ⊆ box ∧
              coord '' Metric.closedBall (0 : V) radius ⊆ U ∧
              ContDiffOn ℝ ∞ (fun z : V => S.weight (c.symm (coord z))) W ∧
              ∃ Q : Set V, IsCompact Q ∧ Q ⊆ W ∧
              let PhQ := c.symm '' (coord '' Q);
              let flat := vol.restrict W;
            (∀ q ∉ PhQ, χ i q = 0) ∧
            ∃ cut : V → ℝ, ContDiff ℝ ∞ cut ∧ tsupport cut ⊆ Q ∧
              (∀ z ∈ W, cut z = χ i (c.symm (coord z))) ∧
              ∃ B > (0 : ℝ), ∀ y : X h,
                ∃ jets : List (Fin 4) → Lp A 2 flat,
                  ((fun z : V => jets [] z) =ᵐ[flat] fun z => R (read0 (T y) (coord z))) ∧
                  (∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
                    ∀ v : V → A, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ W →
                      (∫ z : V, inner ℝ (jets (i :: word) z) (v z) ∂flat) =
                        -(∫ z : V, inner ℝ (jets word z) (δ i v z) ∂flat)) ∧
                  (∑ j : Fin (k+1), ∑ a : Fin j.val → Fin 4, ‖jets (List.ofFn a)‖) ≤ B * ‖y‖)) →
      ∃ (Kpatch : Fin n → Set M) (Dpatch : Fin n → ℝ) (D : ℝ),
        (∀ i, IsCompact (Kpatch i)) ∧
        (∀ i, 0 < Dpatch i) ∧ 0 < D ∧
        (∀ q : P, β q ^ 2 + (endWeight false q.val)^2 + (endWeight true q.val)^2 = 1) ∧
        ∀ y : X h,
          ∃ (piece : Fin n → X k) (body : X k) (seq : ℕ → Core),
            body = ∑ i, piece i ∧ Tendsto (fun m => coreJet (seq m)) atTop (𝓝 body.val) ∧
            (∀ i, ‖piece i‖ ≤ Dpatch i * ‖y‖) ∧ ‖body‖ ≤ D * ‖y‖ ∧
            (∀ i (j : Fin (k+1)), ∀ᵐ q ∂μ, q.val ∉ Kpatch i → (piece i).val.ofLp j q = 0) ∧
            (∀ j : Fin (k+1), ∀ᵐ q ∂μ, q.val ∉ (⋃ i, Kpatch i) → body.val.ofLp j q = 0) ∧
            (∀ i, (fun q : P => (piece i).val.ofLp 0 q) =ᵐ[μ] fun q => (χ i q)^2 • z y q) ∧
            (fun q : P => body.val.ofLp 0 q) =ᵐ[μ] fun q => β q ^ 2 • z y q := by
  classical
  intro K disk ν omega S G P V M
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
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
  intro E J g Aref Dref ad μ Adj Tan AdjMap TanMap hν hAdj hTan hGeom
    n β χ endWeight sites center hβPartition hPartition hAtom weightSmooth weightRange
  intro Jet Native Tensor native0 k h Core coreJet X hX toLow Rlow T z hT hLocal
  trace "AGY66: local inputs introduced"
  have hSquareSum (q : P) : (∑ i, (χ i q)^2) = β q ^ 2 := by
    linarith only [hPartition q, hβPartition q]
  have hSquare (i : Fin n) (q : P) : 0 ≤ (χ i q)^2 ∧ (χ i q)^2 ≤ 1 := by
    have h := (hAtom i).2 q
    exact ⟨sq_nonneg _, by nlinarith only [h.1, h.2, mul_nonneg h.1 (sub_nonneg.mpr h.2)]⟩
  have hSquareMeas (i : Fin n) : Measurable (fun q => (χ i q)^2) :=
    ((hAtom i).1.continuous.pow 2).measurable
  have hRead (i : Fin n) (y : X h) (out : X k)
      (heq : (fun q : P => out.val.ofLp 0 q) =ᵐ[μ]
        native0 (fun q => (χ i q)^2 • T y q)) :
      (fun q : P => out.val.ofLp 0 q) =ᵐ[μ] fun q => (χ i q)^2 • z y q := by
    filter_upwards [heq, (hT y).2] with q hq hz
    have hsmul : native0 (fun p => (χ i p)^2 • T y p) q = (χ i q)^2 • native0 (T y) q :=
      (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0)
        ad g q ASDDomains.coefficientBasis).map_smul ((χ i q)^2) (T y q)
    exact hq.trans (hsmul.trans (congrArg ((χ i q)^2 • ·) hz))
  have patchData (i : Fin n) :
      ∃ (Kpatch : Set M) (Dpatch : ℝ), IsCompact Kpatch ∧ 0 < Dpatch ∧
        ∀ y : X h, ∃ out : X k, ‖out‖ ≤ Dpatch * ‖y‖ ∧
          (∀ j : Fin (k+1), ∀ᵐ q ∂μ, q.val ∉ Kpatch → out.val.ofLp j q = 0) ∧
          (fun q : P => out.val.ofLp 0 q) =ᵐ[μ] fun q => (χ i q)^2 • z y q := by
    rcases hLocal i with hs | hr
    · trace "AGY66: singular patch"
      obtain ⟨s, _, Gamma, fGamma, fromDeck, toDeck, q₀, x₀, radius, r,
        hr, hrR, hFix, hClosed, hBox, hEc, hPhysEc, hPhysOff, hOutside,
        cut, hCut, hCutSupp, hCutDeck, hCutOff, A, hA, hJets⟩ := hs
      letI : Fintype Gamma := fGamma
      let C := S.atlas.charts s
      let U := ASDGeometry.uniformizingSource G ν C.chart
      let phi := ASDGeometry.uniformizingMap G ν C.chart
      let Q := Metric.closedBall x₀ r
      let cutSq := fun x : V => cut x ^ 2
      have hCutSqSupp : tsupport cutSq ⊆ Q :=
        by
          simp only [cutSq, pow_two]
          exact (tsupport_mul_subset_left (f := cut) (g := cut)).trans hCutSupp
      have hCutSqOutside (q : P) (hq : q.val ∉ phi '' Q) : (χ i q)^2 = 0 := by
        rw [hOutside q hq, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      have ret := OriginalASDLocalizedEquivariantHighSolutionReturnsItsActualNativePatch.the_same_compact_equivariant_scalar_solution_returns_its_actual_native_higher_patch
        S hν hGeom hAdj hTan s Gamma fromDeck toDeck q₀ k x₀ radius r hr hrR hFix
        hClosed hBox hEc hPhysEc hPhysOff (fun q => (χ i q)^2) cutSq (hSquareMeas i)
        (hSquare i) hCutSqOutside (hCut.pow 2) hCutSqSupp
        (fun deck x => congrArg (fun t : ℝ => t^2) (hCutDeck deck x))
        (fun w => congrArg (fun t : ℝ => t^2) (hCutOff w)) (X k) (hX k)
      obtain ⟨D, hD, hRet⟩ := ret
      have hPhi : ContinuousOn phi U :=
        C.chart.chart.continuousOn.comp
          (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn fun _ hx => hx
      have hQU : Q ⊆ U := (Metric.closedBall_subset_closedBall hrR.le).trans hClosed
      refine ⟨phi '' Q, D*A,
        (isCompact_closedBall x₀ r).image_of_continuousOn (hPhi.mono hQU),
        mul_pos hD hA, ?_⟩
      intro y
      obtain ⟨u, jets, hAct, hu, hj, hWeak, hBound⟩ := hJets y
      obtain ⟨out, _, _, hNorm, hSupp, hZero⟩ := hRet u (T y) hAct (hT y).1 hu jets hj hWeak
      refine ⟨out, hNorm.trans ?_, hSupp, hRead i y out hZero⟩
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hBound hD.le
    · trace "AGY66: regular patch"
      obtain ⟨a, _, _, L, R, radius, hr, hJac, hChange, hBox, hCoord, hWeightSmooth,
        Q, hQCompact, hQW, hOutside, cut, hCut, hCutSupp, hCutEq, A, hA, hJets⟩ := hr
      let c := extChartAt (𝓡 4) a
      let coord := fun x : V => c a + L x
      let cutSq := fun x : V => cut x ^ 2
      have hCutSqSupp : tsupport cutSq ⊆ Q :=
        by
          simp only [cutSq, pow_two]
          exact (tsupport_mul_subset_left (f := cut) (g := cut)).trans hCutSupp
      have hCutSqOutside (q : P) (hq : q ∉ c.symm '' (coord '' Q)) : (χ i q)^2 = 0 := by
        rw [hOutside q hq, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      have ret := OriginalASDRegularHighNativeReturnHasTheSameNormalizedCutoff.the_actual_regular_high_native_return_has_the_same_normalized_zeroth_value
        S hGeom hAdj hTan a L R radius hr hJac hChange hBox hCoord hWeightSmooth
        weightSmooth.continuous.measurable (fun q => (weightRange q).1)
        Q hQCompact hQW (fun q => (χ i q)^2) cutSq (hSquareMeas i)
        hCutSqOutside (hCut.pow 2) hCutSqSupp
        (fun x hx => congrArg (fun t : ℝ => t^2) (hCutEq x hx)) k (X k) (hX k)
      obtain ⟨Q', hQ'Compact, _, hQ'W, D, hD, hRet⟩ := ret
      have hCoordCont : Continuous coord := continuous_const.add L.continuous
      have hImageTarget : coord '' Q' ⊆ c.target := by
        intro x hx
        have hDom := hCoord (Set.image_mono (hQ'W.trans Metric.ball_subset_closedBall) hx)
        exact hDom.1
      have hCompPre : IsCompact (c.symm '' (coord '' Q')) :=
        (hQ'Compact.image hCoordCont).image_of_continuousOn
          ((continuousOn_extChartAt_symm (I := 𝓡 4) a).mono hImageTarget)
      refine ⟨Subtype.val '' (c.symm '' (coord '' Q')), D*A,
        hCompPre.image continuous_subtype_val, mul_pos hD hA, ?_⟩
      intro y
      obtain ⟨jets, hj, hWeak, hBound⟩ := hJets y
      obtain ⟨out, _, _, hNorm, hSupp, hZero⟩ := hRet (T y) (hT y).1 jets hj hWeak
      refine ⟨out, hNorm.trans ?_, ?_, hRead i y out hZero⟩
      · simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hBound hD.le
      · intro j
        filter_upwards [hSupp j] with q hq hNot
        exact hq (fun hq' => hNot ⟨q, hq', rfl⟩)
  trace "AGY66: both native patch branches assembled"
  choose Kpatch Dpatch hCompact hDpos hPieces using patchData
  let D := 1 + ∑ i, Dpatch i
  have hSumPos : 0 ≤ ∑ i, Dpatch i :=
    Finset.sum_nonneg fun i _ => (hDpos i).le
  refine ⟨Kpatch, Dpatch, D, hCompact, hDpos, by dsimp only [D]; linarith, hβPartition, ?_⟩
  intro y
  choose piece hPieceNorm hPieceSupport hPieceZero using (fun i => hPieces i y)
  let body : X k := ∑ i, piece i
  have hBodyMem : body.val ∈ Native k := by
    rw [← hX k]
    exact body.property
  change body.val ∈ closure (Set.range coreJet) at hBodyMem
  obtain ⟨approx, hRange, hLim⟩ := mem_closure_iff_seq_limit.mp hBodyMem
  have hCoreRange : ∀ m, ∃ t : Core, coreJet t = approx m := hRange
  choose seq hseq using hCoreRange
  have hApprox : (fun m => coreJet (seq m)) = approx := funext hseq
  refine ⟨piece, body, seq, rfl, hApprox.symm ▸ hLim, hPieceNorm, ?_, hPieceSupport, ?_,
    hPieceZero, ?_⟩
  · calc
      ‖body‖ ≤ ∑ i, ‖piece i‖ := norm_sum_le Finset.univ piece
      _ ≤ ∑ i, Dpatch i * ‖y‖ := Finset.sum_le_sum fun i _ => hPieceNorm i
      _ = (∑ i, Dpatch i) * ‖y‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ D * ‖y‖ :=
        mul_le_mul_of_nonneg_right (by dsimp only [D]; linarith) (norm_nonneg _)
  · intro j
    have hAll : ∀ᵐ q ∂μ, ∀ i, q.val ∉ Kpatch i → (piece i).val.ofLp j q = 0 :=
      ae_all_iff.mpr fun i => hPieceSupport i j
    have hSum := coe_jet_sum _ Finset.univ (fun i => (piece i).val) j
    have hval : body.val = ∑ i, (piece i).val :=
      map_sum (X k).subtype piece Finset.univ
    rw [hval]
    filter_upwards [hSum, hAll] with q hq hzero hOutside
    rw [hq]
    exact Finset.sum_eq_zero fun i _ => hzero i (fun hi => hOutside (Set.mem_iUnion_of_mem i hi))
  · have hAll : ∀ᵐ q ∂μ, ∀ i, (piece i).val.ofLp 0 q = (χ i q)^2 • z y q :=
      ae_all_iff.mpr hPieceZero
    have hSum := coe_jet_sum _ Finset.univ (fun i => (piece i).val) 0
    have hval : body.val = ∑ i, (piece i).val :=
      map_sum (X k).subtype piece Finset.univ
    rw [hval]
    filter_upwards [hSum, hAll] with q hq hzero
    rw [hq]
    have hTerms : (∑ i, (piece i).val.ofLp 0 q) = ∑ i, (χ i q)^2 • z y q :=
      Finset.sum_congr rfl fun i _ => hzero i
    rw [hTerms, ← Finset.sum_smul, hSquareSum q]

theorem the_actual_finite_body_atlas_assembles_the_same_local_high_solutions_in_the_original_domain :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let V := Model 4;
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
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
  let ad := ASDAdjoint.AdjointModel;
  let μ := S.measure;
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := V →L[ℝ] V;
  0 < ν →
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt V Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt V Tan q).symmL ℝ q))) →
  S.GeometryConditions →
  ∀ reducible : Bool → Prop,
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible →
  ∀ ε : ℝ, 0 < ε → ε < 1 / 16 →
  ∀ (W : P → Set M) (Ureg : P → Set V),
    (∀ p : P, IsOpen (W p) ∧ p.val ∈ W p ∧ IsOpen (Ureg p) ∧
      extChartAt (𝓡 4) p p ∈ Ureg p) →
  let em := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let height := actualCompletedHeight disk;
  let angle := fun t : ℝ => (Real.pi / 2) * Real.smoothTransition (t - 2);
  let χ := fun t : ℝ => Real.sin (angle t);
  let ζ := fun t : ℝ => Real.cos (angle t);
  S.EndWeightConditions reducible ∧
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight ∧
  (∀ p : P, 0 < S.weight p ∧ S.weight p ≤ 1) ∧
  ∃ weightLift : Completion.Surface disk → V → ℝ,
    (∀ s : Completion.Surface disk,
      let C := S.atlas.charts s;
      let U := ASDGeometry.uniformizingSource G ν C.chart;
      let F := ASDGeometry.uniformizingMap G ν C.chart;
      let w := weightLift s;
      ContDiffOn ℝ ∞ w U ∧ (∀ x ∈ U, 0 < w x) ∧
      (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
        w z.val = S.weight (ASDAdjoint.coverPoint ν C.chart z)) ∧
      (∀ (k : ℤ) x, x ∈ U → w (ASDAdjoint.deckCoordinates ν k x) = w x) ∧
      ∀ e : Bool,
        let O := U ∩ F ⁻¹' (em e '' {p : UnitS3 × Completion.PositiveTime | 1 < p.2.val});
        let κ := @ite ℝ (reducible e) (Classical.propDecidable _) (-(S.delta e)) 0;
        Set.EqOn w (fun x => Real.exp (κ * height (F x))) O) ∧
    ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ ζ ∧
  (∀ t : ℝ, 0 ≤ χ t ∧ χ t ≤ 1) ∧
  (∀ t : ℝ, 0 ≤ ζ t ∧ ζ t ≤ 1) ∧
  (∀ t : ℝ, t ≤ 2 → χ t = 0 ∧ ζ t = 1) ∧
  (∀ t : ℝ, 3 ≤ t → χ t = 1 ∧ ζ t = 0) ∧
  tsupport χ ⊆ Set.Ioi 1 ∧
  tsupport (deriv χ) ⊆ Set.Icc 2 3 ∧ HasCompactSupport (deriv χ) ∧
  ∃ (endWeight : Bool → M → ℝ) (bodyWeight : M → ℝ),
    (∀ e : Bool, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (endWeight e)) ∧
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ bodyWeight ∧ HasCompactSupport bodyWeight ∧
    (∀ e x, 0 ≤ endWeight e x ∧ endWeight e x ≤ 1) ∧
    (∀ x, 0 ≤ bodyWeight x ∧ bodyWeight x ≤ 1) ∧
    (∀ e (z : UnitS3 × Completion.PositiveTime),
      endWeight e (em e z) = χ z.2.val ∧ endWeight (!e) (em e z) = 0 ∧
      bodyWeight (em e z) = ζ z.2.val) ∧
    (∀ (x : M), x ∉ Set.range (em false) ∪ Set.range (em true) →
      bodyWeight x = 1 ∧ ∀ e, endWeight e x = 0) ∧
    (∀ (x : M), bodyWeight x ^ 2 + (endWeight false x)^2 + (endWeight true x)^2 = 1) ∧
    tsupport bodyWeight ⊆ {x : M | height x ≤ 3} ∧
    (∀ e, tsupport (endWeight e) ⊆ actualFarAmbient disk e 2) ∧
    (∀ s : Completion.Surface disk,
      let C := S.atlas.charts s;
      let V := Model 4;
      let U := ASDGeometry.uniformizingSource G ν C.chart;
      let F := ASDGeometry.uniformizingMap G ν C.chart;
      let time := height ∘ F;
      let bodyLift := bodyWeight ∘ F;
      let endLift := fun e => endWeight e ∘ F;
      ContDiffOn ℝ ∞ bodyLift U ∧ (∀ e, ContDiffOn ℝ ∞ (endLift e) U) ∧
      (∀ k : ℤ, Set.EqOn (bodyLift ∘ ASDAdjoint.deckCoordinates ν k) bodyLift U ∧
        ∀ e, Set.EqOn ((endLift e) ∘ ASDAdjoint.deckCoordinates ν k) (endLift e) U) ∧
      (∀ z ∈ U, F z ∉ tsupport bodyWeight → bodyLift z = 0) ∧
      ∀ e : Bool,
        let O := U ∩ F ⁻¹' (em e '' {p : UnitS3 × Completion.PositiveTime | 1 < p.2.val});
        ∃ gc : SmoothMetric (n := 4) V,
          let m := fun (x u v : V) =>
            gc.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v);
          let H := fun (a : V → ℝ) (x u v : V) =>
            (fderiv ℝ (fderiv ℝ a) x) u v -
              fderiv ℝ a x (originalCoverChristoffelLinear gc x u v);
          (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart, ∀ u v : V,
            m z.val u v = S.metricData.metric.tensor (ASDAdjoint.coverPoint ν C.chart z)
              (ASDAdjoint.coverTangent ν C.chart z u) (ASDAdjoint.coverTangent ν C.chart z v)) ∧
          IsOpen O ∧ ContDiffOn ℝ ∞ time O ∧
          Set.EqOn (endLift e) (χ ∘ time) O ∧ Set.EqOn bodyLift (ζ ∘ time) O ∧
          ∀ x ∈ O, ∀ u v : V,
            (fderiv ℝ time x v)^2 ≤ m x v v ∧
            fderiv ℝ (endLift e) x v = deriv χ (time x) * fderiv ℝ time x v ∧
            fderiv ℝ bodyLift x v = deriv ζ (time x) * fderiv ℝ time x v ∧
            H (endLift e) x u v =
              deriv (deriv χ) (time x) * fderiv ℝ time x u * fderiv ℝ time x v ∧
            H bodyLift x u v =
              deriv (deriv ζ) (time x) * fderiv ℝ time x u * fderiv ℝ time x v) ∧

    let A := tsupport bodyWeight;
    let liftOn := fun (f : P → ℝ) (s : Completion.Surface disk) (v : V → ℝ) =>
      let C := S.atlas.charts s;
      let U := ASDGeometry.uniformizingSource G ν C.chart;
      ContDiffOn ℝ ∞ v U ∧
      (∀ (k : ℤ) (x : V), x ∈ U → v (ASDAdjoint.deckCoordinates ν k x) = v x) ∧
      ∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
        v z.val = f (ASDAdjoint.coverPoint ν C.chart z);
    ∃ (n : ℕ) (center : Fin n → M) (plates : Fin n → Set M)
      (bumps : Fin n → M → ℝ) (wides : Fin n → Set M)
      (sites : Fin n → Option (Completion.Surface disk))
      (smallQs : Fin n → Set V) (seeds : Fin n → V → ℝ),
      let β := fun p : P => bodyWeight p.val;
      let ψ := fun i (p : P) => bumps i p.val;
      let normSq := fun p : P => ∑ i, (ψ i p)^2;
      let χ := fun i p => β p * ψ i p / Real.sqrt (normSq p);
      (A ⊆ (⋃ i : Fin n, plates i) ∧
      (∀ i,
        let z := center i;
        let plate := plates i;
        let Φ := bumps i;
        let wide := wides i;
        let smallQ := smallQs i;
        let seed := seeds i;
        z ∈ A ∧ z ∈ plate ∧
        ((∃ s : Completion.Surface disk,
          sites i = some s ∧ z = Completion.surfaceMap disk s ∧
            let C := S.atlas.charts s;
            let U := ASDGeometry.uniformizingSource G ν C.chart;
            let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
            let pc := fun z : ASDAdjoint.OffAxisSource (G := G) ν C.chart =>
              ASDAdjoint.coverPoint ν C.chart z;
            let EndA := ad →L[ℝ] ad;
            ∃ w : Model 4 → ℝ, ContDiffOn ℝ ∞ w U ∧ (∀ x ∈ U, 0 < w x) ∧
              (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart, w z.val = S.weight (pc z)) ∧
              Set.EqOn w (weightLift s) U ∧
            ∃ (gc : SmoothMetric (n := 4) (Model 4))
                (B : Model 4 → Model 4 →L[ℝ] ad →L[ℝ] ad),
              ASDAdjoint.CoverConnectionCondition E C J Aref Dref B ∧
              (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart, ∀ u v : Model 4,
                gc.tensor z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm u)
                  ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) =
                g.tensor (pc z) (ASDAdjoint.coverTangent ν C.chart z u)
                  (ASDAdjoint.coverTangent ν C.chart z v)) ∧
              let gram := fun x : Model 4 => (fun i j : Fin 4 =>
                gc.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (dir i))
                  ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (dir j)) : Matrix (Fin 4) (Fin 4) ℝ);
              let Γ := fun (i j k : Fin 4) (x : Model 4) =>
                (originalCoverChristoffelLinear gc x (dir i) (dir j)).ofLp k;
              let I := ContinuousLinearMap.id ℝ ad;
              let Bφ := fun (i : Fin 4) (x : Model 4) =>
                B x (dir i) + ((w x)⁻¹ * fderiv ℝ w x (dir i)) • I;
              let lower := fun (k : Fin 4) (x : Model 4) =>
                (-∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gram x)) i j) •
                  (((if j = k then Bφ i x else 0) + (if i = k then Bφ j x else 0)) - (Γ i j k x) • I) : EndA);
              let zero := fun x : Model 4 =>
                (-∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gram x)) i j) •
                  (fderiv ℝ (Bφ j) x (dir i) + (Bφ i x).comp (Bφ j x) -
                    ∑ k : Fin 4, (Γ i j k x) • Bφ k x) : EndA);
              ContDiffOn ℝ ∞ gram U ∧ (∀ x ∈ U,Matrix.PosDef (gram x)) ∧
              (∀ i, ContDiffOn ℝ ∞ (lower i) U) ∧ ContDiffOn ℝ ∞ zero U ∧
              (∀ (T : ASDAdjoint.CovariantTensor E 0) (θ : Model 4 → ad),
                CovariantSobolev.SmoothTensor ad T → ContDiffOn ℝ ∞ θ U →
                (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
                  θ z.val = C.fiberIsometry z (T (pc z) 0)) →
                ∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
                  C.fiberIsometry z (((S.weight (pc z))⁻¹) •
                      scalarNativeDeltaCore E J g Aref Dref (fun p => S.weight p • T p) (pc z) 0) =
                    -(∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gram z.val)) i j) •
                        fderiv ℝ (fun x => fderiv ℝ θ x (dir j)) z.val (dir i)) +
                    (∑ i : Fin 4, lower i z.val (fderiv ℝ θ z.val (dir i))) + zero z.val (θ z.val)) ∧
              let V := Model 4;
              let x₀ := C.chart.chart.symm (Completion.surfaceMap disk s);
              let F := ASDGeometry.uniformizingMap G ν C.chart;
              let Mat := Matrix (Fin 4) (Fin 4) ℝ;
              let mi := fun (Gm : Mat) => @Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv Gm;
              let mOne : Mat := fun i j => if i = j then 1 else 0;
              let bin := fun (Gm : Mat) (u v : V) =>
                ∑ i : Fin 4, ∑ j : Fin 4, u.ofLp i * Gm i j * v.ofLp j;
              let op := fun (A : V → Mat) (b : Fin 4 → V → EndA) (c : V → EndA)
                  (f : V → ad) (x : V) =>
                -(∑ i : Fin 4, ∑ j : Fin 4, mi (A x) i j • fderiv ℝ (fun z => fderiv ℝ f z (dir j)) x (dir i)) +
                  (∑ i : Fin 4, b i x (fderiv ℝ f x (dir i))) + c x (f x);
              x₀ ∈ U ∧ ASDGeometry.normalProjection x₀ = 0 ∧ F x₀ = Completion.surfaceMap disk s ∧
                ∃ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) × (ad ≃ₗᵢ[ℝ] ad))) (_ : Fintype Gamma),
                  let same := fun (h : Gamma) (j : ℤ) =>
                    (∀ x : V, h.val.1 x = ASDAdjoint.deckCoordinates ν j x) ∧
                    (∀ v : ad, h.val.2 v = C.isotropy j v);
                  (∀ h : Gamma, ∃ j : ℤ, same h j) ∧ (∀ j : ℤ, ∃ h : Gamma, same h j) ∧
                  (∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (h : Gamma),
                    h.val.1 z.val = z.val → h = 1) ∧
                  ∃ L : V ≃L[ℝ] V,
                    let coord := fun x : V => x₀ + L x;
                    let back := fun x : V => L.symm (x - x₀);
                    let Uhat := coord ⁻¹' U;
                    let Ghat := fun x => (fun i j => bin (gram (coord x)) (L (dir i)) (L (dir j)) : Mat);
                    let bhat := fun i x => ∑ j : Fin 4, (L.symm (dir j)).ofLp i • lower j (coord x);
                    let chat := zero ∘ coord;
                    let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|;
                    let box : Set V := {z | ∀ i : Fin 4, z.ofLp i ∈ Ioo (-Real.pi) Real.pi};
                    IsOpen Uhat ∧ 0 ∈ Uhat ∧ Ghat 0 = mOne ∧
                    ContDiffOn ℝ ∞ Ghat Uhat ∧ (∀ x ∈ Uhat, Matrix.PosDef (Ghat x)) ∧
                    (∀ i, ContDiffOn ℝ ∞ (bhat i) Uhat) ∧ ContDiffOn ℝ ∞ chat Uhat ∧
                    0 < jac ∧ Measure.map coord (volume : Measure V) = ENNReal.ofReal jac⁻¹ • volume ∧
                    (∀ f : V → ad, ContDiff ℝ ∞ f → ∀ x ∈ Uhat,
                      op Ghat bhat chat (f ∘ coord) x = op gram lower zero f (coord x)) ∧
                    ∃ Vsmall : Set V, IsOpen Vsmall ∧ 0 ∈ Vsmall ∧ IsCompact (closure Vsmall) ∧
                      closure Vsmall ⊆ Uhat ∩ box ∧
                      (∀ i j z, z ∈ Vsmall → |mOne i j - mi (Ghat z) i j| ≤ ε) ∧
                      ∃ r R : ℝ, 0 < r ∧ r < R ∧
                        let Q := Metric.closedBall x₀ R;
                        let μQ := (volume : Measure V).restrict Q;
                        IsCompact Q ∧ Q ⊆ U ∧ back '' Q ⊆ Vsmall ∧
                        (∀ h : Gamma, MapsTo (h.val.1 : V → V) Q Q ∧
                          MeasurePreserving (h.val.1.symm : V → V) μQ μQ) ∧
                        ∃ (χ₀ η : V → ℝ),
                          let Aχ₀ := F '' tsupport χ₀;
                          plate = F '' (U ∩ interior {z : V | χ₀ z = 1}) ∧
                          wide = Aχ₀ ∧ smallQ = tsupport χ₀ ∧ seed = (fun x => (χ₀ x)^2) ∧
                          ContDiff ℝ ∞ χ₀ ∧ ContDiff ℝ ∞ η ∧
                          (∀ z : V, χ₀ z ∈ Icc (0 : ℝ) 1 ∧ η z ∈ Icc (0 : ℝ) 1) ∧
                          (∀ z ∈ Metric.ball x₀ r, χ₀ z = 1) ∧
                          tsupport χ₀ ⊆ interior {z : V | η z = 1} ∧
                          tsupport η ⊆ interior Q ∧ tsupport χ₀ ⊆ interior Q ∧
                          (∀ (k : ℤ) (z : V), χ₀ (ASDAdjoint.deckCoordinates ν k z) = χ₀ z ∧
                            η (ASDAdjoint.deckCoordinates ν k z) = η z) ∧
                          IsCompact Aχ₀ ∧ IsOpen plate ∧ Completion.surfaceMap disk s ∈ plate ∧
                          Continuous Φ ∧ (∀ p : M, 0 ≤ Φ p) ∧ tsupport Φ ⊆ Aχ₀ ∧
                          ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p : P => Φ p.val) ∧
                          (∀ p ∈ plate, Φ p = 1) ∧ (∀ z ∈ U, Φ (F z) = (χ₀ z)^2) ∧
                          (∀ t : Completion.Surface disk,
                            let Ct := S.atlas.charts t;
                            let Ut := ASDGeometry.uniformizingSource G ν Ct.chart;
                            let Ft := ASDGeometry.uniformizingMap G ν Ct.chart;
                            let f := Φ ∘ Ft;
                            ContDiffOn ℝ ∞ f Ut ∧
                            ∀ k : ℤ, Set.EqOn (f ∘ ASDAdjoint.deckCoordinates ν k) f Ut) ∧
                          ∃ cut : V → ℝ,
                            liftOn (χ i) s cut ∧ ContDiff ℝ ∞ cut ∧
                            tsupport cut ⊆ tsupport χ₀ ∧ tsupport cut ⊆ Q ∧
                            (∀ (k : ℤ) x, cut (ASDAdjoint.deckCoordinates ν k x) = cut x) ∧
                            ∀ x ∈ tsupport cut, η =ᶠ[𝓝 x] (fun _ => 1)

          ) ∨ (∃ p : P, sites i = none ∧ z = p.val ∧
            let c := extChartAt (𝓡 4) p;
            let toAmbient := (Subtype.val : P → M) ∘ c.symm;
            ∃ (Q : Set V) (χ₁ η : V → ℝ) (Ψ : M → ℝ),
              let Aχ₁ := toAmbient '' tsupport χ₁;
              let Aη := toAmbient '' tsupport η;
              IsCompact Q ∧ Q ⊆ c.target ∩ Ureg p ∧ toAmbient '' Q ⊆ W p ∧
              ContDiff ℝ ∞ χ₁ ∧ ContDiff ℝ ∞ η ∧
              (∀ z : V, χ₁ z ∈ Icc (0 : ℝ) 1 ∧ η z ∈ Icc (0 : ℝ) 1) ∧
              tsupport χ₁ ⊆ interior {z : V | η z = 1} ∧ tsupport η ⊆ interior Q ∧ tsupport χ₁ ⊆ interior Q ∧
              IsCompact Aχ₁ ∧ IsCompact Aη ∧
              ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ Φ ∧ ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ Ψ ∧
              (∀ x : M, Φ x ∈ Icc (0 : ℝ) 1 ∧ Ψ x ∈ Icc (0 : ℝ) 1) ∧
              tsupport Φ ⊆ Aχ₁ ∧ tsupport Ψ ⊆ Aη ∧
              (∀ q : P, q ∈ c.source → Φ q.val = χ₁ (c q) ∧ Ψ q.val = η (c q)) ∧
              wide = Aχ₁ ∧ smallQ = tsupport χ₁ ∧ seed = χ₁ ∧
              IsOpen plate ∧ p.val ∈ plate ∧ plate ⊆ Aχ₁ ∧ (∀ x ∈ plate, Φ x = 1) ∧
              (∀ s : Completion.Surface disk,
                let C := S.atlas.charts s;
                let Us := ASDGeometry.uniformizingSource G ν C.chart;
                let F := ASDGeometry.uniformizingMap G ν C.chart;
                let lift := fun u : M → ℝ => u ∘ F;
                ContDiffOn ℝ ∞ (lift Φ) Us ∧ ContDiffOn ℝ ∞ (lift Ψ) Us ∧
                (∀ k : ℤ, Set.EqOn ((lift Φ) ∘ ASDAdjoint.deckCoordinates ν k) (lift Φ) Us ∧
                  Set.EqOn ((lift Ψ) ∘ ASDAdjoint.deckCoordinates ν k) (lift Ψ) Us) ∧
                ∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
                  lift Φ z.val = Φ (ASDAdjoint.coverPoint ν C.chart z).val ∧
                  lift Ψ z.val = Ψ (ASDAdjoint.coverPoint ν C.chart z).val) ∧
              ∃ cut : V → ℝ,
                ContDiff ℝ ∞ cut ∧ tsupport cut ⊆ tsupport χ₁ ∧ tsupport cut ⊆ Q ∧
                Set.EqOn cut (χ i ∘ c.symm) c.target ∧
                (∀ q : P, q ∈ c.source → cut (c q) = χ i q) ∧
                ∀ x ∈ tsupport cut, η =ᶠ[𝓝 x] (fun _ => 1)
          ))) ∧
      (∀ i, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (χ i) ∧ ∀ p, 0 ≤ χ i p ∧ χ i p ≤ 1) ∧
      (∀ i (p : P), p.val ∉ A ∩ wides i → χ i p = 0) ∧
      (∀ p : P, (∑ i, (χ i p)^2) + (endWeight false p.val)^2 +
        (endWeight true p.val)^2 = 1) ∧
      (∀ i s, ∃ cv : V → ℝ, liftOn (χ i) s cv) ∧
      ∀ i s, sites i = some s → ∃ ci : V → ℝ,
        liftOn (χ i) s ci ∧ ContDiff ℝ ∞ ci ∧ tsupport ci ⊆ smallQs i) ∧
      let Jet := fun k : ℕ => ASDDomains.JetSpace μ 0 k;
      let Native := fun k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
      let Tensor := ASDAdjoint.CovariantTensor E 0;
      let native0 := fun (T : Tensor) (q : P) =>
        CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0)
          ad g q ASDDomains.coefficientBasis (T q);
      let k := S.order+1;
      let h := S.order-1;
      let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 k;
      let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 k;
      ∀ (X : (k : ℕ) → Submodule ℝ (Jet k)),
        (∀ k, (X k : Set (Jet k)) = Native k) →
        ∀ (toLow : X h →L[ℝ] X 0) (Rlow : WithLp 2 (X 2 × ℝ) ≃L[ℝ] X 0)
          (T : X h → Tensor),
          let z := fun (y : X h) (q : P) => (WithLp.ofLp (Rlow.symm (toLow y))).1.val.ofLp 0 q;
          (∀ y, MemLp (native0 (T y)) 2 μ ∧ native0 (T y) =ᵐ[μ] z y) →
          (∀ i : Fin n,
            (∃ s : Completion.Surface disk,
              sites i = some s ∧
                let C := S.atlas.charts s;
                let U := ASDGeometry.uniformizingSource G ν C.chart;
                let phi := ASDGeometry.uniformizingMap G ν C.chart;
                let V := Model 4;
                let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
                let pc := fun z : Off => ASDAdjoint.coverPoint ν C.chart z;
                let nF := Module.finrank ℝ ad;
                let F := EuclideanSpace ℝ (Fin nF);
                let e : ad ≃ₗᵢ[ℝ] F := (stdOrthonormalBasis ℝ ad).repr;
                let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
                let δ := fun (i : Fin 4) (v : V → F) x => fderiv ℝ v x (dir i);
                let vol := (volume : Measure V);
                let box : Set V := {x | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
                let ρ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s);
                let Tensor := ASDAdjoint.CovariantTensor E 0;
                ∃ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) × (ad ≃ₗᵢ[ℝ] ad))) (finiteGamma : Fintype Gamma),
                  letI := finiteGamma;
                  let act := fun (h : Gamma) (f : V → ad) (x : V) => h.val.2 (f (h.val.1.symm x));
                  let isDeck := fun (h : Gamma) (j : ℤ) =>
                    (∀ x : V, h.val.1 x = ASDAdjoint.deckCoordinates ν j x) ∧
                    (∀ v : ad, h.val.2 v = C.isotropy j v);
                  (∀ h : Gamma, ∃ j : ℤ, isDeck h j) ∧ (∀ j : ℤ, ∃ h : Gamma, isDeck h j) ∧
                  ∃ (q₀ : P) (x₀ : V) (R r : ℝ), 0 < r ∧ r < R ∧
                    (∀ h : Gamma, h.val.1 x₀ = x₀) ∧
                    let ec := originalComplementAdaptedChart G C.chart q₀;
                    Metric.closedBall x₀ R ⊆ U ∧ Metric.closedBall (0 : V) R ⊆ box ∧
                    (∀ z : Off, z.val ∈ Metric.closedBall x₀ R → pc z ∈ ec.target) ∧
                    let W := Metric.ball x₀ R;
                    let Q := Metric.closedBall x₀ r;
                    let Phys := {q : P | q.val ∈ phi '' Q};
                    Phys ⊆ ec.target ∧ (∀ z : Off, pc z ∈ Phys ↔ z.val ∈ Q) ∧
                    let flat := vol.restrict W;
                    let phys := flat.withDensity (fun x => ENNReal.ofReal (ρ x));
                    let mZ := ((vol.comap (Subtype.val : Off → V)).withDensity
                      (fun z => ENNReal.ofReal (ρ z.val))).restrict ((Subtype.val : Off → V) ⁻¹' W);
                  (∀ q ∉ Phys, χ i q = 0) ∧
                  ∃ cut : V → ℝ, ContDiff ℝ ∞ cut ∧ tsupport cut ⊆ Q ∧
                    (∀ h : Gamma, ∀ x : V, cut (h.val.1 x) = cut x) ∧
                    (∀ z : Off, cut z.val = χ i (pc z)) ∧
                    ∃ A > (0 : ℝ), ∀ y : X h,
                      ∃ (u : Lp ad 2 phys) (jets : List (Fin 4) → Lp F 2 flat),
                        (∀ h : Gamma, act h (fun x : V => u x) =ᵐ[phys] (fun x : V => u x)) ∧
                        ((fun z : Off => u z.val) =ᵐ[mZ] fun z => C.fiberIsometry z (T y (pc z) 0)) ∧
                        ((fun x : V => jets [] x) =ᵐ[flat] fun x => e (u x)) ∧
                        (∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
                          ∀ v : V → F, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ W →
                            (∫ x : V, inner ℝ (jets (i :: word) x) (v x) ∂flat) =
                              -(∫ x : V, inner ℝ (jets word x) (δ i v x) ∂flat)) ∧
                        (∑ j : Fin (k+1), ∑ a : Fin j.val → Fin 4, ‖jets (List.ofFn a)‖) ≤ A * ‖y‖) ∨
            (∃ a : P, sites i = none ∧ center i = a.val ∧
                let V := Model 4;
                let c := extChartAt (𝓡 4) a;
                let U := AdjointTensorChartReadout.chartDomain E J a;
                let I0 := TensorHSReadout.Index 4 ASDDomains.coefficientDimension 0;
                let W0 := EuclideanSpace ℝ I0;
                let bF := stdOrthonormalBasis ℝ ad;
                let read0 := AdjointTensorChartReadout.localReadout E J (p := 0) g a bF;
                let r := Fintype.card I0;
                let A := EuclideanSpace ℝ (Fin r);
                let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
                let vol := (volume : Measure V);
                let box : Set V := {z | ∀ i : Fin 4, z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
                let δ := fun (i : Fin 4) (f : V → A) x => fderiv ℝ f x (d i);
                let Tensor := ASDAdjoint.CovariantTensor E 0;
                let δ := fun (i : Fin 4) (f : V → A) x => fderiv ℝ f x (d i);
                let Tensor := ASDAdjoint.CovariantTensor E 0;
                let native0 := fun (T : Tensor) (q : P) =>
                  CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0)
                    ad g q ASDDomains.coefficientBasis (T q);
                ∃ (L : V ≃L[ℝ] V) (R : W0 ≃ₗᵢ[ℝ] A) (radius : ℝ), 0 < radius ∧
                  let coord := fun z : V => c a + L z;
                  let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|;
                  0 < jac ∧ Measure.map coord vol = ENNReal.ofReal (jac⁻¹) • vol ∧
                  let W := Metric.ball (0 : V) radius;
                  Metric.closedBall (0 : V) radius ⊆ box ∧
                  coord '' Metric.closedBall (0 : V) radius ⊆ U ∧
                  ContDiffOn ℝ ∞ (fun z : V => S.weight (c.symm (coord z))) W ∧
                  ∃ Q : Set V, IsCompact Q ∧ Q ⊆ W ∧
                  let PhQ := c.symm '' (coord '' Q);
                  let flat := vol.restrict W;
                (∀ q ∉ PhQ, χ i q = 0) ∧
                ∃ cut : V → ℝ, ContDiff ℝ ∞ cut ∧ tsupport cut ⊆ Q ∧
                  (∀ z ∈ W, cut z = χ i (c.symm (coord z))) ∧
                  ∃ B > (0 : ℝ), ∀ y : X h,
                    ∃ jets : List (Fin 4) → Lp A 2 flat,
                      ((fun z : V => jets [] z) =ᵐ[flat] fun z => R (read0 (T y) (coord z))) ∧
                      (∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
                        ∀ v : V → A, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ W →
                          (∫ z : V, inner ℝ (jets (i :: word) z) (v z) ∂flat) =
                            -(∫ z : V, inner ℝ (jets word z) (δ i v z) ∂flat)) ∧
                      (∑ j : Fin (k+1), ∑ a : Fin j.val → Fin 4, ‖jets (List.ofFn a)‖) ≤ B * ‖y‖)) →
          ∃ (Kpatch : Fin n → Set M) (Dpatch : Fin n → ℝ) (D : ℝ),
            (∀ i, IsCompact (Kpatch i)) ∧
            (∀ i, 0 < Dpatch i) ∧ 0 < D ∧
            (∀ q : P, β q ^ 2 + (endWeight false q.val)^2 + (endWeight true q.val)^2 = 1) ∧
            ∀ y : X h,
              ∃ (piece : Fin n → X k) (body : X k) (seq : ℕ → Core),
                body = ∑ i, piece i ∧ Tendsto (fun m => coreJet (seq m)) atTop (𝓝 body.val) ∧
                (∀ i, ‖piece i‖ ≤ Dpatch i * ‖y‖) ∧ ‖body‖ ≤ D * ‖y‖ ∧
                (∀ i (j : Fin (k+1)), ∀ᵐ q ∂μ, q.val ∉ Kpatch i → (piece i).val.ofLp j q = 0) ∧
                (∀ j : Fin (k+1), ∀ᵐ q ∂μ, q.val ∉ (⋃ i, Kpatch i) → body.val.ofLp j q = 0) ∧
                (∀ i, (fun q : P => (piece i).val.ofLp 0 q) =ᵐ[μ] fun q => (χ i q)^2 • z y q) ∧
                (fun q : P => body.val.ofLp 0 q) =ᵐ[μ] fun q => β q ^ 2 • z y q := by
  classical
  intro K disk ν omega S G P V M
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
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
  intro E J g Aref Dref ad μ Adj Tan AdjMap TanMap hν hAdj hTan hGeom
    reducible hWeight ε hε hεSmall W Ureg hNeighborhood em height angle endCut bodyCut
  have atlas := OriginalASDRegularWeightAndFiniteBodyAtlasHaveTheSameNativeCutoffs.the_original_regular_weight_and_actual_chosen_body_atoms_share_the_same_native_cutoffs
      S hGeom reducible hWeight ε hε hεSmall W Ureg hNeighborhood
  have weightSmooth := atlas.2.1
  have weightRange := atlas.2.2.1
  refine ⟨atlas.1, weightSmooth, weightRange, ?_⟩
  let weightLift := atlas.2.2.2.choose
  have weighted := atlas.2.2.2.choose_spec
  refine ⟨weightLift, weighted.1, weighted.2.1, weighted.2.2.1,
    weighted.2.2.2.1, weighted.2.2.2.2.1, weighted.2.2.2.2.2.1,
    weighted.2.2.2.2.2.2.1, weighted.2.2.2.2.2.2.2.1,
    weighted.2.2.2.2.2.2.2.2.1, weighted.2.2.2.2.2.2.2.2.2.1, ?_⟩
  let allEnds := weighted.2.2.2.2.2.2.2.2.2.2
  let endWeight := allEnds.choose
  let bodyWeight := allEnds.choose_spec.choose
  have ends := allEnds.choose_spec.choose_spec
  have bodyPartition := ends.2.2.2.2.2.2.2.1
  refine ⟨endWeight, bodyWeight, ends.1, ends.2.1, ends.2.2.1, ends.2.2.2.1,
    ends.2.2.2.2.1, ends.2.2.2.2.2.1, ends.2.2.2.2.2.2.1, bodyPartition,
    ends.2.2.2.2.2.2.2.2.1, ends.2.2.2.2.2.2.2.2.2.1,
    ends.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
  intro bodySupport liftOn
  have finiteAtlas := ends.2.2.2.2.2.2.2.2.2.2.2
  let n := finiteAtlas.choose
  have h₁ := finiteAtlas.choose_spec
  let center := h₁.choose
  have h₂ := h₁.choose_spec
  let plates := h₂.choose
  have h₃ := h₂.choose_spec
  let bumps := h₃.choose
  have h₄ := h₃.choose_spec
  let wides := h₄.choose
  have h₅ := h₄.choose_spec
  let sites := h₅.choose
  have h₆ := h₅.choose_spec
  let smallQs := h₆.choose
  have h₇ := h₆.choose_spec
  let seeds := h₇.choose
  have atoms := h₇.choose_spec
  refine ⟨n, center, plates, bumps, wides, sites, smallQs, seeds, ?_⟩
  intro β ψ normSq χ
  refine ⟨atoms, ?_⟩
  have hAtom := atoms.2.2.1
  have hPartition := atoms.2.2.2.2.1
  trace "AGY66: actual atlas selected"
  exact assemble_native_body S hν hAdj hTan hGeom n β χ endWeight sites center
    (fun q => bodyPartition q.val) hPartition hAtom weightSmooth weightRange

end KnotHolonomy.ProofExecution20261113.OriginalASDActualFiniteBodyAtlasReturnsTheSameHighInverseBody
