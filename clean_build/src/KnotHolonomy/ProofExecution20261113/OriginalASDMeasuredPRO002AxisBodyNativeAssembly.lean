import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002UniformFullAxisCores
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisWeakNativeClosure
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisCenteredNativeClosure
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeakEquationBridge
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherActualCoverZeroIdentification
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisNativeClosure
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002BodyFourierSmoothCores
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarSameAffineHaarChartReadsAndReturnsItsPhysicalL2
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherTensorDeckReconstruction
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import KnotHolonomy.ProofExecution20261113.OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
import KnotHolonomy.ProofExecution20261113.OriginalASDAffineChartTransportsAllItsActualOrderedWeakJets
import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous

/- BEGIN fragment OriginalASDMeasuredPRO002FullAxisNativeClosure.lean -/
section

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDMeasuredPRO002UniformFullAxisCores
open OriginalASDRegularSourcePRO002HigherFullAxisTensorDescent
open OriginalASDRegularSourcePRO002HigherFullAxisNativeClosure
open OriginalASDRegularSourcePRO002HigherFullAxisSmoothApproximation
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
open OriginalASDRegularSourcePRO002HigherActualCoverZeroReturn
open OriginalASDRegularSourcePRO002HigherActualCoverZeroIdentification
open OriginalASDRegularSourcePRO002HigherFullAxisWeakNativeClosure
open OriginalASDRegularSourcePRO002HigherFullAxisCenteredNativeClosure
open scoped Topology ContDiff Manifold ENNReal BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 150000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002FullAxisNativeClosure

universe u

/-- Actual frame measurability supplies the native return premise of both
original weak full-axis closure theorems.  Its coordinates are the literal
orthonormal tensor coordinates; its measure, tensor and native core are those
of the same Raw.  No source-support consequence of a parametrix is used. -/
theorem actual_source_frames_supply_the_same_uniform_native_core_returns
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (s : Completion.Surface disk) (p : ℕ),
      let C := S.atlas.charts s
      let V := Model 4
      let U := ASDGeometry.uniformizingSource S.completion ν C.chart
      let Fc := ContinuousMultilinearMap ℝ (fun _ : Fin p => V) ASDAdjoint.AdjointModel
      let A := EuclideanSpace ℝ
        (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) p)
      ∃ coord : Fc ≃L[ℝ] A,
        (∀ (v : Fc)
          (i : TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) p),
          (coord v).ofLp i =
            ((stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel).repr
              (v (fun j => EuclideanSpace.single (i.1 j) (1 : ℝ)))).ofLp i.2) ∧
      ∀ (k : ℕ) (Q : Set V), IsCompact Q → Q ⊆ U →
        (∀ (j : ℤ) (z : V), z ∈ Q → ASDAdjoint.deckCoordinates ν j z ∈ Q) →
        ∃ N : ENNReal, N ≠ ⊤ ∧
          ∀ theta : V → Fc, ContDiff ℝ ∞ theta → tsupport theta ⊆ Q →
            (∀ (j : ℤ) (z : V) (v : Fin p → V),
              theta (ASDAdjoint.deckCoordinates ν j z)
                (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) z (v o)) =
                  C.isotropy j (theta z v)) →
            ∃ a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
              S.measure S.reference.val.val S.nativeAdjoint p k,
              a.val.val = actualOriginalCoverTensorDescend S hGeom s p theta ∧
                ∀ l : Fin (k+1),
                  eLpNorm (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
                    S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
                    (fun _ => 1) a.val.val l.val) 2 S.measure ≤
                    N * ∑ j : Fin (k+1), ∑ a : Fin j.val → Fin 4,
                      eLpNorm (axisOrdered (List.ofFn a) (coord ∘ theta)) 2
                        ((volume : Measure V).restrict Q) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro s p C V U Fc A
  obtain ⟨coord,hCoord,hUniform⟩ :=
    actual_source_frames_supply_uniform_native_full_axis_core_bounds S hFrame hGeom s p
  refine ⟨coord,hCoord,?_⟩
  intro k Q hQ hQU hInv
  have hSat := same_actual_deck_invariant_cover_support_is_saturated S s Q hQU hInv
  obtain ⟨N,_,hNtop,hCore⟩ := hUniform k Q hQ hQU hSat
  refine ⟨N,hNtop,?_⟩
  intro theta hTheta hSupport hDeck
  obtain ⟨a,hSame,_,_,hBound⟩ := hCore theta hTheta hSupport hDeck
  refine ⟨a,hSame,?_⟩
  intro l
  simpa only [hSame,axisOrdered] using hBound l

/-- Actual compact smooth equivariant approximants with convergent literal
ordered reads return to the original native closure on any compact invariant
cover support. This direct sequence form has no periodic-box radius premise. -/
theorem actual_source_frames_return_the_same_compact_full_axis_coordinate_limits
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (s : Completion.Surface disk),
      let C := S.atlas.charts s
      let V := Model 4
      let U := ASDGeometry.uniformizingSource S.completion ν C.chart
      let phi := ASDGeometry.uniformizingMap S.completion ν C.chart
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart
      let pc := fun z : Z => ASDAdjoint.coverPoint ν C.chart z
      ∀ (p : ℕ),
      let Fc := ContinuousMultilinearMap ℝ (fun _ : Fin p => V) ASDAdjoint.AdjointModel
      let A := EuclideanSpace ℝ (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) p)
      let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
      let deriv := fun (i : Fin 4) (f : V → A) (x : V) => fderiv ℝ f x (dir i)
      let iter := fun (word : List (Fin 4)) (f : V → A) => List.foldr deriv f word
      ∃ coord : Fc ≃L[ℝ] A,
        (∀ (v : Fc) (i : TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) p),
          (coord v).ofLp i =
            ((stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel).repr
              (v (fun j => dir (i.1 j)))).ofLp i.2) ∧
      ∀ (k : ℕ) (Q : Set V), IsCompact Q → Q ⊆ U →
        (∀ (j : ℤ) (z : V), z ∈ Q → ASDAdjoint.deckCoordinates ν j z ∈ Q) →
        let flat := (volume : Measure V).restrict Q
        let Core := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p k
        ∃ N : ENNReal, 0 < N ∧ N ≠ ⊤ ∧
          ∀ (theta : ℕ → V → Fc),
            (∀ n, ContDiff ℝ ∞ (theta n)) →
            (∀ n, tsupport (theta n) ⊆ Q) →
            (∀ (n : ℕ) (j : ℤ) (z : V) (v : Fin p → V),
              theta n (ASDAdjoint.deckCoordinates ν j z)
                (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) z (v o)) =
                  C.isotropy j (theta n z v)) →
            ∀ (approx : List (Fin 4) → ℕ → Lp A 2 flat)
              (jets : List (Fin 4) → Lp A 2 flat),
              (∀ w, w.length ≤ k → ∀ n,
                (fun z => approx w n z) =ᵐ[flat] iter w (coord ∘ theta n)) →
              (∀ w, w.length ≤ k → Tendsto (approx w) atTop (𝓝 (jets w))) →
              ∃ a : ℕ → Core,
                (∀ n, (a n).val.val = actualOriginalCoverTensorDescend S hGeom s p (theta n)) ∧
                ∃ x : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
                  S.measure S.reference.val.val S.nativeAdjoint p k,
                  Tendsto (fun n => ASDDomains.ofCore S.bundle S.adjoint S.atlas
                    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k (a n))
                    atTop (𝓝 x) ∧
                  ‖(x : ASDDomains.JetSpace S.measure p k)‖ ≤
                    (((k+1 : ℕ) : ℝ) * N.toReal) *
                      ∑ j : Fin (k+1), ∑ i : Fin j.val → Fin 4, ‖jets (List.ofFn i)‖ := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro s C V U phi Z pc p Fc A dir deriv iter
  obtain ⟨coord,hCoord,hUniform⟩ :=
    actual_source_frames_supply_uniform_native_full_axis_core_bounds
      S hFrame hGeom s p
  refine ⟨coord,hCoord,?_⟩
  intro k Q hQ hQU hInv flat Core
  have hSat := same_actual_deck_invariant_cover_support_is_saturated S s Q hQU hInv
  obtain ⟨N,hN,hNtop,hCores⟩ := hUniform k Q hQ hQU hSat
  refine ⟨N,hN,hNtop,?_⟩
  apply same_uniform_actual_core_bounds_close_full_axis_coordinate_approximations
    S hGeom s p k Q coord N hNtop
  intro theta hTheta hSupport hDeck
  obtain ⟨a,hSame,_,_,hBound⟩ := hCores theta hTheta hSupport hDeck
  refine ⟨a,hSame,?_⟩
  intro l
  simpa only [hSame] using hBound l


/-- The original weak-jet return is invoked with the uniform native cores
supplied by the actual frames of this same Raw.  Both the tensor coordinates
and the resulting original Sobolev vector are retained literally. -/
theorem actual_source_frames_return_the_same_full_axis_weak_jets
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (s : Completion.Surface disk) (p k r : ℕ),
      let C := S.atlas.charts s
      let V := Model 4
      let U := ASDGeometry.uniformizingSource S.completion ν C.chart
      let Fc := ContinuousMultilinearMap ℝ (fun _ : Fin p => V) ASDAdjoint.AdjointModel
      let A := EuclideanSpace ℝ
        (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) p)
      let Ar := EuclideanSpace ℝ (Fin r)
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart
      let pc := fun z : Z => ASDAdjoint.coverPoint ν C.chart z
      let Core := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k
      ∃ coord : Fc ≃L[ℝ] A,
        (∀ (v : Fc)
          (i : TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) p),
          (coord v).ofLp i =
            ((stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel).repr
              (v (fun j => EuclideanSpace.single (i.1 j) (1 : ℝ)))).ofLp i.2) ∧
      ∀ (e : A ≃ₗᵢ[ℝ] Ar)
        (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) × (Ar ≃ₗᵢ[ℝ] Ar))) [Fintype Gamma],
        (∀ j : ℤ, ∃ (h : Gamma)
          (rho : ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel),
          (∀ z, h.val.1 z = ASDAdjoint.deckCoordinates ν j z) ∧
          (∀ a, rho a = C.isotropy j a) ∧
          ∀ T : Fc, h.val.2 (e (coord T)) = e (coord
            (rho.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
              (T.compContinuousLinearMap (fun _ =>
                h.val.1.symm.toContinuousLinearEquiv.toContinuousLinearMap))))) →
        ∀ (radius : ℝ), 0 < radius →
          Metric.closedBall 0 radius ⊆
            {z : V | ∀ i : Fin 4, z.ofLp i ∈ Ioo (-Real.pi) Real.pi} →
          Metric.ball 0 radius ⊆ U →
        ∀ (Q : Set V), IsCompact Q → Q ⊆ Metric.ball 0 radius →
          (∀ h : Gamma, MapsTo (h.val.1 : V → V) Q Q) →
        ∀ (ρ : V → ℝ), ContinuousOn ρ (Metric.closedBall 0 radius) →
          (∀ z ∈ Metric.closedBall 0 radius, 0 < ρ z) →
          (∀ h : Gamma, ∀ z ∈ Metric.ball 0 radius, ρ (h.val.1 z) = ρ z) →
        let μ := (volume : Measure V).restrict (Metric.ball 0 radius)
        let nativeRho := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
          (S.metricData.normalConnections s)
        let coverQ := (Measure.comap (Subtype.val : Z → V)
          ((volume : Measure V).withDensity (fun z => ENNReal.ofReal (nativeRho z)))).restrict
            (Subtype.val ⁻¹' Q)
        ∀ jets : Word → Lp Ar 2 μ,
          (∀ h : Gamma, (fun z => h.val.2 (jets [] (h.val.1.symm z))) =ᵐ[μ]
            fun z => jets [] z) →
          OrderedWeakJets (Metric.ball 0 radius) k jets →
          ∃ (Kc : Set V) (theta : ℕ → V → Fc)
            (limitJets : Word → Lp A 2 μ) (approx : Word → ℕ → Lp A 2 μ),
            IsCompact Kc ∧ Kc ⊆ U ∧
            (∀ n, ContDiff ℝ ∞ (theta n) ∧ tsupport (theta n) ⊆ Kc) ∧
            (∀ (n : ℕ) (j : ℤ) (z : V) (v : Fin p → V),
              theta n (ASDAdjoint.deckCoordinates ν j z)
                (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) z (v o)) =
                  C.isotropy j (theta n z v)) ∧
            (∀ word, word.length ≤ k →
              ((fun z => limitJets word z) =ᵐ[(volume : Measure V).restrict Q]
                fun z => e.symm (jets word z)) ∧
              (∀ n, (fun z => approx word n z) =ᵐ[μ]
                axisOrdered word (coord ∘ theta n)) ∧
              Tendsto (approx word) atTop (𝓝 (limitJets word))) ∧
            ∃ a : ℕ → Core,
              (∀ n, (a n).val.val = actualOriginalCoverTensorDescend S hGeom s p (theta n)) ∧
              ∃ x : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
                S.measure S.reference.val.val S.nativeAdjoint p k,
                Tendsto (fun n => ASDDomains.ofCore S.bundle S.adjoint S.atlas
                  S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k (a n))
                  atTop (𝓝 x) ∧
                ((fun z : Z => (x : ASDDomains.JetSpace S.measure p k) 0 (pc z))
                  =ᵐ[coverQ] fun z => CFCMetricReadout.originalTensorReadout
                    ASDAdjoint.AdjointModel S.metricData.metric (pc z)
                    ASDDomains.coefficientBasis
                    (actualOriginalCoverTensorReturnAt S hGeom s z p
                      (coord.symm (e.symm (jets [] z.val))))) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro s p k r C V U Fc A Ar Z pc Core
  obtain ⟨coord,hCoord,hNative⟩ :=
    actual_source_frames_supply_the_same_uniform_native_core_returns S hFrame hGeom s p
  refine ⟨coord,hCoord,?_⟩
  intro e Gamma _ hDeckCoding
  exact same_full_axis_weak_jets_return_through_the_actual_uniform_native_cores
    S hGeom hP s p k r coord e Gamma hDeckCoding (hNative k)

/-- The original weak-jet return is invoked with the uniform native cores
supplied by the actual frames of this same Raw.  Both the tensor coordinates
and the resulting original Sobolev vector are retained literally. -/
theorem actual_source_frames_return_the_same_centered_full_axis_weak_jets
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (s : Completion.Surface disk) (p k r : ℕ),
      let C := S.atlas.charts s
      let V := Model 4
      let U := ASDGeometry.uniformizingSource S.completion nu C.chart
      let Fc := ContinuousMultilinearMap ℝ (fun _ : Fin p => V) ASDAdjoint.AdjointModel
      let A := EuclideanSpace ℝ
        (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) p)
      let Ar := EuclideanSpace ℝ (Fin r)
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart
      let pc := fun z : Z => ASDAdjoint.coverPoint nu C.chart z
      let Core := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k
      ∃ coord : Fc ≃L[ℝ] A,
        (∀ (v : Fc)
          (i : TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) p),
          (coord v).ofLp i =
            ((stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel).repr
              (v (fun j => EuclideanSpace.single (i.1 j) (1 : ℝ)))).ofLp i.2) ∧
      ∀ (e : A ≃ₗᵢ[ℝ] Ar)
        (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) × (Ar ≃ₗᵢ[ℝ] Ar))) [Fintype Gamma]
        (center : V),
        (∀ h : Gamma, h.val.1 center = center) →
        (∀ j : ℤ, ∃ (h : Gamma)
          (rho : ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel),
          (∀ z, h.val.1 z = ASDAdjoint.deckCoordinates nu j z) ∧
          (∀ a, rho a = C.isotropy j a) ∧
          ∀ T : Fc, h.val.2 (e (coord T)) = e (coord
            (rho.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
              (T.compContinuousLinearMap (fun _ =>
                h.val.1.symm.toContinuousLinearEquiv.toContinuousLinearMap))))) →
        ∀ (radius : ℝ), 0 < radius →
          Metric.closedBall 0 radius ⊆
            {z : V | ∀ i : Fin 4, z.ofLp i ∈ Ioo (-Real.pi) Real.pi} →
          (fun z : V => center+z) '' Metric.ball 0 radius ⊆ U →
        ∀ (Q : Set V), IsCompact Q → Q ⊆ Metric.ball 0 radius →
          (∀ h : Gamma, MapsTo (h.val.1 : V → V) Q Q) →
        let flat := (volume : Measure V).restrict (Metric.ball 0 radius)
        let originalQ := (fun z : V => center+z) '' Q
        let nativeRho := actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
          (S.metricData.normalConnections s)
        let coverQ := (Measure.comap (Subtype.val : Z → V)
          ((volume : Measure V).withDensity (fun z => ENNReal.ofReal (nativeRho z)))).restrict
            (Subtype.val ⁻¹' originalQ)
        ∀ jets : List (Fin 4) → Lp Ar 2 flat,
          (∀ h : Gamma, (fun z => h.val.2 (jets [] (h.val.1.symm z))) =ᵐ[flat]
            fun z => jets [] z) →
          OrderedWeakJets (Metric.ball 0 radius) k jets →
          ∃ (Kc : Set V) (theta : ℕ → V → Fc),
            IsCompact Kc ∧ Kc ⊆ U ∧
            (∀ n, ContDiff ℝ ∞ (theta n) ∧ tsupport (theta n) ⊆ Kc) ∧
            (∀ (n : ℕ) (j : ℤ) (z : V) (v : Fin p → V),
              theta n (ASDAdjoint.deckCoordinates nu j z)
                (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates nu j) z (v o)) =
                  C.isotropy j (theta n z v)) ∧
            ∃ a : ℕ → Core,
              (∀ n, (a n).val.val = actualOriginalCoverTensorDescend S hGeom s p (theta n)) ∧
              ∃ x : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
                S.measure S.reference.val.val S.nativeAdjoint p k,
                Tendsto (fun n => ASDDomains.ofCore S.bundle S.adjoint S.atlas
                  S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k (a n))
                  atTop (𝓝 x) ∧
                ((fun z : Z => (x : ASDDomains.JetSpace S.measure p k) 0 (pc z))
                  =ᵐ[coverQ] fun z => CFCMetricReadout.originalTensorReadout
                    ASDAdjoint.AdjointModel S.metricData.metric (pc z)
                    ASDDomains.coefficientBasis
                    (actualOriginalCoverTensorReturnAt S hGeom s z p
                      (coord.symm (e.symm (jets [] (z.val-center)))))) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro s p k r C V U Fc A Ar Z pc Core
  obtain ⟨coord,hCoord,hNative⟩ :=
    actual_source_frames_supply_the_same_uniform_native_core_returns S hFrame hGeom s p
  refine ⟨coord,hCoord,?_⟩
  intro e Gamma _ center hFix hDeckCoding
  exact same_actual_centered_full_axis_jets_return_to_the_original_native_closure
    S hGeom hP s p k r coord e Gamma center hFix hDeckCoding (hNative k)

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002FullAxisNativeClosure

end -- original noncomputable section
end -- isolated fragment
/- END fragment OriginalASDMeasuredPRO002FullAxisNativeClosure.lean -/

/- BEGIN fragment OriginalASDMeasuredPRO002DenseTensorNativeReturn.lean -/
section

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDMeasuredPRO002FullAxisNativeClosure
open OriginalASDRegularSourcePRO002HigherFullAxisSmoothApproximation
open OriginalASDRegularSourcePRO002HigherFullAxisNativeClosure
open OriginalASDRegularSourcePRO002HigherActualCoverZeroReturn
open OriginalASDRegularSourcePRO002HigherActualCoverZeroIdentification
open OriginalASDRegularSourcePRO002HigherFullAxisNativeLimitSupport
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 150000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002DenseTensorNativeReturn
universe u

/-- Dense, literal smooth tensor reads with bounded ordered coordinate maps
admit every completed local graph vector into the same original native
Sobolev closure. Both the physical cover zero read and the original ambient
support are retained. No small periodic-box radius or assumed native return
is used by this completion step. -/
theorem actual_source_frames_complete_the_same_dense_tensor_reads_in_the_native_source
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (s : Completion.Surface disk) (p : ℕ),
      let C := S.atlas.charts s
      let V := Model 4
      let U := ASDGeometry.uniformizingSource S.completion ν C.chart
      let phi := ASDGeometry.uniformizingMap S.completion ν C.chart
      let Fc := ContinuousMultilinearMap ℝ (fun _ : Fin p => V) ASDAdjoint.AdjointModel
      let A := EuclideanSpace ℝ
        (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) p)
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart
      let pc := fun z : Z => ASDAdjoint.coverPoint ν C.chart z
      ∃ coord : Fc ≃L[ℝ] A,
        (∀ (v : Fc)
          (i : TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) p),
          (coord v).ofLp i =
            ((stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel).repr
              (v (fun j => EuclideanSpace.single (i.1 j) (1 : ℝ)))).ofLp i.2) ∧
      ∀ (k : ℕ) (Q : Set V), IsCompact Q → Q ⊆ U →
        (∀ (j : ℤ) (z : V), z ∈ Q → ASDAdjoint.deckCoordinates ν j z ∈ Q) →
        let flat := (volume : Measure V).restrict Q
        let rho := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
          (S.metricData.normalConnections s)
        let cover := (Measure.comap (Subtype.val : Z → V)
          ((volume : Measure V).withDensity (fun z => ENNReal.ofReal (rho z)))).restrict
            (Subtype.val ⁻¹' Q)
        ∃ N : ENNReal, 0 < N ∧ N ≠ ⊤ ∧
          ∀ (D XL : Type*) [NormedAddCommGroup XL] [NormedSpace ℝ XL]
            (dense : D → XL), DenseRange dense →
          ∀ (theta : D → V → Fc),
            (∀ d, ContDiff ℝ ∞ (theta d)) →
            (∀ d, tsupport (theta d) ⊆ Q) →
            (∀ (d : D) (j : ℤ) (z : V) (v : Fin p → V),
              theta d (ASDAdjoint.deckCoordinates ν j z)
                (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) z (v o)) =
                  C.isotropy j (theta d z v)) →
          ∀ W : List (Fin 4) → XL →L[ℝ] Lp A 2 flat,
            (∀ word, word.length ≤ k → ∀ d,
              (fun z => W word (dense d) z) =ᵐ[flat]
                axisOrdered word (coord ∘ theta d)) →
          ∀ u : XL,
            ∃ x : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
                S.measure S.reference.val.val S.nativeAdjoint p k,
              ‖(x : ASDDomains.JetSpace S.measure p k)‖ ≤
                (((k+1 : ℕ) : ℝ) * N.toReal) *
                  ∑ j : Fin (k+1), ∑ i : Fin j.val → Fin 4, ‖W (List.ofFn i) u‖ ∧
              (∀ j : Fin (k+1), ∀ᵐ q ∂S.measure, q.val ∉ phi '' Q →
                (x : ASDDomains.JetSpace S.measure p k) j q = 0) ∧
              ((fun z : Z => (x : ASDDomains.JetSpace S.measure p k) 0 (pc z))
                =ᵐ[cover] fun z => CFCMetricReadout.originalTensorReadout
                  ASDAdjoint.AdjointModel S.metricData.metric (pc z)
                  ASDDomains.coefficientBasis
                  (actualOriginalCoverTensorReturnAt S hGeom s z p
                    (coord.symm (W [] u z.val)))) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  intro s p C V U phi Fc A Z pc
  obtain ⟨coord,hCoord,hLimits⟩ :=
    actual_source_frames_return_the_same_compact_full_axis_coordinate_limits
      S hFrame hGeom s p
  refine ⟨coord,hCoord,?_⟩
  intro k Q hQ hQU hDeckQ flat rho cover
  obtain ⟨N,hN,hNtop,hLimit⟩ := hLimits k Q hQ hQU hDeckQ
  refine ⟨N,hN,hNtop,?_⟩
  intro D XL _ _ dense hDense theta hTheta hSupport hDeck W hRead u
  obtain ⟨seq,hSeqRange,hSeq⟩ := mem_closure_iff_seq_limit.mp (hDense u)
  choose d hd using hSeqRange
  have hDenseLimit : Tendsto (fun n => dense (d n)) atTop (𝓝 u) := by
    have heq : (fun n => dense (d n)) = seq := funext hd
    rw [heq]
    exact hSeq
  have hWordLimit (word : List (Fin 4)) :
      Tendsto (fun n => W word (dense (d n))) atTop (𝓝 (W word u)) :=
    ((W word).continuous.tendsto u).comp hDenseLimit
  obtain ⟨a,hSame,x,hx,hNorm⟩ := hLimit
    (fun n => theta (d n)) (fun n => hTheta (d n))
    (fun n => hSupport (d n)) (fun n => hDeck (d n))
    (fun word n => W word (dense (d n))) (fun word => W word u)
    (fun word hw n => hRead word hw (d n)) (fun word _ => hWordLimit word)
  have hOutside := same_full_axis_native_core_limit_keeps_its_actual_ambient_support
    S hGeom s p k Q hQ hQU (fun n => theta (d n)) (fun n => hTheta (d n))
    (fun n => hSupport (d n)) (fun n => hDeck (d n)) a x hSame hx
  have hSat := same_actual_deck_invariant_cover_support_is_saturated S s Q hQU hDeckQ
  obtain ⟨_,hCover,hSub⟩ :=
    same_saturated_actual_cover_support_supplies_the_exact_restricted_measure_maps
      S hGeom hP s Q hQ hQU hSat
  obtain ⟨ret,hRet⟩ := same_cover_coordinates_have_the_actual_pointwise_native_zero_return
    S hGeom s p coord
  have hLiteral (n : ℕ) (z : Z) (v : Fin p → V) : theta (d n) z.val v =
      C.fiberIsometry z ((a n).val.val (pc z)
        (fun i => ASDAdjoint.coverTangent ν C.chart z (v i))) := by
    rw [hSame n]
    exact (actual_original_descended_tensor_cover_read S hGeom s p (theta (d n))
      (hDeck (d n)) z v).symm
  have hZero := same_actual_native_core_limit_has_the_return_of_its_coordinate_zero_limit
    S hGeom s p k coord ret hRet flat cover hCover hSub a x
    (fun n => theta (d n)) hLiteral hx
    (fun n => W [] (dense (d n))) (W [] u)
    (fun n => hRead [] (by simp) (d n)) (hWordLimit [])
  refine ⟨x,hNorm,hOutside,?_⟩
  filter_upwards [hZero] with z hz
  rw [hz,hRet]
  rfl

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002DenseTensorNativeReturn

end -- original noncomputable section
end -- isolated fragment
/- END fragment OriginalASDMeasuredPRO002DenseTensorNativeReturn.lean -/

/- BEGIN fragment OriginalASDMeasuredPRO002NativeCoordinateReturnCompletion.lean -/
section

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002HigherFullAxisNativeClosure
open OriginalASDRegularSourcePRO002HigherActualCoverZeroReturn
open OriginalASDRegularSourcePRO002HigherActualCoverZeroIdentification
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002NativeCoordinateReturnCompletion
universe u v

/-- Supported native membership with the same linear cover zero read and its
proved bound defines a bounded native return. Linearity is forced by the
original zero-jet faithfulness theorem and the actual cover measure. -/
theorem same_supported_native_coordinate_values_define_the_bounded_return
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (s : Completion.Surface disk) (p k : ℕ) (Q : Set (Model 4)),
      IsCompact Q → Q ⊆ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
      (∀ (j : ℤ) (z : Model 4), z ∈ Q → ASDAdjoint.deckCoordinates ν j z ∈ Q) →
      let C := S.atlas.charts s
      let V := Model 4
      let Fc := ContinuousMultilinearMap ℝ (fun _ : Fin p => V) ASDAdjoint.AdjointModel
      let A := EuclideanSpace ℝ
        (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) p)
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart
      let pc := fun z : Z => ASDAdjoint.coverPoint ν C.chart z
      let phi := ASDGeometry.uniformizingMap S.completion ν C.chart
      let Phys : Set (ASDGeometry.Complement S.completion) := Subtype.val ⁻¹' (phi '' Q)
      let flat := (volume : Measure V).restrict Q
      let rho := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s)
      let cover := (Measure.comap (Subtype.val : Z → V)
        ((volume : Measure V).withDensity (fun z => ENNReal.ofReal (rho z)))).restrict
          (Subtype.val ⁻¹' Q)
      let Native := originalNativeSobolevSubmodule S p k
      ∀ (coord : Fc ≃L[ℝ] A) (XL : Type v) [NormedAddCommGroup XL] [NormedSpace ℝ XL]
        (J : XL →L[ℝ] Lp A 2 flat) (bound : ℝ),
        (∀ u : XL, ∃ x : Native,
          ‖x‖ ≤ bound * ‖u‖ ∧
          (∀ l : Fin (k+1), ∀ᵐ q ∂S.measure, q ∉ Phys →
            (x : ASDDomains.JetSpace S.measure p k) l q = 0) ∧
          ((fun z : Z => (x : ASDDomains.JetSpace S.measure p k) 0 (pc z)) =ᵐ[cover]
            fun z => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
              S.metricData.metric (pc z) ASDDomains.coefficientBasis
              (actualOriginalCoverTensorReturnAt S hGeom s z p (coord.symm (J u z.val))))) →
        ∃ R : XL →L[ℝ] Native,
          (∀ u, ‖R u‖ ≤ bound * ‖u‖) ∧
          (∀ (u : XL) (l : Fin (k+1)), ∀ᵐ q ∂S.measure, q ∉ Phys →
            (R u : ASDDomains.JetSpace S.measure p k) l q = 0) ∧
          (∀ u : XL,
            ((fun z : Z => (R u : ASDDomains.JetSpace S.measure p k) 0 (pc z)) =ᵐ[cover]
              fun z => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
                S.metricData.metric (pc z) ASDDomains.coefficientBasis
                (actualOriginalCoverTensorReturnAt S hGeom s z p (coord.symm (J u z.val))))) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro s p k Q hQ hQU hInv C V Fc A Z pc phi Phys flat rho cover Native
  intro coord XL _ _ J bound hNative
  choose R hBound hOutside hZero using hNative
  obtain ⟨ret,hRet⟩ := same_cover_coordinates_have_the_actual_pointwise_native_zero_return
    S hGeom s p coord
  have hr (u : XL) :
      (fun z : Z => (R u : ASDDomains.JetSpace S.measure p k) 0 (pc z)) =ᵐ[cover]
        fun z => ret z (J u z.val) := by
    filter_upwards [hZero u] with z hz
    rw [hRet]
    exact hz
  have hSat := same_actual_deck_invariant_cover_support_is_saturated S s Q hQU hInv
  obtain ⟨_,hCover,hSub⟩ :=
    same_saturated_actual_cover_support_supplies_the_exact_restricted_measure_maps
      S hGeom hP s Q hQ hQU hSat
  have hAdd (u v : XL) : R (u+v) = R u + R v := by
    apply AdjointZeroJetFaithfulness.zeroJet_injective S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k hGeom.volume
    apply same_original_zero_reads_on_saturated_cover_and_complement_are_equal
      S hGeom hP s Q hQ hQU hSat p
    · have hJ := hSub.ae (Lp.coeFn_add (J u) (J v))
      have hN := hCover.ae (Lp.coeFn_add
        ((R u : ASDDomains.JetSpace S.measure p k) 0)
        ((R v : ASDDomains.JetSpace S.measure p k) 0))
      filter_upwards [hr (u+v),hr u,hr v,hJ,hN] with z huv hu hv hj hn
      change (R (u+v) : ASDDomains.JetSpace S.measure p k) 0 (pc z) =
        (((R u : ASDDomains.JetSpace S.measure p k) 0) +
          ((R v : ASDDomains.JetSpace S.measure p k) 0)) (pc z)
      rw [huv,hn]
      change ret z (J (u+v) z.val) =
        (R u : ASDDomains.JetSpace S.measure p k) 0 (pc z) +
        (R v : ASDDomains.JetSpace S.measure p k) 0 (pc z)
      rw [hu,hv,map_add,hj]
      change ret z (J u z.val + J v z.val) = ret z (J u z.val) + ret z (J v z.val)
      exact (ret z).map_add _ _
    · filter_upwards [hOutside (u+v) 0,hOutside u 0,hOutside v 0,
        Lp.coeFn_add ((R u : ASDDomains.JetSpace S.measure p k) 0)
          ((R v : ASDDomains.JetSpace S.measure p k) 0)] with q huv hu hv hsum
      intro hq
      change (R (u+v) : ASDDomains.JetSpace S.measure p k) 0 q =
        (((R u : ASDDomains.JetSpace S.measure p k) 0) +
          ((R v : ASDDomains.JetSpace S.measure p k) 0)) q
      rw [hsum]
      change _ = (R u : ASDDomains.JetSpace S.measure p k) 0 q +
        (R v : ASDDomains.JetSpace S.measure p k) 0 q
      rw [huv hq,hu hq,hv hq,add_zero]
  have hSmul (a : ℝ) (u : XL) : R (a • u) = a • R u := by
    apply AdjointZeroJetFaithfulness.zeroJet_injective S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k hGeom.volume
    apply same_original_zero_reads_on_saturated_cover_and_complement_are_equal
      S hGeom hP s Q hQ hQU hSat p
    · have hJ := hSub.ae (Lp.coeFn_smul a (J u))
      have hN := hCover.ae (Lp.coeFn_smul a
        ((R u : ASDDomains.JetSpace S.measure p k) 0))
      filter_upwards [hr (a • u),hr u,hJ,hN] with z hau hu hj hn
      change (R (a • u) : ASDDomains.JetSpace S.measure p k) 0 (pc z) =
        (a • ((R u : ASDDomains.JetSpace S.measure p k) 0)) (pc z)
      rw [hau,hn]
      change ret z (J (a • u) z.val) =
        a • (R u : ASDDomains.JetSpace S.measure p k) 0 (pc z)
      rw [hu,map_smul,hj]
      change ret z (a • J u z.val) = a • ret z (J u z.val)
      exact (ret z).map_smul a _
    · filter_upwards [hOutside (a • u) 0,hOutside u 0,
        Lp.coeFn_smul a ((R u : ASDDomains.JetSpace S.measure p k) 0)] with q hau hu hs
      intro hq
      change (R (a • u) : ASDDomains.JetSpace S.measure p k) 0 q =
        (a • ((R u : ASDDomains.JetSpace S.measure p k) 0)) q
      rw [hs]
      change _ = a • (R u : ASDDomains.JetSpace S.measure p k) 0 q
      rw [hau hq,hu hq,smul_zero]
  let Rlin : XL →ₗ[ℝ] Native :=
    { toFun := R
      map_add' := hAdd
      map_smul' := fun a u => by simpa only [RingHom.id_apply] using hSmul a u }
  exact ⟨Rlin.mkContinuous bound hBound,hBound,hOutside,hZero⟩

/-- The native source and the supplied SourceSet carrier have exactly the
same elements. The bounded transfer preserves every jet slot and the given
IX; it chooses no new source realization. -/
theorem same_native_source_return_transfers_to_the_given_source_carrier
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    let Native := originalNativeSobolevSubmodule S 1 1
    ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1)),
      (SX : Set (ASDLinearization.SourceSpace S.measure 1)) =
        ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1 →
    ∀ (IX : X ≃L[ℝ] SX),
      ∃ transfer : Native →L[ℝ] X,
        ∀ x : Native, (IX (transfer x) : ASDLinearization.SourceSpace S.measure 1) = x.val := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro Native X _ _ SX hSX IX
  let toSX : Native →ₗ[ℝ] SX :=
    { toFun := fun x => ⟨x.val,by
        change x.val ∈ (SX : Set (ASDLinearization.SourceSpace S.measure 1))
        rw [hSX]
        exact x.property⟩
      map_add' := by intro x y; apply Subtype.ext; rfl
      map_smul' := by intro a x; apply Subtype.ext; rfl }
  let toSXL : Native →L[ℝ] SX := toSX.mkContinuous 1 (fun x => by
    change ‖x.val‖ ≤ 1 * ‖x‖
    simp)
  refine ⟨IX.symm.toContinuousLinearMap.comp toSXL,?_⟩
  intro x
  exact congrArg Subtype.val (IX.apply_symm_apply (toSX x))

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002NativeCoordinateReturnCompletion

end -- original noncomputable section
end -- isolated fragment
/- END fragment OriginalASDMeasuredPRO002NativeCoordinateReturnCompletion.lean -/

/- BEGIN fragment OriginalASDMeasuredPRO002AffineBodyFirstReads.lean -/
section

noncomputable section
open Set Function Filter MeasureTheory ContinuousLinearMap
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open OriginalASDRegularSourcePRO002BodyNativeReturnCompletion
open OriginalASDRegularSourcePRO002BodyFourierSmoothCores
open scoped Topology ContDiff ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

open private firstDeriv from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAdjointAndHigherBodyGraph

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AffineBodyFirstReads

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
abbrev V := Model 4
abbrev BodyDenseCoefficients := ActualBodyFourierIndex →₀ ℝ

/-- Literal finite sums of the original Riesz parent's Fourier cores. -/
def bodyDenseSmooth (c : BodyDenseCoefficients) : V → BodyValue :=
  fun x => ∑ i ∈ c.support, c i • actualBodyFourierSmooth i x

theorem bodyDenseSmooth_smooth (c : BodyDenseCoefficients) :
    ContDiff ℝ ∞ (bodyDenseSmooth c) := by
  classical
  exact ContDiff.sum fun i _ =>
    (actualBodyFourierSmooth_smooth i).const_smul (c i)

private theorem dense_linear_read
    (J : actualRieszFirstBodyGraph →L[ℝ] PeriodicBodyL2)
    (f : ActualBodyFourierIndex → PeriodicBodyTorus → BodyValue)
    (h : ∀ i, (fun z => J (actualBodyFourierCore i) z) =ᵐ[volume] f i)
    (c : BodyDenseCoefficients) :
    (fun z => J (actualBodyFourierCoefficients c) z) =ᵐ[volume]
      fun z => ∑ i ∈ c.support, c i • f i z := by
  classical
  have hterm (i : ActualBodyFourierIndex) :
      (fun z => (c i • J (actualBodyFourierCore i) : PeriodicBodyL2) z) =ᵐ[volume]
        fun z => c i • f i z := by
    filter_upwards [Lp.coeFn_smul (c i) (J (actualBodyFourierCore i)),h i]
      with z hz hi
    rw [hz]
    change c i • J (actualBodyFourierCore i) z = _
    rw [hi]
  have hsum := Lp.coeFn_fun_finsetSum c.support
    (fun i => c i • J (actualBodyFourierCore i))
  have heq : J (actualBodyFourierCoefficients c) =
      ∑ i ∈ c.support, c i • J (actualBodyFourierCore i) := by
    simp only [actualBodyFourierCoefficients,Finsupp.linearCombination_apply,
      Finsupp.sum,map_sum,map_smul]
  rw [heq]
  filter_upwards [hsum,eventuallyEq_sum (s := c.support) (fun i _ => hterm i)] with z hs ht
  exact hs.trans (by simpa only [Finset.sum_apply] using ht)

theorem bodyDenseSmooth_zero_read (c : BodyDenseCoefficients) :
    (fun z => actualRieszFirstBodyValue (actualBodyFourierCoefficients c) z)
      =ᵐ[(volume : Measure PeriodicBodyTorus)]
        fun z => bodyDenseSmooth c (physicalBoxRead z) :=
  dense_linear_read actualRieszFirstBodyValue
    (fun i z => actualBodyFourierSmooth i (physicalBoxRead z))
    same_actual_body_fourier_core_has_its_smooth_zero_read c

theorem bodyDenseSmooth_first_read (c : BodyDenseCoefficients) (j : Fin 4) :
    (fun z => firstDeriv j (actualBodyFourierCoefficients c) z)
      =ᵐ[(volume : Measure PeriodicBodyTorus)]
        fun z => fderiv ℝ (bodyDenseSmooth c) (physicalBoxRead z)
          (EuclideanSpace.single j (1 : ℝ)) := by
  classical
  have h := dense_linear_read (firstDeriv j)
    (fun i z => fderiv ℝ (actualBodyFourierSmooth i) (physicalBoxRead z)
      (EuclideanSpace.single j (1 : ℝ)))
    (fun i => same_actual_body_fourier_core_has_its_smooth_first_reads i j) c
  filter_upwards [h] with z hz
  rw [hz]
  have hd := HasFDerivAt.fun_sum (u := c.support)
    (fun (i : ActualBodyFourierIndex) (_ : i ∈ c.support) =>
      (((actualBodyFourierSmooth_smooth i).differentiable (by simp)
        (physicalBoxRead z)).hasFDerivAt).const_smul (c i))
  have hd' : fderiv ℝ (bodyDenseSmooth c) (physicalBoxRead z) =
      ∑ i ∈ c.support, c i • fderiv ℝ (actualBodyFourierSmooth i) (physicalBoxRead z) :=
    hd.fderiv
  rw [hd']
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]

section Scalar
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The actual scalar multiplier, including its pointwise representative. -/
def compactScalarL2 (μ : Measure V) (a : V → ℝ)
    (ha : Continuous a) (hcompact : HasCompactSupport a) :
    Lp F 2 μ →L[ℝ] Lp F 2 μ := by
  letI : ENNReal.HolderTriple ∞ 2 2 := ⟨by simp⟩
  let mul : ℝ →L[ℝ] F →L[ℝ] F := ContinuousLinearMap.lsmul ℝ ℝ
  exact mul.holderL μ ∞ 2 2 ((ha.memLp_top_of_hasCompactSupport hcompact μ).toLp a)

theorem compactScalarL2_value (μ : Measure V) (a : V → ℝ)
    (ha : Continuous a) (hcompact : HasCompactSupport a) (f : Lp F 2 μ) :
    (fun x => compactScalarL2 μ a ha hcompact f x) =ᵐ[μ]
      fun x => a x • f x := by
  letI : ENNReal.HolderTriple ∞ 2 2 := ⟨by simp⟩
  let mul : ℝ →L[ℝ] F →L[ℝ] F := ContinuousLinearMap.lsmul ℝ ℝ
  let h := ha.memLp_top_of_hasCompactSupport hcompact μ
  filter_upwards [mul.coeFn_holder (r := 2) (h.toLp a) f,h.coeFn_toLp]
    with x hx ha
  change mul.holder 2 (h.toLp a) f x = _
  rw [hx,ha]
  rfl

end Scalar

/-- A finite-measure affine Haar chart transfers any original torus almost
everywhere equality back to the same retained physical Q. -/
private theorem affine_chart_transfers_ae
    {A : Type*} [MeasurableSpace A] (μA : Measure A)
    (Q : Set V) (chart : A → V) (back : V → A)
    (hEmb : MeasurableEmbedding chart) (mass : ℝ≥0∞) (hmass : mass ≠ 0)
    (hMP : MeasurePreserving chart (μA.restrict (chart ⁻¹' Q))
      (mass • (volume : Measure V).restrict Q))
    (hLeft : ∀ z, back (chart z) = z)
    (P : A → Prop) (hP : ∀ᵐ z ∂μA, P z) :
    ∀ᵐ x ∂(volume : Measure V).restrict Q, P (back x) := by
  apply (Measure.ae_ennreal_smul_measure_iff hmass).mp
  rw [← hMP.map_eq]
  apply hEmb.ae_map_iff.mpr
  filter_upwards [ae_restrict_of_ae hP] with z hz
  simpa only [hLeft] using hz

/-- The same retained affine chart, the actual compact cutoff and the original
Fourier graph supply bounded zero and first derivative reads. The constructor
uses the published affine Haar read; no native return is supplied as a premise. -/
theorem same_actual_affine_cutoff_body_has_bounded_dense_zero_and_first_reads
    (x0 : V) (L : V ≃L[ℝ] V)
    (hJac : 0 < |LinearMap.det L.toLinearEquiv.toLinearMap|)
    (hMap : Measure.map (fun x : V => x0 + L x) (volume : Measure V) =
      ENNReal.ofReal |LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹ • volume)
    (Q : Set V) (hQ : IsCompact Q)
    (hBox : Q ⊆ (fun x : V => x0 + L x) ''
      {x : V | ∀ i : Fin 4, x.ofLp i ∈ Ioc (-Real.pi) Real.pi})
    (eta : V → ℝ) (hEta : ContDiff ℝ ∞ eta)
    (hEtaCompact : HasCompactSupport eta) (hEtaSupport : tsupport eta ⊆ Q)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : BodyValue →L[ℝ] F) :
    let flat := (volume : Measure V).restrict Q
    let back := fun x : V => L.symm (x-x0)
    let theta := fun (c : BodyDenseCoefficients) (x : V) =>
      eta x • B (bodyDenseSmooth c (back x))
    ∃ J : actualRieszFirstBodyGraph →L[ℝ] Lp F 2 flat,
    ∃ W : Fin 4 → actualRieszFirstBodyGraph →L[ℝ] Lp F 2 flat,
      (∀ c, ContDiff ℝ ∞ (theta c)) ∧
      (∀ c, tsupport (theta c) ⊆ Q) ∧
      (∀ c, (fun x => J (actualBodyFourierCoefficients c) x) =ᵐ[flat] theta c) ∧
      (∀ (c : BodyDenseCoefficients) (j : Fin 4),
        (fun x => W j (actualBodyFourierCoefficients c) x) =ᵐ[flat]
          fun x => fderiv ℝ (theta c) x (EuclideanSpace.single j (1 : ℝ))) := by
  classical
  intro flat back theta
  let coord := fun x : V => x0 + L x
  let chart := coord ∘ physicalBoxRead
  let chartInv := fun x : V => physicalToTorus (back x)
  let mass : ℝ := ((2 * Real.pi)^4)⁻¹ *
    |LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹
  obtain ⟨hEmb,hMP,hLeft,hRight,read,ret,hRead,hRet,hRetNorm,hReadNorm,hReadRet,hRetRead⟩ :=
    OriginalASDScalarSameAffineHaarChartReadsAndReturnsItsPhysicalL2.the_same_affine_physical_Haar_chart_has_its_exact_measured_read_and_return
      BodyValue x0 L hJac hMap Q hQ hBox
  have hMass : 0 < mass := mul_pos (inv_pos.mpr (pow_pos (mul_pos (by norm_num)
    Real.pi_pos) _)) (inv_pos.mpr hJac)
  have hPull {P : PeriodicBodyTorus → Prop} (hP : ∀ᵐ z ∂(volume : Measure PeriodicBodyTorus), P z) :
      ∀ᵐ x ∂flat, P (chartInv x) :=
    affine_chart_transfers_ae volume Q chart chartInv hEmb (ENNReal.ofReal mass)
      (ne_of_gt (ENNReal.ofReal_pos.mpr hMass)) hMP hLeft P hP
  have hBoxRead (x : V) (hx : x ∈ Q) : physicalBoxRead (chartInv x) = back x := by
    have h := congrArg (fun y : V => L.symm (y-x0)) (hRight x hx)
    change L.symm (x0 + L (physicalBoxRead (chartInv x)) - x0) = back x at h
    simpa only [add_sub_cancel_left,ContinuousLinearEquiv.symm_apply_apply] using h
  let readB : PeriodicBodyL2 →L[ℝ] Lp F 2 flat := (B.compLpL 2 flat).comp read
  have hReadB (u : PeriodicBodyL2) : (fun x => readB u x) =ᵐ[flat]
      fun x => B (u (chartInv x)) := by
    filter_upwards [B.coeFn_compLpL (read u),hRead u] with x hb hr
    change B.compLpL 2 flat (read u) x = _
    rw [hb,hr]
    rfl
  let Z := readB.comp actualRieszFirstBodyValue
  let D := fun i : Fin 4 => readB.comp (firstDeriv i)
  have hz (c : BodyDenseCoefficients) :
      (fun x => Z (actualBodyFourierCoefficients c) x) =ᵐ[flat]
        fun x => B (bodyDenseSmooth c (back x)) := by
    filter_upwards [hReadB (actualRieszFirstBodyValue (actualBodyFourierCoefficients c)),
      hPull (bodyDenseSmooth_zero_read c),ae_restrict_mem hQ.measurableSet]
      with x hr hf hx
    change (readB (actualRieszFirstBodyValue (actualBodyFourierCoefficients c))) x = _
    exact hr.trans (by rw [hf,hBoxRead x hx])
  have hd (c : BodyDenseCoefficients) (i : Fin 4) :
      (fun x => D i (actualBodyFourierCoefficients c) x) =ᵐ[flat]
        fun x => B (fderiv ℝ (bodyDenseSmooth c) (back x)
          (EuclideanSpace.single i (1 : ℝ))) := by
    filter_upwards [hReadB (firstDeriv i (actualBodyFourierCoefficients c)),
      hPull (bodyDenseSmooth_first_read c i),ae_restrict_mem hQ.measurableSet]
      with x hr hf hx
    change (readB (firstDeriv i (actualBodyFourierCoefficients c))) x = _
    exact hr.trans (by rw [hf,hBoxRead x hx])
  let M := compactScalarL2 (F := F) flat eta hEta.continuous hEtaCompact
  let deta := fun j : Fin 4 => fun x : V => fderiv ℝ eta x (EuclideanSpace.single j (1 : ℝ))
  have hdeta (j : Fin 4) : Continuous (deta j) :=
    (hEta.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdetaCompact (j : Fin 4) : HasCompactSupport (deta j) :=
    hEtaCompact.fderiv_apply ℝ (EuclideanSpace.single j (1 : ℝ))
  let Md := fun j => compactScalarL2 (F := F) flat (deta j) (hdeta j) (hdetaCompact j)
  let coeff := fun j i : Fin 4 => (L.symm (EuclideanSpace.single j (1 : ℝ))).ofLp i
  let J := M.comp Z
  let W := fun j : Fin 4 => (Md j).comp Z +
    ∑ i : Fin 4, coeff j i • M.comp (D i)
  refine ⟨J,W,?_,?_,?_,?_⟩
  · intro c
    exact hEta.smul (B.contDiff.comp ((bodyDenseSmooth_smooth c).comp
      (L.symm.contDiff.comp (contDiff_id.sub contDiff_const))))
  · intro c
    exact (tsupport_smul_subset_left eta (fun x => B (bodyDenseSmooth c (back x)))).trans hEtaSupport
  · intro c
    filter_upwards [compactScalarL2_value flat eta hEta.continuous hEtaCompact
      (Z (actualBodyFourierCoefficients c)),hz c] with x hm hx
    change M (Z _) x = _
    rw [hm,hx]
  · intro c j
    let u := actualBodyFourierCoefficients c
    have hMZ := compactScalarL2_value flat (deta j) (hdeta j) (hdetaCompact j) (Z u)
    have hMD (i : Fin 4) := compactScalarL2_value flat eta hEta.continuous hEtaCompact (D i u)
    have hterm (i : Fin 4) :
        (fun x => (coeff j i • M (D i u) : Lp F 2 flat) x) =ᵐ[flat]
          fun x => coeff j i • (eta x • B (fderiv ℝ (bodyDenseSmooth c) (back x)
            (EuclideanSpace.single i (1 : ℝ)))) := by
      filter_upwards [Lp.coeFn_smul (coeff j i) (M (D i u)),hMD i,hd c i]
        with x hs hm hx
      rw [hs]
      change coeff j i • M (D i u) x = _
      rw [hm,hx]
    filter_upwards [Lp.coeFn_add (Md j (Z u)) (∑ i : Fin 4, coeff j i • M (D i u)),
      Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin 4 => coeff j i • M (D i u)),
      ae_all_iff.mpr hterm,hMZ,hz c] with x ha hs ht hm hx
    have hBack : HasFDerivAt back L.symm.toContinuousLinearMap x :=
      L.symm.toContinuousLinearMap.hasFDerivAt.comp x (hasFDerivAt_id x |>.sub_const x0)
    have hB := B.hasFDerivAt.comp x
      (((bodyDenseSmooth_smooth c).differentiable (by simp) (back x)).hasFDerivAt.comp x hBack)
    have hTheta := ((hEta.differentiable (by simp) x).hasFDerivAt).smul hB
    have hExpand : L.symm (EuclideanSpace.single j (1 : ℝ)) =
        ∑ i : Fin 4, coeff j i • EuclideanSpace.single i (1 : ℝ) := by
      symm
      simpa only [coeff,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr
          (L.symm (EuclideanSpace.single j (1 : ℝ)))
    simp only [W,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]
    rw [ha]
    simp only [Pi.add_apply]
    rw [hs,hm,hx]
    change deta j x • B (bodyDenseSmooth c (back x)) +
      (∑ i : Fin 4, (coeff j i • M (D i u) : Lp F 2 flat) x) = _
    simp only [ht]
    have hTheta' : fderiv ℝ (theta c) x =
        eta x • B.comp ((fderiv ℝ (bodyDenseSmooth c) (back x)).comp L.symm.toContinuousLinearMap) +
          (fderiv ℝ eta x).smulRight (B (bodyDenseSmooth c (back x))) := hTheta.fderiv
    rw [hTheta']
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,deta]
    change deta j x • B (bodyDenseSmooth c (back x)) +
      (∑ i : Fin 4, coeff j i • eta x • B (fderiv ℝ (bodyDenseSmooth c) (back x)
        (EuclideanSpace.single i (1 : ℝ)))) =
      eta x • B (fderiv ℝ (bodyDenseSmooth c) (back x)
        (L.symm (EuclideanSpace.single j (1 : ℝ)))) +
        deta j x • B (bodyDenseSmooth c (back x))
    rw [hExpand]
    simp only [map_sum,map_smul,Finset.smul_sum]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by rw [smul_comm])

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AffineBodyFirstReads

end -- original noncomputable section
end -- isolated fragment
/- END fragment OriginalASDMeasuredPRO002AffineBodyFirstReads.lean -/

/- BEGIN fragment OriginalASDMeasuredPRO002FiniteDeckFirstReads.lean -/
section

noncomputable section
open Set Function Filter MeasureTheory ContinuousLinearMap
open scoped Topology ContDiff InnerProductSpace BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002FiniteDeckFirstReads

abbrev V := EuclideanSpace ℝ (Fin 4)

section
variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Group G] [Fintype G]
  (D : G →* (V ≃ₗᵢ[ℝ] V)) (R : G →* (F ≃ₗᵢ[ℝ] F))

def deckSmoothAction (g : G) (f : V → F) : V → F :=
  fun x => R g (f ((D g).symm x))

def deckSmoothAverage (f : V → F) : V → F :=
  fun x => (Fintype.card G : ℝ)⁻¹ • ∑ g : G, deckSmoothAction D R g f x

theorem deckSmoothAction_smooth (g : G) (f : V → F) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (deckSmoothAction D R g f) :=
  (R g).toContinuousLinearEquiv.contDiff.comp
    (hf.comp (D g).symm.toContinuousLinearEquiv.contDiff)

theorem deckSmoothAverage_smooth (f : V → F) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (deckSmoothAverage D R f) := by
  exact contDiff_const.smul
    (ContDiff.sum fun g _ => deckSmoothAction_smooth D R g f hf)

theorem deckSmoothAction_mul (g h : G) (f : V → F) :
    deckSmoothAction D R g (deckSmoothAction D R h f) =
      deckSmoothAction D R (g*h) f := by
  funext x
  simp only [deckSmoothAction,map_mul]
  rfl

theorem deckSmoothAverage_equivariant (g : G) (f : V → F) (x : V) :
    deckSmoothAverage D R f (D g x) = R g (deckSmoothAverage D R f x) := by
  classical
  have hFixed (y : V) : deckSmoothAction D R g (deckSmoothAverage D R f) y =
      deckSmoothAverage D R f y := by
    change R g ((Fintype.card G : ℝ)⁻¹ •
      ∑ h : G, deckSmoothAction D R h f ((D g).symm y)) = _
    rw [map_smul,map_sum]
    change (Fintype.card G : ℝ)⁻¹ •
      ∑ h : G, deckSmoothAction D R g (deckSmoothAction D R h f) y = _
    simp only [deckSmoothAction_mul]
    exact congrArg ((Fintype.card G : ℝ)⁻¹ • ·)
      (Equiv.sum_comp (Equiv.mulLeft g) (fun h => deckSmoothAction D R h f y))
  have h := hFixed (D g x)
  change R g (deckSmoothAverage D R f ((D g).symm (D g x))) = _ at h
  simpa only [LinearIsometryEquiv.symm_apply_apply] using h.symm

theorem deckSmoothAverage_support (Q : Set V) (hQ : IsClosed Q)
    (hInv : ∀ g : G, MapsTo (D g : V → V) Q Q)
    (f : V → F) (hs : tsupport f ⊆ Q) :
    tsupport (deckSmoothAverage D R f) ⊆ Q := by
  classical
  apply closure_minimal _ hQ
  intro x hx
  by_contra hnot
  have hZero (g : G) : deckSmoothAction D R g f x = 0 := by
    have hPre : (D g).symm x ∉ tsupport f := by
      intro h
      have hxQ := hInv g (hs h)
      rw [LinearIsometryEquiv.apply_symm_apply] at hxQ
      exact hnot hxQ
    simp only [deckSmoothAction,image_eq_zero_of_notMem_tsupport hPre,map_zero]
  apply hx
  simp only [deckSmoothAverage,hZero,Finset.sum_const_zero,smul_zero]

variable (μ : Measure V)
  (hMP : ∀ g : G, MeasurePreserving ((D g).symm : V → V) μ μ)

def deckL2Action (g : G) : Lp F 2 μ →L[ℝ] Lp F 2 μ :=
  (((R g).toContinuousLinearEquiv.toContinuousLinearMap).compLpL 2 μ).comp
    (Lp.compMeasurePreservingₗᵢ ℝ ((D g).symm : V → V)
      (hMP g)).toContinuousLinearMap

theorem deckL2Action_value (g : G) (f : Lp F 2 μ) :
    (fun x => deckL2Action D R μ hMP g f x) =ᵐ[μ]
      fun x => R g (f ((D g).symm x)) := by
  let mp := hMP g
  let pull : Lp F 2 μ →L[ℝ] Lp F 2 μ :=
    (Lp.compMeasurePreservingₗᵢ ℝ ((D g).symm : V → V) mp).toContinuousLinearMap
  let target := (R g).toContinuousLinearEquiv.toContinuousLinearMap
  filter_upwards [target.coeFn_compLpL (pull f),Lp.coeFn_compMeasurePreserving f mp]
    with x ht hp
  change target.compLpL 2 μ (pull f) x = _
  rw [ht]
  change R g (Lp.compMeasurePreserving ((D g).symm : V → V) mp f x) = _
  rw [hp]
  rfl

def deckL2Average : Lp F 2 μ →L[ℝ] Lp F 2 μ :=
  (Fintype.card G : ℝ)⁻¹ • ∑ g : G, deckL2Action D R μ hMP g

theorem deckL2Average_value (f : Lp F 2 μ) :
    (fun x => deckL2Average D R μ hMP f x) =ᵐ[μ] deckSmoothAverage D R f := by
  classical
  have ha := ae_all_iff.mpr (fun g : G => deckL2Action_value D R μ hMP g f)
  filter_upwards [Lp.coeFn_smul (Fintype.card G : ℝ)⁻¹
    (∑ g : G, deckL2Action D R μ hMP g f),
    Lp.coeFn_fun_finsetSum Finset.univ (fun g : G => deckL2Action D R μ hMP g f),ha]
    with x hsm hsum hall
  simp only [deckL2Average,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply]
  rw [hsm]
  simp only [Pi.smul_apply]
  rw [hsum]
  change (Fintype.card G : ℝ)⁻¹ • ∑ g : G, deckL2Action D R μ hMP g f x = _
  simp only [hall,deckSmoothAverage,deckSmoothAction]

theorem deckL2Action_of_smooth_read (g : G) (J : Lp F 2 μ)
    (f : V → F) (hJ : (fun x => J x) =ᵐ[μ] f) :
    (fun x => deckL2Action D R μ hMP g J x) =ᵐ[μ] deckSmoothAction D R g f := by
  filter_upwards [deckL2Action_value D R μ hMP g J,
    (hMP g).quasiMeasurePreserving.ae hJ]
    with x hx hp
  rw [hx,hp]
  rfl

theorem deckSmoothAction_first_derivative (g : G) (f : V → F)
    (hf : ContDiff ℝ ∞ f) (x : V) (j : Fin 4) :
    fderiv ℝ (deckSmoothAction D R g f) x (EuclideanSpace.single j (1 : ℝ)) =
      ∑ i : Fin 4,
        ((D g).symm (EuclideanSpace.single j (1 : ℝ))).ofLp i •
          R g (fderiv ℝ f ((D g).symm x) (EuclideanSpace.single i (1 : ℝ))) := by
  let d := (D g).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let r := (R g).toContinuousLinearEquiv.toContinuousLinearMap
  have hDer := r.hasFDerivAt.comp x
    (((hf.differentiable (by simp) (d x)).hasFDerivAt).comp x d.hasFDerivAt)
  have hRead : fderiv ℝ (deckSmoothAction D R g f) x =
      r.comp ((fderiv ℝ f (d x)).comp d) := hDer.fderiv
  rw [hRead]
  let v : V := d (EuclideanSpace.single j (1 : ℝ))
  have hv : (∑ i : Fin 4, v.ofLp i • EuclideanSpace.single i (1 : ℝ)) = v := by
    simpa only [EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v
  change r (fderiv ℝ f (d x) v) = _
  have h := congrArg (fun w => r (fderiv ℝ f (d x) w)) hv
  simp only [map_sum,map_smul] at h
  exact h.symm

theorem deckSmoothAverage_first_derivative (f : V → F)
    (hf : ContDiff ℝ ∞ f) (x : V) (j : Fin 4) :
    fderiv ℝ (deckSmoothAverage D R f) x (EuclideanSpace.single j (1 : ℝ)) =
      (Fintype.card G : ℝ)⁻¹ • ∑ g : G, ∑ i : Fin 4,
        ((D g).symm (EuclideanSpace.single j (1 : ℝ))).ofLp i •
          R g (fderiv ℝ f ((D g).symm x) (EuclideanSpace.single i (1 : ℝ))) := by
  classical
  have hDer := (HasFDerivAt.fun_sum (fun (g : G) (_ : g ∈ Finset.univ) =>
    ((deckSmoothAction_smooth D R g f hf).differentiable (by simp) x).hasFDerivAt)).const_smul
      (Fintype.card G : ℝ)⁻¹
  have hDer' : fderiv ℝ (deckSmoothAverage D R f) x =
      (Fintype.card G : ℝ)⁻¹ • ∑ g : G, fderiv ℝ (deckSmoothAction D R g f) x :=
    hDer.fderiv
  rw [hDer']
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply]
  exact congrArg ((Fintype.card G : ℝ)⁻¹ • ·)
    (Finset.sum_congr rfl (fun g _ => deckSmoothAction_first_derivative D R g f hf x j))

def deckFirstL2Average (j : Fin 4) :
    (Fin 4 → Lp F 2 μ) →L[ℝ] Lp F 2 μ :=
  (Fintype.card G : ℝ)⁻¹ • ∑ g : G, ∑ i : Fin 4,
    ((D g).symm (EuclideanSpace.single j (1 : ℝ))).ofLp i •
      (deckL2Action D R μ hMP g).comp (ContinuousLinearMap.proj i)

theorem deckFirstL2Average_value (W : Fin 4 → Lp F 2 μ)
    (j : Fin 4) :
    (fun x => deckFirstL2Average D R μ hMP j W x) =ᵐ[μ]
      fun x => (Fintype.card G : ℝ)⁻¹ • ∑ g : G, ∑ i : Fin 4,
        ((D g).symm (EuclideanSpace.single j (1 : ℝ))).ofLp i •
          R g (W i ((D g).symm x)) := by
  classical
  let term (g : G) (i : Fin 4) : Lp F 2 μ :=
    ((D g).symm (EuclideanSpace.single j (1 : ℝ))).ofLp i • deckL2Action D R μ hMP g (W i)
  have hTerm (g : G) (i : Fin 4) : (fun x => term g i x) =ᵐ[μ]
      fun x => ((D g).symm (EuclideanSpace.single j (1 : ℝ))).ofLp i •
        R g (W i ((D g).symm x)) := by
    filter_upwards [Lp.coeFn_smul
      (((D g).symm (EuclideanSpace.single j (1 : ℝ))).ofLp i)
      (deckL2Action D R μ hMP g (W i)),deckL2Action_value D R μ hMP g (W i)] with x hs hv
    change (((D g).symm (EuclideanSpace.single j (1 : ℝ))).ofLp i •
      deckL2Action D R μ hMP g (W i) : Lp F 2 μ) x = _
    rw [hs]
    change (((D g).symm (EuclideanSpace.single j (1 : ℝ))).ofLp i : ℝ) •
      deckL2Action D R μ hMP g (W i) x = _
    rw [hv]
  have hInner (g : G) : (fun x => (∑ i : Fin 4, term g i) x) =ᵐ[μ]
      fun x => ∑ i : Fin 4,
        ((D g).symm (EuclideanSpace.single j (1 : ℝ))).ofLp i •
          R g (W i ((D g).symm x)) := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (term g),
      ae_all_iff.mpr (hTerm g)] with x hs hv
    rw [hs]
    exact Finset.sum_congr rfl (fun i _ => hv i)
  filter_upwards [Lp.coeFn_smul (Fintype.card G : ℝ)⁻¹
      (∑ g : G, ∑ i : Fin 4, term g i),
    Lp.coeFn_fun_finsetSum Finset.univ (fun g => ∑ i : Fin 4, term g i),
    ae_all_iff.mpr hInner] with x hc hs hv
  simp only [deckFirstL2Average,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]
  change (((Fintype.card G : ℝ)⁻¹ • ∑ g : G, ∑ i : Fin 4, term g i) :
    Lp F 2 μ) x = _
  rw [hc]
  simp only [Pi.smul_apply]
  rw [hs]
  change (Fintype.card G : ℝ)⁻¹ • (∑ g : G, (∑ i : Fin 4, term g i) x) = _
  exact congrArg ((Fintype.card G : ℝ)⁻¹ • ·)
    (Finset.sum_congr rfl (fun g _ => hv g))

/-- The finite actual group average acts boundedly on the zero and four
derivative reads and gives the literal derivatives of the same averaged
smooth tensor coordinates. -/
theorem same_deck_average_has_bounded_literal_zero_and_first_reads
    (f : V → F) (hf : ContDiff ℝ ∞ f)
    (J : Lp F 2 μ)
    (W : Fin 4 → Lp F 2 μ)
    (hJ : (fun x => J x) =ᵐ[μ] f)
    (hW : ∀ i : Fin 4, (fun x => W i x) =ᵐ[μ]
      fun x => fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))) :
    ((fun x => deckL2Average D R μ hMP J x) =ᵐ[μ] deckSmoothAverage D R f) ∧
    ∀ j : Fin 4, (fun x => deckFirstL2Average D R μ hMP j W x) =ᵐ[μ]
      fun x => fderiv ℝ (deckSmoothAverage D R f) x (EuclideanSpace.single j (1 : ℝ)) := by
  constructor
  · filter_upwards [deckL2Average_value D R μ hMP J,
      ae_all_iff.mpr (fun g : G =>
        (hMP g).quasiMeasurePreserving.ae hJ)]
      with x hx hread
    rw [hx]
    simp only [deckSmoothAverage,deckSmoothAction,hread]
  · intro j
    have hReads : ∀ g : G, ∀ᵐ x ∂μ, ∀ i : Fin 4,
        W i ((D g).symm x) =
          fderiv ℝ f ((D g).symm x) (EuclideanSpace.single i (1 : ℝ)) := by
      intro g
      exact (hMP g).quasiMeasurePreserving.ae
        (ae_all_iff.mpr hW)
    filter_upwards [deckFirstL2Average_value D R μ hMP W j,ae_all_iff.mpr hReads]
      with x hx hread
    rw [hx,deckSmoothAverage_first_derivative D R f hf x j]
    simp only [hread]

end
end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002FiniteDeckFirstReads

end -- original noncomputable section
end -- isolated fragment
/- END fragment OriginalASDMeasuredPRO002FiniteDeckFirstReads.lean -/

/- BEGIN fragment OriginalASDMeasuredPRO002ActualAxisBodyNativeReturn.lean -/
section

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDMeasuredPRO002DenseTensorNativeReturn
open OriginalASDMeasuredPRO002NativeCoordinateReturnCompletion
open OriginalASDMeasuredPRO002AffineBodyFirstReads
open OriginalASDMeasuredPRO002FiniteDeckFirstReads
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open OriginalASDRegularSourcePRO002BodyNativeReturnCompletion
open OriginalASDRegularSourcePRO002HigherTensorDeckCoordinates
open OriginalASDRegularSourcePRO002HigherTensorDeckReconstruction
open OriginalASDRegularSourcePRO002HigherFullAxisSmoothApproximation
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 150000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAxisBodyNativeReturn
universe u

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : NormedAddCommGroup (ContinuousMultilinearMap ℝ
    (fun _ : Fin 1 => Model 4) ASDAdjoint.AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance : NormedSpace ℝ (ContinuousMultilinearMap ℝ
    (fun _ : Fin 1 => Model 4) ASDAdjoint.AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

/-- The actual original finite deck group, the retained affine chart and its
literal cutoff return every vector of the original Riesz first graph to the
same native source. The proof constructs its smooth approximants and their
bounded first reads; native admission and a native bound are conclusions.
Only the normalized retained compact set lies in the physical periodic box.
The original cover radius is unrestricted. -/
theorem actual_frames_return_the_retained_affine_axis_body_graph_to_the_native_source
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ s : Completion.Surface disk,
      let C := S.atlas.charts s
      let V := Model 4
      let U := ASDGeometry.uniformizingSource S.completion ν C.chart
      let x0 := C.chart.chart.symm (Completion.surfaceMap disk s)
      let Fc := ContinuousMultilinearMap ℝ (fun _ : Fin 1 => V) ASDAdjoint.AdjointModel
      let A := EuclideanSpace ℝ
        (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) 1)
      ∃ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) ×
        (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) (_ : Fintype Gamma),
        let IsActual := fun (g : Gamma) (j : ℤ) =>
          (∀ z : V, g.val.1 z = ASDAdjoint.deckCoordinates ν j z) ∧
          (∀ a : ASDAdjoint.AdjointModel, g.val.2 a = C.isotropy j a)
        (∀ g : Gamma, ∃ j : ℤ, IsActual g j) ∧
        (∀ j : ℤ, ∃ g : Gamma, IsActual g j) ∧
        ∃ (coord : Fc ≃L[ℝ] A)
          (lift : ((V ≃ₗᵢ[ℝ] V) ×
            (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel)) →* (A ≃ₗᵢ[ℝ] A)),
          (∀ (T : Fc) (i : TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) 1),
            (coord T).ofLp i = ((stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel).repr
              (T (fun j => EuclideanSpace.single (i.1 j) (1 : ℝ)))).ofLp i.2) ∧
          (∀ (g : (V ≃ₗᵢ[ℝ] V) ×
              (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel)) (T : Fc),
            lift g (coord T) = coord
              (g.2.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
                (T.compContinuousLinearMap (fun _ =>
                  g.1.symm.toContinuousLinearEquiv.toContinuousLinearMap)))) ∧
          ∀ (radius : ℝ), 0 < radius →
          ∀ (L : V ≃L[ℝ] V),
            0 < |LinearMap.det L.toLinearEquiv.toLinearMap| →
            Measure.map (fun x : V => x0 + L x) (volume : Measure V) =
              ENNReal.ofReal |LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹ • volume →
            let Q := Metric.closedBall x0 radius
            Q ⊆ U →
            Q ⊆ (fun x : V => x0 + L x) ''
              {x : V | ∀ i : Fin 4, x.ofLp i ∈ Ioc (-Real.pi) Real.pi} →
          ∀ (eta : V → ℝ), ContDiff ℝ ∞ eta → HasCompactSupport eta → tsupport eta ⊆ Q →
            let flat := (volume : Measure V).restrict Q
            let D := (MonoidHom.fst (V ≃ₗᵢ[ℝ] V)
              (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel)).comp Gamma.subtype
            let Rho := lift.comp Gamma.subtype
            let fiberBack : BodyValue →L[ℝ] Fc :=
              (ContinuousMultilinearMap.compContinuousLinearMapL
                (fun _ : Fin 1 => L.symm.toContinuousLinearMap)).comp tensorBodyReturn
            let base := fun (c : BodyDenseCoefficients) (x : V) =>
              eta x • coord (fiberBack (bodyDenseSmooth c (L.symm (x-x0))))
            let averaged := fun c => deckSmoothAverage D Rho (base c)
            let Z := ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart
            let pc := fun z : Z => ASDAdjoint.coverPoint ν C.chart z
            let phi := ASDGeometry.uniformizingMap S.completion ν C.chart
            let rho := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
              (S.metricData.normalConnections s)
            let cover := (Measure.comap (Subtype.val : Z → V)
              ((volume : Measure V).withDensity (fun z => ENNReal.ofReal (rho z)))).restrict
                (Subtype.val ⁻¹' Q)
            let Native := originalNativeSobolevSubmodule S 1 1
            ∃ (J : actualRieszFirstBodyGraph →L[ℝ] Lp A 2 flat)
              (R : actualRieszFirstBodyGraph →L[ℝ] Native),
              (∀ c : BodyDenseCoefficients,
                (fun x => J (actualBodyFourierCoefficients c) x) =ᵐ[flat] averaged c) ∧
              (∀ (u : actualRieszFirstBodyGraph) (j : Fin 2), ∀ᵐ q ∂S.measure,
                q.val ∉ phi '' Q → (R u : ASDDomains.JetSpace S.measure 1 1) j q = 0) ∧
              (∀ u : actualRieszFirstBodyGraph,
                ((fun z : Z => (R u : ASDDomains.JetSpace S.measure 1 1) 0 (pc z)) =ᵐ[cover]
                  fun z => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
                    S.metricData.metric (pc z) ASDDomains.coefficientBasis
                    (actualOriginalCoverTensorReturnAt S hGeom s z 1 (coord.symm (J u z.val))))) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  intro s C V U x0 Fc A
  obtain ⟨_,_,_,Gamma,hFinite,hOriginal,hIntegers,hCenter,hFree,hBalls⟩ :=
    OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter.same_original_axis_chart_has_its_actual_finite_free_punctured_deck S s
  letI : Fintype Gamma := hFinite
  refine ⟨Gamma,hFinite,hOriginal,hIntegers,?_⟩
  obtain ⟨coord,hCoord,hComplete⟩ :=
    actual_source_frames_complete_the_same_dense_tensor_reads_in_the_native_source
      S hFrame hGeom hP s 1
  have hTensorCoord := same_literal_full_cover_coordinates_equal_the_standard_tensor_readout
    (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel) coord hCoord
  obtain ⟨lift,hLift⟩ := same_given_tensor_coordinates_carry_the_literal_frame_group_action
    (EuclideanSpace.basisFun (Fin 4) ℝ)
    (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel) coord hTensorCoord
  refine ⟨coord,lift,hCoord,hLift,?_⟩
  intro radius hRadius L hJac hMap Q hQU hBox eta hEta hEtaCompact hEtaSupport
  intro flat D Rho fiberBack base averaged Z pc phi rho cover Native
  obtain ⟨hQ,hGroupQ⟩ := hBalls radius hRadius
  have hInv (j : ℤ) (z : V) (hz : z ∈ Q) : ASDAdjoint.deckCoordinates ν j z ∈ Q := by
    obtain ⟨g,hg,_⟩ := hIntegers j
    rw [← hg]
    exact (hGroupQ g).1 hz
  have hMP (g : Gamma) : MeasurePreserving ((D g).symm : V → V) flat flat :=
    (hGroupQ g).2
  have hGroupInv (g : Gamma) : MapsTo (D g : V → V) Q Q := (hGroupQ g).1
  let B : BodyValue →L[ℝ] A := coord.toContinuousLinearMap.comp fiberBack
  obtain ⟨Jbase,Wbase,hBaseSmooth,hBaseSupport,hBaseZero,hBaseFirst⟩ :=
    same_actual_affine_cutoff_body_has_bounded_dense_zero_and_first_reads
      x0 L hJac hMap Q hQ hBox eta hEta hEtaCompact hEtaSupport B
  let J := (deckL2Average D Rho flat hMP).comp Jbase
  let W := fun j : Fin 4 =>
    (deckFirstL2Average D Rho flat hMP j).comp (ContinuousLinearMap.pi Wbase)
  have hAverage (c : BodyDenseCoefficients) :
      ((fun x => J (actualBodyFourierCoefficients c) x) =ᵐ[flat] averaged c) ∧
      ∀ j : Fin 4, (fun x => W j (actualBodyFourierCoefficients c) x) =ᵐ[flat]
        fun x => fderiv ℝ (averaged c) x (EuclideanSpace.single j (1 : ℝ)) :=
    same_deck_average_has_bounded_literal_zero_and_first_reads D Rho flat hMP
      (base c) (hBaseSmooth c) (Jbase (actualBodyFourierCoefficients c))
      (fun j => Wbase j (actualBodyFourierCoefficients c)) (hBaseZero c) (hBaseFirst c)
  let theta : BodyDenseCoefficients → V → Fc := fun c x => coord.symm (averaged c x)
  have hThetaSmooth (c : BodyDenseCoefficients) : ContDiff ℝ ∞ (theta c) :=
    coord.symm.contDiff.comp (deckSmoothAverage_smooth D Rho (base c) (hBaseSmooth c))
  have hThetaSupport (c : BodyDenseCoefficients) : tsupport (theta c) ⊆ Q := by
    exact (tsupport_comp_subset (map_zero coord.symm) (averaged c)).trans
      (deckSmoothAverage_support D Rho Q hQ.isClosed hGroupInv (base c) (hBaseSupport c))
  have hThetaDeck (c : BodyDenseCoefficients) (j : ℤ) (z : V) (v : Fin 1 → V) :
      theta c (ASDAdjoint.deckCoordinates ν j z)
          (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) z (v o)) =
        C.isotropy j (theta c z v) := by
    obtain ⟨g,hDg,hRhog⟩ := hIntegers j
    have hDer := same_literal_linear_deck_function_has_its_actual_source_derivative
      g.val.1 (ASDAdjoint.deckCoordinates ν j) hDg
    have hCov := same_inverse_tensor_coordinates_restore_literal_covariant_equivariance
      coord (LinearIsometryEquiv.refl ℝ A) g.val.1 g.val.2 (Rho g)
      (fun T => hLift g.val T) (averaged c)
      (fun x => deckSmoothAverage_equivariant D Rho g (base c) x) z v
    change theta c (g.val.1 z) (fun o => g.val.1 (v o)) =
      g.val.2 (theta c z v) at hCov
    simpa only [hDg,hRhog,hDer] using hCov
  let jets : List (Fin 4) → actualRieszFirstBodyGraph →L[ℝ] Lp A 2 flat :=
    fun word => match word with
      | [] => J
      | [j] => W j
      | _ => 0
  have hReads (word : List (Fin 4)) (hw : word.length ≤ 1)
      (c : BodyDenseCoefficients) :
      (fun z => jets word (actualBodyFourierCoefficients c) z) =ᵐ[flat]
        axisOrdered word (coord ∘ theta c) := by
    cases word with
    | nil =>
      simpa only [jets,axisOrdered,List.foldr_nil,Function.comp_def,theta,
        coord.apply_symm_apply] using (hAverage c).1
    | cons j tail =>
      cases tail with
      | nil =>
        simpa only [jets,axisOrdered,List.foldr_cons,List.foldr_nil,Function.comp_def,theta,
          coord.apply_symm_apply] using (hAverage c).2 j
      | cons i rest => simp only [List.length_cons] at hw; omega
  obtain ⟨N,hN,hNtop,hCompletion⟩ := hComplete 1 Q hQ hQU hInv
  let scale : ℝ := ((1+1 : ℕ) : ℝ) * N.toReal
  let bound : ℝ := scale *
    ∑ j : Fin 2, ∑ i : Fin j.val → Fin 4, ‖jets (List.ofFn i)‖
  have hScale : 0 ≤ scale := mul_nonneg (by positivity) ENNReal.toReal_nonneg
  have hAdmission (u : actualRieszFirstBodyGraph) :
      ∃ x : Native,
        ‖x‖ ≤ bound * ‖u‖ ∧
        (∀ l : Fin 2, ∀ᵐ q ∂S.measure, q.val ∉ phi '' Q →
          (x : ASDDomains.JetSpace S.measure 1 1) l q = 0) ∧
        ((fun z : Z => (x : ASDDomains.JetSpace S.measure 1 1) 0 (pc z)) =ᵐ[cover]
          fun z => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
            S.metricData.metric (pc z) ASDDomains.coefficientBasis
            (actualOriginalCoverTensorReturnAt S hGeom s z 1 (coord.symm (J u z.val)))) := by
    obtain ⟨x,hNorm,hOutside,hZero⟩ := hCompletion BodyDenseCoefficients
      actualRieszFirstBodyGraph actualBodyFourierCoefficients
      same_actual_body_fourier_coefficients_are_dense theta hThetaSmooth
      hThetaSupport hThetaDeck jets hReads u
    refine ⟨x,?_,hOutside,hZero⟩
    calc
      ‖(x : ASDDomains.JetSpace S.measure 1 1)‖ ≤
          scale * ∑ j : Fin 2, ∑ i : Fin j.val → Fin 4,
            ‖jets (List.ofFn i) u‖ := hNorm
      _ ≤ scale * ∑ j : Fin 2, ∑ i : Fin j.val → Fin 4,
          ‖jets (List.ofFn i)‖ * ‖u‖ := by
        apply mul_le_mul_of_nonneg_left _ hScale
        exact Finset.sum_le_sum (fun j _ => Finset.sum_le_sum
          (fun i _ => (jets (List.ofFn i)).le_opNorm u))
      _ = bound * ‖u‖ := by simp only [bound,Finset.sum_mul,mul_assoc]
  obtain ⟨R,hRBound,hROutside,hRZero⟩ :=
    same_supported_native_coordinate_values_define_the_bounded_return
      S hGeom hP s 1 1 Q hQ hQU hInv coord actualRieszFirstBodyGraph J bound hAdmission
  exact ⟨J,R,fun c => (hAverage c).1,hROutside,hRZero⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAxisBodyNativeReturn

end -- original noncomputable section
end -- isolated fragment
/- END fragment OriginalASDMeasuredPRO002ActualAxisBodyNativeReturn.lean -/

/- BEGIN fragment OriginalASDMeasuredPRO002ActualAffineBodySourceRead.lean -/
section

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002NativeBodySupportAndWeakJets
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 100000

open private full_twelve_dense_smooth_reads_have_the_actual_weak_relation from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAffineBodySourceRead
universe u v

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
abbrev V := Model 4

private theorem same_equal_measures_transport_the_given_affine_Lp_pullback
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (mu nu : Measure V) (hMeasure : mu = nu) (coord : V → V)
    (hData : ∃ P : Lp A 2 mu ≃L[ℝ] Lp A 2 mu,
      ∀ u : Lp A 2 mu, (fun x => P u x) =ᵐ[mu] fun x => u (coord x)) :
    ∃ P : Lp A 2 nu ≃L[ℝ] Lp A 2 nu,
      ∀ u : Lp A 2 nu, (fun x => P u x) =ᵐ[nu] fun x => u (coord x) := by
  subst nu
  exact hData

/-- Literal affine pullback of the same twelve coordinates. The published
finite-dimensional affine Lp equivalence is only reindexed here. -/
theorem same_actual_affine_chart_has_the_bounded_twelve_pullback
    (x0 : V) (L : V ≃L[ℝ] V)
    (hJac : 0 < |LinearMap.det L.toLinearEquiv.toLinearMap|)
    (hMap : Measure.map (fun x : V => x0 + L x) (volume : Measure V) =
      ENNReal.ofReal |LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹ • volume) :
    ∃ pull : Lp BodyValue 2 (volume : Measure V) →L[ℝ] Lp BodyValue 2 volume,
      ∀ u : Lp BodyValue 2 volume,
        (fun x => pull u x) =ᵐ[volume] fun x => u (x0+L x) := by
  let A := EuclideanSpace ℝ (Fin 12)
  have hExist : ∃ P : Lp A 2 (volume : Measure V) ≃L[ℝ] Lp A 2 volume,
      ∀ u : Lp A 2 volume, (fun x => P u x) =ᵐ[volume] fun x => u (x0+L x) := by
    obtain ⟨P,hP,_⟩ :=
      OriginalASDAffineChartTransportsAllItsActualOrderedWeakJets.the_same_affine_pullback_transports_the_whole_finite_ordered_weak_jet_in_both_directions
        12 x0 L hJac hMap Set.univ isOpen_univ
    have h : ∃ P : Lp A 2 ((volume : Measure V).restrict Set.univ) ≃L[ℝ]
        Lp A 2 ((volume : Measure V).restrict Set.univ),
        ∀ u : Lp A 2 ((volume : Measure V).restrict Set.univ),
          (fun x => P u x) =ᵐ[(volume : Measure V).restrict Set.univ]
            fun x => u (x0+L x) := ⟨P,hP⟩
    exact same_equal_measures_transport_the_given_affine_Lp_pullback
      ((volume : Measure V).restrict Set.univ) volume Measure.restrict_univ
      (fun x : V => x0+L x) h
  obtain ⟨P,hP⟩ := hExist
  let e : BodyValue ≃ₗᵢ[ℝ] A :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finProdFinEquiv : Fin 3 × Fin 4 ≃ Fin 12)
  let E := e.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 (volume : Measure V)
  let Ei := e.symm.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 (volume : Measure V)
  let pull := Ei.comp (P.toContinuousLinearMap.comp E)
  have hQMP : Measure.QuasiMeasurePreserving (fun x : V => x0+L x)
      (volume : Measure V) volume :=
    (show MeasurePreserving (fun x : V => x0+L x) volume
      (ENNReal.ofReal |LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹ • volume) from
        ⟨(continuous_const.add L.continuous).measurable,hMap⟩).quasiMeasurePreserving.mono_right
          Measure.smul_absolutelyContinuous
  refine ⟨pull,?_⟩
  intro u
  filter_upwards [e.symm.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL (P (E u)),
    hP (E u),hQMP.ae (e.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL u)]
    with x hei hp he
  change Ei (P (E u)) x = _
  rw [hei,hp,he]
  exact e.symm_apply_apply _

/-- The actual native compact source read is transported through the retained
affine coordinates into the original periodic first graph. Every source and
fiber coordinate is fixed by the same L. No native inverse is used here. -/
theorem same_original_source_has_its_actual_affine_periodic_body_read
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
      (hSX : (SX : Set (ASDLinearization.SourceSpace S.measure 1)) =
        ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1),
    ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] (IX : X ≃L[ℝ] SX)
      (s : Completion.Surface disk) (x0 : V) (L : V ≃L[ℝ] V),
      0 < |LinearMap.det L.toLinearEquiv.toLinearMap| →
      Measure.map (fun x : V => x0+L x) (volume : Measure V) =
        ENNReal.ofReal |LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹ • volume →
    ∀ (Q O : Set V), IsCompact Q →
      Q ⊆ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
      IsOpen O → O ⊆ physicalOpenBox →
      (fun x : V => L.symm (x-x0)) '' Q ⊆ O →
    ∀ (chi : V → ℝ), ContDiff ℝ ∞ chi → tsupport chi ⊆ Q →
      let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint 1
      let dense := actualOriginalSourceCoefficientMap S 1 SX hSX X IX
      let fiberRead : BodyValue →L[ℝ] BodyValue := tensorBodyRead.comp
        ((ContinuousMultilinearMap.compContinuousLinearMapL
          (fun _ : Fin 1 => L.toContinuousLinearMap)).comp tensorBodyReturn)
      ∃ (J : X →L[ℝ] Lp BodyValue 2 (volume : Measure V))
        (Ds : Fin 4 → X →L[ℝ] Lp BodyValue 2 volume)
        (read : PeriodicBodyL2 →L[ℝ] Lp BodyValue 2 ((volume : Measure V).restrict O))
        (B : X →L[ℝ] actualRieszFirstBodyGraph),
        IsCompactOperator (J : X → Lp BodyValue 2 (volume : Measure V)) ∧
        (∀ x, FullBodyWeak (J x) (fun i => Ds i x)) ∧
        (∀ x, read (actualRieszFirstBodyValue (B x)) = restrictBodyL2 O (J x)) ∧
        (∀ f : PeriodicBodyL2,
          (fun x => read f x) =ᵐ[(volume : Measure V).restrict O]
            fun x => f (physicalToTorus x)) ∧
        ∀ c : Core →₀ ℝ,
          let T := actualOriginalCoreCoefficientHigherChartTensor S 1 1 hGeom hP 0 s c
          let theta := fun z => originalOrbifoldTensorLift S.bundle (S.atlas.charts s) 1
            T.val T.property z
          let f := fun x : V => fiberRead (chi (x0+L x) • tensorBodyRead (theta (x0+L x)))
          ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
          tsupport f ⊆ (fun x : V => L.symm (x-x0)) '' Q ∧
          ((fun z => J (dense c) z) =ᵐ[volume] f) ∧
          ∀ i : Fin 4, (fun z => Ds i (dense c) z) =ᵐ[volume]
            fun z => fderiv ℝ f z (EuclideanSpace.single i (1 : ℝ)) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro SX hSX X _ _ IX s x0 L hJac hMap Q O hQ hQU hO hOBox hKO chi hChi hChiQ
  intro Core dense fiberRead
  let coord := fun x : V => x0+L x
  let back := fun x : V => L.symm (x-x0)
  let Kc := back '' Q
  have hKc : IsCompact Kc := hQ.image (L.symm.continuous.comp (continuous_id.sub continuous_const))
  obtain ⟨J0,D0,hJ0Compact,hWeak0,hOldTensor,hOldReads⟩ :=
    same_original_full_rank_body_has_its_actual_twelve_weak_reads
      S 1 (by omega) SX hSX hGeom hP s Q hQ hQU X IX chi hChi hChiQ
  obtain ⟨pull,hPull⟩ := same_actual_affine_chart_has_the_bounded_twelve_pullback
    x0 L hJac hMap
  have hQMP : Measure.QuasiMeasurePreserving coord (volume : Measure V) volume :=
    (show MeasurePreserving coord volume
      (ENNReal.ofReal |LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹ • volume) from
        ⟨(continuous_const.add L.continuous).measurable,hMap⟩).quasiMeasurePreserving.mono_right
          Measure.smul_absolutelyContinuous
  let F := fiberRead.compLpL 2 (volume : Measure V)
  let J := F.comp (pull.comp J0)
  let coeff := fun j i : Fin 4 => (L (EuclideanSpace.single j (1 : ℝ))).ofLp i
  let Ds := fun j : Fin 4 => ∑ i : Fin 4, coeff j i • F.comp (pull.comp (D0 i))
  have hReads (c : Core →₀ ℝ) :
      ∃ f : V → BodyValue, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Kc ∧
        ((fun z => J (dense c) z) =ᵐ[volume] f) ∧
        (∀ i : Fin 4, (fun z => Ds i (dense c) z) =ᵐ[volume]
          fun z => fderiv ℝ f z (EuclideanSpace.single i (1 : ℝ))) ∧
        f = (fun x : V => fiberRead (chi (coord x) • tensorBodyRead
          (originalOrbifoldTensorLift S.bundle (S.atlas.charts s) 1
            (actualOriginalCoreCoefficientHigherChartTensor S 1 1 hGeom hP 0 s c).val
            (actualOriginalCoreCoefficientHigherChartTensor S 1 1 hGeom hP 0 s c).property (coord x)))) := by
    let T := actualOriginalCoreCoefficientHigherChartTensor S 1 1 hGeom hP 0 s c
    let theta := fun z => originalOrbifoldTensorLift S.bundle (S.atlas.charts s) 1 T.val T.property z
    let f0 := fun z => chi z • tensorBodyRead (theta z)
    let f := fun x => fiberRead (f0 (coord x))
    obtain ⟨hSmooth0,hCompact0,hZero0,hDeriv0⟩ := hOldReads c
    have hSupport0 : tsupport f0 ⊆ Q :=
      (tsupport_smul_subset_left chi (fun z => tensorBodyRead (theta z))).trans hChiQ
    have hSmooth : ContDiff ℝ ∞ f := fiberRead.contDiff.comp
      (hSmooth0.comp (contDiff_const.add L.contDiff))
    have hSupport : tsupport f ⊆ Kc := by
      apply closure_minimal _ hKc.isClosed
      intro x hx
      have hc : coord x ∈ Q := by
        by_contra hn
        have hz := image_eq_zero_of_notMem_tsupport
          (f := f0) (fun h => hn (hSupport0 h))
        apply hx
        change fiberRead (f0 (coord x)) = 0
        rw [hz,map_zero]
      refine ⟨coord x,hc,?_⟩
      simp only [back,coord,add_sub_cancel_left,L.symm_apply_apply]
    have hZero : (fun z => J (dense c) z) =ᵐ[volume] f := by
      filter_upwards [fiberRead.coeFn_compLpL (pull (J0 (dense c))),
        hPull (J0 (dense c)),hQMP.ae hZero0] with x hf hp h0
      change F (pull (J0 (dense c))) x = _
      rw [hf,hp,h0]
    have hFirst (j : Fin 4) : (fun z => Ds j (dense c) z) =ᵐ[volume]
        fun z => fderiv ℝ f z (EuclideanSpace.single j (1 : ℝ)) := by
      let u := dense c
      have hTerm (i : Fin 4) :
          (fun x => (coeff j i • F (pull (D0 i u)) : Lp BodyValue 2 volume) x) =ᵐ[volume]
            fun x => coeff j i • fiberRead
              (fderiv ℝ f0 (coord x) (EuclideanSpace.single i (1 : ℝ))) := by
        filter_upwards [Lp.coeFn_smul (coeff j i) (F (pull (D0 i u))),
          fiberRead.coeFn_compLpL (pull (D0 i u)),hPull (D0 i u),hQMP.ae (hDeriv0 i)]
          with x hs hf hp hd
        rw [hs]
        change coeff j i • F (pull (D0 i u)) x = _
        rw [hf,hp,hd]
        simp only [f0,theta,T,EuclideanSpace.basisFun_apply]
      filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
        (fun i : Fin 4 => coeff j i • F (pull (D0 i u))),ae_all_iff.mpr hTerm]
        with x hs ht
      have hCoord : HasFDerivAt coord L.toContinuousLinearMap x :=
        L.toContinuousLinearMap.hasFDerivAt.const_add x0
      have hF := fiberRead.hasFDerivAt.comp x
        ((hSmooth0.differentiable (by simp) (coord x)).hasFDerivAt.comp x hCoord)
      simp only [Ds,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.comp_apply]
      rw [hs]
      change (∑ i : Fin 4, (coeff j i • F (pull (D0 i u)) : Lp BodyValue 2 volume) x) = _
      simp only [ht]
      have hF' : fderiv ℝ f x = fiberRead.comp
          ((fderiv ℝ f0 (coord x)).comp L.toContinuousLinearMap) := hF.fderiv
      rw [hF']
      have hexpand := (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr
        (L (EuclideanSpace.single j (1 : ℝ)))
      have he : (∑ i : Fin 4, coeff j i • EuclideanSpace.single i (1 : ℝ)) =
          L (EuclideanSpace.single j (1 : ℝ)) := by
        simpa only [coeff,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using hexpand
      have he' := congrArg (fun w => fiberRead (fderiv ℝ f0 (coord x) w)) he
      change (∑ i : Fin 4, coeff j i • fiberRead
        (fderiv ℝ f0 (coord x) (EuclideanSpace.single i (1 : ℝ)))) =
          fiberRead (fderiv ℝ f0 (coord x) (L (EuclideanSpace.single j (1 : ℝ))))
      simpa only [map_sum,map_smul] using he'
    exact ⟨f,hSmooth,hKc.of_isClosed_subset (isClosed_tsupport f) hSupport,
      hSupport,hZero,hFirst,rfl⟩
  have hDense := actual_original_source_coefficient_denseRange S 1 SX hSX X IX
  have hWeak (x : X) : FullBodyWeak (J x) (fun i => Ds i x) :=
    full_twelve_dense_smooth_reads_have_the_actual_weak_relation dense hDense J Ds
      (fun c => by
        obtain ⟨f,hf,hfc,_,hz,hd,_⟩ := hReads c
        exact ⟨f,hf,hfc,hz,by simpa only [EuclideanSpace.basisFun_apply] using hd⟩) x
  have hSupport (x : X) : ∀ᵐ q ∂(volume : Measure V), q ∉ Kc →
      J x q = 0 ∧ ∀ i, Ds i x q = 0 := by
    have hz := same_continuous_L2_read_retains_the_dense_core_support volume dense hDense
      J J.continuous Kc (fun c => by
        obtain ⟨f,_,_,hs,hz,_,_⟩ := hReads c
        filter_upwards [hz] with q hq
        intro hn
        rw [hq]
        exact image_eq_zero_of_notMem_tsupport (fun h => hn (hs h))) x
    have hd (i : Fin 4) := same_continuous_L2_read_retains_the_dense_core_support volume dense hDense
      (Ds i) (Ds i).continuous Kc (fun c => by
        obtain ⟨f,_,_,hs,_,hd,_⟩ := hReads c
        filter_upwards [hd i] with q hq
        intro hn
        rw [hq,fderiv_of_notMem_tsupport ℝ (fun h => hn (hs h)),zero_apply]) x
    filter_upwards [hz,ae_all_iff.mpr hd] with q hq hdq
    intro hn
    exact ⟨hq hn,fun i => hdq i hn⟩
  obtain ⟨periodize,read,B,hPeriod,hRead,hPeriodRead,hSlots,hNorm,hBack⟩ :=
    same_completed_full_body_read_is_bounded_into_the_original_periodic_graph
      O Kc hO hOBox hKc hKO J Ds hWeak hSupport
  let Bfirst := actualWordToFirstBody.comp B
  refine ⟨J,Ds,read,Bfirst,(hJ0Compact.clm_comp pull).clm_comp F,hWeak,?_,hRead,?_⟩
  · intro x
    change read (actualRieszFirstBodyValue (actualWordToFirstBody (B x))) = _
    rw [actualWordToFirstBody_zero]
    exact hBack x
  · intro c T theta f
    obtain ⟨f',hf,hfc,hs,hz,hd,heq⟩ := hReads c
    subst f'
    exact ⟨hf,hfc,hs,hz,hd⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAffineBodySourceRead

end -- original noncomputable section
end -- isolated fragment
/- END fragment OriginalASDMeasuredPRO002ActualAffineBodySourceRead.lean -/

