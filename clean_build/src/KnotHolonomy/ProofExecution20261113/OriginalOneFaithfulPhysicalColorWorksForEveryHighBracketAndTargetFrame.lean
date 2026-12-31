import KnotHolonomy.ProofExecution20261113.OriginalTheOneFormAndBothActualBracketSlotsUseOneFaithfulColor

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open scoped Topology ContDiff Manifold BigOperators Classical
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 30000
set_option maxHeartbeats 120000000
set_option synthInstance.maxHeartbeats 900000
open KnotHolonomy.Dots.Development.GaugeGeometry
open SU2HilbertTrace
open scoped Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.FullContracts20261013.ASDSectors
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open scoped InnerProductSpace
open OriginalTheOneFormAndBothActualBracketSlotsUseOneFaithfulColor

namespace KnotHolonomy.ProofExecution20261113.OriginalOneFaithfulPhysicalColorWorksForEveryHighBracketAndTargetFrame

universe u

theorem one_faithful_physical_color_works_for_every_high_bracket_and_target_frame :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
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
    let E := S.bundle
    letI : MeasurableSpace P := borel P
    let μ := S.measure
    let φ := S.weight
    ∀ j : ASDAdjoint.CovariantTensor E 0,
      (∀ᵐ q ∂μ, ‖j q 0‖ = 1) →
      let g := S.metricData.metric
      let ad := ASDAdjoint.AdjointModel
      let m := S.order
      let X := originalNativeSobolevSubmodule S 1 m
      let Tensor := ASDAdjoint.CovariantTensor S.bundle 1
      let enc := fun x : X =>
        (⟨x.val, by
          rw [← originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 m]
          exact x.property⟩ : ASDDomains.Sobolev S.bundle S.adjoint S.atlas g μ
            S.reference.val.val S.nativeAdjoint 1 m)
      let PhysOne := fun (x : X) (U : Tensor) =>
        ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas g μ
          S.reference.val.val S.nativeAdjoint 1 m (fun _ => 1) (enc x) U
      ∀ R₁ : X →L[ℝ] X,
      let rot := fun (q : P) (x z : ASDAdjoint.Fiber E q) =>
        let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q);
        ∀ t : E.Fiber q, (2 : ℂ) • op z t =
          (op x t - op x (op (j q 0) t)) +
            (op (j q 0) (op x t) - op (j q 0) (op x (op (j q 0) t)))
      (∀ x D D', PhysOne x D → PhysOne (R₁ x) D' →
        ∀ᵐ q ∂μ, ∀ v, rot q (D q ![v]) (D' q ![v])) →
      (∀ x, ∃ D, PhysOne x D) ∧
      ∃ (color : ∀ q : P, ASDAdjoint.Fiber S.bundle q ≃ₗ[ℝ] SU2HilbertTrace.HilbertSU2)
          (readX : X → ∀ q : P, TangentSpace (𝓡 4) q → SU2HilbertTrace.HilbertSU2),
        let jRead := fun q => color q (j q 0)
        let w := fun q => (Real.sqrt 2)⁻¹ • ((1 : Matrix2) + SU2HilbertTrace.toMatrix (jRead q))
        let w' := fun q => (Real.sqrt 2)⁻¹ • ((1 : Matrix2) - SU2HilbertTrace.toMatrix (jRead q))
        (∀ᵐ q ∂μ,
          toMatrix (color q (j q 0)) * toMatrix (color q (j q 0)) = -1 ∧
          ∀ b, ⟪color q (j q 0),color q b⟫_ℝ = ⟪j q 0,b⟫_ℝ) ∧
        (∀ (q : P) (x z : ASDAdjoint.Fiber E q),
          let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
          (∀ t : E.Fiber q, (2 : ℂ) • op z t =
            (op x t - op x (op (j q 0) t)) +
              (op (j q 0) (op x t) - op (j q 0) (op x (op (j q 0) t)))) →
          toMatrix (color q z) =
            ((Real.sqrt 2)⁻¹ • ((1 : Matrix2) + toMatrix (color q (j q 0)))) *
            toMatrix (color q x) *
            ((Real.sqrt 2)⁻¹ • ((1 : Matrix2) - toMatrix (color q (j q 0))))) ∧
        (∀ x y, (∀ᵐ q ∂μ, ∀ v, readX x q v = readX y q v) → x = y) ∧
        (∀ x, ∀ᵐ q ∂μ, ∀ v, SU2HilbertTrace.toMatrix (readX (R₁ x) q v) =
          w q * SU2HilbertTrace.toMatrix (readX x q v) * w' q) ∧
        (∀ (x : X) (D : Tensor), PhysOne x D →
          ∀ᵐ q ∂μ, ∀ v, readX x q v = color q (D q ![v])) ∧
        ∀ (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
          (B : X →L[ℝ] X →L[ℝ] Y)
          (Aall : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 μ)
          (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
          (∀ (p z : X) (U V : ASDAdjoint.CovariantTensor E 1), PhysOne p U → PhysOne z V → ∀ᵐ q ∂μ,
            let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
            let isC := fun x y z : ASDAdjoint.Fiber E q => ∀ t : E.Fiber q,
              op z t = op x (op y t) - op y (op x t)
            let r := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
              (WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 2) ad g q
                ASDDomains.coefficientBasis W.toContinuousMultilinearMap) : NativePointRows)
            let sd := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
              (1 / 2 : ℝ) • (W + ASDGeometry.hodgeAt G g q W)
            ∃ F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q,
              targetFrame q ((Aall (B p z)) q) = r (sd F) ∧
              ∀ x w, ∃ u v : ASDAdjoint.Fiber E q,
                isC (U q ![x]) (V q ![w]) u ∧
                isC (U q ![w]) (V q ![x]) v ∧
                F ![x,w] = φ q • (u - v)) →
          (∀ p z : X, ∀ᵐ q ∂μ,
            let C := fun (b c : SU2HilbertTrace.HilbertSU2) =>
              SU2HilbertTrace.adjoint (SU2HilbertTrace.toActual b) c
            let r := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q =>
              (WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 2) ad g q
                ASDDomains.coefficientBasis W.toContinuousMultilinearMap) : NativePointRows)
            let sd := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q =>
              (1 / 2 : ℝ) • (W + ASDGeometry.hodgeAt G g q W)
            ∃ F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q,
              targetFrame q ((Aall (B p z)) q) = r (sd F) ∧
              (∀ x w, color q (F ![x,w]) =
                φ q • (C (readX p q x) (readX z q w) -
                  C (readX p q w) (readX z q x)))) ∧
          (∀ p z : X, ∀ᵐ q ∂μ, (WithLp.ofLp (targetFrame q ((Aall (B p z)) q))).1 = 0) := by
  intro K disk ν omega S hGeom G P E μ φ j hj g ad m X Tensor enc PhysOne R₁ rot hrot
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P
  obtain ⟨hphys, color, readX, haxis, hconj, hfaith, hturn, hread, hrows⟩ :=
    the_one_form_and_both_actual_bracket_slots_use_one_faithful_color S hGeom j hj R₁ hrot
  refine ⟨hphys, color, readX, haxis, hconj, hfaith, hturn, hread, ?_⟩
  intro Y _ _ B Aall targetFrame hB
  have hraw := hrows (fun p z q => targetFrame q ((Aall (B p z)) q)) hB
  refine ⟨hraw, ?_⟩
  intro p z
  filter_upwards [hraw p z] with q hq
  obtain ⟨F, hF, _⟩ := hq
  exact congrArg (fun row : NativePointRows => (WithLp.ofLp row).1) hF

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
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
    let E := S.bundle
    letI : MeasurableSpace P := borel P
    let μ := S.measure
    let φ := S.weight
    ∀ j : ASDAdjoint.CovariantTensor E 0,
      (∀ᵐ q ∂μ, ‖j q 0‖ = 1) →
      let g := S.metricData.metric
      let ad := ASDAdjoint.AdjointModel
      let m := S.order
      let X := originalNativeSobolevSubmodule S 1 m
      let Tensor := ASDAdjoint.CovariantTensor S.bundle 1
      let enc := fun x : X =>
        (⟨x.val, by
          rw [← originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 m]
          exact x.property⟩ : ASDDomains.Sobolev S.bundle S.adjoint S.atlas g μ
            S.reference.val.val S.nativeAdjoint 1 m)
      let PhysOne := fun (x : X) (U : Tensor) =>
        ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas g μ
          S.reference.val.val S.nativeAdjoint 1 m (fun _ => 1) (enc x) U
      ∀ R₁ : X →L[ℝ] X,
      let rot := fun (q : P) (x z : ASDAdjoint.Fiber E q) =>
        let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q);
        ∀ t : E.Fiber q, (2 : ℂ) • op z t =
          (op x t - op x (op (j q 0) t)) +
            (op (j q 0) (op x t) - op (j q 0) (op x (op (j q 0) t)))
      (∀ x D D', PhysOne x D → PhysOne (R₁ x) D' →
        ∀ᵐ q ∂μ, ∀ v, rot q (D q ![v]) (D' q ![v])) →
      (∀ x, ∃ D, PhysOne x D) ∧
      ∃ (color : ∀ q : P, ASDAdjoint.Fiber S.bundle q ≃ₗ[ℝ] SU2HilbertTrace.HilbertSU2)
          (readX : X → ∀ q : P, TangentSpace (𝓡 4) q → SU2HilbertTrace.HilbertSU2),
        let jRead := fun q => color q (j q 0)
        let w := fun q => (Real.sqrt 2)⁻¹ • ((1 : Matrix2) + SU2HilbertTrace.toMatrix (jRead q))
        let w' := fun q => (Real.sqrt 2)⁻¹ • ((1 : Matrix2) - SU2HilbertTrace.toMatrix (jRead q))
        (∀ᵐ q ∂μ,
          toMatrix (color q (j q 0)) * toMatrix (color q (j q 0)) = -1 ∧
          ∀ b, ⟪color q (j q 0),color q b⟫_ℝ = ⟪j q 0,b⟫_ℝ) ∧
        (∀ (q : P) (x z : ASDAdjoint.Fiber E q),
          let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
          (∀ t : E.Fiber q, (2 : ℂ) • op z t =
            (op x t - op x (op (j q 0) t)) +
              (op (j q 0) (op x t) - op (j q 0) (op x (op (j q 0) t)))) →
          toMatrix (color q z) =
            ((Real.sqrt 2)⁻¹ • ((1 : Matrix2) + toMatrix (color q (j q 0)))) *
            toMatrix (color q x) *
            ((Real.sqrt 2)⁻¹ • ((1 : Matrix2) - toMatrix (color q (j q 0))))) ∧
        (∀ x y, (∀ᵐ q ∂μ, ∀ v, readX x q v = readX y q v) → x = y) ∧
        (∀ x, ∀ᵐ q ∂μ, ∀ v, SU2HilbertTrace.toMatrix (readX (R₁ x) q v) =
          w q * SU2HilbertTrace.toMatrix (readX x q v) * w' q) ∧
        (∀ (x : X) (D : Tensor), PhysOne x D →
          ∀ᵐ q ∂μ, ∀ v, readX x q v = color q (D q ![v])) ∧
        ∀ (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
          (B : X →L[ℝ] X →L[ℝ] Y)
          (Aall : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 μ)
          (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
          (∀ (p z : X) (U V : ASDAdjoint.CovariantTensor E 1), PhysOne p U → PhysOne z V → ∀ᵐ q ∂μ,
            let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
            let isC := fun x y z : ASDAdjoint.Fiber E q => ∀ t : E.Fiber q,
              op z t = op x (op y t) - op y (op x t)
            let r := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
              (WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 2) ad g q
                ASDDomains.coefficientBasis W.toContinuousMultilinearMap) : NativePointRows)
            let sd := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
              (1 / 2 : ℝ) • (W + ASDGeometry.hodgeAt G g q W)
            ∃ F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q,
              targetFrame q ((Aall (B p z)) q) = r (sd F) ∧
              ∀ x w, ∃ u v : ASDAdjoint.Fiber E q,
                isC (U q ![x]) (V q ![w]) u ∧
                isC (U q ![w]) (V q ![x]) v ∧
                F ![x,w] = φ q • (u - v)) →
          (∀ p z : X, ∀ᵐ q ∂μ,
            let C := fun (b c : SU2HilbertTrace.HilbertSU2) =>
              SU2HilbertTrace.adjoint (SU2HilbertTrace.toActual b) c
            let r := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q =>
              (WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 2) ad g q
                ASDDomains.coefficientBasis W.toContinuousMultilinearMap) : NativePointRows)
            let sd := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q =>
              (1 / 2 : ℝ) • (W + ASDGeometry.hodgeAt G g q W)
            ∃ F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q,
              targetFrame q ((Aall (B p z)) q) = r (sd F) ∧
              (∀ x w, color q (F ![x,w]) =
                φ q • (C (readX p q x) (readX z q w) -
                  C (readX p q w) (readX z q x)))) ∧
          (∀ p z : X, ∀ᵐ q ∂μ, (WithLp.ofLp (targetFrame q ((Aall (B p z)) q))).1 = 0) := one_faithful_physical_color_works_for_every_high_bracket_and_target_frame.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneFaithfulPhysicalColorWorksForEveryHighBracketAndTargetFrame
