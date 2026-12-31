import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalTurnAloneForcesTheFullGermAndEveryPureSlot
import KnotHolonomy.ProofExecution20261113.OriginalOneFaithfulPhysicalColorWorksForEveryHighBracketAndTargetFrame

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
open OriginalThePhysicalTurnAloneForcesTheFullGermAndEveryPureSlot
open OriginalOneFaithfulPhysicalColorWorksForEveryHighBracketAndTargetFrame

namespace KnotHolonomy.ProofExecution20261113.OriginalTheNativeOneFormAndTheUnprojectedTurnSupplyOneGerm

universe u

theorem the_native_one_form_and_the_unprojected_turn_supply_one_germ :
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
      ∀ (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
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
          Function.Injective Aall →
          (∀ x z, B x z = B z x) →
          ∀ (T : X →L[ℝ] Y) (f : Y),
          let read := fun (y : Y) (q : P) => targetFrame q ((Aall y) q)
          let pair := fun (q : P) (a : ASDAdjoint.CovariantTensor E 0)
              (F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q) =>
            (WithLp.toLp 2
              (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
                (p := 0) ad g q ASDDomains.coefficientBasis (a q),
               CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
                (p := 2) ad g q ASDDomains.coefficientBasis
                ((1 / 2 : ℝ) • (F + ASDGeometry.hodgeAt G g q F)).toContinuousMultilinearMap) :
                  NativePointRows)
          (∀ x, ∀ᵐ q ∂μ, ∃ (a a' : ASDAdjoint.CovariantTensor E 0)
            (F F' : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q),
            read (T x) q = pair q a F ∧ read (T (R₁ x)) q = pair q a' F' ∧
            rot q (a q 0) (a' q 0) ∧
            ∀ v w, rot q (F ![v,w]) (F' ![v,w])) →
          (∀ᵐ q ∂μ, ∃ (a : ASDAdjoint.CovariantTensor E 0)
            (F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q),
            read f q = pair q a F ∧ rot q (a q 0) (a q 0) ∧
            ∀ v w, rot q (F ![v,w]) (F ![v,w])) →
          ∃ (color : ∀ q : P, ASDAdjoint.Fiber S.bundle q ≃ₗ[ℝ] SU2HilbertTrace.HilbertSU2)
              (readX : X → ∀ q : P, TangentSpace (𝓡 4) q → SU2HilbertTrace.HilbertSU2),
            let jRead := fun q => color q (j q 0)
            let w := fun q => (Real.sqrt 2)⁻¹ • ((1 : Matrix2) + SU2HilbertTrace.toMatrix (jRead q))
            let w' := fun q => (Real.sqrt 2)⁻¹ • ((1 : Matrix2) - SU2HilbertTrace.toMatrix (jRead q))
            (∀ᵐ q ∂μ,
              toMatrix (color q (j q 0)) * toMatrix (color q (j q 0)) = -1 ∧
              ∀ b, ⟪color q (j q 0),color q b⟫_ℝ = ⟪j q 0,b⟫_ℝ) ∧
            (∀ x y, (∀ᵐ q ∂μ, ∀ v, readX x q v = readX y q v) → x = y) ∧
            (∀ x, ∀ᵐ q ∂μ, ∀ v, SU2HilbertTrace.toMatrix (readX (R₁ x) q v) =
              w q * SU2HilbertTrace.toMatrix (readX x q v) * w' q) ∧
            (∀ (x : X) (D : Tensor), PhysOne x D →
              ∀ᵐ q ∂μ, ∀ v, readX x q v = color q (D q ![v])) ∧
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
            (∀ p z : X, ∀ᵐ q ∂μ, (WithLp.ofLp (targetFrame q ((Aall (B p z)) q))).1 = 0) ∧
            let σ := fun q =>
              let K := fun b : HilbertSU2 => (1 / 2 : ℝ) • adjoint (toActual (jRead q)) b
              let Q := fun b => -K (K b);
              fun b => b - Q b + K b
            let P₁ : X →L[ℝ] X := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ X - R₁.comp R₁)
            let J := R₁.comp P₁
            (∀ x, R₁ (R₁ (R₁ (R₁ x))) = x) ∧
            (∀ x, R₁ (R₁ x) = x → R₁ x = x) ∧
            ∃ u : P → NativePointRows →ₗ[ℝ] NativePointRows,
            (∀ᵐ q ∂μ,
              let cq := color q
              let I := (CFCMetricReadout.originalFiberIsometry
                (V := ASDAdjoint.Fiber S.bundle) ad q ASDDomains.coefficientBasis).toLinearMap.comp
                cq.symm.toLinearMap
              let pack := fun A : (Fin 2 → Fin 4) → HilbertSU2 =>
                (WithLp.toLp 2 (0, WithLp.toLp 2 (fun idx => I (A idx.1) idx.2)) : NativePointRows);
              ∀ D, u q (pack D) = pack (fun s => σ q (D s))) ∧
            let Z := Filter.Germ (ae μ) NativePointRows
            ∃ (ι : Y →ₗ[ℝ] Z) (U : Z →ₗ[ℝ] Z),
            let Q : Z →ₗ[ℝ] Z := (1 / 2 : ℝ) • ((LinearMap.id : Z →ₗ[ℝ] Z) - U.comp U)
            let K := U.comp Q
            Function.Injective ι ∧
            (∀ y, ι y = ↑(read y)) ∧
            (∀ g : P → NativePointRows, U (↑g) = ↑(fun q => u q (g q))) ∧
            (∀ x, ι (T (R₁ x)) = U (ι (T x))) ∧
            (∀ x z, ι (B (R₁ x) (R₁ z)) = U (ι (B x z))) ∧
            (∀ x, P₁ (P₁ x) = P₁ x) ∧
            (∀ x, P₁ (J x) = J x) ∧
            (∀ x, J (P₁ x) = J x) ∧
            (∀ x, J (J x) = -P₁ x) ∧
            (∀ x, ι (T (P₁ x)) = Q (ι (T x))) ∧
            (∀ x, ι (T (J x)) = K (ι (T x))) ∧
            Q (ι f) = 0 ∧ K (ι f) = 0 ∧
            (∀ p z, P₁ p = 0 → Q (ι (B p z)) = ι (B p (P₁ z)) ∧
              K (ι (B p z)) = ι (B p (J z))) := by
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
  intro Y _ _ _ B Aall targetFrame hbr hinj hsym T f read pair hT hf
  let _ : CompleteSpace ↥X :=
    Submodule.topologicalClosure.completeSpace (originalCoreJetRangeSubmodule S 1 m)
  obtain ⟨_, color, readX, haxis, hconj, hfaith, hturn, hread, hrows⟩ :=
    one_faithful_physical_color_works_for_every_high_bracket_and_target_frame
      S hGeom j hj R₁ hrot
  obtain ⟨hraw, hzero⟩ := hrows Y B Aall targetFrame hbr
  have hsquare : ∀ᵐ q ∂μ, toMatrix (color q (j q 0)) * toMatrix (color q (j q 0)) = -1 := by
    filter_upwards [haxis] with q hq
    exact hq.1
  refine ⟨color, readX, haxis, hfaith, hturn, hread, hraw, hzero, ?_⟩
  exact the_physical_turn_alone_forces_the_full_germ_and_every_pure_slot
    S color j hsquare hconj X Y Aall hinj targetFrame R₁ readX hfaith
    T f B hsym hturn hraw hT hf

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
      ∀ (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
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
          Function.Injective Aall →
          (∀ x z, B x z = B z x) →
          ∀ (T : X →L[ℝ] Y) (f : Y),
          let read := fun (y : Y) (q : P) => targetFrame q ((Aall y) q)
          let pair := fun (q : P) (a : ASDAdjoint.CovariantTensor E 0)
              (F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q) =>
            (WithLp.toLp 2
              (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
                (p := 0) ad g q ASDDomains.coefficientBasis (a q),
               CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
                (p := 2) ad g q ASDDomains.coefficientBasis
                ((1 / 2 : ℝ) • (F + ASDGeometry.hodgeAt G g q F)).toContinuousMultilinearMap) :
                  NativePointRows)
          (∀ x, ∀ᵐ q ∂μ, ∃ (a a' : ASDAdjoint.CovariantTensor E 0)
            (F F' : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q),
            read (T x) q = pair q a F ∧ read (T (R₁ x)) q = pair q a' F' ∧
            rot q (a q 0) (a' q 0) ∧
            ∀ v w, rot q (F ![v,w]) (F' ![v,w])) →
          (∀ᵐ q ∂μ, ∃ (a : ASDAdjoint.CovariantTensor E 0)
            (F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q),
            read f q = pair q a F ∧ rot q (a q 0) (a q 0) ∧
            ∀ v w, rot q (F ![v,w]) (F ![v,w])) →
          ∃ (color : ∀ q : P, ASDAdjoint.Fiber S.bundle q ≃ₗ[ℝ] SU2HilbertTrace.HilbertSU2)
              (readX : X → ∀ q : P, TangentSpace (𝓡 4) q → SU2HilbertTrace.HilbertSU2),
            let jRead := fun q => color q (j q 0)
            let w := fun q => (Real.sqrt 2)⁻¹ • ((1 : Matrix2) + SU2HilbertTrace.toMatrix (jRead q))
            let w' := fun q => (Real.sqrt 2)⁻¹ • ((1 : Matrix2) - SU2HilbertTrace.toMatrix (jRead q))
            (∀ᵐ q ∂μ,
              toMatrix (color q (j q 0)) * toMatrix (color q (j q 0)) = -1 ∧
              ∀ b, ⟪color q (j q 0),color q b⟫_ℝ = ⟪j q 0,b⟫_ℝ) ∧
            (∀ x y, (∀ᵐ q ∂μ, ∀ v, readX x q v = readX y q v) → x = y) ∧
            (∀ x, ∀ᵐ q ∂μ, ∀ v, SU2HilbertTrace.toMatrix (readX (R₁ x) q v) =
              w q * SU2HilbertTrace.toMatrix (readX x q v) * w' q) ∧
            (∀ (x : X) (D : Tensor), PhysOne x D →
              ∀ᵐ q ∂μ, ∀ v, readX x q v = color q (D q ![v])) ∧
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
            (∀ p z : X, ∀ᵐ q ∂μ, (WithLp.ofLp (targetFrame q ((Aall (B p z)) q))).1 = 0) ∧
            let σ := fun q =>
              let K := fun b : HilbertSU2 => (1 / 2 : ℝ) • adjoint (toActual (jRead q)) b
              let Q := fun b => -K (K b);
              fun b => b - Q b + K b
            let P₁ : X →L[ℝ] X := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ X - R₁.comp R₁)
            let J := R₁.comp P₁
            (∀ x, R₁ (R₁ (R₁ (R₁ x))) = x) ∧
            (∀ x, R₁ (R₁ x) = x → R₁ x = x) ∧
            ∃ u : P → NativePointRows →ₗ[ℝ] NativePointRows,
            (∀ᵐ q ∂μ,
              let cq := color q
              let I := (CFCMetricReadout.originalFiberIsometry
                (V := ASDAdjoint.Fiber S.bundle) ad q ASDDomains.coefficientBasis).toLinearMap.comp
                cq.symm.toLinearMap
              let pack := fun A : (Fin 2 → Fin 4) → HilbertSU2 =>
                (WithLp.toLp 2 (0, WithLp.toLp 2 (fun idx => I (A idx.1) idx.2)) : NativePointRows);
              ∀ D, u q (pack D) = pack (fun s => σ q (D s))) ∧
            let Z := Filter.Germ (ae μ) NativePointRows
            ∃ (ι : Y →ₗ[ℝ] Z) (U : Z →ₗ[ℝ] Z),
            let Q : Z →ₗ[ℝ] Z := (1 / 2 : ℝ) • ((LinearMap.id : Z →ₗ[ℝ] Z) - U.comp U)
            let K := U.comp Q
            Function.Injective ι ∧
            (∀ y, ι y = ↑(read y)) ∧
            (∀ g : P → NativePointRows, U (↑g) = ↑(fun q => u q (g q))) ∧
            (∀ x, ι (T (R₁ x)) = U (ι (T x))) ∧
            (∀ x z, ι (B (R₁ x) (R₁ z)) = U (ι (B x z))) ∧
            (∀ x, P₁ (P₁ x) = P₁ x) ∧
            (∀ x, P₁ (J x) = J x) ∧
            (∀ x, J (P₁ x) = J x) ∧
            (∀ x, J (J x) = -P₁ x) ∧
            (∀ x, ι (T (P₁ x)) = Q (ι (T x))) ∧
            (∀ x, ι (T (J x)) = K (ι (T x))) ∧
            Q (ι f) = 0 ∧ K (ι f) = 0 ∧
            (∀ p z, P₁ p = 0 → Q (ι (B p z)) = ι (B p (P₁ z)) ∧
              K (ι (B p z)) = ι (B p (J z))) := the_native_one_form_and_the_unprojected_turn_supply_one_germ.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheNativeOneFormAndTheUnprojectedTurnSupplyOneGerm
