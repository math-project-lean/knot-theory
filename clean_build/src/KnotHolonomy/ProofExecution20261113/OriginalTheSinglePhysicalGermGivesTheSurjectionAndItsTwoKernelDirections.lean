import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalGermCarriesAllFourLocalQuotientTests
import KnotHolonomy.ProofExecution20261113.OriginalOnlyTheActualPureLoadsOfTheDenseCoreNeedFourLocalTests

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationNormalizedRowNorm
open scoped Topology ContDiff Manifold BigOperators Classical
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1510000000
set_option maxRecDepth 183000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open OriginalASDDataToCoulombQuotient
open KnotHolonomy.Dots.Development.GaugeGeometry
open Pro002V004.OriginalActualCutoffLocalSlot
open OriginalASDSelectedSourceUsesItsActualFrames
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open scoped Matrix Matrix.Norms.Elementwise
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002HigherOriginalBracketRows
open ASDSectors WithLp
open scoped InnerProductSpace
open OriginalThePhysicalGermCarriesAllFourLocalQuotientTests
open OriginalOnlyTheActualPureLoadsOfTheDenseCoreNeedFourLocalTests

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSinglePhysicalGermGivesTheSurjectionAndItsTwoKernelDirections

universe u

theorem the_single_physical_germ_gives_the_surjection_and_its_two_kernel_directions :
    ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
      let G := S.completion
      letI := G.ambientT2
      letI := G.ambientCharts
      letI := G.ambientManifold
      let P := ASDGeometry.Complement G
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
      let g := S.metricData.metric
      let ad := ASDAdjoint.AdjointModel
      0 < ν → S.GeometryConditions →
      let FiberModel := ASDAdjoint.AdjointModel
      let W := ASDAdjoint.Fiber S.bundle
      let Ztan := Model 4
      let Tan := TangentSpace (𝓡 4) (M := P)
      let FiberMap := FiberModel →L[ℝ] FiberModel
      let TangentMap := Ztan →L[ℝ] Ztan
      (∀ a : P,
        @Measurable P FiberMap (borel P) (borel FiberMap)
          (fun q => ((trivializationAt FiberModel W q).continuousLinearMapAt ℝ q).comp
            ((trivializationAt FiberModel W a).symmL ℝ q)) ∧
        @Measurable P FiberMap (borel P) (borel FiberMap)
          (fun q => ((trivializationAt FiberModel W a).continuousLinearMapAt ℝ q).comp
            ((trivializationAt FiberModel W q).symmL ℝ q)) ∧
        @Measurable P TangentMap (borel P) (borel TangentMap)
          (fun q => ((trivializationAt Ztan Tan q).continuousLinearMapAt ℝ q).comp
            ((trivializationAt Ztan Tan a).symmL ℝ q)) ∧
        @Measurable P TangentMap (borel P) (borel TangentMap)
          (fun q => ((trivializationAt Ztan Tan a).continuousLinearMapAt ℝ q).comp
            ((trivializationAt Ztan Tan q).symmL ℝ q))) →
        ∀ (j : ASDAdjoint.CovariantTensor S.bundle 0),
          let φ := S.weight
          letI : MeasurableSpace P := borel P
          let μ := S.measure
          let XT := ASDLinearization.SourceSpace μ 1
          let YT := ASDLinearization.TargetSpace μ 1
          ∀ (isR : Bool → Prop),
            KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
            ∀ (endRegion : Bool → Set P),
              (∀ e, IsOpen (endRegion e)) →
              (∀ e p, p ∈ endRegion e ↔
                ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
                  (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
                  1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
          ∀ (SX : Submodule ℝ XT) (TY : Submodule ℝ YT),
             (TY : Set YT) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
              S.metricData.metric μ S.reference S.nativeAdjoint 1 →
          (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas g μ
            S.reference S.nativeAdjoint 1 →
          ∀ (Pref : SX →L[ℝ] TY),
            ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
              μ S.reference S.nativeAdjoint 1 S.weight 0 SX TY Pref →
            let H := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ
            let nativeRead : YT → P → NativePointRows := fun y q =>
              WithLp.toLp 2 ((WithLp.ofLp y).1 0 q, (WithLp.ofLp y).2 0 q)
            ∀ (IY : H ≃L[ℝ] TY)
              (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
              (∀ y : H, nativeRead (IY y) =ᵐ[μ] fun q => targetFrame q (y q)) →
              ∀ sourceIndex : CovariantSobolev.JetIndex
                  (n := 4) (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12,
              let re := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ sourceIndex
              ∀ value : SX →L[ℝ] H,
                (∀ x : SX, ⇑(value x) =ᵐ[μ] fun q => re (x.val 0 q)) →
      ∀ (β : ASDAdjoint.CovariantTensor S.bundle 1) (Pa : SX →L[ℝ] TY),
        ASDLinearization.Realizes S.bundle S.adjoint S.atlas g μ
          S.reference S.nativeAdjoint 1 S.weight β SX TY Pa →
      (∀ᵐ q ∂μ, ∀ v : TangentSpace (𝓡 4) q, ∃ r : ℝ, β q ![v] = r • j q 0) →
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
      let P₁ := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ X - R₁.comp R₁)
      let J₁ := R₁.comp P₁
    let E := S.bundle;
      (∀ᵐ q ∂μ, ‖j q 0‖ = 1) →
      let rot := fun (q : P) (x z : ASDAdjoint.Fiber E q) =>
        let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q);
        ∀ t : E.Fiber q, (2 : ℂ) • op z t =
          (op x t - op x (op (j q 0) t)) +
            (op (j q 0) (op x t) - op (j q 0) (op x (op (j q 0) t)))
      (∀ x D D', PhysOne x D → PhysOne (R₁ x) D' →
        ∀ᵐ q ∂μ, ∀ v, rot q (D q ![v]) (D' q ![v])) →
    ∀ Y : Submodule ℝ (ASDLinearization.TargetSpace S.measure m),
      (Y : Set (ASDLinearization.TargetSpace S.measure m)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint m →
    let V := originalNativeSobolevSubmodule S 0 (m-1);
          ∀ (B : X →L[ℝ] X →L[ℝ] Y)
          (Aall : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 μ),
      (∀ y : Y, ∀ᵐ p ∂S.measure, targetFrame p (Aall y p) =
        WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 p, (WithLp.ofLp y.val).2 0 p)) →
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
      let VF := ∀ q : P, TangentSpace (𝓡 4) q
      let smooth := fun (V : VF) (q : P) =>
        ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
          (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 4) P)) q
      let good := fun (f : ∀ q : P, ASDAdjoint.Fiber S.bundle q) (q : P) =>
        ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ad)) ∞
          (fun x => (⟨x, f x⟩ : TotalSpace ad (ASDAdjoint.Fiber S.bundle))) q
      (∀ q : P, good (fun x => j x 0) q) →
            (∀ F : ASDClosedGraph.TwoForm S.bundle,
            ∀ I : ∀ q : P, ASDAdjoint.Fiber S.bundle q ≃ₗ[ℝ] SU2HilbertTrace.HilbertSU2,
            (∀ q : P, ∀ V W : VF, smooth V q → smooth W q →
              good (fun x => F x ![V x,W x]) q) →
            (∀ᵐ q ∂μ,
              SU2HilbertTrace.toMatrix (I q (j q 0)) * SU2HilbertTrace.toMatrix (I q (j q 0)) = -1 ∧
              ∀ b, ⟪I q (j q 0),I q b⟫_ℝ = ⟪j q 0,b⟫_ℝ) →
            ∀ η ξ : P → ℝ,
            ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ η →
            HasCompactSupport η →
            ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ξ →
                  ∃ (T : ASDAdjoint.CovariantTensor S.bundle 1)
                    (γ : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
                    CovariantSobolev.SmoothTensor ad T ∧
                    ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 1 T ∧
                    (∀ q : P,
                      let J := CovariantSobolev.jetAt ad g S.nativeAdjoint.val T 1 q;
                      -(∑ i : Fin 4, J ![CovariantSobolev.metricFrame g q i,
                        CovariantSobolev.metricFrame g q i]) = 0) ∧
                    (∀ q : P,
                      let J := CovariantSobolev.jetAt ad g S.nativeAdjoint.val T 1 q
                      ∃ a : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ,
                        a + ASDGeometry.hodgeAt G g q a = 0 ∧
                        ∀ u v, J ![u,v] - J ![v,u] + γ q ![u,v] • j q 0 = a ![u,v] • j q 0) ∧
                    MemLp (fun q => (φ q)⁻¹ • CFCMetricReadout.originalTensorReadout
                      (V := ASDAdjoint.Fiber S.bundle) ad g q ASDDomains.coefficientBasis (T q)) 2 μ ∧
                    (∀ᵐ q ∂μ, ∀ v : TangentSpace (𝓡 4) q, ∃ c : ℝ, T q ![v] = c • j q 0) ∧
                    ∀ᵐ q ∂μ,
                      let Wq := ASDAdjoint.Fiber S.bundle q
                      let I : Wq ≃ₗ[ℝ] SU2HilbertTrace.HilbertSU2 := I q
                      let j₀ := I (j q 0)
                      let C := fun (b c : SU2HilbertTrace.HilbertSU2) =>
                        SU2HilbertTrace.adjoint (SU2HilbertTrace.toActual b) c
                      let K := fun b : SU2HilbertTrace.HilbertSU2 => (1 / 2 : ℝ) • C j₀ b
                      let Q := fun b : SU2HilbertTrace.HilbertSU2 => -K (K b)
                      ∀ x w, γ q ![x,w] • j₀ =
                        -(φ q * (η q ^ 2 * ξ q)) • (I (F q ![x,w]) - Q (I (F q ![x,w])))) →
      let Q₀ := IY.symm.toContinuousLinearMap.comp Pa
      Q₀.IsFredholm → T.range = Q₀.range.comap Aall.toLinearMap →
      T.IsFredholm → T.index = 1 →
    ∃ q : Y →L[ℝ] V,
      (∀ y : Y, (q y).val = (WithLp.ofLp y.val).1) ∧
            (∀ x, R₁ (R₁ (R₁ (R₁ x))) = x) ∧
            (∀ x, R₁ (R₁ x) = x → R₁ x = x) ∧
            ∃ u : P → NativePointRows →ₗ[ℝ] NativePointRows,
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
            (∀ x, P₁ (J₁ x) = J₁ x) ∧
            (∀ x, J₁ (P₁ x) = J₁ x) ∧
            (∀ x, J₁ (J₁ x) = -P₁ x) ∧
            (∀ x, ι (T (P₁ x)) = Q (ι (T x))) ∧
            (∀ x, ι (T (J₁ x)) = K (ι (T x))) ∧
            Q (ι f) = 0 ∧ K (ι f) = 0 ∧
            (∀ p z, P₁ p = 0 → Q (ι (B p z)) = ι (B p (P₁ z)) ∧
              K (ι (B p z)) = ι (B p (J₁ z))) ∧
      let pairs₀ : Set (Y × Y) :=
        {v | ∃ p z : X, P₁ p = 0 ∧ v = (-B p (J₁ z), B p (P₁ z))}
      ∀ (ell : Y →ₗ[ℝ] ℝ),
      (∀ x, ell (T x) = 0) → 0 < ell f →
      (∀ x, P₁ x = 0 → T x = 0 → x = 0) →
      ∀ Λ : V →ₗ[ℝ] ℝ, ell = Λ.comp q.toLinearMap →
      ∀ (U₀ : Type) [AddCommGroup U₀] [Module ℝ U₀]
        (d : U₀ →ₗ[ℝ] X) (E : U₀ ≃ₗ[ℝ] LinearMap.ker Λ),
      (∀ w, q (T (d w)) = -(E w).val) →
      let V₁ := WithLp 2 (X × ℝ)
      ∃ D : V₁ →L[ℝ] Y, ∃ P' J' : V₁ →L[ℝ] V₁,
        (∀ v : V₁, D v = T (ofLp v).1 + (ofLp v).2 • f) ∧
        (∀ v : V₁, P' v = toLp 2 (P₁ (ofLp v).1, 0)) ∧
        (∀ v : V₁, J' v = toLp 2 (J₁ (ofLp v).1, 0)) ∧
      ∃ pairs : List (Y × Y), (∀ p ∈ pairs, p ∈ pairs₀) ∧
      D.range ⊔ Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1} = ⊤ ∧
      let targets := {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2}
      let H := Submodule.span ℝ targets
      ∃ L : V₁ →L[ℝ] Y,
        (∀ v, L v ∈ H) ∧ IsCompactOperator (L : V₁ → Y) ∧
        (D + L).IsFredholm ∧ (D + L).index = 2 ∧
        (∀ v, P' v = 0 → L v = 0) ∧
        (∀ v, ι (L (P' v)) = Q (ι (L v))) ∧
        (∀ v, ι (L (J' v)) = K (ι (L v))) ∧
        (∀ v, (D + L) v = 0 → P' v = v ∧ (D + L) (J' v) = 0) ∧
        Function.Surjective (D + L) ∧ Module.finrank ℝ (D + L).ker = 2 ∧
        (∀ (v : V₁) (c s : ℝ), ι (L (v - P' v + c • P' v + s • J' v)) =
          c • ι (L v) + s • K (ι (L v))) ∧
        (∀ v : V₁, L v = L (toLp 2 ((ofLp v).1, 0))) ∧
        (∀ v, ell (L v) = 0) ∧
        ∀ v : V₁, ell ((D + L) v) = 0 → (ofLp v).2 = 0 := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P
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
  intro g ad hν hG _F _W _Ztan _Tan _FiberMap _TangentMap hBorel j φ
  let _ : MeasurableSpace P := borel P
  intro μ XT YT isR hReg endRegion hOpen hRegion SX TY hTY hSX Pref hPref
    H nativeRead IY targetFrame hframe sourceIndex re value hvalue
    β Pa hPa hβ m X Tensor enc PhysOne R₁ P₁ J₁ E hunit rot hrot
    Y hY V B Aall hslots hbr hinj hsym T f read pair hT hf VF smooth good hj hsupply
    Q₀ hQ₀ hRange hFred hiT
  let _ := G.ambientSecondCountable
  let _ : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace (Model 4) P
  let _ : SigmaCompactSpace P := sigmaCompactSpace_of_locallyCompact_secondCountable
  have hclosed : IsClosed (Y : Set (ASDLinearization.TargetSpace S.measure m)) := by
    rw [hY]
    exact isClosed_closure
  let _ : CompleteSpace Y := hclosed.completeSpace_coe
  let _ : CompleteSpace ↥X :=
    Submodule.topologicalClosure.completeSpace (originalCoreJetRangeSubmodule S 1 m)
  obtain ⟨hzero, h4, hfix, u, ι, U, hi, hι, hU, hTR, hBR, hPP, hPJ, hJP, hJJ,
      hTP, hTJ, hfQ, hfK, hB, hloc⟩ :=
    the_physical_germ_carries_all_four_local_quotient_tests
      S hν hG hBorel j isR hReg endRegion hOpen hRegion
      SX TY hTY hSX Pref hPref IY targetFrame hframe sourceIndex value hvalue
      β Pa hPa hβ R₁ hunit hrot Y B Aall hbr hinj hsym T f hT hf hj hsupply
  obtain ⟨q, hq, hfinish⟩ :=
    only_the_actual_pure_loads_of_the_dense_core_need_four_local_tests
      S hG m Y hY Aall targetFrame hslots
  refine ⟨q, hq, h4, hfix, u, ι, U, hi, hι, hU, hTR, hBR, hPP, hPJ, hJP, hJJ,
    hTP, hTJ, hfQ, hfK, hB, ?_⟩
  intro pairs₀ ell hellT hpos hfix0 Λ hell U₀ _ _ d E₀ hd
  let Z := Filter.Germ (ae μ) NativePointRows
  let Q : Z →ₗ[ℝ] Z := (1 / 2 : ℝ) • ((LinearMap.id : Z →ₗ[ℝ] Z) - U.comp U)
  exact hfinish X Z P₁ J₁ ι Q (U.comp Q) hi hPP hPJ hJP hJJ T hFred hiT
    f ell hellT hpos hfix0 hTP hTJ hfQ hfK SX Q₀ hQ₀ B hB Λ hell U₀ d E₀ hd
    hzero hRange hloc

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
      let G := S.completion
      letI := G.ambientT2
      letI := G.ambientCharts
      letI := G.ambientManifold
      let P := ASDGeometry.Complement G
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
      let g := S.metricData.metric
      let ad := ASDAdjoint.AdjointModel
      0 < ν → S.GeometryConditions →
      let FiberModel := ASDAdjoint.AdjointModel
      let W := ASDAdjoint.Fiber S.bundle
      let Ztan := Model 4
      let Tan := TangentSpace (𝓡 4) (M := P)
      let FiberMap := FiberModel →L[ℝ] FiberModel
      let TangentMap := Ztan →L[ℝ] Ztan
      (∀ a : P,
        @Measurable P FiberMap (borel P) (borel FiberMap)
          (fun q => ((trivializationAt FiberModel W q).continuousLinearMapAt ℝ q).comp
            ((trivializationAt FiberModel W a).symmL ℝ q)) ∧
        @Measurable P FiberMap (borel P) (borel FiberMap)
          (fun q => ((trivializationAt FiberModel W a).continuousLinearMapAt ℝ q).comp
            ((trivializationAt FiberModel W q).symmL ℝ q)) ∧
        @Measurable P TangentMap (borel P) (borel TangentMap)
          (fun q => ((trivializationAt Ztan Tan q).continuousLinearMapAt ℝ q).comp
            ((trivializationAt Ztan Tan a).symmL ℝ q)) ∧
        @Measurable P TangentMap (borel P) (borel TangentMap)
          (fun q => ((trivializationAt Ztan Tan a).continuousLinearMapAt ℝ q).comp
            ((trivializationAt Ztan Tan q).symmL ℝ q))) →
        ∀ (j : ASDAdjoint.CovariantTensor S.bundle 0),
          let φ := S.weight
          letI : MeasurableSpace P := borel P
          let μ := S.measure
          let XT := ASDLinearization.SourceSpace μ 1
          let YT := ASDLinearization.TargetSpace μ 1
          ∀ (isR : Bool → Prop),
            KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
            ∀ (endRegion : Bool → Set P),
              (∀ e, IsOpen (endRegion e)) →
              (∀ e p, p ∈ endRegion e ↔
                ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
                  (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
                  1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
          ∀ (SX : Submodule ℝ XT) (TY : Submodule ℝ YT),
             (TY : Set YT) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
              S.metricData.metric μ S.reference S.nativeAdjoint 1 →
          (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas g μ
            S.reference S.nativeAdjoint 1 →
          ∀ (Pref : SX →L[ℝ] TY),
            ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
              μ S.reference S.nativeAdjoint 1 S.weight 0 SX TY Pref →
            let H := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ
            let nativeRead : YT → P → NativePointRows := fun y q =>
              WithLp.toLp 2 ((WithLp.ofLp y).1 0 q, (WithLp.ofLp y).2 0 q)
            ∀ (IY : H ≃L[ℝ] TY)
              (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
              (∀ y : H, nativeRead (IY y) =ᵐ[μ] fun q => targetFrame q (y q)) →
              ∀ sourceIndex : CovariantSobolev.JetIndex
                  (n := 4) (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12,
              let re := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ sourceIndex
              ∀ value : SX →L[ℝ] H,
                (∀ x : SX, ⇑(value x) =ᵐ[μ] fun q => re (x.val 0 q)) →
      ∀ (β : ASDAdjoint.CovariantTensor S.bundle 1) (Pa : SX →L[ℝ] TY),
        ASDLinearization.Realizes S.bundle S.adjoint S.atlas g μ
          S.reference S.nativeAdjoint 1 S.weight β SX TY Pa →
      (∀ᵐ q ∂μ, ∀ v : TangentSpace (𝓡 4) q, ∃ r : ℝ, β q ![v] = r • j q 0) →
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
      let P₁ := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ X - R₁.comp R₁)
      let J₁ := R₁.comp P₁
    let E := S.bundle;
      (∀ᵐ q ∂μ, ‖j q 0‖ = 1) →
      let rot := fun (q : P) (x z : ASDAdjoint.Fiber E q) =>
        let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q);
        ∀ t : E.Fiber q, (2 : ℂ) • op z t =
          (op x t - op x (op (j q 0) t)) +
            (op (j q 0) (op x t) - op (j q 0) (op x (op (j q 0) t)))
      (∀ x D D', PhysOne x D → PhysOne (R₁ x) D' →
        ∀ᵐ q ∂μ, ∀ v, rot q (D q ![v]) (D' q ![v])) →
    ∀ Y : Submodule ℝ (ASDLinearization.TargetSpace S.measure m),
      (Y : Set (ASDLinearization.TargetSpace S.measure m)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint m →
    let V := originalNativeSobolevSubmodule S 0 (m-1);
          ∀ (B : X →L[ℝ] X →L[ℝ] Y)
          (Aall : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 μ),
      (∀ y : Y, ∀ᵐ p ∂S.measure, targetFrame p (Aall y p) =
        WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 p, (WithLp.ofLp y.val).2 0 p)) →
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
      let VF := ∀ q : P, TangentSpace (𝓡 4) q
      let smooth := fun (V : VF) (q : P) =>
        ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
          (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 4) P)) q
      let good := fun (f : ∀ q : P, ASDAdjoint.Fiber S.bundle q) (q : P) =>
        ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ad)) ∞
          (fun x => (⟨x, f x⟩ : TotalSpace ad (ASDAdjoint.Fiber S.bundle))) q
      (∀ q : P, good (fun x => j x 0) q) →
            (∀ F : ASDClosedGraph.TwoForm S.bundle,
            ∀ I : ∀ q : P, ASDAdjoint.Fiber S.bundle q ≃ₗ[ℝ] SU2HilbertTrace.HilbertSU2,
            (∀ q : P, ∀ V W : VF, smooth V q → smooth W q →
              good (fun x => F x ![V x,W x]) q) →
            (∀ᵐ q ∂μ,
              SU2HilbertTrace.toMatrix (I q (j q 0)) * SU2HilbertTrace.toMatrix (I q (j q 0)) = -1 ∧
              ∀ b, ⟪I q (j q 0),I q b⟫_ℝ = ⟪j q 0,b⟫_ℝ) →
            ∀ η ξ : P → ℝ,
            ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ η →
            HasCompactSupport η →
            ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ξ →
                  ∃ (T : ASDAdjoint.CovariantTensor S.bundle 1)
                    (γ : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
                    CovariantSobolev.SmoothTensor ad T ∧
                    ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 1 T ∧
                    (∀ q : P,
                      let J := CovariantSobolev.jetAt ad g S.nativeAdjoint.val T 1 q;
                      -(∑ i : Fin 4, J ![CovariantSobolev.metricFrame g q i,
                        CovariantSobolev.metricFrame g q i]) = 0) ∧
                    (∀ q : P,
                      let J := CovariantSobolev.jetAt ad g S.nativeAdjoint.val T 1 q
                      ∃ a : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ,
                        a + ASDGeometry.hodgeAt G g q a = 0 ∧
                        ∀ u v, J ![u,v] - J ![v,u] + γ q ![u,v] • j q 0 = a ![u,v] • j q 0) ∧
                    MemLp (fun q => (φ q)⁻¹ • CFCMetricReadout.originalTensorReadout
                      (V := ASDAdjoint.Fiber S.bundle) ad g q ASDDomains.coefficientBasis (T q)) 2 μ ∧
                    (∀ᵐ q ∂μ, ∀ v : TangentSpace (𝓡 4) q, ∃ c : ℝ, T q ![v] = c • j q 0) ∧
                    ∀ᵐ q ∂μ,
                      let Wq := ASDAdjoint.Fiber S.bundle q
                      let I : Wq ≃ₗ[ℝ] SU2HilbertTrace.HilbertSU2 := I q
                      let j₀ := I (j q 0)
                      let C := fun (b c : SU2HilbertTrace.HilbertSU2) =>
                        SU2HilbertTrace.adjoint (SU2HilbertTrace.toActual b) c
                      let K := fun b : SU2HilbertTrace.HilbertSU2 => (1 / 2 : ℝ) • C j₀ b
                      let Q := fun b : SU2HilbertTrace.HilbertSU2 => -K (K b)
                      ∀ x w, γ q ![x,w] • j₀ =
                        -(φ q * (η q ^ 2 * ξ q)) • (I (F q ![x,w]) - Q (I (F q ![x,w])))) →
      let Q₀ := IY.symm.toContinuousLinearMap.comp Pa
      Q₀.IsFredholm → T.range = Q₀.range.comap Aall.toLinearMap →
      T.IsFredholm → T.index = 1 →
    ∃ q : Y →L[ℝ] V,
      (∀ y : Y, (q y).val = (WithLp.ofLp y.val).1) ∧
            (∀ x, R₁ (R₁ (R₁ (R₁ x))) = x) ∧
            (∀ x, R₁ (R₁ x) = x → R₁ x = x) ∧
            ∃ u : P → NativePointRows →ₗ[ℝ] NativePointRows,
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
            (∀ x, P₁ (J₁ x) = J₁ x) ∧
            (∀ x, J₁ (P₁ x) = J₁ x) ∧
            (∀ x, J₁ (J₁ x) = -P₁ x) ∧
            (∀ x, ι (T (P₁ x)) = Q (ι (T x))) ∧
            (∀ x, ι (T (J₁ x)) = K (ι (T x))) ∧
            Q (ι f) = 0 ∧ K (ι f) = 0 ∧
            (∀ p z, P₁ p = 0 → Q (ι (B p z)) = ι (B p (P₁ z)) ∧
              K (ι (B p z)) = ι (B p (J₁ z))) ∧
      let pairs₀ : Set (Y × Y) :=
        {v | ∃ p z : X, P₁ p = 0 ∧ v = (-B p (J₁ z), B p (P₁ z))}
      ∀ (ell : Y →ₗ[ℝ] ℝ),
      (∀ x, ell (T x) = 0) → 0 < ell f →
      (∀ x, P₁ x = 0 → T x = 0 → x = 0) →
      ∀ Λ : V →ₗ[ℝ] ℝ, ell = Λ.comp q.toLinearMap →
      ∀ (U₀ : Type) [AddCommGroup U₀] [Module ℝ U₀]
        (d : U₀ →ₗ[ℝ] X) (E : U₀ ≃ₗ[ℝ] LinearMap.ker Λ),
      (∀ w, q (T (d w)) = -(E w).val) →
      let V₁ := WithLp 2 (X × ℝ)
      ∃ D : V₁ →L[ℝ] Y, ∃ P' J' : V₁ →L[ℝ] V₁,
        (∀ v : V₁, D v = T (ofLp v).1 + (ofLp v).2 • f) ∧
        (∀ v : V₁, P' v = toLp 2 (P₁ (ofLp v).1, 0)) ∧
        (∀ v : V₁, J' v = toLp 2 (J₁ (ofLp v).1, 0)) ∧
      ∃ pairs : List (Y × Y), (∀ p ∈ pairs, p ∈ pairs₀) ∧
      D.range ⊔ Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1} = ⊤ ∧
      let targets := {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2}
      let H := Submodule.span ℝ targets
      ∃ L : V₁ →L[ℝ] Y,
        (∀ v, L v ∈ H) ∧ IsCompactOperator (L : V₁ → Y) ∧
        (D + L).IsFredholm ∧ (D + L).index = 2 ∧
        (∀ v, P' v = 0 → L v = 0) ∧
        (∀ v, ι (L (P' v)) = Q (ι (L v))) ∧
        (∀ v, ι (L (J' v)) = K (ι (L v))) ∧
        (∀ v, (D + L) v = 0 → P' v = v ∧ (D + L) (J' v) = 0) ∧
        Function.Surjective (D + L) ∧ Module.finrank ℝ (D + L).ker = 2 ∧
        (∀ (v : V₁) (c s : ℝ), ι (L (v - P' v + c • P' v + s • J' v)) =
          c • ι (L v) + s • K (ι (L v))) ∧
        (∀ v : V₁, L v = L (toLp 2 ((ofLp v).1, 0))) ∧
        (∀ v, ell (L v) = 0) ∧
        ∀ v : V₁, ell ((D + L) v) = 0 → (ofLp v).2 = 0 := the_single_physical_germ_gives_the_surjection_and_its_two_kernel_directions.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSinglePhysicalGermGivesTheSurjectionAndItsTwoKernelDirections
