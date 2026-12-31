import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalDiagonalDeterminesEverySymmetricHighPair
import KnotHolonomy.ProofExecution20261113.OriginalTheActualGaugeLeavesOnlyOneExteriorEquationForTheLowReference

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 70000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationIntrinsicPairings

open OriginalThePhysicalDiagonalDeterminesEverySymmetricHighPair
open OriginalTheActualGaugeLeavesOnlyOneExteriorEquationForTheLowReference

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameHighQuadraticTermHasItsPhysicalSymmetricPolarization

universe u

private theorem symmetrize.{v,w}
    {X : Type u} {E : Type v} {Y : Type w}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (C : X →L[ℝ] X →L[ℝ] E) (M : X →L[ℝ] X) (R : E →L[ℝ] Y) :
    ∃ B : X →L[ℝ] X →L[ℝ] Y,
      (∀ x z, B x z = (1 / 2 : ℝ) • (R (C (M x) z) + R (C (M z) x))) ∧
      (∀ x z, B x z = B z x) ∧
      (∀ x, B x x = R (C (M x) x)) := by
  let D : X →L[ℝ] X →L[ℝ] Y :=
    (ContinuousLinearMap.compL ℝ X E Y R).comp (C.comp M)
  let B : X →L[ℝ] X →L[ℝ] Y := (1 / 2 : ℝ) • (D + D.flip)
  have formula (x z : X) :
      B x z = (1 / 2 : ℝ) • (R (C (M x) z) + R (C (M z) x)) := by
    rfl
  refine ⟨B, formula, ?_, ?_⟩
  · intro x z
    rw [formula, formula, add_comm]
  · intro x
    rw [formula, ← two_smul ℝ, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]

theorem the_same_high_quadratic_term_has_its_physical_symmetric_polarization :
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
      let g := S.metricData.metric
      let ad := ASDAdjoint.AdjointModel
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
      let φ := S.weight
      letI : MeasurableSpace P := borel P
      let μ := S.measure
      let H := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ
      ∀ (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
              let m := S.order
              ∀ (X : Submodule ℝ (ASDLinearization.SourceSpace μ m))
                (hX : (X : Set (ASDLinearization.SourceSpace μ m)) =
                  ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas g μ
                    S.reference.val.val S.nativeAdjoint 1 m),
              let Tensor := ASDAdjoint.CovariantTensor S.bundle 1
              let enc := fun x : X =>
                (⟨x.val, by
                  rw [← hX]
                  exact x.property⟩ : ASDDomains.Sobolev S.bundle S.adjoint S.atlas g μ
                    S.reference.val.val S.nativeAdjoint 1 m)
              let PhysOne := fun (x : X) (U : Tensor) =>
                ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas g μ
                  S.reference.val.val S.nativeAdjoint 1 m (fun _ => 1) (enc x) U
              ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
                (C : X →L[ℝ] X →L[ℝ] E) (M : X →L[ℝ] X)
                (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
                (R : E →L[ℝ] Y) (A : Y →L[ℝ] H),
                let read := fun (q : P)
                    (W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q) =>
                  (WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout
                    (V := ASDAdjoint.Fiber S.bundle) (p := 2) ad g q
                    ASDDomains.coefficientBasis
                    ((1 / 2 : ℝ) • (W + ASDGeometry.hodgeAt G g q W)).toContinuousMultilinearMap) :
                    NativePointRows)
                (∀ (x : X) (b : Tensor), PhysOne x b → ∀ᵐ q ∂μ,
                  ∃ D : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q,
                    (∀ v w, D ![v,w] = (2 * φ q) • originalAdjointCommutator (S.bundle.Fiber q)
                      (b q ![v]) (b q ![w])) ∧
                    targetFrame q ((A (R (C (M x) x))) q) = read q D) →
                ∃ B : X →L[ℝ] X →L[ℝ] Y,
                  (∀ x z, B x z = (1 / 2 : ℝ) • (R (C (M x) z) + R (C (M z) x))) ∧
                  (∀ x z, B x z = B z x) ∧
                  (∀ x, B x x = R (C (M x) x)) ∧
                  ∀ (p z : X) (U V : Tensor), PhysOne p U → PhysOne z V → ∀ᵐ q ∂μ,
                    let op := ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q)
                    let isC := fun x y z : ASDAdjoint.Fiber S.bundle q => ∀ t : S.bundle.Fiber q,
                      op z t = op x (op y t) - op y (op x t)
                    let r := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q =>
                      (WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout
                        (V := ASDAdjoint.Fiber S.bundle) (p := 2) ad g q
                        ASDDomains.coefficientBasis W.toContinuousMultilinearMap) : NativePointRows)
                    let sd := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q =>
                      (1 / 2 : ℝ) • (W + ASDGeometry.hodgeAt G g q W)
                    ∃ F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q,
                      targetFrame q ((A (B p z)) q) = r (sd F) ∧
                      ∀ x w, ∃ u v : ASDAdjoint.Fiber S.bundle q,
                        isC (U q ![x]) (V q ![w]) u ∧
                        isC (U q ![w]) (V q ![x]) v ∧
                        F ![x,w] = φ q • (u - v) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro g ad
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
  intro φ
  let _ : MeasurableSpace P := borel P
  intro μ H targetFrame m X hX Tensor enc PhysOne E _ _ C M
    Y _ _ _ R A read hread
  obtain ⟨B, formula, hsym, hdiag⟩ := symmetrize C M R
  refine ⟨B, formula, hsym, hdiag, ?_⟩
  refine the_physical_diagonal_determines_every_symmetric_high_pair
    S targetFrame X hX Y A B hsym ?_
  intro x b hb
  rw [hdiag x]
  exact hread x b hb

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
      let g := S.metricData.metric
      let ad := ASDAdjoint.AdjointModel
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
      let φ := S.weight
      letI : MeasurableSpace P := borel P
      let μ := S.measure
      let H := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ
      ∀ (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
              let m := S.order
              ∀ (X : Submodule ℝ (ASDLinearization.SourceSpace μ m))
                (hX : (X : Set (ASDLinearization.SourceSpace μ m)) =
                  ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas g μ
                    S.reference.val.val S.nativeAdjoint 1 m),
              let Tensor := ASDAdjoint.CovariantTensor S.bundle 1
              let enc := fun x : X =>
                (⟨x.val, by
                  rw [← hX]
                  exact x.property⟩ : ASDDomains.Sobolev S.bundle S.adjoint S.atlas g μ
                    S.reference.val.val S.nativeAdjoint 1 m)
              let PhysOne := fun (x : X) (U : Tensor) =>
                ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas g μ
                  S.reference.val.val S.nativeAdjoint 1 m (fun _ => 1) (enc x) U
              ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
                (C : X →L[ℝ] X →L[ℝ] E) (M : X →L[ℝ] X)
                (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
                (R : E →L[ℝ] Y) (A : Y →L[ℝ] H),
                let read := fun (q : P)
                    (W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q) =>
                  (WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout
                    (V := ASDAdjoint.Fiber S.bundle) (p := 2) ad g q
                    ASDDomains.coefficientBasis
                    ((1 / 2 : ℝ) • (W + ASDGeometry.hodgeAt G g q W)).toContinuousMultilinearMap) :
                    NativePointRows)
                (∀ (x : X) (b : Tensor), PhysOne x b → ∀ᵐ q ∂μ,
                  ∃ D : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q,
                    (∀ v w, D ![v,w] = (2 * φ q) • originalAdjointCommutator (S.bundle.Fiber q)
                      (b q ![v]) (b q ![w])) ∧
                    targetFrame q ((A (R (C (M x) x))) q) = read q D) →
                ∃ B : X →L[ℝ] X →L[ℝ] Y,
                  (∀ x z, B x z = (1 / 2 : ℝ) • (R (C (M x) z) + R (C (M z) x))) ∧
                  (∀ x z, B x z = B z x) ∧
                  (∀ x, B x x = R (C (M x) x)) ∧
                  ∀ (p z : X) (U V : Tensor), PhysOne p U → PhysOne z V → ∀ᵐ q ∂μ,
                    let op := ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q)
                    let isC := fun x y z : ASDAdjoint.Fiber S.bundle q => ∀ t : S.bundle.Fiber q,
                      op z t = op x (op y t) - op y (op x t)
                    let r := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q =>
                      (WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout
                        (V := ASDAdjoint.Fiber S.bundle) (p := 2) ad g q
                        ASDDomains.coefficientBasis W.toContinuousMultilinearMap) : NativePointRows)
                    let sd := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q =>
                      (1 / 2 : ℝ) • (W + ASDGeometry.hodgeAt G g q W)
                    ∃ F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q,
                      targetFrame q ((A (B p z)) q) = r (sd F) ∧
                      ∀ x w, ∃ u v : ASDAdjoint.Fiber S.bundle q,
                        isC (U q ![x]) (V q ![w]) u ∧
                        isC (U q ![w]) (V q ![x]) v ∧
                        F ![x,w] = φ q • (u - v) := the_same_high_quadratic_term_has_its_physical_symmetric_polarization.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameHighQuadraticTermHasItsPhysicalSymmetricPolarization
