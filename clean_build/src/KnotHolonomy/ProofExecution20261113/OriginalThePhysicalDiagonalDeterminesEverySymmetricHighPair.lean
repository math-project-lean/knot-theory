import KnotHolonomy.ProofExecution20261113.OriginalTheThreeDiagonalReadsGiveTheActualMixedSelfDualBracket

noncomputable section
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

open OriginalTheThreeDiagonalReadsGiveTheActualMixedSelfDualBracket

namespace KnotHolonomy.ProofExecution20261113.OriginalThePhysicalDiagonalDeterminesEverySymmetricHighPair

universe u

private theorem recover_mixed_read (a b c d : NativePointRows)
    (h : a + b + (c + c) = a + b + (2 : ℝ) • d) : c = d := by
  have h₂ : (2 : ℝ) • c = (2 : ℝ) • d := by
    rw [two_smul ℝ c]
    exact add_left_cancel h
  have e := congrArg (fun x : NativePointRows => (1 / 2 : ℝ) • x) h₂
  simpa only [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] using e

theorem the_physical_diagonal_determines_every_symmetric_high_pair :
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
              ∀ (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
                (A : Y →L[ℝ] H)
                (B : X →L[ℝ] X →L[ℝ] Y),
                let read := fun (q : P)
                    (W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q) =>
                  (WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout
                    (V := ASDAdjoint.Fiber S.bundle) (p := 2) ad g q
                    ASDDomains.coefficientBasis
                    ((1 / 2 : ℝ) • (W + ASDGeometry.hodgeAt G g q W)).toContinuousMultilinearMap) :
                    NativePointRows)
                (∀ p z : X, B p z = B z p) →
                (∀ (x : X) (b : Tensor), PhysOne x b → ∀ᵐ q ∂μ,
                  ∃ D : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q,
                    (∀ v w, D ![v,w] = (2 * φ q) • originalAdjointCommutator (S.bundle.Fiber q)
                      (b q ![v]) (b q ![w])) ∧
                    targetFrame q ((A (B x x)) q) = read q D) →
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
  intro μ H targetFrame m X hX Tensor enc PhysOne Y _ _ _ A B read hs hd p z U V hp hz
  let val := fun (b : Tensor) (q : P) =>
    CovariantWeakSobolev.weightedTensor (V := ASDAdjoint.Fiber S.bundle) (p := 1)
      ad g ASDDomains.coefficientBasis (fun _ => 1) b q
  have hval (q : P) : val (U + V) q = val U q + val V q := by
    simp only [val, CovariantWeakSobolev.weightedTensor, one_mul]
    exact map_add (CFCMetricReadout.originalTensorReadout
      (V := ASDAdjoint.Fiber S.bundle) (p := 1) ad g q ASDDomains.coefficientBasis) (U q) (V q)
  have hsum : PhysOne (p + z) (U + V) := by
    change ∀ᵐ q ∂μ, val U q = (1 : ℝ) • (p.val 0 q) at hp
    change ∀ᵐ q ∂μ, val V q = (1 : ℝ) • (z.val 0 q) at hz
    change ∀ᵐ q ∂μ, val (U + V) q = (1 : ℝ) • ((p.val 0 + z.val 0) q)
    filter_upwards [hp, hz, Lp.coeFn_add (p.val 0) (z.val 0)] with q hu hv hq
    change (p.val 0 + z.val 0) q = p.val 0 q + z.val 0 q at hq
    rw [hval, hu, hv, hq, smul_add]
  let a : H := A (B p p)
  let b : H := A (B z z)
  let c : H := A (B p z)
  have hdiag : A (B (p + z) (p + z)) = a + b + (c + c) := by
    rw [map_add B, _root_.add_apply, map_add (B p), map_add (B z), hs z p,
      map_add A, map_add A, map_add A]
    change (a + c) + (c + b) = _
    abel
  filter_upwards [hd p U hp, hd z V hz, hd (p + z) (U + V) hsum,
    Lp.coeFn_add (a + b) (c + c), Lp.coeFn_add a b, Lp.coeFn_add c c]
    with q h₁ h₂ h₃ habc hab hcc
  obtain ⟨D₁, d₁, e₁⟩ := h₁
  obtain ⟨D₂, d₂, e₂⟩ := h₂
  obtain ⟨D₃, d₃, e₃⟩ := h₃
  let F := (1 / 2 : ℝ) • (D₃ - D₁ - D₂)
  obtain ⟨hread, hbracket⟩ :=
    the_three_diagonal_reads_give_the_actual_mixed_self_dual_bracket S q (φ q)
      (fun v => U q ![v]) (fun v => V q ![v]) D₁ D₂ D₃ d₁ d₂ d₃
  refine ⟨F, ?_, hbracket⟩
  change targetFrame q (c q) = read q F
  change targetFrame q (a q) = read q D₁ at e₁
  change targetFrame q (b q) = read q D₂ at e₂
  change read q D₃ = read q D₁ + read q D₂ + (2 : ℝ) • read q F at hread
  change (a + b + (c + c)) q = (a + b) q + (c + c) q at habc
  change (a + b) q = a q + b q at hab
  change (c + c) q = c q + c q at hcc
  rw [hdiag, habc, hab, hcc, map_add, map_add, map_add, e₁, e₂, hread] at e₃
  exact recover_mixed_read _ _ _ _ e₃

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
              ∀ (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
                (A : Y →L[ℝ] H)
                (B : X →L[ℝ] X →L[ℝ] Y),
                let read := fun (q : P)
                    (W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q) =>
                  (WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout
                    (V := ASDAdjoint.Fiber S.bundle) (p := 2) ad g q
                    ASDDomains.coefficientBasis
                    ((1 / 2 : ℝ) • (W + ASDGeometry.hodgeAt G g q W)).toContinuousMultilinearMap) :
                    NativePointRows)
                (∀ p z : X, B p z = B z p) →
                (∀ (x : X) (b : Tensor), PhysOne x b → ∀ᵐ q ∂μ,
                  ∃ D : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q,
                    (∀ v w, D ![v,w] = (2 * φ q) • originalAdjointCommutator (S.bundle.Fiber q)
                      (b q ![v]) (b q ![w])) ∧
                    targetFrame q ((A (B x x)) q) = read q D) →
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
                      F ![x,w] = φ q • (u - v) := the_physical_diagonal_determines_every_symmetric_high_pair.{u}

end KnotHolonomy.ProofExecution20261113.OriginalThePhysicalDiagonalDeterminesEverySymmetricHighPair
