import KnotHolonomy.ProofExecution20261113.OriginalTheVerySameTurnReadsTheFourPhysicalPairsAndTheWholeEquivariantGerm
import KnotHolonomy.ProofExecution20261113.OriginalTheActualAdjointQuarterTurnFixesPreciselyTheHalfTurnKernel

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
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 30000
set_option maxHeartbeats 120000000
set_option synthInstance.maxHeartbeats 900000

open OriginalASDDataToCoulombQuotient
open KnotHolonomy.Dots.Development.GaugeGeometry
open Pro002V004.OriginalActualCutoffLocalSlot
open OriginalASDSelectedSourceUsesItsActualFrames
open SU2HilbertTrace
open scoped Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.FullContracts20261013.ASDSectors
open private read_scalar from KnotHolonomy.ProofExecution20261113.OriginalTheSamePointwiseTurnCarriesBothScalarAndHodgeRows
open OriginalTheVerySameTurnReadsTheFourPhysicalPairsAndTheWholeEquivariantGerm
open OriginalTheActualAdjointQuarterTurnFixesPreciselyTheHalfTurnKernel

namespace KnotHolonomy.ProofExecution20261113.OriginalThePhysicalTurnAloneForcesTheFullGermAndEveryPureSlot

universe u

private theorem pack_rows (x : NativeCoordinate 0) (y : NativeCoordinate 2) :
    (WithLp.toLp 2 (x, 0) : NativePointRows) +
      (WithLp.toLp 2 (0, y) : NativePointRows) = WithLp.toLp 2 (x, y) := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · exact add_zero x
  · exact zero_add y

private theorem color_turn (j b z : HilbertSU2)
    (hj : toMatrix j * toMatrix j = -1)
    (hz : toMatrix z =
      ((Real.sqrt 2)⁻¹ • ((1 : Matrix2) + toMatrix j)) * toMatrix b *
      ((Real.sqrt 2)⁻¹ • ((1 : Matrix2) - toMatrix j))) :
    let K := fun x : HilbertSU2 => (1 / 2 : ℝ) • adjoint (toActual j) x
    let Q := fun x => -K (K x);
    z = b - Q b + K b := by
  apply toActual.injective
  apply Subtype.val_injective
  exact hz.trans
    ((the_actual_adjoint_quarter_turn_fixes_precisely_the_half_turn_kernel.{0}).1 j hj b).1.symm

theorem the_physical_turn_alone_forces_the_full_germ_and_every_pure_slot :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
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
    let g := S.metricData.metric
    let ad := ASDAdjoint.AdjointModel
    let μ := S.measure
    let φ := S.weight
    ∀ (colors : ∀ q : P, ASDAdjoint.Fiber S.bundle q ≃ₗ[ℝ] HilbertSU2)
      (j : ASDAdjoint.CovariantTensor E 0),
      let axes := fun q : P => colors q (j q 0)
      (∀ᵐ q ∂S.measure, toMatrix (axes q) * toMatrix (axes q) = -1) →
      let w := fun q => (Real.sqrt 2)⁻¹ • ((1 : Matrix2) + toMatrix (axes q))
      let w' := fun q => (Real.sqrt 2)⁻¹ • ((1 : Matrix2) - toMatrix (axes q))
      let σ := fun q =>
        let K := fun b : HilbertSU2 => (1 / 2 : ℝ) • adjoint (toActual (axes q)) b
        let Q := fun b => -K (K b);
        fun b => b - Q b + K b
      let rot := fun (q : P) (x z : ASDAdjoint.Fiber E q) =>
        let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q);
        ∀ t : E.Fiber q, (2 : ℂ) • op z t =
          (op x t - op x (op (j q 0) t)) +
            (op (j q 0) (op x t) - op (j q 0) (op x (op (j q 0) t)))
      let pair := fun (q : P) (a : ASDAdjoint.CovariantTensor E 0)
          (F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q) =>
        (WithLp.toLp 2
          (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
            (p := 0) ad g q ASDDomains.coefficientBasis (a q),
           CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
            (p := 2) ad g q ASDDomains.coefficientBasis
            ((1 / 2 : ℝ) • (F + ASDGeometry.hodgeAt G g q F)).toContinuousMultilinearMap) :
              NativePointRows)
      (∀ q b b', rot q b b' →
        toMatrix (colors q b') = w q * toMatrix (colors q b) * w' q) →
      ∀ (X Y : Type)
        [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
        [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y],
      let H := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ
      ∀ Aall : Y →L[ℝ] H, Function.Injective Aall →
      ∀ targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows,
      let read := fun (y : Y) (q : P) => targetFrame q ((Aall y) q)
      ∀ (R : X →L[ℝ] X)
        (readX : X → ∀ q : P, TangentSpace (𝓡 4) q → HilbertSU2),
      let P₁ : X →L[ℝ] X := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ X - R.comp R)
      let J := R.comp P₁
      (∀ x y, (∀ᵐ q ∂μ, ∀ v, readX x q v = readX y q v) → x = y) →
      ∀ (T : X →L[ℝ] Y) (f : Y) (B : X →L[ℝ] X →L[ℝ] Y),
      (∀ x z, B x z = B z x) →
      (∀ x, ∀ᵐ q ∂μ, ∀ v, toMatrix (readX (R x) q v) =
        w q * toMatrix (readX x q v) * w' q) →
        (∀ p z : X, ∀ᵐ q ∂μ,
          let C := fun (b c : SU2HilbertTrace.HilbertSU2) =>
            SU2HilbertTrace.adjoint (SU2HilbertTrace.toActual b) c
          let r := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q =>
            (WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle) (p := 2) ad g q
              ASDDomains.coefficientBasis W.toContinuousMultilinearMap) : NativePointRows)
          let sd := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q =>
            (1 / 2 : ℝ) • (W + ASDGeometry.hodgeAt G g q W)
          ∃ F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q,
            targetFrame q ((Aall (B p z)) q) = r (sd F) ∧
            (∀ x w, colors q (F ![x,w]) =
              φ q • (C (readX p q x) (readX z q w) -
                C (readX p q w) (readX z q x)))) →
      (∀ x, ∀ᵐ q ∂μ, ∃ (a a' : ASDAdjoint.CovariantTensor E 0)
        (F F' : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q),
        read (T x) q = pair q a F ∧ read (T (R x)) q = pair q a' F' ∧
        rot q (a q 0) (a' q 0) ∧
        ∀ v w, rot q (F ![v,w]) (F' ![v,w])) →
      (∀ᵐ q ∂μ, ∃ (a : ASDAdjoint.CovariantTensor E 0)
        (F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q),
        read f q = pair q a F ∧ rot q (a q 0) (a q 0) ∧
        ∀ v w, rot q (F ![v,w]) (F ![v,w])) →
      (∀ x, R (R (R (R x))) = x) ∧
      (∀ x, R (R x) = x → R x = x) ∧
      ∃ u : P → NativePointRows →ₗ[ℝ] NativePointRows,
      (∀ᵐ q ∂μ,
        let color := colors q
        let I := (CFCMetricReadout.originalFiberIsometry
          (V := ASDAdjoint.Fiber S.bundle) ad q ASDDomains.coefficientBasis).toLinearMap.comp
          color.symm.toLinearMap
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
      (∀ x, ι (T (R x)) = U (ι (T x))) ∧
      (∀ x z, ι (B (R x) (R z)) = U (ι (B x z))) ∧
      (∀ x, P₁ (P₁ x) = P₁ x) ∧
      (∀ x, P₁ (J x) = J x) ∧
      (∀ x, J (P₁ x) = J x) ∧
      (∀ x, J (J x) = -P₁ x) ∧
      (∀ x, ι (T (P₁ x)) = Q (ι (T x))) ∧
      (∀ x, ι (T (J x)) = K (ι (T x))) ∧
      Q (ι f) = 0 ∧ K (ι f) = 0 ∧
      (∀ p z, P₁ p = 0 → Q (ι (B p z)) = ι (B p (P₁ z)) ∧
        K (ι (B p z)) = ι (B p (J z))) := by
  intro Knot disk ν omega S G P E g ad μ φ colors j axes hj w w' σ rot pair hconj
  let _ := G.ambientT2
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
  intro X Y _ _ _ _ _ _ _H Aall hinj targetFrame read R readX _P₁ _J hfaith
    T f B hsym hrot hraw hT hf
  obtain ⟨h4, hfixed⟩ :=
    (the_actual_adjoint_quarter_turn_fixes_precisely_the_half_turn_kernel.{0}).2
      X R P μ (fun q : P => TangentSpace (𝓡 4) q) readX hfaith axes hj hrot
  have hturn (q : P) (hq : toMatrix (axes q) * toMatrix (axes q) = -1)
      (b b' : ASDAdjoint.Fiber E q) (hb : rot q b b') :
      colors q b' = σ q (colors q b) :=
    color_turn (axes q) _ _ hq (hconj q b b' hb)
  let asRows := fun (q : P) (b : ASDAdjoint.Fiber S.bundle q)
      (F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q) =>
    let color := colors q
    let I := (CFCMetricReadout.originalFiberIsometry
      (V := ASDAdjoint.Fiber S.bundle) ad q ASDDomains.coefficientBasis).toLinearMap.comp
      color.symm.toLinearMap
    let scalar := fun b : ASDAdjoint.Fiber S.bundle q =>
      (WithLp.toLp 2 (WithLp.toLp 2 (fun idx => I (color b) idx.2), 0) : NativePointRows)
    let r := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q =>
      (WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber S.bundle) (p := 2) ad g q
        ASDDomains.coefficientBasis W.toContinuousMultilinearMap) : NativePointRows)
    let sd := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q =>
      (1 / 2 : ℝ) • (W + ASDGeometry.hodgeAt G g q W);
    scalar b + r (sd F)
  have hp (q : P) (a : ASDAdjoint.CovariantTensor E 0)
      (F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q) :
      pair q a F = asRows q (a q 0) F := by
    let x := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
      (p := 0) ad g q ASDDomains.coefficientBasis (a q)
    let y := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
      (p := 2) ad g q ASDDomains.coefficientBasis
        ((1 / 2 : ℝ) • (F + ASDGeometry.hodgeAt G g q F)).toContinuousMultilinearMap
    refine (pack_rows x y).symm.trans ?_
    exact congrArg (fun z : NativePointRows => z + (WithLp.toLp 2 (0, y) : NativePointRows))
      (read_scalar S q (colors q) a).symm
  refine ⟨h4, hfixed, ?_⟩
  refine the_very_same_turn_reads_the_four_physical_pairs_and_the_whole_equivariant_germ
    S colors axes hj X Y Aall hinj targetFrame R readX h4 hfixed T f B hsym hrot hraw ?_ ?_
  · intro x
    filter_upwards [hj, hT x] with q hq hx
    obtain ⟨a, a', F, F', hr, hr', ha, hF⟩ := hx
    exact ⟨a q 0, a' q 0, F, F', hr.trans (hp q a F), hr'.trans (hp q a' F'),
      hturn q hq _ _ ha, fun v z => hturn q hq _ _ (hF v z)⟩
  · filter_upwards [hj, hf] with q hq hx
    obtain ⟨a, F, hr, ha, hF⟩ := hx
    exact ⟨a q 0, F, hr.trans (hp q a F), hturn q hq _ _ ha,
      fun v z => hturn q hq _ _ (hF v z)⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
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
    let g := S.metricData.metric
    let ad := ASDAdjoint.AdjointModel
    let μ := S.measure
    let φ := S.weight
    ∀ (colors : ∀ q : P, ASDAdjoint.Fiber S.bundle q ≃ₗ[ℝ] HilbertSU2)
      (j : ASDAdjoint.CovariantTensor E 0),
      let axes := fun q : P => colors q (j q 0)
      (∀ᵐ q ∂S.measure, toMatrix (axes q) * toMatrix (axes q) = -1) →
      let w := fun q => (Real.sqrt 2)⁻¹ • ((1 : Matrix2) + toMatrix (axes q))
      let w' := fun q => (Real.sqrt 2)⁻¹ • ((1 : Matrix2) - toMatrix (axes q))
      let σ := fun q =>
        let K := fun b : HilbertSU2 => (1 / 2 : ℝ) • adjoint (toActual (axes q)) b
        let Q := fun b => -K (K b);
        fun b => b - Q b + K b
      let rot := fun (q : P) (x z : ASDAdjoint.Fiber E q) =>
        let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q);
        ∀ t : E.Fiber q, (2 : ℂ) • op z t =
          (op x t - op x (op (j q 0) t)) +
            (op (j q 0) (op x t) - op (j q 0) (op x (op (j q 0) t)))
      let pair := fun (q : P) (a : ASDAdjoint.CovariantTensor E 0)
          (F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q) =>
        (WithLp.toLp 2
          (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
            (p := 0) ad g q ASDDomains.coefficientBasis (a q),
           CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
            (p := 2) ad g q ASDDomains.coefficientBasis
            ((1 / 2 : ℝ) • (F + ASDGeometry.hodgeAt G g q F)).toContinuousMultilinearMap) :
              NativePointRows)
      (∀ q b b', rot q b b' →
        toMatrix (colors q b') = w q * toMatrix (colors q b) * w' q) →
      ∀ (X Y : Type)
        [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
        [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y],
      let H := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ
      ∀ Aall : Y →L[ℝ] H, Function.Injective Aall →
      ∀ targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows,
      let read := fun (y : Y) (q : P) => targetFrame q ((Aall y) q)
      ∀ (R : X →L[ℝ] X)
        (readX : X → ∀ q : P, TangentSpace (𝓡 4) q → HilbertSU2),
      let P₁ : X →L[ℝ] X := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ X - R.comp R)
      let J := R.comp P₁
      (∀ x y, (∀ᵐ q ∂μ, ∀ v, readX x q v = readX y q v) → x = y) →
      ∀ (T : X →L[ℝ] Y) (f : Y) (B : X →L[ℝ] X →L[ℝ] Y),
      (∀ x z, B x z = B z x) →
      (∀ x, ∀ᵐ q ∂μ, ∀ v, toMatrix (readX (R x) q v) =
        w q * toMatrix (readX x q v) * w' q) →
        (∀ p z : X, ∀ᵐ q ∂μ,
          let C := fun (b c : SU2HilbertTrace.HilbertSU2) =>
            SU2HilbertTrace.adjoint (SU2HilbertTrace.toActual b) c
          let r := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q =>
            (WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle) (p := 2) ad g q
              ASDDomains.coefficientBasis W.toContinuousMultilinearMap) : NativePointRows)
          let sd := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q =>
            (1 / 2 : ℝ) • (W + ASDGeometry.hodgeAt G g q W)
          ∃ F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q,
            targetFrame q ((Aall (B p z)) q) = r (sd F) ∧
            (∀ x w, colors q (F ![x,w]) =
              φ q • (C (readX p q x) (readX z q w) -
                C (readX p q w) (readX z q x)))) →
      (∀ x, ∀ᵐ q ∂μ, ∃ (a a' : ASDAdjoint.CovariantTensor E 0)
        (F F' : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q),
        read (T x) q = pair q a F ∧ read (T (R x)) q = pair q a' F' ∧
        rot q (a q 0) (a' q 0) ∧
        ∀ v w, rot q (F ![v,w]) (F' ![v,w])) →
      (∀ᵐ q ∂μ, ∃ (a : ASDAdjoint.CovariantTensor E 0)
        (F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q),
        read f q = pair q a F ∧ rot q (a q 0) (a q 0) ∧
        ∀ v w, rot q (F ![v,w]) (F ![v,w])) →
      (∀ x, R (R (R (R x))) = x) ∧
      (∀ x, R (R x) = x → R x = x) ∧
      ∃ u : P → NativePointRows →ₗ[ℝ] NativePointRows,
      (∀ᵐ q ∂μ,
        let color := colors q
        let I := (CFCMetricReadout.originalFiberIsometry
          (V := ASDAdjoint.Fiber S.bundle) ad q ASDDomains.coefficientBasis).toLinearMap.comp
          color.symm.toLinearMap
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
      (∀ x, ι (T (R x)) = U (ι (T x))) ∧
      (∀ x z, ι (B (R x) (R z)) = U (ι (B x z))) ∧
      (∀ x, P₁ (P₁ x) = P₁ x) ∧
      (∀ x, P₁ (J x) = J x) ∧
      (∀ x, J (P₁ x) = J x) ∧
      (∀ x, J (J x) = -P₁ x) ∧
      (∀ x, ι (T (P₁ x)) = Q (ι (T x))) ∧
      (∀ x, ι (T (J x)) = K (ι (T x))) ∧
      Q (ι f) = 0 ∧ K (ι f) = 0 ∧
      (∀ p z, P₁ p = 0 → Q (ι (B p z)) = ι (B p (P₁ z)) ∧
        K (ι (B p z)) = ι (B p (J z))) := the_physical_turn_alone_forces_the_full_germ_and_every_pure_slot.{u}

end KnotHolonomy.ProofExecution20261113.OriginalThePhysicalTurnAloneForcesTheFullGermAndEveryPureSlot
