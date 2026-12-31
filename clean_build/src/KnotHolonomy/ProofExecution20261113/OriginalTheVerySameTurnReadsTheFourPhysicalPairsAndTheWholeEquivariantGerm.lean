import KnotHolonomy.ProofExecution20261113.OriginalOneTurnPreservesAllPureSlotsAndTheActualHighDiagonal
import KnotHolonomy.ProofExecution20261113.OriginalOneFaithfulLowReadAndOnePhysicalTurnSupplyBothHighRotations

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
open OriginalOneTurnPreservesAllPureSlotsAndTheActualHighDiagonal
open OriginalOneFaithfulLowReadAndOnePhysicalTurnSupplyBothHighRotations

namespace KnotHolonomy.ProofExecution20261113.OriginalTheVerySameTurnReadsTheFourPhysicalPairsAndTheWholeEquivariantGerm

universe u

theorem the_very_same_turn_reads_the_four_physical_pairs_and_the_whole_equivariant_germ :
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
      letI : MeasurableSpace P := borel P
      ∀ (colors : ∀ q : P, ASDAdjoint.Fiber S.bundle q ≃ₗ[ℝ] HilbertSU2)
        (axes : P → HilbertSU2),
        (∀ᵐ q ∂S.measure, toMatrix (axes q) * toMatrix (axes q) = -1) →
      let μ := S.measure
      let φ := S.weight
      let w := fun q => (Real.sqrt 2)⁻¹ • ((1 : Matrix2) + toMatrix (axes q))
      let w' := fun q => (Real.sqrt 2)⁻¹ • ((1 : Matrix2) - toMatrix (axes q))
      let σ := fun q =>
        let K := fun b : HilbertSU2 => (1 / 2 : ℝ) • adjoint (toActual (axes q)) b
        let Q := fun b => -K (K b);
        fun b => b - Q b + K b
      let pair := fun (q : P) (b : ASDAdjoint.Fiber S.bundle q)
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
      (∀ x, R (R (R (R x))) = x) →
      (∀ x, R (R x) = x → R x = x) →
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
      (∀ x, ∀ᵐ q ∂μ, ∃ (b b' : ASDAdjoint.Fiber S.bundle q)
          (F F' : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q),
        read (T x) q = pair q b F ∧ read (T (R x)) q = pair q b' F' ∧
        colors q b' = σ q (colors q b) ∧
        ∀ v z, colors q (F' ![v,z]) = σ q (colors q (F ![v,z]))) →
      (∀ᵐ q ∂μ, ∃ (b : ASDAdjoint.Fiber S.bundle q)
          (F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q),
        read f q = pair q b F ∧ colors q b = σ q (colors q b) ∧
        ∀ v z, colors q (F ![v,z]) = σ q (colors q (F ![v,z]))) →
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
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro _g _ad
  let _ : MeasurableSpace P := borel P
  intro colors axes hj
    μ φ _w _w' _σ _pair X Y _ _ _ _ _ _ _H Aall hinj targetFrame read R readX
    _P₁ _J h4 hfix T f B hsym hrot hraw hT hf
  obtain ⟨u, hu⟩ :=
    one_turn_preserves_all_pure_slots_and_the_actual_high_diagonal S colors axes hj
  have hlinear (x : X) : ∀ᵐ q ∂μ, read (T (R x)) q = u q (read (T x) q) := by
    filter_upwards [hu, hT x] with q hq hx
    obtain ⟨b, b', F, F', hr, hr', hb, hF⟩ := hx
    obtain ⟨_, _, _, hsum, _, _⟩ := hq
    exact hr'.trans ((hsum b b' F F' hb hF).trans (congrArg (u q) hr.symm))
  have hconstant : ∀ᵐ q ∂μ, u q (read f q) = read f q := by
    filter_upwards [hu, hf] with q hq hx
    obtain ⟨b, F, hr, hb, hF⟩ := hx
    obtain ⟨_, _, _, hsum, _, _⟩ := hq
    exact (congrArg (u q) hr).trans ((hsum b b F F hb hF).symm.trans hr.symm)
  have hdiag (x : X) : ∀ᵐ q ∂μ, read (B (R x) (R x)) q = u q (read (B x x) q) := by
    filter_upwards [hu, hrot x, hraw x x, hraw (R x) (R x)] with q hq hv hx hx'
    obtain ⟨F, hr, hF⟩ := hx
    obtain ⟨F', hr', hF'⟩ := hx'
    obtain ⟨_, _, _, _, _, hprod⟩ := hq
    have hturn := hprod (readX x q) (readX x q) (readX (R x) q) (readX (R x) q)
      (φ q) F F' hv hv hF hF'
    exact hr'.trans (hturn.trans (congrArg (u q) hr.symm))
  refine ⟨u, ?_, ?_⟩
  · filter_upwards [hu] with q hq
    obtain ⟨hpure, _⟩ := hq
    exact hpure
  · exact one_faithful_low_read_and_one_physical_turn_supply_both_high_rotations
      X Y P μ Aall hinj targetFrame u R h4 hfix T f B hsym hlinear hdiag hconstant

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
      letI : MeasurableSpace P := borel P
      ∀ (colors : ∀ q : P, ASDAdjoint.Fiber S.bundle q ≃ₗ[ℝ] HilbertSU2)
        (axes : P → HilbertSU2),
        (∀ᵐ q ∂S.measure, toMatrix (axes q) * toMatrix (axes q) = -1) →
      let μ := S.measure
      let φ := S.weight
      let w := fun q => (Real.sqrt 2)⁻¹ • ((1 : Matrix2) + toMatrix (axes q))
      let w' := fun q => (Real.sqrt 2)⁻¹ • ((1 : Matrix2) - toMatrix (axes q))
      let σ := fun q =>
        let K := fun b : HilbertSU2 => (1 / 2 : ℝ) • adjoint (toActual (axes q)) b
        let Q := fun b => -K (K b);
        fun b => b - Q b + K b
      let pair := fun (q : P) (b : ASDAdjoint.Fiber S.bundle q)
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
      (∀ x, R (R (R (R x))) = x) →
      (∀ x, R (R x) = x → R x = x) →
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
      (∀ x, ∀ᵐ q ∂μ, ∃ (b b' : ASDAdjoint.Fiber S.bundle q)
          (F F' : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q),
        read (T x) q = pair q b F ∧ read (T (R x)) q = pair q b' F' ∧
        colors q b' = σ q (colors q b) ∧
        ∀ v z, colors q (F' ![v,z]) = σ q (colors q (F ![v,z]))) →
      (∀ᵐ q ∂μ, ∃ (b : ASDAdjoint.Fiber S.bundle q)
          (F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q),
        read f q = pair q b F ∧ colors q b = σ q (colors q b) ∧
        ∀ v z, colors q (F ![v,z]) = σ q (colors q (F ![v,z]))) →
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
        K (ι (B p z)) = ι (B p (J z))) := the_very_same_turn_reads_the_four_physical_pairs_and_the_whole_equivariant_germ.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheVerySameTurnReadsTheFourPhysicalPairsAndTheWholeEquivariantGerm
