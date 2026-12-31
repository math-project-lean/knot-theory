import KnotHolonomy.ProofExecution20261113.OriginalOneColorReadsBothPhysicalRowsAtTheSelectedAxis
import KnotHolonomy.ProofExecution20261113.OriginalASDZeroJetHasItsExactPhysicalRepresentative
import KnotHolonomy.ProofExecution20261113.AdjointZeroJetFaithfulness
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators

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
open CFCMetricReadout PhysicalTangentMetric.PhysicalTangent
open OriginalOneColorReadsBothPhysicalRowsAtTheSelectedAxis
open OriginalASDZeroJetHasItsExactPhysicalRepresentative

namespace KnotHolonomy.ProofExecution20261113.OriginalTheOneFormAndBothActualBracketSlotsUseOneFaithfulColor

universe u

private theorem same_unit_representatives
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (m : ℕ)
    (a : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 m)
    (r t : ASDAdjoint.CovariantTensor S.bundle 1)
    (hr : ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 1 m (fun _ => 1) a r)
    (ht : ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 1 m (fun _ => 1) a t) :
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ᵐ q ∂S.measure, r q = t q := by
  let G := S.completion
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let μ := S.measure
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  change ∀ᵐ q ∂μ, r q = t q
  unfold ASDDomains.PhysicalRealization at hr ht
  filter_upwards [hr, ht] with q hrq htq
  have hread :
      originalTensorReadout (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q
        ASDDomains.coefficientBasis (r q) =
      originalTensorReadout (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q
        ASDDomains.coefficientBasis (t q) := by
    simpa only [CovariantWeakSobolev.weightedTensor, originalTensorReadout_full_value, one_mul]
      using hrq.trans htq.symm
  let B : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q) :=
    (originalMetricONB g q).toBasis.map (toNative g q)
  have hB (i : Fin 4) : B i = CovariantSobolev.metricFrame g q i := by
    simp [B, originalMetricONB_full_value]
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ : Fin 1 => B)
  intro slots
  let isometry := originalFiberIsometry (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel q
    ASDDomains.coefficientBasis
  apply isometry.injective
  change isometry (r q (fun j => B (slots j))) = isometry (t q (fun j => B (slots j)))
  simp only [hB]
  have hValue := originalFiberIsometry_full_value (n := 4) (V := ASDAdjoint.Fiber E)
    ASDAdjoint.AdjointModel q ASDDomains.coefficientBasis
  refine Eq.trans (congrFun hValue _) (Eq.trans ?_ (congrFun hValue _).symm)
  apply congrArg (WithLp.toLp 2)
  funext i
  have hi := congrArg
    (fun z : EuclideanSpace ℝ ((Fin 1 → Fin 4) × Fin ASDDomains.coefficientDimension) =>
      z (slots, i)) hread
  simpa only [originalTensorReadout_full_value] using hi

private theorem unit_representatives_detect_equality
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) (m : ℕ)
    (a b : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 m)
    (r t : ASDAdjoint.CovariantTensor S.bundle 1)
    (hr : ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 1 m (fun _ => 1) a r)
    (ht : ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 1 m (fun _ => 1) b t) :
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    (∀ᵐ q ∂S.measure, r q = t q) → a = b := by
  let G := S.completion
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  change (∀ᵐ q ∂S.measure, r q = t q) → a = b
  intro hrt
  apply AdjointZeroJetFaithfulness.zeroJet_injective S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 1 m hGeom.volume
  apply Lp.ext
  unfold ASDDomains.PhysicalRealization at hr ht
  filter_upwards [hr, ht, hrt] with q hrq htq he
  have hcoeff :
      CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
        S.metricData.metric (V := ASDAdjoint.Fiber S.bundle)
        ASDDomains.coefficientBasis (p := 1) (fun _ => 1) r q =
      CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
        S.metricData.metric (V := ASDAdjoint.Fiber S.bundle)
        ASDDomains.coefficientBasis (p := 1) (fun _ => 1) t q := by
    change r q = t q at he
    unfold CovariantWeakSobolev.weightedTensor
    rw [he]
  simpa only [one_smul] using hrq.symm.trans (hcoeff.trans htq)

theorem the_one_form_and_both_actual_bracket_slots_use_one_faithful_color :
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
        ∀ T : X → X → P → NativePointRows,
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
              T p z q = r (sd F) ∧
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
              T p z q = r (sd F) ∧
              (∀ x w, color q (F ![x,w]) =
                φ q • (C (readX p q x) (readX z q w) -
                  C (readX p q w) (readX z q x)))) := by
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
  have hphys : ∀ x : X, ∃ D : Tensor, PhysOne x D := by
    intro x
    obtain ⟨D, _, hD⟩ :=
      (the_original_asd_zero_jet_has_its_exact_physical_representative S).1
        m (fun _ => 1) (enc x)
    exact ⟨D, hD⟩
  obtain ⟨D, hD⟩ := Classical.axiomOfChoice hphys
  obtain ⟨color, haxis, hconj, hbracket⟩ :=
    one_color_reads_both_physical_rows_at_the_selected_axis S j hj
  let readX := fun (x : X) (q : P) (v : TangentSpace (𝓡 4) q) =>
    color q (D x q ![v])
  refine ⟨hphys, color, readX, haxis, hconj, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    have hsame : ∀ᵐ q ∂μ, D x q = D y q := by
      filter_upwards [hxy] with q hq
      apply ContinuousMultilinearMap.toMultilinearMap_injective
      apply MultilinearMap.ext
      intro v
      have hv : ![v 0] = v := by
        funext i
        exact (congrArg (![v 0]) (Subsingleton.elim i (0 : Fin 1))).trans
          (congrArg v (Subsingleton.elim (0 : Fin 1) i))
      change D x q v = D y q v
      have hslot : D x q ![v 0] = D y q ![v 0] :=
        (color q).injective (hq (v 0))
      rwa [hv] at hslot
    have he := unit_representatives_detect_equality S hGeom m (enc x) (enc y)
      (D x) (D y) (hD x) (hD y) hsame
    apply Subtype.ext
    exact congrArg Subtype.val he
  · intro x
    filter_upwards [hrot x (D x) (D (R₁ x)) (hD x) (hD (R₁ x))] with q hq
    intro v
    exact hconj q (D x q ![v]) (D (R₁ x) q ![v]) (hq v)
  · intro x U hU
    filter_upwards [same_unit_representatives S m (enc x) (D x) U (hD x) hU] with q hq
    intro v
    change D x q = U q at hq
    change color q (D x q ![v]) = color q (U q ![v])
    rw [hq]
  · intro T hT p z
    filter_upwards [hT p z (D p) (D z) (hD p) (hD z)] with q hq
    obtain ⟨F, hF, hcoeff⟩ := hq
    refine ⟨F, hF, ?_⟩
    intro x w
    obtain ⟨u, v, hu, hv, he⟩ := hcoeff x w
    rw [he]
    exact hbracket q (D p q ![x]) (D z q ![w]) (D p q ![w]) (D z q ![x])
      u v hu hv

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
        ∀ T : X → X → P → NativePointRows,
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
              T p z q = r (sd F) ∧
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
              T p z q = r (sd F) ∧
              (∀ x w, color q (F ![x,w]) =
                φ q • (C (readX p q x) (readX z q w) -
                  C (readX p q w) (readX z q x)))) := the_one_form_and_both_actual_bracket_slots_use_one_faithful_color.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheOneFormAndBothActualBracketSlotsUseOneFaithfulColor
