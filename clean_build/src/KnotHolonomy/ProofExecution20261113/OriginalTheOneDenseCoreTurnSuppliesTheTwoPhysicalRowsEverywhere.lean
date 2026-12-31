import KnotHolonomy.ProofExecution20261113.OriginalTheTwoRotatedPhysicalRowsFormAClosedPointwiseRelation

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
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
open scoped Matrix
open OriginalTheTwoRotatedPhysicalRowsFormAClosedPointwiseRelation

namespace KnotHolonomy.ProofExecution20261113.OriginalTheOneDenseCoreTurnSuppliesTheTwoPhysicalRowsEverywhere

universe u

theorem the_one_dense_core_turn_supplies_the_two_physical_rows_everywhere :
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
    let J := S.adjoint
    let m := S.order
    let XT := ASDLinearization.SourceSpace S.measure m
    ∀ j : ASDAdjoint.CovariantTensor E 0,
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
      ∀ X : Submodule ℝ XT,
        (X : Set XT) = ASDLinearization.SourceSet E J S.atlas g μ S.reference S.nativeAdjoint m →
        ∀ (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
          (T : X →L[ℝ] Y) (R₁ : X →L[ℝ] X)
          (Aall : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 μ)
          (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
          let read := fun (y : Y) (q : P) => targetFrame q ((Aall y) q)
          let test := fun x : X => ∀ᵐ q ∂μ, ∃ (a a' : ASDAdjoint.CovariantTensor E 0)
            (F F' : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q),
            read (T x) q = pair q a F ∧ read (T (R₁ x)) q = pair q a' F' ∧
            rot q (a q 0) (a' q 0) ∧
            ∀ v w, rot q (F ![v,w]) (F' ![v,w]);
          (∀ (v : ASDLinearization.InputCore E J S.atlas g μ S.reference S.nativeAdjoint m)
            (x : X), x.val = ASDDomains.jetMap E J S.atlas g μ S.reference.val.val
              S.nativeAdjoint 1 m v → test x) →
          ∀ x, test x := by
  intro K disk ν omega S G P E g ad μ J m XT j rot pair X hX Y _ _ T R₁ Aall targetFrame
    read test hcore x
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
  let jet := ASDDomains.jetMap E J S.atlas g μ S.reference.val.val S.nativeAdjoint 1 m
  have hclosure : (X : Set XT) = closure (Set.range jet) := hX
  have hmem : x.val ∈ closure (Set.range jet) := by
    rw [← hclosure]
    exact x.property
  obtain ⟨u, hu, huLim⟩ := mem_closure_iff_seq_limit.mp hmem
  let z : ℕ → X := fun n => ⟨u n, by
    change u n ∈ (X : Set XT)
    rw [hclosure]
    exact subset_closure (hu n)⟩
  have hz : Tendsto z atTop (𝓝 x) := tendsto_subtype_rng.mpr huLim
  have rows (n : ℕ) : test (z n) := by
    obtain ⟨v, hv⟩ := hu n
    exact hcore v (z n) hv.symm
  have h₁ : Tendsto (fun n => Aall (T (z n))) atTop (𝓝 (Aall (T x))) :=
    (Aall.continuous.tendsto _).comp ((T.continuous.tendsto _).comp hz)
  have h₂ : Tendsto (fun n => Aall (T (R₁ (z n)))) atTop (𝓝 (Aall (T (R₁ x)))) :=
    (Aall.continuous.tendsto _).comp
      ((T.continuous.tendsto _).comp ((R₁.continuous.tendsto _).comp hz))
  obtain ⟨i, hi, hiLim⟩ := (tendstoInMeasure_of_tendsto_Lp h₁).exists_seq_tendsto_ae
  have h₂i : Tendsto (fun n => Aall (T (R₁ (z (i n))))) atTop (𝓝 (Aall (T (R₁ x)))) :=
    h₂.comp hi.tendsto_atTop
  obtain ⟨k, hk, hkLim⟩ := (tendstoInMeasure_of_tendsto_Lp h₂i).exists_seq_tendsto_ae
  unfold test at rows ⊢
  filter_upwards [hiLim, hkLim, ae_all_iff.mpr rows] with q hq hq' hrows
  obtain ⟨W, hclosed, hW⟩ :=
    the_two_rotated_physical_rows_form_a_closed_pointwise_relation S j q
  have hleft : Tendsto (fun n => read (T (z (i (k n)))) q) atTop (𝓝 (read (T x) q)) :=
    ((targetFrame q).continuous.tendsto _).comp (hq.comp hk.tendsto_atTop)
  have hright : Tendsto (fun n => read (T (R₁ (z (i (k n))))) q)
      atTop (𝓝 (read (T (R₁ x)) q)) :=
    ((targetFrame q).continuous.tendsto _).comp hq'
  apply (hW (read (T x) q) (read (T (R₁ x)) q)).mp
  apply hclosed.mem_of_tendsto (hleft.prodMk_nhds hright)
  refine Eventually.of_forall fun n => ?_
  exact (hW (read (T (z (i (k n)))) q) (read (T (R₁ (z (i (k n))))) q)).mpr
    (hrows (i (k n)))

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
    let J := S.adjoint
    let m := S.order
    let XT := ASDLinearization.SourceSpace S.measure m
    ∀ j : ASDAdjoint.CovariantTensor E 0,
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
      ∀ X : Submodule ℝ XT,
        (X : Set XT) = ASDLinearization.SourceSet E J S.atlas g μ S.reference S.nativeAdjoint m →
        ∀ (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
          (T : X →L[ℝ] Y) (R₁ : X →L[ℝ] X)
          (Aall : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 μ)
          (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
          let read := fun (y : Y) (q : P) => targetFrame q ((Aall y) q)
          let test := fun x : X => ∀ᵐ q ∂μ, ∃ (a a' : ASDAdjoint.CovariantTensor E 0)
            (F F' : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q),
            read (T x) q = pair q a F ∧ read (T (R₁ x)) q = pair q a' F' ∧
            rot q (a q 0) (a' q 0) ∧
            ∀ v w, rot q (F ![v,w]) (F' ![v,w]);
          (∀ (v : ASDLinearization.InputCore E J S.atlas g μ S.reference S.nativeAdjoint m)
            (x : X), x.val = ASDDomains.jetMap E J S.atlas g μ S.reference.val.val
              S.nativeAdjoint 1 m v → test x) →
          ∀ x, test x := the_one_dense_core_turn_supplies_the_two_physical_rows_everywhere.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheOneDenseCoreTurnSuppliesTheTwoPhysicalRowsEverywhere
