import KnotHolonomy.ProofExecution20261113.OriginalTheTwoParallelUnitFieldsSupplyTheSameCenterAngle

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 19000
set_option maxHeartbeats 45000000
set_option synthInstance.maxHeartbeats 1200000

open Set Function Filter Bundle Manifold
open scoped _root_.Topology Bundle Manifold ContDiff InnerProductSpace
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis
open ASDAdjoint
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalTheTwoParallelUnitFieldsSupplyTheSameCenterAngle
open private physical_center from
  KnotHolonomy.ProofExecution20261113.OriginalTheTwoUnitAxisLiftsNeedOnlyContinuityAtThePhysicalCenter

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothParallelismReadsTheSameTwoCenterSigns

universe u

private theorem smoothOriginalSection_surjective_at
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (q : ASDGeometry.Complement G) (w : E.Fiber q) :
    ∃ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s ∧ s q = w := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) := by
    let _ := E.bundle.normedFiber
    let _ := E.bundle.totalTopology
    let _ := E.bundle.fiberBundle
    let _ := E.bundle.realVectorBundle
    let _ := E.bundle.smoothVectorBundle
    let f : ContMDiffMap (𝓡 4) (𝓡 4) (ASDGeometry.Complement G) (Completion.Ambient d) ∞ :=
      ⟨Subtype.val, contMDiff_subtype_val⟩
    exact ContMDiffVectorBundle.pullback SU2Model E.AmbientFiber (𝓡 4) f
  let e := trivializationAt SU2Model E.Fiber q
  have hq : q ∈ e.baseSet := mem_baseSet_trivializationAt SU2Model E.Fiber q
  let z : SU2Model := (e ⟨q, w⟩).2
  let σ : ASDAdjoint.OriginalSection E := fun x => e.symm x z
  have hσq : σ q = w := e.symm_apply_apply_mk hq w
  obtain ⟨χ, -, hχ⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) q).mem_iff.mp
      (e.open_baseSet.mem_nhds hq)
  let τ : ASDAdjoint.OriginalSection E := fun x => χ x • σ x
  refine ⟨τ, ?_, ?_⟩
  · change ∀ x, ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun y => (⟨y, τ y⟩ : TotalSpace SU2Model E.Fiber)) x
    intro x
    by_cases hx : x ∈ tsupport χ
    · have hs : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
          (fun y => (⟨y, σ y⟩ : TotalSpace SU2Model E.Fiber)) x := by
        apply (e.contMDiffAt_section_iff (IB := 𝓡 4) (s := σ) (hχ hx)).mpr
        apply (contMDiffAt_const (c := z)).congr_of_eventuallyEq
        filter_upwards [e.open_baseSet.mem_nhds (hχ hx)] with y hy
        change (e ⟨y, e.symm y z⟩).2 = z
        rw [e.apply_mk_symm hy]
      simpa [τ] using χ.contMDiffAt.smul_section hs
    · have hzero : ∀ᶠ y in 𝓝 x, χ y = 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
        have : y ∉ support χ := fun hy' => hy (subset_closure hy')
        simpa [Function.mem_support] using this
      apply (Bundle.contMDiffAt_zeroSection (IB := 𝓡 4) (F := SU2Model)
        (E := E.Fiber) (n := ∞) ℝ).congr_of_eventuallyEq
      filter_upwards [hzero] with y hy
      simp [τ, hy, Bundle.zeroSection]
  · have hχq : χ q = 1 := χ.eventuallyEq_one.eq_of_nhds
    change χ q • σ q = w
    rw [hχq, one_smul, hσq]

theorem smooth_parallelism_reads_the_same_two_center_signs :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    0 < omega → omega < 1 / 2 →
    let W := S.completion
    let P := ASDGeometry.Complement W
    letI := W.ambientCharts
    letI := W.ambientManifold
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
    let Tan := TangentSpace (𝓡 4) (M := P)
    ∀ (A : ASDConfiguration.SmoothSU2Connection E) (aa : ASDAdjoint.CovariantTensor E 1)
      (n j : ASDAdjoint.CovariantTensor E 0),
    let par := fun (r : ASDAdjoint.CovariantTensor E 0)
        (B : ASDConfiguration.SmoothSU2Connection E) =>
      let R := fun (s : ASDAdjoint.OriginalSection E) (p : P) =>
        ASDAdjoint.AdjointFiber.toEnd _ (r p 0) (s p)
      ∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
        ASDAdjoint.SmoothOriginalSection E (R s) ∧
        ∀ (q : P) (d : Tan q),
          B.val.val (R s) q d =
            ASDAdjoint.AdjointFiber.toEnd _ (r q 0) (B.val.val s q d)
    A.val.val = ASDAdjoint.addToConnection E S.reference.val.val aa →
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel n →
    par n A →
    (∀ p, ‖n p 0‖ = 1 ∧ ‖j p 0‖ = 1) →
    ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j →
    (∀ s : Completion.Surface disk,
      let C := S.atlas.charts s
      let x := C.chart.chart.symm (Completion.surfaceMap disk s)
      (∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ z in 𝓝 x,
        ∀ hz : z ∈ OffAxisSource (G := W) ν C.chart, ∀ v : Model 4,
          ‖aa (coverPoint ν C.chart ⟨z, hz⟩) ![coverTangent ν C.chart ⟨z, hz⟩ v]‖ ≤
            L * ‖v‖)) →
    let T : ASDAdjoint.Section E := fun p => n p 0
    ASDAdjoint.SmoothSection E S.adjoint T ∧
    (∀ p v, S.nativeAdjoint.val T p v +
      originalAdjointCommutator (E.Fiber p) (aa p ![v]) (T p) = 0) ∧
    ∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart
      let x := C.chart.symm (Completion.surfaceMap disk s)
      ∃ f : Model 4 → ℝ, ContinuousAt f x ∧ (f x = 1 ∨ f x = -1) ∧
        ∀ᶠ z in 𝓝 x, ∀ hz : z ∈ ASDAdjoint.OffAxisSource (G := W) ν C,
          let p := ASDAdjoint.coverPoint ν C ⟨z, hz⟩
          f z = ⟪n p 0, j p 0⟫_ℝ := by
  intro K disk ν omega S hG hpos hsmall W P E Tan A aa n j par hA hn hp hu hj hb T
  let _ := W.ambientCharts
  let _ := W.ambientManifold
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
  have hs : ASDAdjoint.SmoothSection E S.adjoint T :=
    original_smooth_scalar_tensor_has_smooth_native_section E S.adjoint n hn
  have hact (s : ASDAdjoint.OriginalSection E) (q : P) (v : Tan q) :
      A.val.val s q v = S.reference.val.val s q v +
        ASDAdjoint.AdjointFiber.toEnd _ (aa q ![v]) (s q) := by
    have one : (fun _ : Fin 1 => v) = ![v] := by
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rfl
    rw [hA, ASDAdjoint.addToConnection_apply, one]
  have hD : ∀ (q : P) (v : Tan q), S.nativeAdjoint.val T q v +
      originalAdjointCommutator (E.Fiber q) (aa q ![v]) (T q) = 0 := by
    intro q v
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro u
    change ASDAdjoint.AdjointFiber.toEnd _ (S.nativeAdjoint.val T q v) u +
      ASDAdjoint.AdjointFiber.toEnd _
        (originalAdjointCommutator (E.Fiber q) (aa q ![v]) (T q)) u = 0
    obtain ⟨s, hsm, hsq⟩ := smoothOriginalSection_surjective_at E q u
    rw [← hsq, original_adjoint_commutator_toEnd_apply]
    let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
    let R : ASDAdjoint.OriginalSection E :=
      fun p => ASDAdjoint.AdjointFiber.toEnd _ (T p) (s p)
    have hd := S.nativeAdjoint.property.2 T s hs hsm q v
    change op (S.nativeAdjoint.val T q v) (s q) =
      S.reference.val.val R q v - op (T q) (S.reference.val.val s q v) at hd
    have he : A.val.val R q v = op (T q) (A.val.val s q v) := (hp s hsm).2 q v
    rw [hact R, hact s, map_add] at he
    change S.reference.val.val R q v + op (aa q ![v]) (op (T q) (s q)) =
      op (T q) (S.reference.val.val s q v) + op (T q) (op (aa q ![v]) (s q)) at he
    change op (S.nativeAdjoint.val T q v) (s q) +
      (op (aa q ![v]) (op (T q) (s q)) - op (T q) (op (aa q ![v]) (s q))) = 0
    rw [hd, sub_add_sub_comm, he, sub_self]
  refine ⟨hs, hD, the_two_parallel_unit_fields_supply_the_same_center_angle
    S hG hpos hsmall n j aa hs (fun p => (hu p).1) hD hb (fun p => (hu p).2) ?_⟩
  intro s C x
  obtain ⟨f, hf, hread, _⟩ := hj s
  have hx : x ∈ ASDGeometry.uniformizingSource W ν C.chart :=
    (physical_center S hG s).1
  refine ⟨fun z => f z 0, ?_, ?_⟩
  · have hc : ContinuousAt f x :=
      hf.continuousOn.continuousAt (C.uniformizing_open.mem_nhds hx)
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Model 4)
      AdjointModel 0).continuous.continuousAt.comp hc
  · apply Filter.Eventually.of_forall
    intro z hz
    have he := hread ⟨z, hz⟩ 0
    have hempty : (fun i : Fin 0 => coverTangent ν C.chart ⟨z, hz⟩ ((0 : Fin 0 → Model 4) i)) =
        (0 : Fin 0 → TangentSpace (𝓡 4) (coverPoint ν C.chart ⟨z, hz⟩)) := by
      funext i
      exact Fin.elim0 i
    change f z 0 = C.fiberIsometry ⟨z, hz⟩
      (j (coverPoint ν C.chart ⟨z, hz⟩)
        (fun i => coverTangent ν C.chart ⟨z, hz⟩ ((0 : Fin 0 → Model 4) i))) at he
    rw [hempty] at he
    exact he

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    0 < omega → omega < 1 / 2 →
    let W := S.completion
    let P := ASDGeometry.Complement W
    letI := W.ambientCharts
    letI := W.ambientManifold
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
    let Tan := TangentSpace (𝓡 4) (M := P)
    ∀ (A : ASDConfiguration.SmoothSU2Connection E) (aa : ASDAdjoint.CovariantTensor E 1)
      (n j : ASDAdjoint.CovariantTensor E 0),
    let par := fun (r : ASDAdjoint.CovariantTensor E 0)
        (B : ASDConfiguration.SmoothSU2Connection E) =>
      let R := fun (s : ASDAdjoint.OriginalSection E) (p : P) =>
        ASDAdjoint.AdjointFiber.toEnd _ (r p 0) (s p)
      ∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
        ASDAdjoint.SmoothOriginalSection E (R s) ∧
        ∀ (q : P) (d : Tan q),
          B.val.val (R s) q d =
            ASDAdjoint.AdjointFiber.toEnd _ (r q 0) (B.val.val s q d)
    A.val.val = ASDAdjoint.addToConnection E S.reference.val.val aa →
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel n →
    par n A →
    (∀ p, ‖n p 0‖ = 1 ∧ ‖j p 0‖ = 1) →
    ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j →
    (∀ s : Completion.Surface disk,
      let C := S.atlas.charts s
      let x := C.chart.chart.symm (Completion.surfaceMap disk s)
      (∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ z in 𝓝 x,
        ∀ hz : z ∈ OffAxisSource (G := W) ν C.chart, ∀ v : Model 4,
          ‖aa (coverPoint ν C.chart ⟨z, hz⟩) ![coverTangent ν C.chart ⟨z, hz⟩ v]‖ ≤
            L * ‖v‖)) →
    let T : ASDAdjoint.Section E := fun p => n p 0
    ASDAdjoint.SmoothSection E S.adjoint T ∧
    (∀ p v, S.nativeAdjoint.val T p v +
      originalAdjointCommutator (E.Fiber p) (aa p ![v]) (T p) = 0) ∧
    ∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart
      let x := C.chart.symm (Completion.surfaceMap disk s)
      ∃ f : Model 4 → ℝ, ContinuousAt f x ∧ (f x = 1 ∨ f x = -1) ∧
        ∀ᶠ z in 𝓝 x, ∀ hz : z ∈ ASDAdjoint.OffAxisSource (G := W) ν C,
          let p := ASDAdjoint.coverPoint ν C ⟨z, hz⟩
          f z = ⟪n p 0, j p 0⟫_ℝ := smooth_parallelism_reads_the_same_two_center_signs.{u}

end KnotHolonomy.ProofExecution20261113.OriginalSmoothParallelismReadsTheSameTwoCenterSigns
