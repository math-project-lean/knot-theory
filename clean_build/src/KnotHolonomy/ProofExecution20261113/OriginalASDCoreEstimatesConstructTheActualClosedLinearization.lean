import KnotHolonomy.ProofExecution20261113.OriginalASDOrderRestrictionCommutesWithTheActualNativeLinearization

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCoreEstimatesConstructTheActualClosedLinearization

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let stderr ← IO.getStderr
  stderr.putStrLn s!"B1053:{stage}:NOT_PASS"
  stderr.flush

run_cmd recordBoundary "ACTUAL_FROZEN_PREDECESSOR"

private theorem closed_operator_from_dense_bounded_core
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (SX : Submodule ℝ X) (TY : Submodule ℝ Y)
    (hSX : IsClosed (SX : Set X)) (hTY : IsClosed (TY : Set Y))
    (Gin : Set (X × Y))
    (hGin : ∀ w ∈ Gin, w.1 ∈ SX ∧ w.2 ∈ TY)
    (hDomain : closure (Prod.fst '' Gin) = (SX : Set X))
    (C : ℝ) (hC : 0 ≤ C)
    (hBound : ∀ w ∈ Submodule.span ℝ Gin, ‖w.2‖ ≤ C * ‖w.1‖) :
    ∃! L : SX →L[ℝ] TY, ‖L‖ ≤ C ∧
      Set.range (fun x : SX => ((x : X), (L x : Y))) = closure Gin := by
  let W : Submodule ℝ (X × Y) := Submodule.span ℝ Gin
  let M : Submodule ℝ (X × Y) := SX.prod TY
  have hW : W ≤ M := Submodule.span_le.mpr (fun w hw => hGin w hw)
  let e : W →ₗ[ℝ] SX :=
    ((LinearMap.fst ℝ X Y).comp W.subtype).codRestrict SX (fun w => (hW w.property).1)
  let f : W →ₗ[ℝ] TY :=
    ((LinearMap.snd ℝ X Y).comp W.subtype).codRestrict TY (fun w => (hW w.property).2)
  have hNorm (w : W) : ‖f w‖ ≤ C * ‖e w‖ := hBound w.val w.property
  have hInj : Function.Injective e := by
    intro a b hb
    have h0 : e (a-b) = 0 := by rw [map_sub, hb, sub_self]
    have hf : f (a-b) = 0 := by
      apply norm_le_zero_iff.mp
      simpa only [h0, norm_zero, mul_zero] using hNorm (a-b)
    have hz : a-b = 0 := by
      apply Subtype.ext
      exact Prod.ext (congrArg (fun z : SX => (z : X)) h0)
        (congrArg (fun z : TY => (z : Y)) hf)
    exact sub_eq_zero.mp hz
  let A : Set SX := (Subtype.val : SX → X) ⁻¹' (Prod.fst '' Gin)
  have hAimage : (Subtype.val : SX → X) '' A = Prod.fst '' Gin := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w.1, (hGin w hw).1⟩, ⟨w,hw,rfl⟩, rfl⟩
  have hAdense (x : SX) : x ∈ closure A := by
    apply closure_subtype.mpr
    rw [hAimage, hDomain]
    exact x.property
  have hInRange : A ⊆ Set.range e := by
    intro x hx
    obtain ⟨w,hw,hxw⟩ := hx
    exact ⟨⟨w, Submodule.subset_span hw⟩, Subtype.ext hxw⟩
  let Dom := LinearMap.range e
  let eIso : W ≃ₗ[ℝ] Dom := LinearEquiv.ofInjective e hInj
  let op : Dom →ₗ[ℝ] TY := f.comp eIso.symm.toLinearMap
  have hIncl : DenseRange Dom.subtype := by
    intro x
    apply closure_mono _ (hAdense x)
    intro z hz
    obtain ⟨w,rfl⟩ := hInRange hz
    exact ⟨⟨e w,LinearMap.mem_range_self e w⟩,rfl⟩
  have hOp (z : Dom) : ‖op z‖ ≤ C * ‖Dom.subtype z‖ := by
    obtain ⟨w,rfl⟩ := eIso.surjective z
    change ‖f (eIso.symm (eIso w))‖ ≤ C * ‖e w‖
    rw [eIso.symm_apply_apply]
    exact hNorm w
  let : CompleteSpace TY := hTY.isComplete.completeSpace_coe
  let L : SX →L[ℝ] TY := op.extendOfNorm Dom.subtype
  have hLNorm : ‖L‖ ≤ C := LinearMap.opNorm_extendOfNorm_le hIncl hC hOp
  have hLAt (w : W) : L (e w) = f w := by
    calc
      L (e w) = L (Dom.subtype (eIso w)) := rfl
      _ = op (eIso w) := LinearMap.extendOfNorm_eq hIncl ⟨C,hOp⟩ (eIso w)
      _ = f w := congrArg f (eIso.symm_apply_apply w)
  let graph (B : SX →L[ℝ] TY) (x : SX) : X × Y := (x.val,(B x).val)
  have hSub : Gin ⊆ Set.range (graph L) := by
    intro w hw
    let t : W := ⟨w,Submodule.subset_span hw⟩
    refine ⟨e t,?_⟩
    change ((e t).val,(L (e t)).val) = w
    rw [hLAt]
    exact Prod.ext rfl rfl
  let incl : SX × TY → X × Y := Prod.map Subtype.val Subtype.val
  have hInclClosed : Topology.IsClosedEmbedding incl :=
    hSX.isClosedEmbedding_subtypeVal.prodMap hTY.isClosedEmbedding_subtypeVal
  have hImage : incl '' (fun x : SX => L x).graph = Set.range (graph L) := by
    ext w
    constructor
    · rintro ⟨⟨x,y⟩,hy,rfl⟩
      change L x = y at hy
      exact ⟨x, congrArg (fun z : TY => (x.val,z.val)) hy⟩
    · rintro ⟨x,rfl⟩
      exact ⟨(x,L x),rfl,rfl⟩
  have hClosed : IsClosed (Set.range (graph L)) := by
    rw [← hImage]
    exact hInclClosed.isClosedMap _ L.continuous.isClosed_graph
  have hGraphCont : Continuous (graph L) :=
    continuous_subtype_val.prodMk (continuous_subtype_val.comp L.continuous)
  have hCore (x : SX) (hx : x ∈ A) : graph L x ∈ Gin := by
    obtain ⟨w, hw, hwx⟩ := hx
    obtain ⟨z,hz⟩ := hSub hw
    have he : z = x := Subtype.ext ((congrArg Prod.fst hz).trans hwx)
    simpa only [← he, hz] using hw
  have hExact : Set.range (graph L) = closure Gin := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      apply closure_minimal (t := (graph L) ⁻¹' closure Gin) _ _ (hAdense x)
      · intro z hz
        exact subset_closure (hCore z hz)
      · exact isClosed_closure.preimage hGraphCont
    · exact closure_minimal hSub hClosed
  refine ⟨L, ⟨hLNorm,hExact⟩, ?_⟩
  intro B hB
  apply ContinuousLinearMap.ext
  intro x
  have hm : graph B x ∈ Set.range (graph L) := by
    rw [hExact, ← hB.2]
    exact Set.mem_range_self x
  obtain ⟨z,hz⟩ := hm
  have he : z = x := Subtype.ext (congrArg Prod.fst hz)
  have hv : (L z : Y) = (B x : Y) := congrArg Prod.snd hz
  rw [he] at hv
  exact Subtype.ext hv.symm

run_cmd recordBoundary "DENSE_BOUNDED_CORE_EXTENDS_AND_ITS_AMBIENT_GRAPH_IS_THE_EXACT_CLOSURE"

theorem the_same_actual_native_core_rows_and_finite_estimate_construct_the_unique_closed_operator :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  let E := S.bundle;
  let J := S.adjoint;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let D := S.nativeAdjoint;
  let φ := S.weight;
  let XT := fun k : ℕ => ASDLinearization.SourceSpace μ k;
  let YT := fun k : ℕ => ASDLinearization.TargetSpace μ k;
  ∀ (k : ℕ) (_hk : 1 ≤ k) (a : ASDAdjoint.CovariantTensor E 1)
    (SX : Submodule ℝ (XT k)) (TY : Submodule ℝ (YT k)),
    (SX : Set (XT k)) = ASDLinearization.SourceSet E J S.atlas g μ S.reference D k →
    (TY : Set (YT k)) = ASDLinearization.TargetSet E J S.atlas g μ S.reference D k →
    let Gin := ASDLinearization.CoreGraph E J S.atlas g μ S.reference D k φ a;
    let V := ASDLinearization.InputCore E J S.atlas g μ S.reference D k;
    let j := ASDDomains.jetMap E J S.atlas g μ S.reference.val.val D 1 k;
    (∀ b : V, ∃ y : YT k, (j b,y) ∈ Gin) →
    ∀ (C : ℝ), 0 ≤ C →
    (∀ w ∈ Submodule.span ℝ Gin, ‖w.2‖ ≤ C * ‖w.1‖) →
      ((Prod.fst : XT k × YT k → XT k) '' Gin = Set.range j) ∧
      (∃! L : SX →L[ℝ] TY, ‖L‖ ≤ C ∧
        ASDLinearization.Realizes E J S.atlas g μ S.reference D k φ a SX TY L) := by
  intro K disk ν omega S G P E J g μ D φ XT YT k hk a SX TY hSX hTY Gin V j hRows C hC hBound
  have hf (w : XT k × YT k) (hw : w ∈ Gin) :
      ∃ b : V, w.1 = j b ∧ w.2 ∈ ASDLinearization.TargetSet E J S.atlas g μ S.reference D k := by
    obtain ⟨b,u0,u2,r0,r2,F,hIn,hOut,hY,hP0,hP2,hExterior,hNeg,hSelf⟩ := hw
    exact ⟨b,hIn,hY⟩
  have hFirst : (Prod.fst : XT k × YT k → XT k) '' Gin = Set.range j := by
    ext x
    constructor
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨b,hb,_⟩ := hf w hw
      exact ⟨b,hb.symm⟩
    · rintro ⟨b,rfl⟩
      obtain ⟨y,hy⟩ := hRows b
      exact ⟨(j b,y),hy,rfl⟩
  have hSrcClosure : closure (Set.range j) = (SX : Set (XT k)) := hSX.symm
  have hDomain : closure (Prod.fst '' Gin) = (SX : Set (XT k)) := by
    rw [hFirst,hSrcClosure]
  have hSXclosed : IsClosed (SX : Set (XT k)) := hSrcClosure ▸ isClosed_closure
  have hTYclosed : IsClosed (TY : Set (YT k)) := by
    rw [hTY]
    exact isClosed_closure
  have hMem (w : XT k × YT k) (hw : w ∈ Gin) : w.1 ∈ SX ∧ w.2 ∈ TY := by
    obtain ⟨b,hb,hy⟩ := hf w hw
    constructor
    · change w.1 ∈ (SX : Set (XT k))
      rw [← hSrcClosure,hb]
      exact subset_closure (Set.mem_range_self b)
    · change w.2 ∈ (TY : Set (YT k))
      rw [hTY]
      exact hy
  obtain ⟨L,hL,hUniq⟩ := closed_operator_from_dense_bounded_core
    SX TY hSXclosed hTYclosed Gin hMem hDomain C hC hBound
  refine ⟨hFirst, L, ⟨hL.1,hSX,hTY,hSXclosed,hTYclosed,hL.2⟩, ?_⟩
  intro L' hL'
  exact hUniq L' ⟨hL'.1,hL'.2.2.2.2.2⟩

run_cmd recordBoundary "ACTUAL_NATIVE_OPERATOR_HAS_THE_SAME_CLOSED_GRAPH"

set_option linter.unusedVariables false in
theorem the_same_original_native_core_and_closed_graph_are_independent_of_the_ae_background :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  let E := S.bundle;
  let J := S.adjoint;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let D := S.nativeAdjoint;
  let φ := S.weight;
  let XT := fun k : ℕ => ASDLinearization.SourceSpace μ k;
  let YT := fun k : ℕ => ASDLinearization.TargetSpace μ k;
  ∀ (k : ℕ) (a a' : ASDAdjoint.CovariantTensor E 1), (∀ᵐ q : P ∂μ, a q = a' q) →
    ASDLinearization.CoreGraph E J S.atlas g μ S.reference D k φ a =
      ASDLinearization.CoreGraph E J S.atlas g μ S.reference D k φ a' ∧
    ASDLinearization.ClosedGraph E J S.atlas g μ S.reference D k φ a =
      ASDLinearization.ClosedGraph E J S.atlas g μ S.reference D k φ a' := by
  intro K disk ν omega S G P E J g μ D φ XT YT k a a' hAE
  let graph (v : ASDAdjoint.CovariantTensor E 1) :=
    ASDLinearization.CoreGraph E J S.atlas g μ S.reference D k φ v
  have hAux (v v' : ASDAdjoint.CovariantTensor E 1)
      (he : ∀ᵐ q : P ∂μ, v q = v' q) : graph v ⊆ graph v' := by
    intro w hw
    obtain ⟨b,u0,u2,r0,r2,F,hIn,hOut,hY,hP0,hP2,hExterior,hNeg,hSelf⟩ := hw
    let B := ASDLinearization.physicalVariation E J S.atlas g μ S.reference D k φ b
    have hAction (q : P) (hq : v q = v' q)
        (X Y : TangentSpace (𝓡 4) q) (s : E.Fiber q) :
        ASDLinearization.covariantAction E J g S.reference D v B q X Y s =
          ASDLinearization.covariantAction E J g S.reference D v' B q X Y s := by
      unfold ASDLinearization.covariantAction
      rw [hq]
    refine ⟨b,u0,u2,r0,r2,F,hIn,hOut,hY,hP0,hP2,?_,?_,hSelf⟩
    · unfold ASDLinearization.ExteriorDerivativeRepresents at hExterior ⊢
      filter_upwards [he,hExterior] with q hq hqE
      intro X Y s
      exact (hqE X Y s).trans (congrArg₂ (· - ·) (hAction q hq X Y s) (hAction q hq Y X s))
    · filter_upwards [he,hNeg] with q hq hqN
      intro s
      refine (hqN s).trans ?_
      unfold ASDLinearization.negativeCodifferentialAction
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hAction q hq]
  have hEq : graph a = graph a' := (hAux a a' hAE).antisymm
    (hAux a' a (hAE.mono (fun q hq => hq.symm)))
  exact ⟨hEq,congrArg closure hEq⟩

run_cmd recordBoundary "AE_BACKGROUND_PRESERVES_ALL_ORIGINAL_GRAPH_ROWS"

end KnotHolonomy.ProofExecution20261113.OriginalASDCoreEstimatesConstructTheActualClosedLinearization
