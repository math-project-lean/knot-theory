import KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualEndJetHasItsActualCodifferentialRows
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedEndsHaveTheirActualSignedPhysicalFrame
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualMetricFrameNorm
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFiniteBasisTrace

noncomputable section

open Set Filter Function Topology Manifold Bundle
open scoped Manifold ContDiff BigOperators InnerProductSpace
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113
open PhysicalTangentMetric

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarActualSignedEndCodifferential

universe u

private theorem open_val_derivative {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless] (U : TopologicalSpace.Opens M) (x : U) :
    mfderiv I I (Subtype.val : U → M) x = ContinuousLinearMap.id ℝ E := by
  apply HasMFDerivAt.mfderiv
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have he : writtenInExtChartAt I I x (Subtype.val : U → M)
      =ᶠ[𝓝 (extChartAt I x x)] id := by
    filter_upwards [(isOpen_extChartAt_target (I := I) x).mem_nhds
      (mem_extChartAt_target x)] with v hv
    change extChartAt I x.val ((extChartAt I x).symm v).val = v
    exact (extChartAt I x).right_inv hv
  exact ((hasFDerivAt_id (extChartAt I x x)).congr_of_eventuallyEq he).hasFDerivWithinAt

private theorem trace_in_two_native_axes
    {M : Type u} [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
    (g : SmoothMetric (n := 4) M) (q : M) (f : Fin 4 → TangentSpace (𝓡 4) q)
    (hf : ∀ i j, g.tensor q (f i) (f j) = if i = j then 1 else 0)
    (J : TangentSpace (𝓡 4) q [×3]→L[ℝ] ℝ) :
    let e := CovariantSobolev.metricFrame g q
    let A : Fin 4 → ℝ := fun i => -(∑ j : Fin 4, J ![f j,f j,f i])
    let B : Fin 4 → ℝ := fun i => -(∑ j : Fin 4, J ![e j,e j,e i])
    (∀ i, A i = ∑ j : Fin 4, g.tensor q (f i) (e j) * B j) ∧
    ‖(WithLp.toLp 2 A : EuclideanSpace ℝ (Fin 4))‖ =
      ‖(WithLp.toLp 2 B : EuclideanSpace ℝ (Fin 4))‖ := by
  classical
  intro e A B
  let X := PhysicalTangent g q
  let T := PhysicalTangent.physicalTensor g q J
  let a := CFCMetricReadout.originalMetricONB g q
  obtain ⟨b,hb⟩ :=
    OriginalASDRegularSourcePRO002ActualMetricFrameNorm.actual_metric_frame_has_its_same_physical_orthonormal_basis
      g q f hf
  let toN := PhysicalTangent.toNative g q
  have ha (i : Fin 4) : toN (a i) = e i := by
    change toN ((CFCMetricReadout.originalMetricONB g q) i) = e i
    rw [congrFun (CFCMetricReadout.originalMetricONB_full_value g q) i, toN.apply_symm_apply]
  have hT (x y z : X) : T ![x,y,z] = J ![toN x,toN y,toN z] := by
    rw [PhysicalTangent.physicalTensor_apply]
    apply congrArg J
    funext i
    fin_cases i <;> rfl
  have hCurry (x y z : X) : T.curryRight ![x,y] z = T ![x,y,z] := by
    rw [ContinuousMultilinearMap.curryRight_apply]
    congr 1
    funext i
    fin_cases i <;> rfl
  have hTrace (v : X) : (∑ j : Fin 4, T ![a j,a j,v]) = ∑ j : Fin 4, T ![b j,b j,v] := by
    let ev : (X →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
    let Bv := (ev.compContinuousMultilinearMap T.curryRight).toMultilinearMap
    have hBv (x y : X) : Bv ![x,y] = T ![x,y,v] := hCurry x y v
    have h₁ :=
      OriginalASDRegularSourcePRO002HigherFiniteBasisTrace.same_inverse_gram_contracts_to_the_orthonormal_trace
        a a.toBasis Bv
    have h₂ :=
      OriginalASDRegularSourcePRO002HigherFiniteBasisTrace.same_inverse_gram_contracts_to_the_orthonormal_trace
        b a.toBasis Bv
    simpa only [hBv] using h₁.trans h₂.symm
  let tr : X →L[ℝ] ℝ := -(∑ j : Fin 4, T.curryRight ![a j,a j])
  have hTa (v : X) : tr v = -(∑ j : Fin 4, T ![a j,a j,v]) := by
    simp only [tr, neg_apply, sum_apply]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun j _ => hCurry (a j) (a j) v)
  have hA (i : Fin 4) : tr (b i) = A i := by
    rw [hTa, hTrace]
    change -(∑ j : Fin 4, T ![b j,b j,b i]) = -(∑ j : Fin 4, J ![f j,f j,f i])
    apply congrArg Neg.neg
    refine Finset.sum_congr rfl fun j _ => (hT (b j) (b j) (b i)).trans ?_
    have hj : toN (b j) = f j := hb j
    have hi : toN (b i) = f i := hb i
    rw [hj,hi]
  have hB (i : Fin 4) : tr (a i) = B i := by
    rw [hTa]
    simp only [hT,ha,B]
  have hCoord (i j : Fin 4) : a.repr (b i) j = g.tensor q (f i) (e j) := by
    rw [a.repr_apply_apply, real_inner_comm, PhysicalTangent.inner_eq_g]
    change g.tensor q (toN (b i)) (toN (a j)) = _
    have hi : toN (b i) = f i := hb i
    rw [hi,ha j]
  constructor
  · intro i
    calc
      A i = tr (b i) := (hA i).symm
      _ = tr (∑ j : Fin 4, a.repr (b i) j • a j) := congrArg tr (a.sum_repr (b i)).symm
      _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,hCoord,hB]
  · let w := (InnerProductSpace.toDual ℝ X).symm tr
    have hw (v : X) : tr v = ⟪w,v⟫_ℝ := by
      have h := (InnerProductSpace.toDual ℝ X).apply_symm_apply tr
      exact (DFunLike.congr_fun h v).symm
    have hA' : (WithLp.toLp 2 A : EuclideanSpace ℝ (Fin 4)) = b.repr w := by
      ext i
      change A i = b.repr w i
      rw [← hA, hw, b.repr_apply_apply, real_inner_comm]
    have hB' : (WithLp.toLp 2 B : EuclideanSpace ℝ (Fin 4)) = a.repr w := by
      ext i
      change B i = a.repr w i
      rw [← hB, hw, a.repr_apply_apply, real_inner_comm]
    rw [hA',hB',b.repr.norm_map,a.repr.norm_map]

private theorem scalar_triple_scaling {V : Type*} [TopologicalSpace V]
    [AddCommMonoid V] [Module ℝ V] (T : V [×3]→L[ℝ] ℝ) (a b c : ℝ) (x y z : V) :
    T ![a • x,b • y,c • z] = a * b * c * T ![x,y,z] := by
  let s : Fin 3 → ℝ := ![a,b,c]
  let v : Fin 3 → V := ![x,y,z]
  have hv : ![a • x,b • y,c • z] = fun i => s i • v i := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
  change T.toMultilinearMap (fun i => s i • v i) = _
  rw [T.toMultilinearMap.map_smul_univ]
  simp [s,v,Fin.prod_univ_succ,mul_assoc,smul_eq_mul]

/-- The signed physical B4442 time axis and the increasing-time B2349 axis use the
same cone directions. In the signed basis the two orientation signs in the curl
row cancel, and the four contracted rows are an orthogonal read of the stock
codifferential, without changing the tensor or rescaling its length. -/
theorem the_same_actual_signed_end_jet_has_its_stock_codifferential
  {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega) (hG : S.GeometryConditions) :
      let G := S.completion
      let P := ASDGeometry.Complement G
      letI := G.ambientCharts
      letI := G.ambientManifold
      let g := S.metricData.metric
      let D := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
      ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime) (_ht : 1 < p.2.val)
        (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)),
        let q := ASDGeometry.endPoint G side p hp
        let Kb := ASDGeometry.endKnot (K := K) side
        let b := ASDGeometry.endBoundaryPoint G side p hp
        let spatial := fun j : Fin 3 =>
          mfderiv (𝓡 3) (𝓡 3)
            (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement Kb → UnitS3) b
            (SphereIntegration.patchedConeFrame Kb (ν : ℝ) 1 b j)
        let σ := ASDGeometry.endTimeSign side
        let v : Fin 4 → TangentSpace Completion.ambientEndModel p :=
          Fin.cons (0,σ) (fun j => (spatial j,0))
        let f := fun i => ASDGeometry.endVector G side p hp (v i)
        let old := OriginalASDRegularSourcePRO002NativeEndMetricFrame.actualEndMetricFrame S side p hp 1
        let e := CovariantSobolev.metricFrame g q
        (∀ i : Fin 4, f i = (if i = 0 then σ else 1) • old i) ∧
        ∀ (β : (z : P) → TangentSpace (𝓡 4) z [⋀^Fin 2]→L[ℝ] ℝ),
          let T := fun z => (β z).toContinuousMultilinearMap
          CovariantSobolev.SmoothTensor ℝ T →
          (∀ z, ASDGeometry.hodgeAt G g z (β z) = β z) →
          let J := fun k i j : Fin 4 => CovariantSobolev.jetAt ℝ g D T 1 q ![f k,f i,f j]
          let E := fun k i j : Fin 4 => CovariantSobolev.jetAt ℝ g D T 1 q ![e k,e i,e j]
          let δ := fun i : Fin 4 => -(∑ j : Fin 4, J j j i)
          let δstock := fun i : Fin 4 => -(∑ j : Fin 4, E j j i)
          let aDt := fun i : Fin 3 => J 0 0 i.succ
          let y := fun j i : Fin 3 => J j.succ 0 i.succ
          let rot : Fin 3 → ℝ := ![y 1 2 - y 2 1, y 2 0 - y 0 2, y 0 1 - y 1 0]
          let div := -(∑ i : Fin 3, y i i)
          (∀ i, δ i = ∑ j : Fin 4, g.tensor q (f i) (e j) * δstock j) ∧
          ‖(WithLp.toLp 2 δ : EuclideanSpace ℝ (Fin 4))‖ =
            ‖(WithLp.toLp 2 δstock : EuclideanSpace ℝ (Fin 4))‖ ∧
          (∀ i, ‖δ i‖ ≤ ‖(WithLp.toLp 2 δstock : EuclideanSpace ℝ (Fin 4))‖) ∧
          δ 0 = -div ∧
          ∀ i : Fin 3, δ i.succ = -(aDt i - rot i) := by
  classical
  intro G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro g D side p ht hp q Kb b spatial σ v f old e
  let s : Fin 4 → ℝ := fun i => if i = 0 then σ else 1
  have hInc :
      mfderiv (𝓡 3) (𝓡 3)
        (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement Kb → UnitS3) b =
        ContinuousLinearMap.id ℝ (Model 3) :=
    open_val_derivative (𝓡 3) (KnotHolonomy.Family.KnotComplement.complementOpen Kb) b
  have hSpace (i : Fin 3) : spatial i = SphereIntegration.patchedConeFrame Kb (ν : ℝ) 1 b i := by
    change mfderiv (𝓡 3) (𝓡 3) _ b _ = _
    rw [hInc]
    rfl
  have hScale (i : Fin 4) : f i = s i • old i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · change ASDGeometry.endVector G side p hp (0,σ) =
        σ • ASDGeometry.endVector G side p hp (0,1)
      have hv : (0,σ) = σ • ((0,1) : TangentSpace Completion.ambientEndModel p) := by
        change (0,σ) = σ • ((0,1) : Model 3 × ℝ)
        simp
      rw [hv]
      simp only [ASDGeometry.endVector,map_smul]
    · change ASDGeometry.endVector G side p hp (spatial j,0) =
        (if j.succ = 0 then σ else 1) • ASDGeometry.endVector G side p hp
          (SphereIntegration.patchedConeFrame Kb (ν : ℝ) 1 b j,0)
      rw [hSpace,ite_eq_right (Fin.succ_ne_zero j),one_smul]
  have hσ : σ * σ = 1 := by cases side <;> norm_num [σ,ASDGeometry.endTimeSign]
  have hSq (i : Fin 4) : s i * s i = 1 := by
    by_cases hi : i = 0 <;> simp [s,hi,hσ]
  obtain ⟨L,hL,hLGram,_⟩ :=
    OriginalASDPerturbedEndsHaveTheirActualSignedPhysicalFrame.the_original_perturbed_ends_have_their_actual_signed_physical_frame
      S hG side p ht hp
  have hColumn (i : Fin 4) : L (EuclideanSpace.single i (1 : ℝ)) = f i := hL i
  have hGram (i j : Fin 4) : g.tensor q (f i) (f j) = if i = j then 1 else 0 := by
    rw [← hColumn i, ← hColumn j]
    exact hLGram i j
  refine ⟨hScale, ?_⟩
  intro β T hT hSelf J E δ δstock aDt y rot div
  let W := FirstCovariantTensor.firstTensor ℝ g D T hT q
  have hW := FirstCovariantTensor.firstTensor_full_value ℝ g D T hT q
  have hJ (k i j : Fin 4) : W ![f k,f i,f j] = J k i j := congrFun hW _
  have hE (k i j : Fin 4) : W ![e k,e i,e j] = E k i j := congrFun hW _
  let δf : Fin 4 → ℝ := fun i => -(∑ j : Fin 4, W ![f j,f j,f i])
  let δe : Fin 4 → ℝ := fun i => -(∑ j : Fin 4, W ![e j,e j,e i])
  have hδf : δf = δ := by
    funext i
    exact congrArg Neg.neg (Finset.sum_congr rfl fun j _ => hJ j j i)
  have hδe : δe = δstock := by
    funext i
    exact congrArg Neg.neg (Finset.sum_congr rfl fun j _ => hE j j i)
  have hMetric :
      (∀ i, δ i = ∑ j : Fin 4, g.tensor q (f i) (e j) * δstock j) ∧
      ‖(WithLp.toLp 2 δ : EuclideanSpace ℝ (Fin 4))‖ =
        ‖(WithLp.toLp 2 δstock : EuclideanSpace ℝ (Fin 4))‖ := by
    have h := trace_in_two_native_axes g q f hGram W
    change (∀ i, δf i = ∑ j : Fin 4, g.tensor q (f i) (e j) * δe j) ∧
      ‖(WithLp.toLp 2 δf : EuclideanSpace ℝ (Fin 4))‖ =
        ‖(WithLp.toLp 2 δe : EuclideanSpace ℝ (Fin 4))‖ at h
    rwa [hδf,hδe] at h
  have hMajor (i : Fin 4) : ‖δ i‖ ≤ ‖(WithLp.toLp 2 δstock : EuclideanSpace ℝ (Fin 4))‖ := by
    rw [← hMetric.2]
    exact PiLp.norm_apply_le
      (WithLp.toLp 2 δ : EuclideanSpace ℝ (Fin 4)) i
  let J₀ : Fin 4 → Fin 4 → Fin 4 → ℝ := fun k i j =>
    CovariantSobolev.jetAt ℝ g D T 1 q ![old k,old i,old j]
  let δ₀ : Fin 4 → ℝ := fun i => -(∑ j : Fin 4, J₀ j j i)
  let y₀ := fun j i : Fin 3 => J₀ j.succ 0 i.succ
  let rot₀ : Fin 3 → ℝ := ![y₀ 1 2 - y₀ 2 1, y₀ 2 0 - y₀ 0 2, y₀ 0 1 - y₀ 1 0]
  let div₀ := -(∑ i : Fin 3, y₀ i i)
  have hJ₀ (k i j : Fin 4) : W ![old k,old i,old j] = J₀ k i j := congrFun hW _
  have hJScale (k i j : Fin 4) : J k i j = s k * s i * s j * J₀ k i j := by
    rw [← hJ,← hJ₀,hScale k,hScale i,hScale j,scalar_triple_scaling]
  have hδScale (i : Fin 4) : δ i = s i * δ₀ i := by
    simp only [δ,δ₀,hJScale,hSq,one_mul,← Finset.mul_sum]
    ring
  have hTime (i : Fin 3) : aDt i = J₀ 0 0 i.succ := by
    change J 0 0 i.succ = _
    rw [hJScale,hSq]
    simp [s,Fin.succ_ne_zero]
  have hY (j i : Fin 3) : y j i = σ * y₀ j i := by
    simp [y,y₀,hJScale,s,Fin.succ_ne_zero]
  have hRot (i : Fin 3) : rot i = σ * rot₀ i := by
    fin_cases i <;> simp [rot,rot₀,hY] <;> ring
  have hDiv : div = σ * div₀ := by
    simp only [div,div₀,hY,← Finset.mul_sum]
    ring
  have hOld :=
    OriginalScalarSelfDualEndJetHasItsActualCodifferentialRows.the_same_scalar_self_dual_end_jet_has_its_actual_codifferential_rows
      S hG β hT hSelf side p ht hp
  have hOld₀ : δ₀ 0 = -div₀ := hOld.2.2.1
  have hOldS (i : Fin 3) : δ₀ i.succ = -(J₀ 0 0 i.succ - σ * rot₀ i) :=
    hOld.2.2.2.1 i
  refine ⟨hMetric.1,hMetric.2,hMajor,?_,?_⟩
  · rw [hδScale,hOld₀,hDiv]
    simp [s]
  · intro i
    rw [hδScale,hOldS,hTime,hRot]
    simp [s,Fin.succ_ne_zero]


private theorem signed_end_contract_from_actual_named_frame :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega) (_ : S.GeometryConditions),
      let G := S.completion
      let P := ASDGeometry.Complement G
      letI := G.ambientCharts
      letI := G.ambientManifold
      let g := S.metricData.metric
      let D := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
      ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime) (_ht : 1 < p.2.val)
        (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)),
        let q := ASDGeometry.endPoint G side p hp
        let Kb := ASDGeometry.endKnot (K := K) side
        let b := ASDGeometry.endBoundaryPoint G side p hp
        let spatial := fun j : Fin 3 =>
          mfderiv (𝓡 3) (𝓡 3)
            (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement Kb → UnitS3) b
            (SphereIntegration.patchedConeFrame Kb (ν : ℝ) 1 b j)
        let σ := ASDGeometry.endTimeSign side
        let v : Fin 4 → TangentSpace Completion.ambientEndModel p :=
          Fin.cons (0,σ) (fun j => (spatial j,0))
        let f := fun i => ASDGeometry.endVector G side p hp (v i)
        let old := OriginalASDRegularSourcePRO002NativeEndMetricFrame.actualEndMetricFrame S side p hp 1
        let e := CovariantSobolev.metricFrame g q
        (∀ i : Fin 4, f i = (if i = 0 then σ else 1) • old i) ∧
        ∀ (β : (z : P) → TangentSpace (𝓡 4) z [⋀^Fin 2]→L[ℝ] ℝ),
          let T := fun z => (β z).toContinuousMultilinearMap
          CovariantSobolev.SmoothTensor ℝ T →
          (∀ z, ASDGeometry.hodgeAt G g z (β z) = β z) →
          let J := fun k i j : Fin 4 => CovariantSobolev.jetAt ℝ g D T 1 q ![f k,f i,f j]
          let E := fun k i j : Fin 4 => CovariantSobolev.jetAt ℝ g D T 1 q ![e k,e i,e j]
          let δ := fun i : Fin 4 => -(∑ j : Fin 4, J j j i)
          let δstock := fun i : Fin 4 => -(∑ j : Fin 4, E j j i)
          let aDt := fun i : Fin 3 => J 0 0 i.succ
          let y := fun j i : Fin 3 => J j.succ 0 i.succ
          let rot : Fin 3 → ℝ := ![y 1 2 - y 2 1, y 2 0 - y 0 2, y 0 1 - y 1 0]
          let div := -(∑ i : Fin 3, y i i)
          (∀ i, δ i = ∑ j : Fin 4, g.tensor q (f i) (e j) * δstock j) ∧
          ‖(WithLp.toLp 2 δ : EuclideanSpace ℝ (Fin 4))‖ =
            ‖(WithLp.toLp 2 δstock : EuclideanSpace ℝ (Fin 4))‖ ∧
          (∀ i, ‖δ i‖ ≤ ‖(WithLp.toLp 2 δstock : EuclideanSpace ℝ (Fin 4))‖) ∧
          δ 0 = -div ∧
          ∀ i : Fin 3, δ i.succ = -(aDt i - rot i) :=
  @the_same_actual_signed_end_jet_has_its_stock_codifferential.{u}

private theorem actual_named_frame_from_signed_end_contract
  {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega) (hG : S.GeometryConditions) :
      let G := S.completion
      let P := ASDGeometry.Complement G
      letI := G.ambientCharts
      letI := G.ambientManifold
      let g := S.metricData.metric
      let D := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
      ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime) (_ht : 1 < p.2.val)
        (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)),
        let q := ASDGeometry.endPoint G side p hp
        let Kb := ASDGeometry.endKnot (K := K) side
        let b := ASDGeometry.endBoundaryPoint G side p hp
        let spatial := fun j : Fin 3 =>
          mfderiv (𝓡 3) (𝓡 3)
            (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement Kb → UnitS3) b
            (SphereIntegration.patchedConeFrame Kb (ν : ℝ) 1 b j)
        let σ := ASDGeometry.endTimeSign side
        let v : Fin 4 → TangentSpace Completion.ambientEndModel p :=
          Fin.cons (0,σ) (fun j => (spatial j,0))
        let f := fun i => ASDGeometry.endVector G side p hp (v i)
        let old := OriginalASDRegularSourcePRO002NativeEndMetricFrame.actualEndMetricFrame S side p hp 1
        let e := CovariantSobolev.metricFrame g q
        (∀ i : Fin 4, f i = (if i = 0 then σ else 1) • old i) ∧
        ∀ (β : (z : P) → TangentSpace (𝓡 4) z [⋀^Fin 2]→L[ℝ] ℝ),
          let T := fun z => (β z).toContinuousMultilinearMap
          CovariantSobolev.SmoothTensor ℝ T →
          (∀ z, ASDGeometry.hodgeAt G g z (β z) = β z) →
          let J := fun k i j : Fin 4 => CovariantSobolev.jetAt ℝ g D T 1 q ![f k,f i,f j]
          let E := fun k i j : Fin 4 => CovariantSobolev.jetAt ℝ g D T 1 q ![e k,e i,e j]
          let δ := fun i : Fin 4 => -(∑ j : Fin 4, J j j i)
          let δstock := fun i : Fin 4 => -(∑ j : Fin 4, E j j i)
          let aDt := fun i : Fin 3 => J 0 0 i.succ
          let y := fun j i : Fin 3 => J j.succ 0 i.succ
          let rot : Fin 3 → ℝ := ![y 1 2 - y 2 1, y 2 0 - y 0 2, y 0 1 - y 1 0]
          let div := -(∑ i : Fin 3, y i i)
          (∀ i, δ i = ∑ j : Fin 4, g.tensor q (f i) (e j) * δstock j) ∧
          ‖(WithLp.toLp 2 δ : EuclideanSpace ℝ (Fin 4))‖ =
            ‖(WithLp.toLp 2 δstock : EuclideanSpace ℝ (Fin 4))‖ ∧
          (∀ i, ‖δ i‖ ≤ ‖(WithLp.toLp 2 δstock : EuclideanSpace ℝ (Fin 4))‖) ∧
          δ 0 = -div ∧
          ∀ i : Fin 3, δ i.succ = -(aDt i - rot i) :=
  @signed_end_contract_from_actual_named_frame.{u} K disk ν omega S hG

private theorem actual_signed_end_geometry_argument_stays_named
  {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega) (hG : S.GeometryConditions) :
      let G := S.completion
      let P := ASDGeometry.Complement G
      letI := G.ambientCharts
      letI := G.ambientManifold
      let g := S.metricData.metric
      let D := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
      ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime) (_ht : 1 < p.2.val)
        (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)),
        let q := ASDGeometry.endPoint G side p hp
        let Kb := ASDGeometry.endKnot (K := K) side
        let b := ASDGeometry.endBoundaryPoint G side p hp
        let spatial := fun j : Fin 3 =>
          mfderiv (𝓡 3) (𝓡 3)
            (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement Kb → UnitS3) b
            (SphereIntegration.patchedConeFrame Kb (ν : ℝ) 1 b j)
        let σ := ASDGeometry.endTimeSign side
        let v : Fin 4 → TangentSpace Completion.ambientEndModel p :=
          Fin.cons (0,σ) (fun j => (spatial j,0))
        let f := fun i => ASDGeometry.endVector G side p hp (v i)
        let old := OriginalASDRegularSourcePRO002NativeEndMetricFrame.actualEndMetricFrame S side p hp 1
        let e := CovariantSobolev.metricFrame g q
        (∀ i : Fin 4, f i = (if i = 0 then σ else 1) • old i) ∧
        ∀ (β : (z : P) → TangentSpace (𝓡 4) z [⋀^Fin 2]→L[ℝ] ℝ),
          let T := fun z => (β z).toContinuousMultilinearMap
          CovariantSobolev.SmoothTensor ℝ T →
          (∀ z, ASDGeometry.hodgeAt G g z (β z) = β z) →
          let J := fun k i j : Fin 4 => CovariantSobolev.jetAt ℝ g D T 1 q ![f k,f i,f j]
          let E := fun k i j : Fin 4 => CovariantSobolev.jetAt ℝ g D T 1 q ![e k,e i,e j]
          let δ := fun i : Fin 4 => -(∑ j : Fin 4, J j j i)
          let δstock := fun i : Fin 4 => -(∑ j : Fin 4, E j j i)
          let aDt := fun i : Fin 3 => J 0 0 i.succ
          let y := fun j i : Fin 3 => J j.succ 0 i.succ
          let rot : Fin 3 → ℝ := ![y 1 2 - y 2 1, y 2 0 - y 0 2, y 0 1 - y 1 0]
          let div := -(∑ i : Fin 3, y i i)
          (∀ i, δ i = ∑ j : Fin 4, g.tensor q (f i) (e j) * δstock j) ∧
          ‖(WithLp.toLp 2 δ : EuclideanSpace ℝ (Fin 4))‖ =
            ‖(WithLp.toLp 2 δstock : EuclideanSpace ℝ (Fin 4))‖ ∧
          (∀ i, ‖δ i‖ ≤ ‖(WithLp.toLp 2 δstock : EuclideanSpace ℝ (Fin 4))‖) ∧
          δ 0 = -div ∧
          ∀ i : Fin 3, δ i.succ = -(aDt i - rot i) :=
  the_same_actual_signed_end_jet_has_its_stock_codifferential.{u} (K := K) (disk := disk) (ν := ν) (omega := omega) S (hG := hG)

end KnotHolonomy.ProofExecution20261113.OriginalScalarActualSignedEndCodifferential
