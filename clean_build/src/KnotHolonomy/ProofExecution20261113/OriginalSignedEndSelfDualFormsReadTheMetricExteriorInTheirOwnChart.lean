import KnotHolonomy.ProofExecution20261113.OriginalComplexChartExteriorReadsItsActualMetricRows
import KnotHolonomy.ProofExecution20261113.OriginalSignedEndFrameHasItsSameSelfDualRows

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 16000000
open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise InnerProductSpace Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalScalarMixedEndHasItsActualWeakTimeCells
open OriginalComplexChartExteriorReadsItsActualMetricRows
open OriginalSignedEndFrameHasItsSameSelfDualRows

namespace KnotHolonomy.ProofExecution20261113.OriginalSignedEndSelfDualFormsReadTheMetricExteriorInTheirOwnChart

universe u

/- The signed-frame theorem takes a section with a global algebraic
   identity. Only the identity at the centre is needed. This auxiliary
   section is never differentiated. All jets below use γ itself. -/
private theorem rows_at_one_point :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hG : S.GeometryConditions),
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ frame : ∀ q : nativeEndRegion G e, Fin 4 → TangentSpace (𝓡 4) q.val,
    SameSignedEndFrame S e c frame →
    ∀ w : NativeEndCylinder K e,
    let q := (c w).val
    ∀ γ : ∀ p : P, TangentSpace (𝓡 4) p [⋀^Fin 2]→L[ℝ] ℝ,
    ASDGeometry.hodgeAt G S.metricData.metric q (γ q) = γ q →
    let R := fun i j => γ q ![frame (c w) i,frame (c w) j]
    R 2 3 = R 0 1 ∧ R 3 1 = R 0 2 ∧ R 1 2 = R 0 3 := by
  classical
  intro K disk ν omega S hG e c G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro frame hframe w q γ hγ R
  let g := S.metricData.metric
  let good := fun p : P => ASDGeometry.hodgeAt G g p (γ p) = γ p
  let α : ∀ p : P, TangentSpace (𝓡 4) p [⋀^Fin 2]→L[ℝ] ℝ :=
    fun p => if good p then γ p else 0
  have hα (p : P) : ASDGeometry.hodgeAt G g p (α p) = α p := by
    by_cases hp : good p
    · have h : α p = γ p := ite_eq_left hp
      rw [h]
      exact hp
    · have h : α p = 0 := ite_eq_right hp
      rw [h]
      apply ContinuousAlternatingMap.ext
      intro v
      simp only [ASDGeometry.hodgeAt, ASDGeometry.raisedCoefficient,
        ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smulRight_apply,
        ContinuousAlternatingMap.coe_zero, Pi.zero_apply, smul_zero, Finset.sum_const_zero]
  have heq : α q = γ q := ite_eq_left (show good q from hγ)
  obtain ⟨_,_,h23,h31,h12⟩ :=
    the_same_signed_end_frame_has_its_self_dual_rows S hG e c frame hframe α hα w
  let R' := fun i j => α q ![frame (c w) i,frame (c w) j]
  have h : R' = R := by
    funext i j
    exact congrArg (fun B : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ =>
      B ![frame (c w) i,frame (c w) j]) heq
  rw [← h]
  exact ⟨h23,h31,h12⟩

private abbrev Triple := EuclideanSpace ℝ (Fin 3)
private abbrev Quad := EuclideanSpace ℝ (Fin 4)
private abbrev Six := EuclideanSpace ℝ (Fin 6)
private abbrev Two := Model 4 [⋀^Fin 2]→L[ℝ] ℂ

/- The order in the second block is 23,31,12. In particular the
   middle term does not acquire a minus sign when the two blocks
   are compared. -/
private theorem chart_blocks
    (R : Fin 4 → Fin 4 → ℝ) (f : Fin 4 → Model 4) (B : Two)
    (hB : ∀ i j, B ![f i,f j] = (R i j : ℂ))
    (h23 : R 2 3 = R 0 1) (h31 : R 3 1 = R 0 2) (h12 : R 1 2 = R 0 3) :
    let A := (WithLp.toLp 2 (fun i : Fin 3 => R 0 i.succ) : Triple)
    let r := (WithLp.toLp 2 (fun i : Fin 6 =>
      R (ASDGeometry.pairFirst i) (ASDGeometry.pairSecond i)) : Six)
    (∀ i : Fin 3, B ![f 0,f i.succ] = (A i : ℂ)) ∧
    (∀ i : Fin 3,
      ![B ![f 2,f 3],B ![f 3,f 1],B ![f 1,f 2]] i = (A i : ℂ)) ∧
    r = (WithLp.toLp 2 ![A 0,A 1,A 2,A 0,A 1,A 2] : Six) := by
  intro A r
  refine ⟨fun i => hB 0 i.succ,?_,?_⟩
  · intro i
    fin_cases i
    · exact (hB 2 3).trans (congrArg Complex.ofReal h23)
    · exact (hB 3 1).trans (congrArg Complex.ofReal h31)
    · exact (hB 1 2).trans (congrArg Complex.ofReal h12)
  · ext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · exact h23
    · exact h31
    · exact h12

/- In a chart the map on a tuple acts componentwise. Stating
   this first for arbitrary vectors avoids reducing the frame
   or the chart map under a finite vector constructor. -/
private theorem chart_pair
    {X : Type*} (F : X → Model 4) (B : Two) (R : (Fin 2 → X) → ℝ)
    (hB : ∀ v : Fin 2 → X, B (F ∘ v) = (R v : ℂ))
    (x y : X) :
    B ![F x,F y] = (R ![x,y] : ℂ) := by
  have h : F ∘ ![x,y] = ![F x,F y] := by
    funext i
    fin_cases i <;> rfl
  rw [← h]
  exact hB ![x,y]

private theorem exterior_norm
    (Z : Model 4 → Two) (z : Model 4) (e₀ : Fin 4 → Model 4)
    (b : Fin 4 → ℝ)
    (h : (∑ j : Fin 4, ‖extDeriv Z z (j.removeNth e₀)‖ ^ 2) =
      ∑ j : Fin 4, (b j) ^ 2)
    (δ : Quad) (hδ : ∀ j, δ j = b j) :
    (∑ j : Fin 4, ‖extDeriv Z z (j.removeNth e₀)‖ ^ 2) = ‖δ‖ ^ 2 ∧
    (∑ j : Fin 4, (b j) ^ 2) = ‖δ‖ ^ 2 := by
  have he : (∑ j : Fin 4, (b j) ^ 2) = ‖δ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro j _
    rw [Real.norm_eq_abs,sq_abs,hδ j]
  exact ⟨h.trans he,he⟩

/- The uncut alternative can also be used after a change of
   representative. The coordinate maps only need to agree near z,
   while the frame is evaluated just at the single centre. -/
private theorem uncut_germ
    (Z : Model 4 → Two) (z : Model 4) (U : Set (Model 4))
    (f e₀ : Fin 4 → Model 4) (A : Triple) (b : Fin 4 → ℝ)
    (hopen : IsOpen U) (hz : z ∈ U) (hZ : ContDiffOn ℝ ∞ Z U)
    (ht : ∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ))
    (hs : ∀ i : Fin 3,
      ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ))
    (hw : ∀ j : Fin 4,
      ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
        extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j =
          (b j : ℂ))
    (δ : Quad) (hsum : (∑ j : Fin 4, (b j) ^ 2) = ‖δ‖ ^ 2) :
    let six : Triple → Triple → Six := fun x y =>
      WithLp.toLp 2 ![x 0,x 1,x 2,y 0,y 1,y 2]
    ∀ (u : Six) (D₀ : ℝ), u = six A A → D₀ = 2 * ‖δ‖ ^ 2 →
    ∀ (Y₀ : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ) (f₁ : Fin 4 → Model 4),
    Y₀ =ᶠ[𝓝 z] Z → (∀ i, f₁ i = f i) →
      ∃ (U : Set (Model 4)) (Y : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ)
        (a : Triple) (b : Fin 4 → ℝ),
      IsOpen U ∧ z ∈ U ∧ ContDiffOn ℝ ∞ Y U ∧ Y₀ =ᶠ[𝓝 z] Y ∧
      (∀ i : Fin 3, Y z ![f₁ 0,f₁ i.succ] = (a i : ℂ)) ∧
      (∀ i : Fin 3,
        ![Y z ![f₁ 2,f₁ 3],Y z ![f₁ 3,f₁ 1],Y z ![f₁ 1,f₁ 2]] i = (a i : ℂ)) ∧
      (∀ j : Fin 4,
        ![extDeriv Y z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Y z ![e₀ 0,e₀ 3,e₀ 2],
          extDeriv Y z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Y z ![e₀ 0,e₀ 2,e₀ 1]] j =
            (b j : ℂ)) ∧
      u = six a a ∧ 2 * (∑ j : Fin 4, (b j) ^ 2) ≤ D₀ := by
  intro six u D₀ hu hD Y₀ f₁ hgerm hf
  have htime (i : Fin 3) : Z z ![f₁ 0,f₁ i.succ] = (A i : ℂ) := by
    rw [hf 0,hf i.succ]
    exact ht i
  have hspace (i : Fin 3) :
      ![Z z ![f₁ 2,f₁ 3],Z z ![f₁ 3,f₁ 1],Z z ![f₁ 1,f₁ 2]] i =
        (A i : ℂ) := by
    rw [hf 1,hf 2,hf 3]
    exact hs i
  have hcost : 2 * (∑ j : Fin 4, (b j) ^ 2) ≤ D₀ := by
    rw [hsum,hD]
  exact ⟨U,Z,A,b,hopen,hz,hZ,hgerm,htime,hspace,hw,hu,hcost⟩

/-- The signed frame supplies both algebraic blocks. The exterior
read and its norm stay in the metric frame. The last clause also
gives the uncorrected local alternative wherever a cutoff is constant
and the coordinate germ is still that of the original form. -/
theorem signed_end_self_dual_forms_read_the_metric_exterior_in_their_own_chart :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hG : S.GeometryConditions),
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ frame : ∀ q : nativeEndRegion G e, Fin 4 → TangentSpace (𝓡 4) q.val,
    SameSignedEndFrame S e c frame →
    ∀ w : NativeEndCylinder K e,
    let q := (c w).val
    let C := chartAt (Model 4) q
    let z := C q
    let f := fun i => (mfderiv (𝓡 4) (𝓡 4) C q (frame (c w) i) : Model 4)
    let t₄ := extChartAt (𝓡 4) q
    let T := fun y => mfderivWithin (𝓡 4) (𝓡 4) t₄.symm (Set.range (⇑(𝓡 4))) y
    let Forms := ∀ p : P, TangentSpace (𝓡 4) p [⋀^Fin 2]→L[ℝ] ℝ
    let coord : Forms → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ := fun β y =>
        (Complex.ofRealCLM.compContinuousAlternatingMap (β (t₄.symm y))).compContinuousLinearMap (T y)
    ∀ γ : Forms,
    let Z := coord γ
    let V₃ := EuclideanSpace ℝ (Fin 3)
    let e₁ := frame (c w)
    let A := (WithLp.toLp 2 (fun i : Fin 3 => γ q ![e₁ 0,e₁ i.succ]) : V₃)
    let V₂ := EuclideanSpace ℝ (Fin 6)
    let six : V₃ → V₃ → V₂ := fun u v =>
      WithLp.toLp 2 ![u 0,u 1,u 2,v 0,v 1,v 2]
    let readSix := fun (α : Forms) =>
      (WithLp.toLp 2 (fun i : Fin 6 =>
        α q ![e₁ (ASDGeometry.pairFirst i),e₁ (ASDGeometry.pairSecond i)]) : V₂)
    let g₀ := S.metricData.metric
    let E₀ := CovariantSobolev.metricFrame g₀ q
    let e₀ := fun j => (mfderiv (𝓡 4) (𝓡 4) C q (E₀ j) : Model 4)
    let Jets := EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4)
    let ortho := fun q (i : Fin 4) => CovariantSobolev.metricFrame g₀ q i
    let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
    let tensor := fun (β : Forms) (q : P) => (β q).toContinuousMultilinearMap
    let readOne := fun (β : Forms) (q : P) =>
      (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
        CovariantSobolev.jetAt ℝ g₀ Dref (tensor β) 1 q
          ![ortho q i.1,ortho q i.2.1,ortho q i.2.2]) : Jets)
    let W := fun (v : Jets) (i : Fin 4) =>
      let a := (![1,0,0,0] : Fin 4 → Fin 4) i
      let b := (![2,3,1,2] : Fin 4 → Fin 4) i
      let c := (![3,2,3,1] : Fin 4 → Fin 4) i
      v (a,b,c) + v (b,c,a) + v (c,a,b)
    CovariantSobolev.SmoothTensor ℝ (tensor γ) →
    ASDGeometry.hodgeAt G g₀ q (γ q) = γ q →
    IsOpen t₄.target ∧ z ∈ t₄.target ∧
    ContDiffOn ℝ ∞ Z t₄.target ∧ ContDiffAt ℝ ∞ Z z ∧
    (∀ i j, g₀.tensor q (E₀ i) (E₀ j) = if i = j then 1 else 0) ∧
    (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) ∧
    (∀ i : Fin 3,
      ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) ∧
    (∀ j : Fin 4,
      ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
        extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j =
          (W (readOne γ q) j : ℂ)) ∧
    (∀ b : Fin 4 → ℝ,
      (∀ j : Fin 4,
        ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
          extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j =
            (b j : ℂ)) → b = W (readOne γ q)) ∧
    readSix γ = six A A ∧
    (∀ i j, Z z ![f i,f j] = (γ q ![e₁ i,e₁ j] : ℂ)) ∧
    ∀ δ : EuclideanSpace ℝ (Fin 4),
    (∀ j : Fin 4, δ j = W (readOne γ q) j) →
    (∀ j : Fin 4,
      ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
        extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j =
          (δ j : ℂ)) ∧
    (∑ j : Fin 4, ‖extDeriv Z z (j.removeNth e₀)‖ ^ 2) = ‖δ‖ ^ 2 ∧
    ∀ (u : V₂) (D₀ : ℝ), u = readSix γ → D₀ = 2 * ‖δ‖ ^ 2 →
    ∀ (Y₀ : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ) (f₁ : Fin 4 → Model 4),
    Y₀ =ᶠ[𝓝 z] Z → (∀ i, f₁ i = f i) →
      ∃ (U : Set (Model 4)) (Y : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ)
        (a : V₃) (b : Fin 4 → ℝ),
      IsOpen U ∧ z ∈ U ∧ ContDiffOn ℝ ∞ Y U ∧ Y₀ =ᶠ[𝓝 z] Y ∧
      (∀ i : Fin 3, Y z ![f₁ 0,f₁ i.succ] = (a i : ℂ)) ∧
      (∀ i : Fin 3,
        ![Y z ![f₁ 2,f₁ 3],Y z ![f₁ 3,f₁ 1],Y z ![f₁ 1,f₁ 2]] i = (a i : ℂ)) ∧
      (∀ j : Fin 4,
        ![extDeriv Y z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Y z ![e₀ 0,e₀ 3,e₀ 2],
          extDeriv Y z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Y z ![e₀ 0,e₀ 2,e₀ 1]] j =
            (b j : ℂ)) ∧
      u = six a a ∧ 2 * (∑ j : Fin 4, (b j) ^ 2) ≤ D₀ := by
  intro K disk ν omega S hG e c G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro frame hframe w q C z f t₄ T Forms coord γ Z V₃ e₁ A V₂ six readSix
    g₀ E₀ e₀ Jets ortho Dref tensor readOne W hsmooth hself
  obtain ⟨hopen,hz,hZ,hZat,hgram,hcenter,_,hW,henergy⟩ :=
    complex_chart_exterior_reads_its_actual_metric_rows G g₀ γ hsmooth q
  obtain ⟨h23,h31,h12⟩ :=
    rows_at_one_point S hG e c frame hframe w γ hself
  let F : TangentSpace (𝓡 4) q → Model 4 := fun v => mfderiv (𝓡 4) (𝓡 4) C q v
  let R := fun i j => γ q ![e₁ i,e₁ j]
  have hpair (i j : Fin 4) : Z z ![f i,f j] = (R i j : ℂ) :=
    chart_pair F (Z z) (fun v => γ q v) hcenter (e₁ i) (e₁ j)
  obtain ⟨ht,hs,hread⟩ := chart_blocks R f (Z z) hpair h23 h31 h12
  have hA : readSix γ = six A A := hread
  have hunique (b : Fin 4 → ℝ)
      (hb : ∀ j : Fin 4,
        ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
          extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j =
            (b j : ℂ)) : b = W (readOne γ q) := by
    funext j
    have h : (b j : ℂ) = (W (readOne γ q) j : ℂ) := (hb j).symm.trans (hW j)
    exact Complex.ofReal_injective h
  refine ⟨hopen,hz,hZ,hZat,hgram,ht,hs,hW,hunique,hA,hpair,?_⟩
  intro δ hδ
  obtain ⟨hnorm,hsum⟩ :=
    exterior_norm Z z e₀ (W (readOne γ q)) henergy δ hδ
  refine ⟨?_,hnorm,?_⟩
  · intro j
    exact (hW j).trans (congrArg Complex.ofReal (hδ j).symm)
  · intro u D₀ hu hD
    exact uncut_germ Z z t₄.target f e₀ A (W (readOne γ q))
      hopen hz hZ ht hs hW δ hsum u D₀ (hu.trans hA) hD

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hG : S.GeometryConditions),
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ frame : ∀ q : nativeEndRegion G e, Fin 4 → TangentSpace (𝓡 4) q.val,
    SameSignedEndFrame S e c frame →
    ∀ w : NativeEndCylinder K e,
    let q := (c w).val
    let C := chartAt (Model 4) q
    let z := C q
    let f := fun i => (mfderiv (𝓡 4) (𝓡 4) C q (frame (c w) i) : Model 4)
    let t₄ := extChartAt (𝓡 4) q
    let T := fun y => mfderivWithin (𝓡 4) (𝓡 4) t₄.symm (Set.range (⇑(𝓡 4))) y
    let Forms := ∀ p : P, TangentSpace (𝓡 4) p [⋀^Fin 2]→L[ℝ] ℝ
    let coord : Forms → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ := fun β y =>
        (Complex.ofRealCLM.compContinuousAlternatingMap (β (t₄.symm y))).compContinuousLinearMap (T y)
    ∀ γ : Forms,
    let Z := coord γ
    let V₃ := EuclideanSpace ℝ (Fin 3)
    let e₁ := frame (c w)
    let A := (WithLp.toLp 2 (fun i : Fin 3 => γ q ![e₁ 0,e₁ i.succ]) : V₃)
    let V₂ := EuclideanSpace ℝ (Fin 6)
    let six : V₃ → V₃ → V₂ := fun u v =>
      WithLp.toLp 2 ![u 0,u 1,u 2,v 0,v 1,v 2]
    let readSix := fun (α : Forms) =>
      (WithLp.toLp 2 (fun i : Fin 6 =>
        α q ![e₁ (ASDGeometry.pairFirst i),e₁ (ASDGeometry.pairSecond i)]) : V₂)
    let g₀ := S.metricData.metric
    let E₀ := CovariantSobolev.metricFrame g₀ q
    let e₀ := fun j => (mfderiv (𝓡 4) (𝓡 4) C q (E₀ j) : Model 4)
    let Jets := EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4)
    let ortho := fun q (i : Fin 4) => CovariantSobolev.metricFrame g₀ q i
    let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
    let tensor := fun (β : Forms) (q : P) => (β q).toContinuousMultilinearMap
    let readOne := fun (β : Forms) (q : P) =>
      (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
        CovariantSobolev.jetAt ℝ g₀ Dref (tensor β) 1 q
          ![ortho q i.1,ortho q i.2.1,ortho q i.2.2]) : Jets)
    let W := fun (v : Jets) (i : Fin 4) =>
      let a := (![1,0,0,0] : Fin 4 → Fin 4) i
      let b := (![2,3,1,2] : Fin 4 → Fin 4) i
      let c := (![3,2,3,1] : Fin 4 → Fin 4) i
      v (a,b,c) + v (b,c,a) + v (c,a,b)
    CovariantSobolev.SmoothTensor ℝ (tensor γ) →
    ASDGeometry.hodgeAt G g₀ q (γ q) = γ q →
    IsOpen t₄.target ∧ z ∈ t₄.target ∧
    ContDiffOn ℝ ∞ Z t₄.target ∧ ContDiffAt ℝ ∞ Z z ∧
    (∀ i j, g₀.tensor q (E₀ i) (E₀ j) = if i = j then 1 else 0) ∧
    (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) ∧
    (∀ i : Fin 3,
      ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) ∧
    (∀ j : Fin 4,
      ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
        extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j =
          (W (readOne γ q) j : ℂ)) ∧
    (∀ b : Fin 4 → ℝ,
      (∀ j : Fin 4,
        ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
          extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j =
            (b j : ℂ)) → b = W (readOne γ q)) ∧
    readSix γ = six A A ∧
    (∀ i j, Z z ![f i,f j] = (γ q ![e₁ i,e₁ j] : ℂ)) ∧
    ∀ δ : EuclideanSpace ℝ (Fin 4),
    (∀ j : Fin 4, δ j = W (readOne γ q) j) →
    (∀ j : Fin 4,
      ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
        extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j =
          (δ j : ℂ)) ∧
    (∑ j : Fin 4, ‖extDeriv Z z (j.removeNth e₀)‖ ^ 2) = ‖δ‖ ^ 2 ∧
    ∀ (u : V₂) (D₀ : ℝ), u = readSix γ → D₀ = 2 * ‖δ‖ ^ 2 →
    ∀ (Y₀ : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ) (f₁ : Fin 4 → Model 4),
    Y₀ =ᶠ[𝓝 z] Z → (∀ i, f₁ i = f i) →
      ∃ (U : Set (Model 4)) (Y : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ)
        (a : V₃) (b : Fin 4 → ℝ),
      IsOpen U ∧ z ∈ U ∧ ContDiffOn ℝ ∞ Y U ∧ Y₀ =ᶠ[𝓝 z] Y ∧
      (∀ i : Fin 3, Y z ![f₁ 0,f₁ i.succ] = (a i : ℂ)) ∧
      (∀ i : Fin 3,
        ![Y z ![f₁ 2,f₁ 3],Y z ![f₁ 3,f₁ 1],Y z ![f₁ 1,f₁ 2]] i = (a i : ℂ)) ∧
      (∀ j : Fin 4,
        ![extDeriv Y z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Y z ![e₀ 0,e₀ 3,e₀ 2],
          extDeriv Y z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Y z ![e₀ 0,e₀ 2,e₀ 1]] j =
            (b j : ℂ)) ∧
      u = six a a ∧ 2 * (∑ j : Fin 4, (b j) ^ 2) ≤ D₀ := signed_end_self_dual_forms_read_the_metric_exterior_in_their_own_chart.{u}

end KnotHolonomy.ProofExecution20261113.OriginalSignedEndSelfDualFormsReadTheMetricExteriorInTheirOwnChart
