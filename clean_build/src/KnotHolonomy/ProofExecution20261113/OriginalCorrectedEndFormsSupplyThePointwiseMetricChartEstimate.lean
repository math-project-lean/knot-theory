import KnotHolonomy.ProofExecution20261113.OriginalSignedEndSelfDualFormsReadTheMetricExteriorInTheirOwnChart
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalEndCutoffSuppliesTheLocalSixRowEstimate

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
open OriginalASDLinearizationToNativeFredholm
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative
open OriginalScalarMixedEndHasItsActualWeakTimeCells
open KnotHolonomy.Dots.Development
open OriginalEndGraphPrimitiveRecoversItsPhysicalCurl (Core valueRead jetRead)
open OriginalOrdinaryEndPullbackReadsItsActualPhysicalPrimitive
open OriginalSignedEndChartsReadThePhysicalCutoffInEveryDirection
open OriginalOrdinaryEndCutoffReadsItsActualPhysicalGerm
open OriginalPhysicalEndCutoffReadsItsActualCorrectedCoordinates
open OriginalSignedEndSelfDualFormsReadTheMetricExteriorInTheirOwnChart
open OriginalPhysicalEndCutoffSuppliesTheLocalSixRowEstimate

namespace KnotHolonomy.ProofExecution20261113.OriginalCorrectedEndFormsSupplyThePointwiseMetricChartEstimate

universe u

private abbrev Triple := EuclideanSpace ℝ (Fin 3)
private abbrev Six := EuclideanSpace ℝ (Fin 6)
private abbrev Two := Model 4 [⋀^Fin 2]→L[ℝ] ℂ

private def pack (x y : Triple) : Six :=
  WithLp.toLp 2 ![x 0,x 1,x 2,y 0,y 1,y 2]

private theorem scaled_uncut (A : Triple) (d : ℝ) :
    d • pack A A = pack (d • A) (d • A) := by
  ext i
  fin_cases i <;> rfl

/- Only the germ of the corrected coordinate enters the local
   estimate. This permits a different global extension of the form.
   Transport the signed columns at the centre, keeping the exterior
   columns and the primitive on the original open set. -/
private theorem change_chart_representative
    (z : Model 4) (f e₀ : Fin 4 → Model 4)
    (a₀ : Model 4 → Two) (u : Six) (D₀ : ℝ) :
    let V₃ := Triple
    let six := pack
    (∃ (U : Set (Model 4)) (l : (Model 4) → ℝ) (Z : (Model 4) → (Model 4) [⋀^Fin 2]→L[ℝ] ℂ)
            (B : (Model 4) → (Model 4) [⋀^Fin 1]→L[ℝ] ℂ)
            (d ρ σ : ℝ) (A B₀ C : V₃) (W : Fin 4 → ℝ),
          IsOpen U ∧ z ∈ U ∧
          ContDiffOn ℝ ∞ l U ∧ ContDiffOn ℝ ∞ Z U ∧ ContDiffOn ℝ ∞ B U ∧
          let a := (fun y => l y • (Z y - extDeriv B y)) + extDeriv (fun y => l y • B y)
          a₀ =ᶠ[𝓝 z] a ∧
          l z = d ∧
          fderiv ℝ l z (f 0) = -(σ * ρ) ∧
          (∀ i : Fin 3, fderiv ℝ l z (f i.succ) = 0) ∧
          (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) ∧
          (∀ i : Fin 3,
            ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) ∧
          (∀ i : Fin 3, B z ![f i.succ] = (B₀ i : ℂ)) ∧
          (∀ i : Fin 3,
            ![extDeriv B z ![f 2,f 3],extDeriv B z ![f 3,f 1],
              extDeriv B z ![f 1,f 2]] i = (C i : ℂ)) ∧
          (∀ j : Fin 4,
            ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
              extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j = (W j : ℂ)) ∧
          σ ^ 2 = 1 ∧
          u = six (d • A - (σ * ρ) • B₀) (d • A) ∧
          2 * (d ^ 2 * (∑ j : Fin 4, (W j) ^ 2) + ‖ρ • (A - C)‖ ^ 2) ≤ D₀) →
    ∀ (a₁ : Model 4 → Two) (f₁ : Fin 4 → Model 4) (D₁ : ℝ),
      a₁ =ᶠ[𝓝 z] a₀ → (∀ i, f₁ i = f i) → D₀ ≤ D₁ →
      ∃ (U : Set (Model 4)) (l : (Model 4) → ℝ) (Z : (Model 4) → (Model 4) [⋀^Fin 2]→L[ℝ] ℂ)
            (B : (Model 4) → (Model 4) [⋀^Fin 1]→L[ℝ] ℂ)
            (d ρ σ : ℝ) (A B₀ C : V₃) (W : Fin 4 → ℝ),
          IsOpen U ∧ z ∈ U ∧
          ContDiffOn ℝ ∞ l U ∧ ContDiffOn ℝ ∞ Z U ∧ ContDiffOn ℝ ∞ B U ∧
          let a := (fun y => l y • (Z y - extDeriv B y)) + extDeriv (fun y => l y • B y)
          a₁ =ᶠ[𝓝 z] a ∧
          l z = d ∧
          fderiv ℝ l z (f₁ 0) = -(σ * ρ) ∧
          (∀ i : Fin 3, fderiv ℝ l z (f₁ i.succ) = 0) ∧
          (∀ i : Fin 3, Z z ![f₁ 0,f₁ i.succ] = (A i : ℂ)) ∧
          (∀ i : Fin 3,
            ![Z z ![f₁ 2,f₁ 3],Z z ![f₁ 3,f₁ 1],Z z ![f₁ 1,f₁ 2]] i = (A i : ℂ)) ∧
          (∀ i : Fin 3, B z ![f₁ i.succ] = (B₀ i : ℂ)) ∧
          (∀ i : Fin 3,
            ![extDeriv B z ![f₁ 2,f₁ 3],extDeriv B z ![f₁ 3,f₁ 1],
              extDeriv B z ![f₁ 1,f₁ 2]] i = (C i : ℂ)) ∧
          (∀ j : Fin 4,
            ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
              extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j = (W j : ℂ)) ∧
          σ ^ 2 = 1 ∧
          u = six (d • A - (σ * ρ) • B₀) (d • A) ∧
          2 * (d ^ 2 * (∑ j : Fin 4, (W j) ^ 2) + ‖ρ • (A - C)‖ ^ 2) ≤ D₁ := by
  intro V₃ six hlocal a₁ f₁ D₁ ha hf hD
  obtain ⟨U,l,Z,B,d,ρ,σ,A,B₀,C,W,ho,hz,hl,hZ,hB,hrest⟩ := hlocal
  let a := (fun y => l y • (Z y - extDeriv B y)) + extDeriv (fun y => l y • B y)
  obtain ⟨hgerm,hlz,ht,hs,hmixed,hspatial,hvalue,hcurl,hW,hσ,hu,hcost⟩ := hrest
  have heq : f₁ = f := funext hf
  have hnew : a₁ =ᶠ[𝓝 z] a := ha.trans hgerm
  have hbound : 2 * (d ^ 2 * (∑ j : Fin 4, (W j) ^ 2) +
      ‖ρ • (A - C)‖ ^ 2) ≤ D₁ := hcost.trans hD
  rw [heq]
  refine ⟨U,l,Z,B,d,ρ,σ,A,B₀,C,W,ho,hz,hl,hZ,hB,?_⟩
  intro _
  exact ⟨hnew,hlz,ht,hs,hmixed,hspatial,hvalue,hcurl,hW,hσ,hu,hbound⟩

/-- On each physical end the exterior test uses the metric frame
while the signed end frame supplies the two blocks of the six-vector.
The density uses precisely the cyclic jet and the primitive curl error.
The first conclusion is the chart witness itself. The final clause
allows the same witness for another representative of this germ. -/
theorem corrected_end_forms_supply_the_pointwise_metric_chart_estimate :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hG : S.GeometryConditions)
    (χ χ' : ℝ → ℝ),
    ContDiff ℝ ∞ χ → (∀ t, HasDerivAt χ (χ' t) t) → Continuous χ' →
    (∀ t, χ t ∈ Icc (0 : ℝ) 1) →
    (∀ t ≤ (5 : ℝ) / 4, χ t = 0 ∧ χ' t = 0) →
    (∀ t ≥ (7 : ℝ) / 4, χ t = 1 ∧ χ' t = 0) →
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ frame : ∀ q : nativeEndRegion G e, Fin 4 → TangentSpace (𝓡 4) q.val,
    SameSignedEndFrame S e c frame →
    ∀ w : NativeEndCylinder K e,
    let D := EndBase K e × Completion.PositiveTime
    let j : D → UnitS3 × Completion.PositiveTime := fun a => (a.1.val, a.2)
    let E := ASDGeometry.openEndMap (d := disk) e
    let q := (c w).val
    let C := chartAt (Model 4) q
    let z := C q
    let k := ASDGeometry.endKnot (K := K) e
    let f := fun i => (mfderiv (𝓡 4) (𝓡 4) C q (frame (c w) i) : Model 4)
    let V := fun (a : D) (v : TangentSpace (𝓡 3) a.1) (s : ℝ) =>
      (mfderiv Completion.ambientEndModel (𝓡 4) E (j a)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : EndBase K e → UnitS3) a.1 v,s) : Model 4)
    let H := actualCompletedHeight disk
    let t := w.2.val
    let σ := ASDGeometry.endTimeSign e
    let ρ := χ' t
    ∀ (hn : (ν : ℝ) ≠ 0) (m : ℕ) (b : Fin m → Core k ν hn)
      (g : Fin m → ℝ → ℝ), (∀ i, ContDiff ℝ ∞ (g i)) →
    let V₃ := EuclideanSpace ℝ (Fin 3)
    let value := ∑ i, g i t • valueRead k ν (b i).val w.1
    let curl := ∑ i, g i t •
      (let U := jetRead k ν hn (b i).val w.1
       (WithLp.toLp 2 ![U (1,2) - U (2,1), U (2,0) - U (0,2), U (0,1) - U (1,0)] : V₃))
    let primitive := fun (τ : ℝ) (p : EndBase K e) => ∑ i, g i τ • (b i).val p
    let t₄ := extChartAt (𝓡 4) q
    let T := fun y => mfderivWithin (𝓡 4) (𝓡 4) t₄.symm (Set.range (⇑(𝓡 4))) y
    let Forms := ∀ p : P, TangentSpace (𝓡 4) p [⋀^Fin 2]→L[ℝ] ℝ
    let coord : Forms → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ := fun β y =>
        (Complex.ofRealCLM.compContinuousAlternatingMap (β (t₄.symm y))).compContinuousLinearMap (T y)
    ∀ β : Forms,
        (∀ a : NativeEndCylinder K e,
          let p : D := (a.1,⟨a.2.val,lt_trans (by norm_num : (0 : ℝ) < 1)
            (show (1 : ℝ) < a.2.val from a.2.property)⟩)
          ∀ (v u : TangentSpace (𝓡 3) a.1) (s h : ℝ),
            β (c a).val ![V p v s,V p u h] =
              -χ' a.2.val * (s * primitive a.2.val a.1 u - h * primitive a.2.val a.1 v)) →
    ∀ γ : Forms,
    let Z := coord γ
    let Γ : Forms := fun p => (1 - χ (H p.val)) • γ p + β p
    let a₀ := coord Γ
    let e₁ := frame (c w)
    let A := (WithLp.toLp 2 (fun i : Fin 3 => γ q ![e₁ 0,e₁ i.succ]) : V₃)
    let V₂ := EuclideanSpace ℝ (Fin 6)
    let six : V₃ → V₃ → V₂ := fun u v =>
      WithLp.toLp 2 ![u 0,u 1,u 2,v 0,v 1,v 2]
    let readSix := fun (α : Forms) =>
      (WithLp.toLp 2 (fun i : Fin 6 =>
        α q ![e₁ (ASDGeometry.pairFirst i),e₁ (ASDGeometry.pairSecond i)]) : V₂)
    let perm := Function.Involutive.toPerm ASDGeometry.complementaryPair
      (by intro i; fin_cases i <;> rfl)
    let J : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm
    let d := 1 - χ t
    let error := ρ • (A - curl)
    let cut := six (d • A - (σ * ρ) • value) (d • A)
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
    ∀ δ : EuclideanSpace ℝ (Fin 4),
    (∀ j : Fin 4, δ j = W (readOne γ q) j) →
    ∀ (u : V₂) (D₀ : ℝ),
    u = cut → D₀ = 2 * (d ^ 2 * ‖δ‖ ^ 2 + ‖error‖ ^ 2) →
    (∃ E₀ : Fin 4 → TangentSpace (𝓡 4) q,
        (∀ i j, g₀.tensor q (E₀ i) (E₀ j) = if i = j then 1 else 0) ∧
        let e₀ := fun j => (mfderiv (𝓡 4) (𝓡 4) C q (E₀ j) : Model 4)
        ∃ (U : Set (Model 4)) (l : (Model 4) → ℝ) (Z : (Model 4) → (Model 4) [⋀^Fin 2]→L[ℝ] ℂ)
            (B : (Model 4) → (Model 4) [⋀^Fin 1]→L[ℝ] ℂ)
            (d ρ σ : ℝ) (A B₀ C : V₃) (W : Fin 4 → ℝ),
          IsOpen U ∧ z ∈ U ∧
          ContDiffOn ℝ ∞ l U ∧ ContDiffOn ℝ ∞ Z U ∧ ContDiffOn ℝ ∞ B U ∧
          let a := (fun y => l y • (Z y - extDeriv B y)) + extDeriv (fun y => l y • B y)
          a₀ =ᶠ[𝓝 z] a ∧
          l z = d ∧
          fderiv ℝ l z (f 0) = -(σ * ρ) ∧
          (∀ i : Fin 3, fderiv ℝ l z (f i.succ) = 0) ∧
          (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) ∧
          (∀ i : Fin 3,
            ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) ∧
          (∀ i : Fin 3, B z ![f i.succ] = (B₀ i : ℂ)) ∧
          (∀ i : Fin 3,
            ![extDeriv B z ![f 2,f 3],extDeriv B z ![f 3,f 1],
              extDeriv B z ![f 1,f 2]] i = (C i : ℂ)) ∧
          (∀ j : Fin 4,
            ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
              extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j = (W j : ℂ)) ∧
          σ ^ 2 = 1 ∧
          u = six (d • A - (σ * ρ) • B₀) (d • A) ∧
          2 * (d ^ 2 * (∑ j : Fin 4, (W j) ^ 2) + ‖ρ • (A - C)‖ ^ 2) ≤ D₀) ∧
    u = readSix Γ ∧
    D₀ = 2 * (d ^ 2 * (∑ j : Fin 4, ‖extDeriv Z z (j.removeNth e₀)‖ ^ 2) + ‖error‖ ^ 2) ∧
    0 ≤ D₀ ∧ D₀ ≤ 2 * ‖δ‖ ^ 2 + 2 * ‖error‖ ^ 2 ∧
    inner ℝ u (J u) = 2 * inner ℝ (d • A - (σ * ρ) • value) (d • A) ∧
    ‖readSix γ‖ ^ 2 = 2 * ‖A‖ ^ 2 ∧
    ‖u‖ ^ 2 = ‖d • A - (σ * ρ) • value‖ ^ 2 + ‖d • A‖ ^ 2 ∧
    ‖u - d • readSix γ‖ ^ 2 = ‖ρ • value‖ ^ 2 ∧
    (t ≤ 5 / 4 → u = readSix γ ∧ D₀ = 2 * ‖δ‖ ^ 2) ∧
    (7 / 4 ≤ t → u = 0 ∧ D₀ = 0) ∧
    ∀ (a₁ : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ)
      (E₁ : Fin 4 → TangentSpace (𝓡 4) q) (D₁ : ℝ),
      a₁ =ᶠ[𝓝 z] a₀ → (∀ i, E₁ i = frame (c w) i) → D₀ ≤ D₁ →
      let f₁ := fun i => (mfderiv (𝓡 4) (𝓡 4) C q (E₁ i) : Model 4)
      ∃ E₀ : Fin 4 → TangentSpace (𝓡 4) q,
        (∀ i j, g₀.tensor q (E₀ i) (E₀ j) = if i = j then 1 else 0) ∧
        let e₀ := fun j => (mfderiv (𝓡 4) (𝓡 4) C q (E₀ j) : Model 4)
        ∃ (U : Set (Model 4)) (l : (Model 4) → ℝ) (Z : (Model 4) → (Model 4) [⋀^Fin 2]→L[ℝ] ℂ)
            (B : (Model 4) → (Model 4) [⋀^Fin 1]→L[ℝ] ℂ)
            (d ρ σ : ℝ) (A B₀ C : V₃) (W : Fin 4 → ℝ),
          IsOpen U ∧ z ∈ U ∧
          ContDiffOn ℝ ∞ l U ∧ ContDiffOn ℝ ∞ Z U ∧ ContDiffOn ℝ ∞ B U ∧
          let a := (fun y => l y • (Z y - extDeriv B y)) + extDeriv (fun y => l y • B y)
          a₁ =ᶠ[𝓝 z] a ∧
          l z = d ∧
          fderiv ℝ l z (f₁ 0) = -(σ * ρ) ∧
          (∀ i : Fin 3, fderiv ℝ l z (f₁ i.succ) = 0) ∧
          (∀ i : Fin 3, Z z ![f₁ 0,f₁ i.succ] = (A i : ℂ)) ∧
          (∀ i : Fin 3,
            ![Z z ![f₁ 2,f₁ 3],Z z ![f₁ 3,f₁ 1],Z z ![f₁ 1,f₁ 2]] i = (A i : ℂ)) ∧
          (∀ i : Fin 3, B z ![f₁ i.succ] = (B₀ i : ℂ)) ∧
          (∀ i : Fin 3,
            ![extDeriv B z ![f₁ 2,f₁ 3],extDeriv B z ![f₁ 3,f₁ 1],
              extDeriv B z ![f₁ 1,f₁ 2]] i = (C i : ℂ)) ∧
          (∀ j : Fin 4,
            ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
              extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j = (W j : ℂ)) ∧
          σ ^ 2 = 1 ∧
          u = six (d • A - (σ * ρ) • B₀) (d • A) ∧
          2 * (d ^ 2 * (∑ j : Fin 4, (W j) ^ 2) + ‖ρ • (A - C)‖ ^ 2) ≤ D₁ := by
  intro K disk ν omega S hG χ χ' hχ hd hc hbox hlo hhi e c G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro frame hframe w D j E q C z k f V H t σ ρ hn m b g hg
    V₃ value curl primitive t₄ T Forms coord β hβ γ Z Γ a₀ e₁ A V₂ six readSix
    perm J d error cut g₀ E₀ e₀ Jets ortho Dref tensor readOne W
    hsmooth hself δ hδ u D₀ hu hD
  obtain ⟨ho,hz,hZ,_,hgram,ht,hs,_,_,hread,_,hmetric⟩ :=
    signed_end_self_dual_forms_read_the_metric_exterior_in_their_own_chart
      S hG e c frame hframe w γ hsmooth hself
  obtain ⟨hW,hnorm,_⟩ := hmetric δ hδ
  have hnear : ∃ U ∈ 𝓝 z, ContDiffOn ℝ ∞ Z U :=
    ⟨t₄.target,ho.mem_nhds hz,hZ⟩
  have hest := physical_end_cutoff_supplies_the_local_six_row_estimate
    S hG χ χ' hχ hd hc hbox hlo hhi e c frame hframe w hn m b g hg
      β hβ γ hnear A ht hs
  obtain ⟨hΓ,_,_,hpos,hupper,hpair,henergy,huNorm,hmixed,hlow,hhigh,hlocal⟩ :=
    hest.2 δ hW u D₀ hu hD
  have hcost : D₀ = 2 * (d ^ 2 *
      (∑ j : Fin 4, ‖extDeriv Z z (j.removeNth e₀)‖ ^ 2) + ‖error‖ ^ 2) := by
    have he : (∑ j : Fin 4, ‖extDeriv Z z (j.removeNth e₀)‖ ^ 2) = ‖δ‖ ^ 2 :=
      hnorm
    rw [he]
    exact hD
  have hscale : d • readSix γ = six (d • A) (d • A) := by
    have ha : readSix γ = six A A := hread
    rw [ha]
    exact scaled_uncut A d
  have hdiff : ‖u - d • readSix γ‖ ^ 2 = ‖ρ • value‖ ^ 2 := by
    rw [hscale]
    exact hmixed
  refine ⟨⟨E₀,hgram,hlocal⟩,hΓ,hcost,hpos,hupper,hpair,henergy,huNorm,
    hdiff,hlow,hhigh,?_⟩
  intro a₁ E₁ D₁ ha hE hle f₁
  have hf (i : Fin 4) : f₁ i = f i := by
    exact congrArg (fun v : TangentSpace (𝓡 4) q =>
      (mfderiv (𝓡 4) (𝓡 4) C q v : Model 4)) (hE i)
  exact ⟨E₀,hgram,change_chart_representative z f e₀ a₀ u D₀ hlocal
    a₁ f₁ D₁ ha hf hle⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hG : S.GeometryConditions)
    (χ χ' : ℝ → ℝ),
    ContDiff ℝ ∞ χ → (∀ t, HasDerivAt χ (χ' t) t) → Continuous χ' →
    (∀ t, χ t ∈ Icc (0 : ℝ) 1) →
    (∀ t ≤ (5 : ℝ) / 4, χ t = 0 ∧ χ' t = 0) →
    (∀ t ≥ (7 : ℝ) / 4, χ t = 1 ∧ χ' t = 0) →
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ frame : ∀ q : nativeEndRegion G e, Fin 4 → TangentSpace (𝓡 4) q.val,
    SameSignedEndFrame S e c frame →
    ∀ w : NativeEndCylinder K e,
    let D := EndBase K e × Completion.PositiveTime
    let j : D → UnitS3 × Completion.PositiveTime := fun a => (a.1.val, a.2)
    let E := ASDGeometry.openEndMap (d := disk) e
    let q := (c w).val
    let C := chartAt (Model 4) q
    let z := C q
    let k := ASDGeometry.endKnot (K := K) e
    let f := fun i => (mfderiv (𝓡 4) (𝓡 4) C q (frame (c w) i) : Model 4)
    let V := fun (a : D) (v : TangentSpace (𝓡 3) a.1) (s : ℝ) =>
      (mfderiv Completion.ambientEndModel (𝓡 4) E (j a)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : EndBase K e → UnitS3) a.1 v,s) : Model 4)
    let H := actualCompletedHeight disk
    let t := w.2.val
    let σ := ASDGeometry.endTimeSign e
    let ρ := χ' t
    ∀ (hn : (ν : ℝ) ≠ 0) (m : ℕ) (b : Fin m → Core k ν hn)
      (g : Fin m → ℝ → ℝ), (∀ i, ContDiff ℝ ∞ (g i)) →
    let V₃ := EuclideanSpace ℝ (Fin 3)
    let value := ∑ i, g i t • valueRead k ν (b i).val w.1
    let curl := ∑ i, g i t •
      (let U := jetRead k ν hn (b i).val w.1
       (WithLp.toLp 2 ![U (1,2) - U (2,1), U (2,0) - U (0,2), U (0,1) - U (1,0)] : V₃))
    let primitive := fun (τ : ℝ) (p : EndBase K e) => ∑ i, g i τ • (b i).val p
    let t₄ := extChartAt (𝓡 4) q
    let T := fun y => mfderivWithin (𝓡 4) (𝓡 4) t₄.symm (Set.range (⇑(𝓡 4))) y
    let Forms := ∀ p : P, TangentSpace (𝓡 4) p [⋀^Fin 2]→L[ℝ] ℝ
    let coord : Forms → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ := fun β y =>
        (Complex.ofRealCLM.compContinuousAlternatingMap (β (t₄.symm y))).compContinuousLinearMap (T y)
    ∀ β : Forms,
        (∀ a : NativeEndCylinder K e,
          let p : D := (a.1,⟨a.2.val,lt_trans (by norm_num : (0 : ℝ) < 1)
            (show (1 : ℝ) < a.2.val from a.2.property)⟩)
          ∀ (v u : TangentSpace (𝓡 3) a.1) (s h : ℝ),
            β (c a).val ![V p v s,V p u h] =
              -χ' a.2.val * (s * primitive a.2.val a.1 u - h * primitive a.2.val a.1 v)) →
    ∀ γ : Forms,
    let Z := coord γ
    let Γ : Forms := fun p => (1 - χ (H p.val)) • γ p + β p
    let a₀ := coord Γ
    let e₁ := frame (c w)
    let A := (WithLp.toLp 2 (fun i : Fin 3 => γ q ![e₁ 0,e₁ i.succ]) : V₃)
    let V₂ := EuclideanSpace ℝ (Fin 6)
    let six : V₃ → V₃ → V₂ := fun u v =>
      WithLp.toLp 2 ![u 0,u 1,u 2,v 0,v 1,v 2]
    let readSix := fun (α : Forms) =>
      (WithLp.toLp 2 (fun i : Fin 6 =>
        α q ![e₁ (ASDGeometry.pairFirst i),e₁ (ASDGeometry.pairSecond i)]) : V₂)
    let perm := Function.Involutive.toPerm ASDGeometry.complementaryPair
      (by intro i; fin_cases i <;> rfl)
    let J : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm
    let d := 1 - χ t
    let error := ρ • (A - curl)
    let cut := six (d • A - (σ * ρ) • value) (d • A)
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
    ∀ δ : EuclideanSpace ℝ (Fin 4),
    (∀ j : Fin 4, δ j = W (readOne γ q) j) →
    ∀ (u : V₂) (D₀ : ℝ),
    u = cut → D₀ = 2 * (d ^ 2 * ‖δ‖ ^ 2 + ‖error‖ ^ 2) →
    (∃ E₀ : Fin 4 → TangentSpace (𝓡 4) q,
        (∀ i j, g₀.tensor q (E₀ i) (E₀ j) = if i = j then 1 else 0) ∧
        let e₀ := fun j => (mfderiv (𝓡 4) (𝓡 4) C q (E₀ j) : Model 4)
        ∃ (U : Set (Model 4)) (l : (Model 4) → ℝ) (Z : (Model 4) → (Model 4) [⋀^Fin 2]→L[ℝ] ℂ)
            (B : (Model 4) → (Model 4) [⋀^Fin 1]→L[ℝ] ℂ)
            (d ρ σ : ℝ) (A B₀ C : V₃) (W : Fin 4 → ℝ),
          IsOpen U ∧ z ∈ U ∧
          ContDiffOn ℝ ∞ l U ∧ ContDiffOn ℝ ∞ Z U ∧ ContDiffOn ℝ ∞ B U ∧
          let a := (fun y => l y • (Z y - extDeriv B y)) + extDeriv (fun y => l y • B y)
          a₀ =ᶠ[𝓝 z] a ∧
          l z = d ∧
          fderiv ℝ l z (f 0) = -(σ * ρ) ∧
          (∀ i : Fin 3, fderiv ℝ l z (f i.succ) = 0) ∧
          (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) ∧
          (∀ i : Fin 3,
            ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) ∧
          (∀ i : Fin 3, B z ![f i.succ] = (B₀ i : ℂ)) ∧
          (∀ i : Fin 3,
            ![extDeriv B z ![f 2,f 3],extDeriv B z ![f 3,f 1],
              extDeriv B z ![f 1,f 2]] i = (C i : ℂ)) ∧
          (∀ j : Fin 4,
            ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
              extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j = (W j : ℂ)) ∧
          σ ^ 2 = 1 ∧
          u = six (d • A - (σ * ρ) • B₀) (d • A) ∧
          2 * (d ^ 2 * (∑ j : Fin 4, (W j) ^ 2) + ‖ρ • (A - C)‖ ^ 2) ≤ D₀) ∧
    u = readSix Γ ∧
    D₀ = 2 * (d ^ 2 * (∑ j : Fin 4, ‖extDeriv Z z (j.removeNth e₀)‖ ^ 2) + ‖error‖ ^ 2) ∧
    0 ≤ D₀ ∧ D₀ ≤ 2 * ‖δ‖ ^ 2 + 2 * ‖error‖ ^ 2 ∧
    inner ℝ u (J u) = 2 * inner ℝ (d • A - (σ * ρ) • value) (d • A) ∧
    ‖readSix γ‖ ^ 2 = 2 * ‖A‖ ^ 2 ∧
    ‖u‖ ^ 2 = ‖d • A - (σ * ρ) • value‖ ^ 2 + ‖d • A‖ ^ 2 ∧
    ‖u - d • readSix γ‖ ^ 2 = ‖ρ • value‖ ^ 2 ∧
    (t ≤ 5 / 4 → u = readSix γ ∧ D₀ = 2 * ‖δ‖ ^ 2) ∧
    (7 / 4 ≤ t → u = 0 ∧ D₀ = 0) ∧
    ∀ (a₁ : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ)
      (E₁ : Fin 4 → TangentSpace (𝓡 4) q) (D₁ : ℝ),
      a₁ =ᶠ[𝓝 z] a₀ → (∀ i, E₁ i = frame (c w) i) → D₀ ≤ D₁ →
      let f₁ := fun i => (mfderiv (𝓡 4) (𝓡 4) C q (E₁ i) : Model 4)
      ∃ E₀ : Fin 4 → TangentSpace (𝓡 4) q,
        (∀ i j, g₀.tensor q (E₀ i) (E₀ j) = if i = j then 1 else 0) ∧
        let e₀ := fun j => (mfderiv (𝓡 4) (𝓡 4) C q (E₀ j) : Model 4)
        ∃ (U : Set (Model 4)) (l : (Model 4) → ℝ) (Z : (Model 4) → (Model 4) [⋀^Fin 2]→L[ℝ] ℂ)
            (B : (Model 4) → (Model 4) [⋀^Fin 1]→L[ℝ] ℂ)
            (d ρ σ : ℝ) (A B₀ C : V₃) (W : Fin 4 → ℝ),
          IsOpen U ∧ z ∈ U ∧
          ContDiffOn ℝ ∞ l U ∧ ContDiffOn ℝ ∞ Z U ∧ ContDiffOn ℝ ∞ B U ∧
          let a := (fun y => l y • (Z y - extDeriv B y)) + extDeriv (fun y => l y • B y)
          a₁ =ᶠ[𝓝 z] a ∧
          l z = d ∧
          fderiv ℝ l z (f₁ 0) = -(σ * ρ) ∧
          (∀ i : Fin 3, fderiv ℝ l z (f₁ i.succ) = 0) ∧
          (∀ i : Fin 3, Z z ![f₁ 0,f₁ i.succ] = (A i : ℂ)) ∧
          (∀ i : Fin 3,
            ![Z z ![f₁ 2,f₁ 3],Z z ![f₁ 3,f₁ 1],Z z ![f₁ 1,f₁ 2]] i = (A i : ℂ)) ∧
          (∀ i : Fin 3, B z ![f₁ i.succ] = (B₀ i : ℂ)) ∧
          (∀ i : Fin 3,
            ![extDeriv B z ![f₁ 2,f₁ 3],extDeriv B z ![f₁ 3,f₁ 1],
              extDeriv B z ![f₁ 1,f₁ 2]] i = (C i : ℂ)) ∧
          (∀ j : Fin 4,
            ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
              extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j = (W j : ℂ)) ∧
          σ ^ 2 = 1 ∧
          u = six (d • A - (σ * ρ) • B₀) (d • A) ∧
          2 * (d ^ 2 * (∑ j : Fin 4, (W j) ^ 2) + ‖ρ • (A - C)‖ ^ 2) ≤ D₁ := corrected_end_forms_supply_the_pointwise_metric_chart_estimate.{u}

end KnotHolonomy.ProofExecution20261113.OriginalCorrectedEndFormsSupplyThePointwiseMetricChartEstimate
