import KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualEndHasItsActualSignedProductRows
import KnotHolonomy.ProofExecution20261113.OriginalScalarMixedEndHasItsActualWeakTimeCells

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalASDRegularSourcePRO002NativeEndMetricFrame

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

open OriginalScalarMixedEndHasItsActualWeakTimeCells

namespace KnotHolonomy.ProofExecution20261113.OriginalSignedEndFrameHasItsSameSelfDualRows

universe u

private theorem scaledFirst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E [⋀^Fin 2]→L[ℝ] ℝ) (σ : ℝ) (x y : E) :
    B ![σ • x,y] = σ * B ![x,y] := by
  classical
  have hv : Function.update (![x,y] : Fin 2 → E) 0 (σ • x) = ![σ • x,y] := by
    funext i
    fin_cases i <;> simp
  have hb : Function.update (![x,y] : Fin 2 → E) 0 x = ![x,y] :=
    Function.update_eq_self 0 _
  simpa only [hv,hb,smul_eq_mul,ContinuousAlternatingMap.coe_toContinuousMultilinearMap] using
    B.toContinuousMultilinearMap.map_update_smul ![x,y] 0 σ x

private theorem signedColumns {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E [⋀^Fin 2]→L[ℝ] ℝ) (σ : ℝ) (e f : Fin 4 → E)
    (hf : ∀ i, f i = (if i = 0 then σ else 1) • e i)
    (h23 : B ![e 2,e 3] = σ * B ![e 0,e 1])
    (h31 : B ![e 3,e 1] = σ * B ![e 0,e 2])
    (h12 : B ![e 1,e 2] = σ * B ![e 0,e 3]) :
    let R := fun i j => B ![f i,f j]
    (∀ i j, R j i = -R i j) ∧ (∀ i, R i i = 0) ∧
    R 2 3 = R 0 1 ∧ R 3 1 = R 0 2 ∧ R 1 2 = R 0 3 := by
  intro R
  have h0 : f 0 = σ • e 0 := by simpa using hf 0
  have h1 : f 1 = e 1 := by simpa using hf 1
  have h2 : f 2 = e 2 := by simpa using hf 2
  have h3 : f 3 = e 3 := by simpa using hf 3
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j
    change B ![f j,f i] = -B ![f i,f j]
    have hswap : (![f i,f j] : Fin 2 → E) ∘ Equiv.swap 0 1 = ![f j,f i] := by
      funext k
      fin_cases k <;> rfl
    rw [← hswap]
    exact B.map_swap (v := ![f i,f j]) (i := 0) (j := 1) (by decide)
  · intro i
    exact B.map_eq_zero_of_eq ![f i,f i] (i := 0) (j := 1) rfl (by decide)
  · simpa only [R,h0,h1,h2,h3,scaledFirst] using h23
  · simpa only [R,h0,h1,h2,h3,scaledFirst] using h31
  · simpa only [R,h0,h1,h2,h3,scaledFirst] using h12

theorem the_same_signed_end_frame_has_its_self_dual_rows :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hG : S.GeometryConditions)
    (side : Bool) (c : NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion S.completion side)),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let g := S.metricData.metric
    ∀ (frame : ∀ q : nativeEndRegion G side, Fin 4 → TangentSpace (𝓡 4) q.val),
      SameSignedEndFrame S side c frame →
      ∀ β : (q : P) → TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ,
        (∀ q, ASDGeometry.hodgeAt G g q (β q) = β q) →
        ∀ w : NativeEndCylinder K side,
          let R := fun i j => β (c w).val ![frame (c w) i,frame (c w) j]
          (∀ i j, R j i = -R i j) ∧ (∀ i, R i i = 0) ∧
          R 2 3 = R 0 1 ∧ R 3 1 = R 0 2 ∧ R 1 2 = R 0 3 := by
  classical
  intro K disk ν omega S hG side c G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro g frame hFrame β hSelf w
  let p : UnitS3 × Completion.PositiveTime :=
    (w.1.val, ⟨w.2.val,lt_trans (by norm_num : (0 : ℝ) < 1) w.2.property⟩)
  have ht : 1 < p.2.val := w.2.property
  obtain ⟨hp,hPoint,hfr⟩ := hFrame w
  let q := ASDGeometry.endPoint G side p hp
  let e := actualEndMetricFrame S side p hp 1
  let f : Fin 4 → Model 4 := frame (c w)
  let σ := ASDGeometry.endTimeSign side
  have hStock :=
    (OriginalScalarActualSignedEndCodifferential.the_same_actual_signed_end_jet_has_its_stock_codifferential
      S hG side p ht hp).1
  have hf (i : Fin 4) : f i = (if i = 0 then σ else 1) • e i :=
    eq_of_heq ((hfr i).trans (heq_of_eq (hStock i)))
  have hSelfRows :=
    (OriginalScalarSelfDualEndHasItsActualSignedProductRows.the_same_scalar_self_dual_end_has_its_actual_signed_product_rows
      S hG side p ht hp).2 (β q) (hSelf q)
  obtain ⟨_,h23,h31,h12,_⟩ := hSelfRows
  have hrows := signedColumns (β q : Model 4 [⋀^Fin 2]→L[ℝ] ℝ) σ e f hf h23 h31 h12
  have hβ : (β q : Model 4 [⋀^Fin 2]→L[ℝ] ℝ) = β (c w).val :=
    by
      have transport (v v' : P) (h : v = v') :
          (β v : Model 4 [⋀^Fin 2]→L[ℝ] ℝ) = β v' := by
        subst v'
        rfl
      exact transport q (c w).val hPoint
  rw [hβ] at hrows
  exact hrows

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hG : S.GeometryConditions)
    (side : Bool) (c : NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion S.completion side)),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let g := S.metricData.metric
    ∀ (frame : ∀ q : nativeEndRegion G side, Fin 4 → TangentSpace (𝓡 4) q.val),
      SameSignedEndFrame S side c frame →
      ∀ β : (q : P) → TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ,
        (∀ q, ASDGeometry.hodgeAt G g q (β q) = β q) →
        ∀ w : NativeEndCylinder K side,
          let R := fun i j => β (c w).val ![frame (c w) i,frame (c w) j]
          (∀ i j, R j i = -R i j) ∧ (∀ i, R i i = 0) ∧
          R 2 3 = R 0 1 ∧ R 3 1 = R 0 2 ∧ R 1 2 = R 0 3 := the_same_signed_end_frame_has_its_self_dual_rows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalSignedEndFrameHasItsSameSelfDualRows
