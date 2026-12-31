import KnotHolonomy.ProofExecution20261113.OriginalBothRawChartsGiveTheActualInvertibleDerivativeAndOneAffineGram
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineMeasure

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical
open scoped Matrix Matrix.Norms.Elementwise
set_option synthInstance.maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1050000000
set_option maxRecDepth 113000
set_option synthInstance.maxSize 8100
set_option linter.style.haveILetI false
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
open private cover_germ from
  KnotHolonomy.ProofExecution20261113.OriginalBothRawChartsGiveTheActualInvertibleDerivativeAndOneAffineGram

namespace KnotHolonomy.ProofExecution20261113.OriginalOneAffineTensorReadingIsTheVerySameEndColumn

universe u


-- The affine scaling acts on the coefficients before applying the
-- derivative. This calculation requires no cancellation by the scale.
private theorem column_value
    (f : Model 4 →L[ℝ] Model 4) (x y : Model 4) (t : ℝ)
    (hx : ∀ k, x.ofLp k = t * y.ofLp k) :
    t • ∑ k : Fin 4, y.ofLp k • f (S4StereographicMetric.basis k) = f x := by
  have repr_x : (∑ k : Fin 4, x.ofLp k • S4StereographicMetric.basis k) = x := by
    have he := (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr x
    simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at he
    exact he
  calc
    _ = ∑ k : Fin 4, x.ofLp k • f (S4StereographicMetric.basis k) := by
      simp only [Finset.smul_sum, hx, mul_smul]
    _ = f (∑ k : Fin 4, x.ofLp k • S4StereographicMetric.basis k) := by
      simp only [map_sum, map_smul]
    _ = f x := congrArg f repr_x

-- Use the same singleton tuple for a constant model vector at every
-- base point. The tensor itself still takes values in a dependent fiber.
private theorem singleton_value (w : Model 4) :
    ![w] = (fun _ : Fin 1 => w) := by
  funext i
  exact congrArg (![w] : Fin 1 → Model 4) (Subsingleton.elim i (0 : Fin 1))

private theorem ordinary_value
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (a : ASDGeometry.Complement S.completion)
    (z u w : Model 4) :
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let X := Model 4
    let V := ASDAdjoint.AdjointModel
    let χ := extChartAt (𝓡 4) a
    let p := χ.symm z
    let Tr := trivializationAt V (ASDAdjoint.Fiber E) a
    z ∈ χ.target →
    w = mfderiv 𝓘(ℝ, X) (𝓡 4) χ.symm z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u) →
    ∀ (h : ASDAdjoint.CovariantTensor E 1) (δ : ASDAdjoint.Section E),
      δ p = h p ![w] →
      (continuousMultilinearCurryFin1 ℝ X V).symm (anchoredHomRead V a h z)
        (fun _ => u) = Tr.continuousLinearMapAt ℝ p (δ p) := by
  intro G
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro X V χ p Tr ht hw h δ hδ
  let P := ASDGeometry.Complement G
  let v := (trivializationAt X (TangentSpace (𝓡 4) (M := P)) a).symmL ℝ p
  have hv : (v u : Model 4) = w := by
    have hs : p ∈ χ.source := χ.map_target ht
    have hmap : (v : Model 4 →L[ℝ] Model 4) =
        (mfderivWithin 𝓘(ℝ, Model 4) (𝓡 4) χ.symm (range (𝓡 4)) (χ p) :
          Model 4 →L[ℝ] Model 4) :=
      TangentBundle.symmL_trivializationAt (I := 𝓡 4) (x₀ := a) (x := p)
        (by simpa [χ] using hs)
    rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ,
      show χ p = z from χ.right_inv ht] at hmap
    exact (DFunLike.congr_fun hmap u).trans hw.symm
  have tuple : (fun _ : Fin 1 => (v u : Model 4)) = ![w] :=
    (congrArg (fun x : Model 4 => fun _ : Fin 1 => x) hv).trans (singleton_value w).symm
  rw [continuousMultilinearCurryFin1_symm_apply]
  change Tr.continuousLinearMapAt ℝ p (h p (fun _ => v u)) = _
  exact congrArg (Tr.continuousLinearMapAt ℝ p) ((congrArg (h p) tuple).trans hδ.symm)

private theorem cover_value
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (s : Completion.Surface disk)
    (q : Model 4 → ASDGeometry.Complement S.completion) (y u w : Model 4) :
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let X := Model 4
    let C := S.atlas.charts s
    let U := ASDAdjoint.OffAxisSource (G := G) ν C.chart
    (∀ z : U, q z.val = ASDAdjoint.coverPoint ν C.chart z) →
    y ∈ U →
    w = mfderiv 𝓘(ℝ, X) (𝓡 4) q y
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm u) →
    ∀ (h : ASDAdjoint.CovariantTensor E 1) (δ : ASDAdjoint.Section E),
      δ (q y) = h (q y) ![w] →
      originalActualOffAxisCoverTensor E J C 1 h y (fun _ => u) =
        if hy : y ∈ U then
          C.fiberIsometry ⟨y,hy⟩ (δ (ASDAdjoint.coverPoint ν C.chart ⟨y,hy⟩)) else 0 := by
  intro G
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro X C U hq hy hw h δ hδ
  let z : U := ⟨y,hy⟩
  let p := ASDAdjoint.coverPoint ν C.chart z
  have ht := (cover_germ S s q hq z).2.2 u
  have hv : w = (ASDAdjoint.coverTangent ν C.chart z u : Model 4) := hw.trans ht
  -- Transport an equality in a single fiber as a proposition, keeping
  -- the supplied direction fixed throughout the change of base point.
  have hp : δ p = h p ![w] :=
    Eq.mp (congrArg (fun a : ASDGeometry.Complement G => δ a = h a ![w]) (hq z)) hδ
  have tuple : ![w] = (fun _ : Fin 1 => (ASDAdjoint.coverTangent ν C.chart z u : Model 4)) :=
    (singleton_value w).trans (congrArg (fun x : Model 4 => fun _ : Fin 1 => x) hv)
  rw [dite_eq_left hy]
  refine (original_actual_off_axis_cover_tensor_full_value E J C 1 h z (fun _ => u)).trans ?_
  exact congrArg (C.fiberIsometry z) (hp.trans (congrArg (h p) tuple)).symm

theorem one_affine_tensor_reading_is_the_very_same_end_column :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let V := ASDAdjoint.AdjointModel
    let X := Model 4
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let valid := fun i : I => Sum.elim (fun a => AdjointTensorChartReadout.chartDomain E J a)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let e := S4StereographicMetric.basis
    let H := ASDAdjoint.CovariantTensor E 1
    let read := fun (i : I) (h : H) (z : X) => Sum.elim
      (fun a : P => (continuousMultilinearCurryFin1 ℝ X V).symm (anchoredHomRead V a h z))
      (fun s => originalActualOffAxisCoverTensor E J (C s) 1 h z) i
    let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (T a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    ∀ (i : I) (q₀ : X → P),
      Sum.elim (fun a : P => q₀ = (χ a).symm)
        (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := G) ν (C s).chart,
          q₀ z.val = ASDAdjoint.coverPoint ν (C s).chart z) i →
      let D := Sum.elim (fun a : P => (χ a).target)
        (fun s => ASDAdjoint.OffAxisSource (G := G) ν (C s).chart) i
      let d := fun y => (mfderiv 𝓘(ℝ, X) (𝓡 4) q₀ y).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
      ∀ (Pscale L : X ≃L[ℝ] X) (t : ℝ),
        (∀ a j, (Pscale (e j)).ofLp a = t * (L (e j)).ofLp a) →
        let α := actualAffineCoordinateEquiv (ctr i) Pscale
        let Q₀ := q₀ ∘ α
        ∀ z : X, α z ∈ valid i → α z ∈ D →
          ∀ (j : Fin 4) (w : Model 4),
            w = t • ∑ k : Fin 4, (L (e j)).ofLp k • d (α z) (e k) →
            w = d (α z) (Pscale (e j)) ∧
            ∀ (h : H) (δ : ASDAdjoint.Section S.bundle), δ (Q₀ z) = h (Q₀ z) ![w] →
              read i h (α z) (fun _ => Pscale (e j)) = obs i δ (α z) := by
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro P
  let : MeasurableSpace P := borel _
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro V X I C χ ctr valid e H read T obs i q₀ hq D d Pscale L t hscale α Q₀ z _hz hzD j w hw
  have col : w = d (α z) (Pscale (e j)) :=
    hw.trans (column_value (d (α z)) (Pscale (e j)) (L (e j)) t (fun k => hscale k j))
  refine ⟨col, ?_⟩
  cases i with
  | inl a =>
    change q₀ = (χ a).symm at hq
    subst q₀
    exact ordinary_value S a (α z) (Pscale (e j)) w hzD col
  | inr s =>
    exact cover_value S s q₀ (α z) (Pscale (e j)) w hq hzD col

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let V := ASDAdjoint.AdjointModel
    let X := Model 4
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let valid := fun i : I => Sum.elim (fun a => AdjointTensorChartReadout.chartDomain E J a)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let e := S4StereographicMetric.basis
    let H := ASDAdjoint.CovariantTensor E 1
    let read := fun (i : I) (h : H) (z : X) => Sum.elim
      (fun a : P => (continuousMultilinearCurryFin1 ℝ X V).symm (anchoredHomRead V a h z))
      (fun s => originalActualOffAxisCoverTensor E J (C s) 1 h z) i
    let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (T a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    ∀ (i : I) (q₀ : X → P),
      Sum.elim (fun a : P => q₀ = (χ a).symm)
        (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := G) ν (C s).chart,
          q₀ z.val = ASDAdjoint.coverPoint ν (C s).chart z) i →
      let D := Sum.elim (fun a : P => (χ a).target)
        (fun s => ASDAdjoint.OffAxisSource (G := G) ν (C s).chart) i
      let d := fun y => (mfderiv 𝓘(ℝ, X) (𝓡 4) q₀ y).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
      ∀ (Pscale L : X ≃L[ℝ] X) (t : ℝ),
        (∀ a j, (Pscale (e j)).ofLp a = t * (L (e j)).ofLp a) →
        let α := actualAffineCoordinateEquiv (ctr i) Pscale
        let Q₀ := q₀ ∘ α
        ∀ z : X, α z ∈ valid i → α z ∈ D →
          ∀ (j : Fin 4) (w : Model 4),
            w = t • ∑ k : Fin 4, (L (e j)).ofLp k • d (α z) (e k) →
            w = d (α z) (Pscale (e j)) ∧
            ∀ (h : H) (δ : ASDAdjoint.Section S.bundle), δ (Q₀ z) = h (Q₀ z) ![w] →
              read i h (α z) (fun _ => Pscale (e j)) = obs i δ (α z) := one_affine_tensor_reading_is_the_very_same_end_column.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneAffineTensorReadingIsTheVerySameEndColumn
