import KnotHolonomy.ProofExecution20261113.OriginalTheGivenGenuineGaugeRecoversItsFirstRowOnEveryStrongWindow
import KnotHolonomy.ProofExecution20261113.OriginalTheTrueOrdinaryAndCoverTangentsRepresentAllOneFormsInTheSameActingFrame

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical
set_option maxHeartbeats 1080000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 6500000
set_option synthInstance.maxSize 7900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
open KnotHolonomy.Dots.Development.SingularAnalysis
open scoped Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization (StrongWithRowsAt)
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalTheGivenGenuineGaugeRecoversItsFirstRowOnEveryStrongWindow
open OriginalTheTrueOrdinaryAndCoverTangentsRepresentAllOneFormsInTheSameActingFrame

namespace KnotHolonomy.ProofExecution20261113.OriginalEachFirstPhysicalActionIsAlreadyTheOrdinaryAndCoverGaugeEquation

universe u

private theorem solve_action (d Y X Z : Matrix2)
    (hY : Y ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (h : ∀ c : Matrix2, d + c * Y = Y * X → Z = c) :
    d + Z * Y = Y * X := by
  have hs : star Y * Y = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp hY).1
  let c := (Y * X - d) * star Y
  have hc : d + c * Y = Y * X := by
    dsimp only [c]
    rw [mul_assoc (Y * X - d), hs, mul_one, add_comm d, sub_add_cancel]
  rw [h c hc]
  exact hc

theorem each_first_physical_action_is_already_the_ordinary_and_cover_gauge_equation :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    let D := S.nativeAdjoint
    let X := Model 4
    let V := ASDAdjoint.AdjointModel
    let b := ASDDomains.coefficientBasis
    let H := S.endGeometry
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let valid := fun i : I => Sum.elim (fun a => AdjointTensorChartReadout.chartDomain E J a)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let e := EuclideanSpace.basisFun (Fin 4) ℝ
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let Tr := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : X) =>
        (Tr a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : X) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let Frame := fun (i : I) (y : X) (p : P) (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (F v) =
          F (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    let Tan := fun p : P => TangentSpace (𝓡 4) p
    let Via := fun (i : I) (y w : X) (R : ∀ p : P, Tan p → Prop) => Sum.elim
      (fun a : P => R ((χ a).symm y)
        ((trivializationAt X (TangentSpace (𝓡 4) (M := P)) a).symmL ℝ ((χ a).symm y) w))
      (fun s => ∀ h : y ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart,
        R (ASDAdjoint.coverPoint ν (C s).chart ⟨y,h⟩)
          (ASDAdjoint.coverTangent ν (C s).chart ⟨y,h⟩ w)) i
    letI : MeasurableSpace P := borel _
    let g := S.metricData.metric
    let μ := S.measure
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let M := Completion.Ambient disk
    let read := fun (i : I) (h : ASDAdjoint.CovariantTensor E 1) (z : X) => Sum.elim
      (fun a : P => (continuousMultilinearCurryFin1 ℝ X V).symm (anchoredHomRead V a h z))
      (fun s => originalActualOffAxisCoverTensor E J (C s) 1 h z) i
    let proj := fun i : I => Sum.elim (fun a : P => fun y : X => ((χ a).symm y).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let valid₀ := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let Phys := fun (a : S.Configuration) (A : ASDAdjoint.CovariantTensor E 1) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val S.nativeAdjoint
        1 (S.order - 1) (fun _ => 1) a A
    S.GeometryConditions → Measured S → 0 < ν → S.order = 4 →
    ∀ u : S.Gauge,
      let γ := u.val.1
      let Has := fun (i : I) (ρ : ℝ) (r : Fin 4 → X → V)
          (L : X ≃L[ℝ] X) (U : Set X) (Y : X → Matrix2) =>
        let c := ctr i
        let W := Metric.ball c ρ
        let α := fun z => c + L z
        0 < ρ ∧ Metric.closedBall c ρ ⊆ valid i ∧
        (∀ s, i = .inr s → ASDGeometry.normalProjection c = 0) ∧
        Sum.elim (fun a : P => ∀ z ∈ W, ∀ j (o l : Fin ASDDomains.coefficientDimension),
          b.repr (bracket (r j z) (b l)) o =
            CovariantWeakSobolev.connectionCoefficient V D.val b a j o l z)
          (fun s => ∃ B : X → X →L[ℝ] V →L[ℝ] V,
            ASDAdjoint.CoverConnectionCondition E (C s) J S.reference.val.val D B ∧
            ∀ j z, z ∈ W → bracket (r j z) = B z (e j)) i ∧
        IsOpen U ∧ U ⊆ Metric.closedBall (0 : X) 1 ∧
        α '' Metric.closedBall (0 : X) 1 ⊆ W ∧
        (∀ x ∈ U, StrongWithRowsAt 3 x (fun _ => Y)) ∧
        (∀ z ∈ U, Via i (α z) 0 fun q _ =>
          ∀ B, Frame i (α z) q B → ∀ v, op (Y z) (B v) = B (γ.map q v))
      0 < S.order →
        (∀ p₀ : M, ∃ (i : I) (ρ : ℝ) (r : Fin 4 → X → V) (L : X ≃L[ℝ] X)
          (Z : Set M) (U : Set X) (Y : X → Matrix2),
          let α := fun z => ctr i + L z
          let Z₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
          p₀ ∈ interior Z ∧ IsCompact Z₀ ∧ (proj i ∘ α) '' Z₀ = Z ∧ Z₀ ⊆ U ∧
          Has i ρ r L U Y) →
        ∀ a b : S.Configuration, weakArrow S u a b →
          ∀ (A B : ASDAdjoint.CovariantTensor E 1), Phys a A → Phys b B →
          ∀ (i : I) (ρ : ℝ) (r : Fin 4 → X → V) (L : X ≃L[ℝ] X) (U : Set X)
            (Y : X → Matrix2), Has i ρ r L U Y →
            let α := fun z => ctr i + L z
            (∀ z ∈ U, Y z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
            (∀ᵐ z ∂(volume : Measure X).restrict U, ∃ p : P, proj i (α z) = p.val ∧
              ∃ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F) →
            ∀ᵐ z ∂(volume : Measure X).restrict U, ∀ j : Fin 4,
              let ξ := α z
              let v := L (e j)
              let r₀ := ∑ l : Fin 4, v.ofLp l • r l ξ
              let X₀ := read i A ξ (fun _ => v)
              let Z₀ := read i B ξ (fun _ => v)
              fderiv ℝ Y z (e j) + matrixRead (Z₀ + r₀) * Y z =
                Y z * matrixRead (X₀ + r₀) := by
  intro Knot disk ν omega S G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro P D X V b H
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  intro I C χ valid e op Tr obs Frame Tan Via
  let _ : MeasurableSpace P := borel _
  intro g μ ctr M read proj valid₀ Phys hg hmeas hν horder u γ Has hm windows
    a b' hab A B hA hB i ρ r L U Y has α hY frames
  obtain ⟨T₁, _, hfirst, hact⟩ :=
    the_given_genuine_gauge_recovers_its_first_row_on_every_strong_window
      S hg hmeas hν horder u hm windows
  have first := hfirst i ρ r L U Y has
  obtain ⟨hρ, hvalid, hnormal, _, hopen, hU, himage, _, gauge⟩ := has
  let Q := fun p : P =>
    ∀ (v : TangentSpace (𝓡 4) p) (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model)
          (Y d c : Matrix2) (x y r : V),
          (∀ s, op Y (F s) = F (u.val.1.map p s)) →
          (∀ s, op (matrixRead x) (F s) = F (ASDAdjoint.AdjointFiber.toEnd _
            (A p (fun _ => v)) s)) →
          (∀ s, op (matrixRead y) (F s) = F (ASDAdjoint.AdjointFiber.toEnd _
            (B p (fun _ => v)) s)) →
          (∀ s, op (d + matrixRead r * Y - Y * matrixRead r) (F s) =
            F (ASDAdjoint.FrobeniusEnd.toEnd _ (T₁ ⟨1,Nat.succ_lt_succ hm⟩ p (fun _ => v)) s)) →
          d + c * Y = Y * matrixRead (x+r) → matrixRead (y+r) = c
  have physical : ∀ᵐ p ∂μ, Q p := (hact a b' hab).2 A B hA hB hm
  have lifted :=
    the_real_lifted_point_and_its_actual_tangent_simultaneously_read_every_native_one_form_in_every_frame
      S hg i ρ L U hρ hvalid hnormal himage hU Q physical
  filter_upwards [ae_restrict_mem (μ := (volume : Measure X)) hopen.measurableSet,
    first, frames, lifted] with z hz hjet hframe hlift
  obtain ⟨p, hp, hQ, transport⟩ := hlift
  obtain ⟨q, hq, F, hF⟩ := hframe
  have heq : q = p := Subtype.ext (hq.symm.trans hp)
  subst q
  obtain ⟨_, viaZero, _⟩ := transport 0
  have hy := viaZero (fun t _ => ∀ B₀, Frame i (α z) t B₀ →
    ∀ x, op (Y z) (B₀ x) = B₀ (γ.map t x)) (gauge z hz) F hF
  intro j ξ v r₀ X₀ Z₀
  obtain ⟨w, viaTangent, representation⟩ := transport v
  have hd := viaTangent (fun t s =>
    ∀ F₀ : E.Fiber t ≃ₗᵢ[ℂ] SU2Model, Frame i ξ t F₀ → ∀ x,
      op (fderiv ℝ Y z (e j) + matrixRead r₀ * Y z - Y z * matrixRead r₀) (F₀ x) =
        F₀ (ASDAdjoint.FrobeniusEnd.toEnd _
          (T₁ ⟨1,Nat.succ_lt_succ hm⟩ t (fun _ => s)) x)) (hjet j) F hF
  refine solve_action _ _ _ _ (hY z hz) ?_
  intro c hc
  exact hQ w F (Y z) (fderiv ℝ Y z (e j)) c X₀ Z₀ r₀ hy
    (representation F hF A) (representation F hF B) hd hc

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    let D := S.nativeAdjoint
    let X := Model 4
    let V := ASDAdjoint.AdjointModel
    let b := ASDDomains.coefficientBasis
    let H := S.endGeometry
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let valid := fun i : I => Sum.elim (fun a => AdjointTensorChartReadout.chartDomain E J a)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let e := EuclideanSpace.basisFun (Fin 4) ℝ
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let Tr := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : X) =>
        (Tr a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : X) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let Frame := fun (i : I) (y : X) (p : P) (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (F v) =
          F (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    let Tan := fun p : P => TangentSpace (𝓡 4) p
    let Via := fun (i : I) (y w : X) (R : ∀ p : P, Tan p → Prop) => Sum.elim
      (fun a : P => R ((χ a).symm y)
        ((trivializationAt X (TangentSpace (𝓡 4) (M := P)) a).symmL ℝ ((χ a).symm y) w))
      (fun s => ∀ h : y ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart,
        R (ASDAdjoint.coverPoint ν (C s).chart ⟨y,h⟩)
          (ASDAdjoint.coverTangent ν (C s).chart ⟨y,h⟩ w)) i
    letI : MeasurableSpace P := borel _
    let g := S.metricData.metric
    let μ := S.measure
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let M := Completion.Ambient disk
    let read := fun (i : I) (h : ASDAdjoint.CovariantTensor E 1) (z : X) => Sum.elim
      (fun a : P => (continuousMultilinearCurryFin1 ℝ X V).symm (anchoredHomRead V a h z))
      (fun s => originalActualOffAxisCoverTensor E J (C s) 1 h z) i
    let proj := fun i : I => Sum.elim (fun a : P => fun y : X => ((χ a).symm y).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let valid₀ := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let Phys := fun (a : S.Configuration) (A : ASDAdjoint.CovariantTensor E 1) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val S.nativeAdjoint
        1 (S.order - 1) (fun _ => 1) a A
    S.GeometryConditions → Measured S → 0 < ν → S.order = 4 →
    ∀ u : S.Gauge,
      let γ := u.val.1
      let Has := fun (i : I) (ρ : ℝ) (r : Fin 4 → X → V)
          (L : X ≃L[ℝ] X) (U : Set X) (Y : X → Matrix2) =>
        let c := ctr i
        let W := Metric.ball c ρ
        let α := fun z => c + L z
        0 < ρ ∧ Metric.closedBall c ρ ⊆ valid i ∧
        (∀ s, i = .inr s → ASDGeometry.normalProjection c = 0) ∧
        Sum.elim (fun a : P => ∀ z ∈ W, ∀ j (o l : Fin ASDDomains.coefficientDimension),
          b.repr (bracket (r j z) (b l)) o =
            CovariantWeakSobolev.connectionCoefficient V D.val b a j o l z)
          (fun s => ∃ B : X → X →L[ℝ] V →L[ℝ] V,
            ASDAdjoint.CoverConnectionCondition E (C s) J S.reference.val.val D B ∧
            ∀ j z, z ∈ W → bracket (r j z) = B z (e j)) i ∧
        IsOpen U ∧ U ⊆ Metric.closedBall (0 : X) 1 ∧
        α '' Metric.closedBall (0 : X) 1 ⊆ W ∧
        (∀ x ∈ U, StrongWithRowsAt 3 x (fun _ => Y)) ∧
        (∀ z ∈ U, Via i (α z) 0 fun q _ =>
          ∀ B, Frame i (α z) q B → ∀ v, op (Y z) (B v) = B (γ.map q v))
      0 < S.order →
        (∀ p₀ : M, ∃ (i : I) (ρ : ℝ) (r : Fin 4 → X → V) (L : X ≃L[ℝ] X)
          (Z : Set M) (U : Set X) (Y : X → Matrix2),
          let α := fun z => ctr i + L z
          let Z₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
          p₀ ∈ interior Z ∧ IsCompact Z₀ ∧ (proj i ∘ α) '' Z₀ = Z ∧ Z₀ ⊆ U ∧
          Has i ρ r L U Y) →
        ∀ a b : S.Configuration, weakArrow S u a b →
          ∀ (A B : ASDAdjoint.CovariantTensor E 1), Phys a A → Phys b B →
          ∀ (i : I) (ρ : ℝ) (r : Fin 4 → X → V) (L : X ≃L[ℝ] X) (U : Set X)
            (Y : X → Matrix2), Has i ρ r L U Y →
            let α := fun z => ctr i + L z
            (∀ z ∈ U, Y z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
            (∀ᵐ z ∂(volume : Measure X).restrict U, ∃ p : P, proj i (α z) = p.val ∧
              ∃ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F) →
            ∀ᵐ z ∂(volume : Measure X).restrict U, ∀ j : Fin 4,
              let ξ := α z
              let v := L (e j)
              let r₀ := ∑ l : Fin 4, v.ofLp l • r l ξ
              let X₀ := read i A ξ (fun _ => v)
              let Z₀ := read i B ξ (fun _ => v)
              fderiv ℝ Y z (e j) + matrixRead (Z₀ + r₀) * Y z =
                Y z * matrixRead (X₀ + r₀) := each_first_physical_action_is_already_the_ordinary_and_cover_gauge_equation.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEachFirstPhysicalActionIsAlreadyTheOrdinaryAndCoverGaugeEquation
