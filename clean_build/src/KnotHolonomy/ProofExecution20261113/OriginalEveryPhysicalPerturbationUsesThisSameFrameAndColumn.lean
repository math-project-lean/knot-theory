import KnotHolonomy.ProofExecution20261113.OriginalOneAffineTensorReadingIsTheVerySameEndColumn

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
open OriginalOneAffineTensorReadingIsTheVerySameEndColumn

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryPhysicalPerturbationUsesThisSameFrameAndColumn

universe u

theorem every_physical_perturbation_uses_this_same_frame_and_column :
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
        ∀ side : Bool,
          let R' := originalActualAdjointEndCoefficientLinear S.bundle side
          ∀ z : X, α z ∈ valid i → α z ∈ D →
            let p := Q₀ z
            ∀ σ : V ≃ₗᵢ[ℝ] V,
              (∀ δ : ASDAdjoint.Section S.bundle, obs i δ (α z) = σ (R' p (δ p))) →
              ∀ (j : Fin 4) (w : Model 4),
                w = t • ∑ k : Fin 4, (L (e j)).ofLp k • d (α z) (e k) →
                w = d (α z) (Pscale (e j)) ∧
                ∀ h : H,
                  read i h (α z) (fun _ => Pscale (e j)) = σ (R' p (h p ![w])) ∧
                  ∀ (m : Fin 4 → ℝ) (X₀ : Fin 4 → V),
                    R' p (h p ![w]) = ∑ k, m k • X₀ k →
                    read i h (α z) (fun _ => Pscale (e j)) = ∑ k, m k • σ (X₀ k) := by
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
  intro V X I C χ ctr valid e H read T obs i q₀ hq D d Pscale L t hscale α Q₀
    side R' z hz hzD p σ hσ j w hw
  obtain ⟨col, eval⟩ := one_affine_tensor_reading_is_the_very_same_end_column
    S i q₀ hq Pscale L t hscale z hz hzD j w hw
  refine ⟨col, ?_⟩
  intro h
  let δ : ASDAdjoint.Section E := fun q => h q ![w]
  have hr : read i h (α z) (fun _ => Pscale (e j)) = σ (R' p (h p ![w])) :=
    (eval h δ rfl).trans (hσ δ)
  refine ⟨hr, ?_⟩
  intro m X₀ hm
  rw [hr, hm, map_sum]
  exact Finset.sum_congr rfl (fun k _ => map_smul σ (m k) (X₀ k))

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
        ∀ side : Bool,
          let R' := originalActualAdjointEndCoefficientLinear S.bundle side
          ∀ z : X, α z ∈ valid i → α z ∈ D →
            let p := Q₀ z
            ∀ σ : V ≃ₗᵢ[ℝ] V,
              (∀ δ : ASDAdjoint.Section S.bundle, obs i δ (α z) = σ (R' p (δ p))) →
              ∀ (j : Fin 4) (w : Model 4),
                w = t • ∑ k : Fin 4, (L (e j)).ofLp k • d (α z) (e k) →
                w = d (α z) (Pscale (e j)) ∧
                ∀ h : H,
                  read i h (α z) (fun _ => Pscale (e j)) = σ (R' p (h p ![w])) ∧
                  ∀ (m : Fin 4 → ℝ) (X₀ : Fin 4 → V),
                    R' p (h p ![w]) = ∑ k, m k • X₀ k →
                    read i h (α z) (fun _ => Pscale (e j)) = ∑ k, m k • σ (X₀ k) := every_physical_perturbation_uses_this_same_frame_and_column.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryPhysicalPerturbationUsesThisSameFrameAndColumn
