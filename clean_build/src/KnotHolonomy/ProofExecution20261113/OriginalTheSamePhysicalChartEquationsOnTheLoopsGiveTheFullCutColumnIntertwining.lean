import KnotHolonomy.ProofExecution20261113.OriginalTheSameChangingUnitaryFrameTransfersTheGaugeEquationWithVanishingCoreErrors
import KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open B2853NativeDeterminantFrame B2853ActualPhysicalSelfDualAtom
open scoped _root_.Topology ContDiff Manifold Bundle BigOperators NNReal ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open private restrictedFrame from KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.GaugeGeometry
open OriginalTheSameChangingUnitaryFrameTransfersTheGaugeEquationWithVanishingCoreErrors
set_option synthInstance.maxHeartbeats 1500000
set_option maxRecDepth 50000
set_option maxHeartbeats 28000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false
def KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalChartEquationsOnTheLoopsGiveTheFullCutColumnIntertwining.SameAtomChartEquations.{u}
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (X : Atom S) (A₀ : ℕ → ASDConfiguration.SmoothSU2Connection S.bundle)
    (f : ℕ → ∀ q : P S, S.bundle.Fiber q ≃L[ℂ] S.bundle.Fiber q) : Prop :=
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let E := S.bundle
    let R := restrictedFrame E X.frameChart
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let I₀ := Icc (0 : ℝ) 1
    let Y := ↥(tsupport X.ζ) × Fin X.arity × ↥I₀
    let τ := fun y : Y => y.2.2.val
    let c := extChartAt (𝓡 4) X.baseChart
    let γ := fun (y : Y) s => X.Q y.2.1 (c y.1.val, s)
    ∃ (F : ∀ (y : Y) (s : ℝ), E.Fiber (γ y s) ≃ₗᵢ[ℂ] SU2Model)
      (dD : Y → Matrix2) (Q : ℕ → Y → ℝ → Matrix2)
      (A B L : ℕ → Y → Matrix2),
      let D := fun y s => op.symm (((F y s).symm.trans (R (γ y s))).toContinuousLinearEquiv.toContinuousLinearMap)
      (∀ y, HasDerivWithinAt (D y) (dD y) I₀ (τ y)) ∧
      (∀ n y, ∀ᶠ s in 𝓝[I₀] (τ y), ∀ w, op (Q n y s) (F y s w) = F y s (f n (γ y s) w)) ∧
      (∀ n y, HasDerivWithinAt (Q n y)
        (Q n y (τ y) * A n y - B n y * Q n y (τ y)) I₀ (τ y)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ y,
        ‖B m y - B n y‖ < ε) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ y,
        ‖L n y - (D y (τ y) * A n y - dD y) * star (D y (τ y))‖ < ε) ∧
      ∀ n y,
        let q := γ y (τ y)
        let v := realCurveTangent (𝓡 4) (γ y) (τ y)
        ∀ χ : P S → ℝ, (∀ j, ASDConfiguration.SmoothSection E (cutColumn E X.frameChart χ j)) →
          χ =ᶠ[𝓝 q] (fun _ => 1) → cutColumnMatrix E X.frameChart χ (A₀ n) q v = L n y

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalChartEquationsOnTheLoopsGiveTheFullCutColumnIntertwining

universe u

theorem each_actual_chart_equation_on_the_original_atom_transfers_to_all_its_normalized_cut_column_equations :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (X : Atom S) (A : ℕ → ASDConfiguration.SmoothSU2Connection S.bundle)
    (f : ℕ → ∀ q : P S, S.bundle.Fiber q ≃L[ℂ] S.bundle.Fiber q)
    (g : ℕ → P S → SU2),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let E := S.bundle
    let R := restrictedFrame E X.frameChart
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let c := extChartAt (𝓡 4) X.baseChart
    let Y := ↥(tsupport X.ζ)
    let loop := fun (p : Y) i t => X.Q i (c p.val, t)
    let I₀ := Icc (0 : ℝ) 1
    SameAtomChartEquations S X A f →
    (∀ (q : P S) (B : E.Fiber q ≃ₗᵢ[ℂ] SU2Model),
        let D := op.symm ((B.symm.trans (R q)).toContinuousLinearEquiv.toContinuousLinearMap)
        D * star D = 1 ∧ star D * D = 1 ∧
        (∃! Q : ℕ → SU2, ∀ n w, op (Q n) (B w) = B (f n q w)) ∧
        ∀ (n : ℕ) (M : Matrix2), (∀ w, op M (B w) = B (f n q w)) →
          M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
          (g n q : Matrix2) = D * M * star D) →
    ∃ C : ℕ → Y → Fin X.arity → ℝ → Matrix2,
    (∀ (n : ℕ) (p : Y) (i : Fin X.arity) (t : ℝ), t ∈ I₀ →
      let q := loop p i t
      let v := realCurveTangent (𝓡 4) (loop p i) t
      ∀ χ : P S → ℝ, (∀ j, ASDConfiguration.SmoothSection E (cutColumn E X.frameChart χ j)) →
      χ =ᶠ[𝓝 q] (fun _ => 1) →
      HasDerivWithinAt (fun s => (g n (loop p i s) : Matrix2))
        ((g n q : Matrix2) * cutColumnMatrix E X.frameChart χ (A n) q v -
          C n p i t * (g n q : Matrix2)) I₀ t) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ p i t, t ∈ I₀ →
      ‖C m p i t - C n p i t‖ < ε) := by
  classical
  intro Knot disk ν omega S X A f g E R op c Y loop I₀ hchart hframe
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let Z := Y × Fin X.arity × ↥I₀
  let τ := fun z : Z => z.2.2.val
  let γ := fun z : Z => loop z.1 z.2.1
  let G := fun (n : ℕ) (z : Z) (s : ℝ) => g n (γ z s)
  have hτ : ∀ z : Z, τ z ∈ I₀ := fun z => z.2.2.property
  unfold SameAtomChartEquations at hchart
  obtain ⟨F, dD, Q, A', B, L, hdata⟩ := hchart
  let D := fun (z : Z) (s : ℝ) =>
    op.symm (((F z s).symm.trans (R (γ z s))).toContinuousLinearEquiv.toContinuousLinearMap)
  obtain ⟨hD, hact, hQ, hB, hL, hcut⟩ := hdata
  -- The frame is evaluated on the original curve at s. The index z
  -- also records the time at which the derivative will be taken.
  have hunit (z : Z) : ∀ᶠ s in 𝓝[I₀] (τ z),
      D z s * star (D z s) = 1 ∧ star (D z s) * D z s = 1 := by
    apply Filter.Eventually.of_forall
    intro s
    have h := hframe (γ z s) (F z s)
    exact ⟨h.1, h.2.1⟩
  have hconj (n : ℕ) (z : Z) : ∀ᶠ s in 𝓝[I₀] (τ z),
      (G n z s : Matrix2) = D z s * Q n z s * star (D z s) := by
    filter_upwards [hact n z] with s hs
    have h := hframe (γ z s) (F z s)
    exact (h.2.2.2 n (Q n z s) hs).2
  obtain ⟨C₀, hder, hcauchy⟩ :=
    one_uniformly_cauchy_family_of_corrected_coefficients_transfers_the_actual_intertwining_equations
      Z τ G D dD Q A' B L hτ hD hunit hconj hQ hB hL
  -- The extension is only used as a coefficient value at the base
  -- time, so neither a derivative nor continuity across the ends is needed.
  let C := fun (n : ℕ) (p : Y) (i : Fin X.arity) (t : ℝ) =>
    if ht : t ∈ I₀ then C₀ n (p, i, ⟨t, ht⟩) else 0
  have hC (n : ℕ) (p : Y) (i : Fin X.arity) (t : ℝ) (ht : t ∈ I₀) :
      C n p i t = C₀ n (p, i, ⟨t, ht⟩) := by
    unfold C
    rw [dite_eq_left ht]
  refine ⟨C, ?_, ?_⟩
  · intro n p i t ht q v χ hχ hone
    let z : Z := (p, i, ⟨t, ht⟩)
    have hvalue : cutColumnMatrix E X.frameChart χ (A n) q v = L n z :=
      hcut n z χ hχ hone
    rw [hvalue, hC n p i t ht]
    exact hder n z
  · intro ε hε
    obtain ⟨N, hN⟩ := hcauchy ε hε
    refine ⟨N, ?_⟩
    intro m hm n hn p i t ht
    rw [hC m p i t ht, hC n p i t ht]
    exact hN m hm n hn (p, i, ⟨t, ht⟩)

end KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalChartEquationsOnTheLoopsGiveTheFullCutColumnIntertwining
