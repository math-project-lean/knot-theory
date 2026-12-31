import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateCommonCoulombWeakPotential
import KnotHolonomy.ProofExecution20261113.FourCoordinateWeakSobolevGraph

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

local instance b379ExponentSix : Fact (1 ≤ (6 : ENNReal)) := ⟨by norm_num⟩


namespace KnotHolonomy.ProofExecution20261113.FourCoordinateCoulombIntoWeakSobolevGraph

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open KnotHolonomy.ProofExecution20261113
open MeasureTheory Set Filter
open scoped _root_.Topology MeasureTheory ContDiff ENNReal NNReal BigOperators Matrix


private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B379:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_8d6e81a60fb2_B379_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B379" then
    IO.FS.withFile "B379_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev ValueSpace (r : ENNReal) :=
  Fin 4 → Lp ℝ r (volume : Measure E4)

private abbrev GradientSpace (p : ENNReal) :=
  Fin 4 → Fin 4 → Lp ℝ p (volume : Measure E4)

private theorem lift_to_original_graph
    (p p' r r' : ENNReal)
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ r)] [Fact (1 ≤ r')]
    [ENNReal.HolderConjugate p p'] [ENNReal.HolderConjugate r r']
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (potential : F →L[ℝ] ValueSpace r) (gradient : F →L[ℝ] GradientSpace p)
    (hPair : ∀ g : F, WithLp.toLp 1 (potential g, gradient g) ∈
      FourCoordinateWeakSobolevGraph.originalFourCoordinateWeakSobolevGraph p p' r r') :
    ∃ T : F →L[ℝ] FourCoordinateWeakSobolevGraph.originalFourCoordinateWeakSobolevGraph p p' r r',
      (∀ g : F, (T g).1 = WithLp.toLp 1 (potential g, gradient g)) ∧
      ‖T‖ ≤ ‖potential‖ + ‖gradient‖ := by
  let ambient : F →L[ℝ] WithLp 1 (ValueSpace r × GradientSpace p) :=
    (WithLp.prodContinuousLinearEquiv 1 ℝ (ValueSpace r) (GradientSpace p)).symm.toContinuousLinearMap.comp
      (potential.prod gradient)
  let X := FourCoordinateWeakSobolevGraph.originalFourCoordinateWeakSobolevGraph p p' r r'
  let T : F →L[ℝ] X := ambient.codRestrict X fun g => hPair g
  have hNorm :=
    (FourCoordinateWeakSobolevGraph.originalFourCoordinateWeakSobolevGraph_closed_complete_unique
      p p' r r').2.2.1
  refine ⟨T, fun _ => rfl, T.opNorm_le_bound (add_nonneg (norm_nonneg _) (norm_nonneg _)) ?_⟩
  intro g
  calc
    ‖T g‖ = ‖potential g‖ + ‖gradient g‖ := hNorm (T g)
    _ ≤ ‖potential‖ * ‖g‖ + ‖gradient‖ * ‖g‖ :=
      add_le_add (potential.le_opNorm g) (gradient.le_opNorm g)
    _ = (‖potential‖ + ‖gradient‖) * ‖g‖ := (add_mul _ _ _).symm

run_cmd recordBoundary "ORIGINAL_GRAPH_CONTINUOUS_LINEAR_PAIR_AND_SUM_NORM_END"

theorem original_common_coulomb_into_weak_sobolev_graph :
    let μ : Measure E4 := volume;
      let S0 := fun (ξ : Fin 4 → ℝ) =>
        (!![-ξ 0, -ξ 1, -ξ 2, -ξ 3;
           -ξ 1,  ξ 0, -ξ 3,  ξ 2;
           -ξ 2,  ξ 3,  ξ 0, -ξ 1;
           -ξ 3, -ξ 2,  ξ 1,  ξ 0] : Matrix (Fin 4) (Fin 4) ℝ);
      let A := fun k : Fin 4 => S0 (Pi.single k (1 : ℝ));
      let Φ := fun x : E4 => -(1 / (4 * Real.pi ^ 2)) * (‖x‖ ^ 2)⁻¹;
      let D := fun (w : E4 → ℝ) (l : Fin 4) (x : E4) => fderiv ℝ w x (basis l);
      let U := fun (g : Fin 4 → E4 → ℝ) (a : Fin 4) (x : E4) =>
        ∫ y : E4, Φ y * g a (x - y) ∂μ;
      let Q := fun (g : Fin 4 → E4 → ℝ) (i : Fin 4) (x : E4) =>
        ∑ k : Fin 4, ∑ a : Fin 4, A k a i * D (U g a) k x;
      let V₂ := Fin 4 → Lp ℝ 2 μ;
      let V₃ := Fin 4 → Lp ℝ 3 μ;
      let V₄ := Fin 4 → Lp ℝ 4 μ;
      let V₁₂ := Fin 4 → Lp ℝ 12 μ;
      let V₆ := Fin 4 → Lp ℝ 6 μ;
      let J₂ := Fin 4 → Fin 4 → Lp ℝ 2 μ;
      let J₃ := Fin 4 → Fin 4 → Lp ℝ 3 μ;
      let J₆ := Fin 4 → Fin 4 → Lp ℝ 6 μ;
      let C0 := ((36 / (2 * Real.pi ^ 2)) * (32 : ℝ)) * (2 * μ.real (Metric.ball (0 : E4) 1));
      let bound := fun p : ℝ =>
        let q := p / (p - 1);
        let K := q * (2 * (689 + 4 * C0) / (q - 1) + 4 / (2 - q));
        ((ENNReal.ofReal (K ^ (p / q))) ^ (1 / p)).toReal;
      ∀ (p₂' p₃' r₄' r₁₂' : ENNReal)
        [Fact (1 ≤ (3 : ENNReal))] [Fact (1 ≤ (4 : ENNReal))] [Fact (1 ≤ (12 : ENNReal))]
        [Fact (1 ≤ p₂')] [Fact (1 ≤ p₃')] [Fact (1 ≤ r₄')] [Fact (1 ≤ r₁₂')]
        [ENNReal.HolderConjugate 2 p₂'] [ENNReal.HolderConjugate 3 p₃']
        [ENNReal.HolderConjugate 4 r₄'] [ENNReal.HolderConjugate 12 r₁₂'],
        let X₂ := FourCoordinateWeakSobolevGraph.originalFourCoordinateWeakSobolevGraph 2 p₂' 4 r₄';
        let X₃ := FourCoordinateWeakSobolevGraph.originalFourCoordinateWeakSobolevGraph 3 p₃' 12 r₁₂';
        ∃ (C₂ C₃ : NNReal) (Q₂ : V₂ →L[ℝ] V₄) (Q₃ : V₃ →L[ℝ] V₁₂)
        (G₂ : V₂ →L[ℝ] J₂) (G₃ : V₃ →L[ℝ] J₃) (G₆ : V₆ →L[ℝ] J₆),
        0 < C₂ ∧ 0 < C₃ ∧ ‖Q₂‖ ≤ 4 * (C₂ : ℝ) ∧ ‖Q₃‖ ≤ 4 * (C₃ : ℝ) ∧
        ‖G₂‖ ≤ 16 ∧ ‖G₃‖ ≤ 16 * bound 3 ∧ ‖G₆‖ ≤ 16 * bound 6 ∧
        (∀ g : Fin 4 → E4 → ℝ,
          (∀ a : Fin 4, ContDiff ℝ ∞ (g a)) → (∀ a : Fin 4, HasCompactSupport (g a)) →
          (∀ (h₂ : ∀ a : Fin 4, MemLp (g a) 2 μ) (i : Fin 4),
            (fun x : E4 => Q₂ (fun a => (h₂ a).toLp (g a)) i x) =ᵐ[μ] Q g i) ∧
          (∀ (h₃ : ∀ a : Fin 4, MemLp (g a) 3 μ) (i : Fin 4),
            (fun x : E4 => Q₃ (fun a => (h₃ a).toLp (g a)) i x) =ᵐ[μ] Q g i)) ∧
        (∀ g : Fin 4 → E4 → ℝ,
          (∀ a : Fin 4, ContDiff ℝ ∞ (g a)) → (∀ a : Fin 4, HasCompactSupport (g a)) →
          ∀ (h : ∀ a : Fin 4, MemLp (g a) 2 μ) (j i : Fin 4),
            (fun x : E4 => G₂ (fun a => (h a).toLp (g a)) j i x) =ᵐ[μ] D (Q g i) j) ∧
        (∀ g : Fin 4 → E4 → ℝ,
          (∀ a : Fin 4, ContDiff ℝ ∞ (g a)) → (∀ a : Fin 4, HasCompactSupport (g a)) →
          ∀ (h : ∀ a : Fin 4, MemLp (g a) 3 μ) (j i : Fin 4),
            (fun x : E4 => G₃ (fun a => (h a).toLp (g a)) j i x) =ᵐ[μ] D (Q g i) j) ∧
        (∀ g : Fin 4 → E4 → ℝ,
          (∀ a : Fin 4, ContDiff ℝ ∞ (g a)) → (∀ a : Fin 4, HasCompactSupport (g a)) →
          ∀ (h : ∀ a : Fin 4, MemLp (g a) 6 μ) (j i : Fin 4),
            (fun x : E4 => G₆ (fun a => (h a).toLp (g a)) j i x) =ᵐ[μ] D (Q g i) j) ∧
        (∀ g : V₂,
          (∀ (i j : Fin 4) (φ : E4 → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
            Integrable (fun x : E4 => G₂ g j i x * φ x) μ ∧
            Integrable (fun x : E4 => Q₂ g i x * D φ j x) μ ∧
            (∫ x : E4, G₂ g j i x * φ x ∂μ) = -(∫ x : E4, Q₂ g i x * D φ j x ∂μ)) ∧
          (∀ a : Fin 4, (fun x : E4 => ∑ j : Fin 4, ∑ i : Fin 4, A j a i * G₂ g j i x)
            =ᵐ[μ] fun x : E4 => g a x)) ∧
        (∀ g : V₃,
          (∀ (i j : Fin 4) (φ : E4 → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
            Integrable (fun x : E4 => G₃ g j i x * φ x) μ ∧
            Integrable (fun x : E4 => Q₃ g i x * D φ j x) μ ∧
            (∫ x : E4, G₃ g j i x * φ x ∂μ) = -(∫ x : E4, Q₃ g i x * D φ j x ∂μ)) ∧
          (∀ a : Fin 4, (fun x : E4 => ∑ j : Fin 4, ∑ i : Fin 4, A j a i * G₃ g j i x)
            =ᵐ[μ] fun x : E4 => g a x)) ∧
        (∀ g : Fin 4 → E4 → ℝ,
          ∀ (h₂ : ∀ a : Fin 4, MemLp (g a) 2 μ) (hp : ∀ a : Fin 4, MemLp (g a) 3 μ) (j i : Fin 4),
            (fun x : E4 => G₂ (fun a => (h₂ a).toLp (g a)) j i x) =ᵐ[μ]
              fun x : E4 => G₃ (fun a => (hp a).toLp (g a)) j i x) ∧
        (∀ g : Fin 4 → E4 → ℝ,
          ∀ (h₂ : ∀ a : Fin 4, MemLp (g a) 2 μ) (hp : ∀ a : Fin 4, MemLp (g a) 6 μ) (j i : Fin 4),
            (fun x : E4 => G₂ (fun a => (h₂ a).toLp (g a)) j i x) =ᵐ[μ]
              fun x : E4 => G₆ (fun a => (hp a).toLp (g a)) j i x) ∧
        (∀ (K : Set E4), IsCompact K → ∀ g : Fin 4 → E4 → ℝ,
          (∀ a : Fin 4, g a =ᵐ[μ.restrict Kᶜ] (0 : E4 → ℝ)) →
          ∀ (h₂ : ∀ a : Fin 4, MemLp (g a) 2 μ) (h₃ : ∀ a : Fin 4, MemLp (g a) 3 μ) (i : Fin 4),
            (fun x : E4 => Q₂ (fun a => (h₂ a).toLp (g a)) i x) =ᵐ[μ]
              fun x : E4 => Q₃ (fun a => (h₃ a).toLp (g a)) i x) ∧
        ∃ (T₂ : V₂ →L[ℝ] X₂) (T₃ : V₃ →L[ℝ] X₃),
          (∀ g : V₂, (T₂ g).1 = WithLp.toLp 1 (Q₂ g, G₂ g)) ∧
          (∀ g : V₃, (T₃ g).1 = WithLp.toLp 1 (Q₃ g, G₃ g)) ∧
          ‖T₂‖ ≤ ‖Q₂‖ + ‖G₂‖ ∧ ‖T₃‖ ≤ ‖Q₃‖ + ‖G₃‖ := by
  intro μ S0 A Φ D U Q V₂ V₃ V₄ V₁₂ V₆ J₂ J₃ J₆ C0 bound p₂' p₃' r₄' r₁₂'
    h3 h4 h12 hp₂' hp₃' hr₄' hr₁₂' hpp₂ hpp₃ hrr₄ hrr₁₂ X₂ X₃
  obtain ⟨C₂, C₃, Q₂, Q₃, G₂, G₃, G₆, hC₂, hC₃, hQ₂, hQ₃, hG₂, hG₃, hG₆,
      hCoreQ, hCoreG₂, hCoreG₃, hCoreG₆, hWeak₂, hWeak₃, hCommonG₂₃, hCommonG₂₆, hCommonQ⟩ :=
    FourCoordinateCommonCoulombWeakPotential.original_common_coulomb_weak_right_inverse
  have hPair₂ (g : V₂) : WithLp.toLp 1 (Q₂ g, G₂ g) ∈ X₂ :=
    (FourCoordinateWeakSobolevGraph.originalFourCoordinateWeakSobolevGraph_value
      2 p₂' 4 r₄' (WithLp.toLp 1 (Q₂ g, G₂ g))).2 (hWeak₂ g).1
  have hPair₃ (g : V₃) : WithLp.toLp 1 (Q₃ g, G₃ g) ∈ X₃ :=
    (FourCoordinateWeakSobolevGraph.originalFourCoordinateWeakSobolevGraph_value
      3 p₃' 12 r₁₂' (WithLp.toLp 1 (Q₃ g, G₃ g))).2 (hWeak₃ g).1
  obtain ⟨T₂, hValue₂, hBound₂⟩ := lift_to_original_graph 2 p₂' 4 r₄' Q₂ G₂ hPair₂
  obtain ⟨T₃, hValue₃, hBound₃⟩ := lift_to_original_graph 3 p₃' 12 r₁₂' Q₃ G₃ hPair₃
  exact ⟨C₂, C₃, Q₂, Q₃, G₂, G₃, G₆, hC₂, hC₃, hQ₂, hQ₃, hG₂, hG₃, hG₆,
    hCoreQ, hCoreG₂, hCoreG₃, hCoreG₆, hWeak₂, hWeak₃, hCommonG₂₃, hCommonG₂₆, hCommonQ,
    T₂, T₃, hValue₂, hValue₃, hBound₂, hBound₃⟩

run_cmd recordBoundary "EXACT_SHARED_COULOMB_WITNESSES_AND_BOTH_GRAPH_MAPS_END"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateCoulombIntoWeakSobolevGraph

set_option linter.ambiguousOpen false
