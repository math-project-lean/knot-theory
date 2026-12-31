import KnotHolonomy.ProofExecution20261113.OriginalTheAlignedGaugeActionOnAnyActualPairIsABoundedLinearReadOfThePhysicalCurvature
import KnotHolonomy.ProofExecution20261113.OriginalTheVerySameAmbientGaugeActionCarriesTheNativeAtomIntoEverySelectedUnitaryFrame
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
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open OriginalUniformGaugeStabilityOfTheEquivariantTestOnActualBasedHolonomyTuples
set_option maxRecDepth 50000
set_option maxHeartbeats 141000000
set_option synthInstance.maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false
open private restrictedFrame from KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalTheAlignedGaugeActionOnAnyActualPairIsABoundedLinearReadOfThePhysicalCurvature OriginalTheVerySameAmbientGaugeActionCarriesTheNativeAtomIntoEverySelectedUnitaryFrame

namespace KnotHolonomy.ProofExecution20261113.OriginalPointwiseWeakGaugeReadingsFollowFromAtomDependentTailsOfTheSamePhysicalGaugeSequence

universe u

/-- Remove the translation only after the two sequences have been
compared. The index supplied here belongs to just one atom. -/
private theorem recover_original_indices (z : ℕ → Matrix2) (d : ℕ)
    (h : CauchySeq (fun n => z (d + n))) : CauchySeq z := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp h ε hε
  refine ⟨d + N, ?_⟩
  intro m hm n hn
  have hm' : N ≤ m - d := by omega
  have hn' : N ≤ n - d := by omega
  have em : d + (m - d) = m := by omega
  have en : d + (n - d) = n := by omega
  have hdist : dist (z (d + (m - d))) (z (d + (n - d))) < ε :=
    hN (m - d) hm' (n - d) hn'
  rw [em, en] at hdist
  exact hdist

/-- The ratio acts on the left. Taking its star reverses the two
factors on the right, so the very same unitary cancels there. -/
private theorem cancel_intermediate_gauge (P₁ Q : SU2) (D : Matrix2) :
    ((P₁ : Matrix2) * star (Q : Matrix2)) *
      ((Q : Matrix2) * D * star (Q : Matrix2)) *
      star ((P₁ : Matrix2) * star (Q : Matrix2)) =
      (P₁ : Matrix2) * D * star (P₁ : Matrix2) := by
  let U : Matrix2 := Q
  let V : Matrix2 := P₁
  have hinv : star U * U = 1 := Q.property.1.1
  have hleft : (V * star U) * U = V := by
    rw [mul_assoc, hinv, mul_one]
  have hright : star U * star (V * star U) = star V := by
    rw [star_mul, star_star, ← mul_assoc, hinv, one_mul]
  change (V * star U) * (U * D * star U) * star (V * star U) =
    V * D * star V
  calc
    (V * star U) * (U * D * star U) * star (V * star U) =
        ((V * star U) * U) * D * (star U * star (V * star U)) := by
      simp only [mul_assoc]
    _ = V * D * star V := by rw [hleft, hright]

/-- Neither unitary sequence is required to converge individually.
Completeness is used for the ratio and the observed matrices. -/
private theorem cauchy_after_ratio
    (P₁ Q : ℕ → SU2) (D : ℕ → Matrix2)
    (hr : CauchySeq (fun n => (P₁ n : Matrix2) * star (Q n : Matrix2)))
    (hz : CauchySeq (fun n => (Q n : Matrix2) * D n * star (Q n : Matrix2))) :
    CauchySeq (fun n => (P₁ n : Matrix2) * D n * star (P₁ n : Matrix2)) := by
  let r := fun n => (P₁ n : Matrix2) * star (Q n : Matrix2)
  let z := fun n => (Q n : Matrix2) * D n * star (Q n : Matrix2)
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hr
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hz
  have hpair : Tendsto (fun n => (r n, z n)) atTop (𝓝 (a, b)) :=
    ha.prodMk_nhds hb
  let F := fun p : Matrix2 × Matrix2 => p.1 * p.2 * star p.1
  have hF : Continuous F := by
    have h₁ : Continuous (Prod.fst : Matrix2 × Matrix2 → Matrix2) := continuous_fst
    have h₂ : Continuous (Prod.snd : Matrix2 × Matrix2 → Matrix2) := continuous_snd
    change Continuous (fun p : Matrix2 × Matrix2 => p.1 * p.2 * p.1ᴴ)
    exact (h₁.matrix_mul h₂).matrix_mul h₁.matrix_conjTranspose
  have hlim : Tendsto (fun n => F (r n, z n)) atTop (𝓝 (F (a, b))) :=
    (hF.tendsto (a, b)).comp hpair
  have heq : (fun n => (P₁ n : Matrix2) * D n * star (P₁ n : Matrix2)) =
      (fun n => F (r n, z n)) := by
    funext n
    exact (cancel_intermediate_gauge (P₁ n) (Q n) (D n)).symm
  rw [heq]
  exact hlim.cauchySeq

/-- Work at a single support point. The connection, form and gauge in
the atom theorem all use the same translated time variable. -/
private theorem supported_atom :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let E := S.bundle
    ∀ (q : NativeP S) (v : Fin 2 → TangentSpace (𝓡 4) q)
      (B : E.Fiber q ≃ₗᵢ[ℂ] SU2Model),
      let M := fun (Q : SU2) (Y : ASDClosedGraph.TwoForm E) =>
        (Q : Matrix2) * ASDAdjoint.modelMatrix
          (AdjointUnitaryConjugation.adjointConjugation E q B (Y q v)) * star (Q : Matrix2)
      let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
      ∀ (Z : ℕ → Atom S) (A : ℕ → ASDConfiguration.SmoothSU2Connection E)
        (T : ℕ → ℕ → ASDClosedGraph.TwoForm E)
        (P₀ : ℕ → SU2),
        (∀ n i, fixedPhysicalAtomRead S (Z i) (A n) (T n i)) →
        ∀ i, (
          let X := Z i
          let c := extChartAt (𝓡 4) X.baseChart
          let K := ↥(tsupport X.ζ)
          let loop := fun (p : K) j t => X.Q j (c p.val, t)
          let I₀ := Icc (0 : ℝ) 1
          let R := restrictedFrame E X.frameChart q
          ∃ (d : ℕ) (g : ℕ → P S → SU2) (f : ℕ → E.Fiber q ≃L[ℂ] E.Fiber q)
            (Q : ℕ → SU2) (C : ℕ → K → Fin X.arity → ℝ → Matrix2),
            (∀ n w, op (g n q) (R w) = R (f n w)) ∧
            (∀ n w, op (Q n) (B w) = B (f n w)) ∧
            CauchySeq (fun n => (P₀ (d + n) : Matrix2) * star (Q n : Matrix2)) ∧
            (∀ (n : ℕ) (p : K) (i : Fin X.arity) (t : ℝ), t ∈ I₀ →
              let q := loop p i t
              let v := realCurveTangent (𝓡 4) (loop p i) t
              ∀ χ : P S → ℝ, (∀ j, ASDConfiguration.SmoothSection E (cutColumn E X.frameChart χ j)) →
              χ =ᶠ[𝓝 q] (fun _ => 1) →
              HasDerivWithinAt (fun s => (g n (loop p i s) : Matrix2))
                ((g n q : Matrix2) * cutColumnMatrix E X.frameChart χ (A (d + n)) q v -
                  C n p i t * (g n q : Matrix2)) I₀ t) ∧
            (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ p i t, t ∈ I₀ →
              ‖C m p i t - C n p i t‖ < ε)) →
        CauchySeq (fun n => M (P₀ n) (T n i)) := by
  intro Knot disk ν omega S
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro E q v B M op Z A T P₀ hread i htail
  obtain ⟨d, g, f, Q, C, hg, hQ, hr, hderiv, hC⟩ := htail
  let X := Z i
  let A' := fun n => A (d + n)
  let T' := fun n => T (d + n) i
  let U := AdjointUnitaryConjugation.adjointConjugation E q B
  let D := fun n => U (T' n q v)
  have hread' (n : ℕ) : fixedPhysicalAtomRead S X (A' n) (T' n) :=
    hread (d + n) i
  have hD (n : ℕ) (w : E.Fiber q) :
      ASDAdjoint.AdjointFiber.toEnd SU2Model (D n) (B w) =
      B (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (T' n q v) w) := by
    have hval : ASDAdjoint.AdjointFiber.toEnd SU2Model (D n) =
        ASDAdjoint.conjugateInFrame E q B (T' n q v) :=
      congrFun (AdjointUnitaryConjugation.adjointConjugation_full_value E q B) (T' n q v)
    rw [hval]
    change B (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (T' n q v)
      (B.symm (B w))) = _
    rw [B.symm_apply_apply]
  let N := fun n => ASDAdjoint.modelMatrix (D n)
  have hlocal :
      CauchySeq (fun n => (Q n : Matrix2) * N n * star (Q n : Matrix2)) :=
    the_actual_atom_is_cauchy_for_every_chart_reading_of_the_same_pointwise_bundle_action
      S X A' T' g hread' C hderiv hC q v B f Q D hg hQ hD
  have htranslated : CauchySeq (fun n => M (P₀ (d + n)) (T' n)) :=
    cauchy_after_ratio (fun n => P₀ (d + n)) Q N hr hlocal
  exact recover_original_indices (fun n => M (P₀ n) (T n i)) d htranslated

/-- The observation implication must receive a uniformly bounded family
on the whole read space. Its values on the individual forms are then
identified using the pointwise inverse of the physical tensor read. -/
private theorem pass_to_observation :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let E := S.bundle
    ∀ (q : NativeP S) (v : Fin 2 → TangentSpace (𝓡 4) q)
      (B : E.Fiber q ≃ₗᵢ[ℂ] SU2Model),
      let M := fun (Q : SU2) (Y : ASDClosedGraph.TwoForm E) =>
        (Q : Matrix2) * ASDAdjoint.modelMatrix
          (AdjointUnitaryConjugation.adjointConjugation E q B (Y q v)) * star (Q : Matrix2)
      ∀ (T : ℕ → ℕ → ASDClosedGraph.TwoForm E)
        (Y W : ℕ → ASDClosedGraph.TwoForm E) (P₀ : ℕ → SU2),
        (∀ (J : ℕ → ActualReadVector →L[ℝ] Matrix2) (d : ℝ),
          0 ≤ d → (∀ n u, ‖J n u‖ ≤ d * ‖u‖) →
          (∀ i, CauchySeq (fun n => J n (readOriginalFullCurvature S (T n i) q))) →
          CauchySeq (fun n => J n (readOriginalFullCurvature S (W n) q)) →
          CauchySeq (fun n => J n (readOriginalFullCurvature S (Y n) q))) →
        (∀ i, CauchySeq (fun n => M (P₀ n) (T n i))) →
        CauchySeq (fun n => M (P₀ n) (W n)) →
        CauchySeq (fun n => M (P₀ n) (Y n)) := by
  intro Knot disk ν omega S
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro E q v B M T Y W P₀ hpass hT hW
  obtain ⟨L, d, hd, hbound, hvalue, _⟩ :=
    one_family_of_bounded_linear_observations_recovers_all_actual_unitary_matrix_entries_on_a_tangent_pair
      S q v B
  let J := fun n => L (P₀ n)
  have hJ (n : ℕ) (x : ActualReadVector) : ‖J n x‖ ≤ d * ‖x‖ :=
    hbound (P₀ n) x
  have heq (H : ℕ → ASDClosedGraph.TwoForm E) :
      (fun n => J n (readOriginalFullCurvature S (H n) q)) =
      (fun n => M (P₀ n) (H n)) := by
    funext n
    exact hvalue (P₀ n) (H n)
  have hJT (i : ℕ) :
      CauchySeq (fun n => J n (readOriginalFullCurvature S (T n i) q)) := by
    rw [heq (fun n => T n i)]
    exact hT i
  have hJW : CauchySeq (fun n => J n (readOriginalFullCurvature S (W n) q)) := by
    rw [heq W]
    exact hW
  have hJY := hpass J d hd hJ hJT hJW
  rw [heq Y] at hJY
  exact hJY

theorem each_atom_may_start_on_its_own_tail_when_passing_to_the_projected_curvature_in_one_unitary_frame :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let E := S.bundle
    ∀ (q : NativeP S) (v : Fin 2 → TangentSpace (𝓡 4) q)
      (B : E.Fiber q ≃ₗᵢ[ℂ] SU2Model),
      let M := fun (Q : SU2) (Y : ASDClosedGraph.TwoForm E) =>
        (Q : Matrix2) * ASDAdjoint.modelMatrix
          (AdjointUnitaryConjugation.adjointConjugation E q B (Y q v)) * star (Q : Matrix2)
      let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
      ∀ (Z : ℕ → Atom S) (A : ℕ → ASDConfiguration.SmoothSU2Connection E)
        (T : ℕ → ℕ → ASDClosedGraph.TwoForm E) (Y W : ℕ → ASDClosedGraph.TwoForm E)
        (P₀ : ℕ → SU2),
        (∀ n i, fixedPhysicalAtomRead S (Z i) (A n) (T n i)) →
        (∀ n i p, p ∉ tsupport (Z i).ζ → T n i p = 0) →
        (∀ (J : ℕ → ActualReadVector →L[ℝ] Matrix2) (d : ℝ),
          0 ≤ d → (∀ n u, ‖J n u‖ ≤ d * ‖u‖) →
          (∀ i, CauchySeq (fun n => J n (readOriginalFullCurvature S (T n i) q))) →
          CauchySeq (fun n => J n (readOriginalFullCurvature S (W n) q)) →
          CauchySeq (fun n => J n (readOriginalFullCurvature S (Y n) q))) →
        (∀ i, q ∈ tsupport (Z i).ζ →
          let X := Z i
          let c := extChartAt (𝓡 4) X.baseChart
          let K := ↥(tsupport X.ζ)
          let loop := fun (p : K) j t => X.Q j (c p.val, t)
          let I₀ := Icc (0 : ℝ) 1
          let R := restrictedFrame E X.frameChart q
          ∃ (d : ℕ) (g : ℕ → P S → SU2) (f : ℕ → E.Fiber q ≃L[ℂ] E.Fiber q)
            (Q : ℕ → SU2) (C : ℕ → K → Fin X.arity → ℝ → Matrix2),
            (∀ n w, op (g n q) (R w) = R (f n w)) ∧
            (∀ n w, op (Q n) (B w) = B (f n w)) ∧
            CauchySeq (fun n => (P₀ (d + n) : Matrix2) * star (Q n : Matrix2)) ∧
            (∀ (n : ℕ) (p : K) (i : Fin X.arity) (t : ℝ), t ∈ I₀ →
              let q := loop p i t
              let v := realCurveTangent (𝓡 4) (loop p i) t
              ∀ χ : P S → ℝ, (∀ j, ASDConfiguration.SmoothSection E (cutColumn E X.frameChart χ j)) →
              χ =ᶠ[𝓝 q] (fun _ => 1) →
              HasDerivWithinAt (fun s => (g n (loop p i s) : Matrix2))
                ((g n q : Matrix2) * cutColumnMatrix E X.frameChart χ (A (d + n)) q v -
                  C n p i t * (g n q : Matrix2)) I₀ t) ∧
            (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ p i t, t ∈ I₀ →
              ‖C m p i t - C n p i t‖ < ε)) →
        CauchySeq (fun n => M (P₀ n) (W n)) →
        CauchySeq (fun n => M (P₀ n) (Y n)) := by
  intro Knot disk ν omega S
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro E q v B M op Z A T Y W P₀ hread hoff hpass htails hW
  refine pass_to_observation S q v B T Y W P₀ hpass ?_ hW
  intro i
  by_cases hi : q ∈ tsupport (Z i).ζ
  · exact supported_atom S q v B Z A T P₀ hread i (htails i hi)
  have hzero : ASDAdjoint.modelMatrix 0 = 0 := by
    let R := ASDAdjoint.AdjointFiber.endInclusion SU2Model
    funext j k
    exact congrArg (fun A : ASDAdjoint.EndModel =>
      A (EuclideanSpace.basisFun (Fin 2) ℂ k) j) (map_zero R)
  have heq : (fun n => M (P₀ n) (T n i)) = (fun _ : ℕ => (0 : Matrix2)) := by
    funext n
    let U := AdjointUnitaryConjugation.adjointConjugation E q B
    have ht : T n i q v = 0 := by
      rw [hoff n i q hi]
      rfl
    change (P₀ n : Matrix2) * ASDAdjoint.modelMatrix (U (T n i q v)) *
      star (P₀ n : Matrix2) = 0
    rw [ht, map_zero, hzero, mul_zero, zero_mul]
  rw [heq]
  exact cauchySeq_const (0 : Matrix2)

end KnotHolonomy.ProofExecution20261113.OriginalPointwiseWeakGaugeReadingsFollowFromAtomDependentTailsOfTheSamePhysicalGaugeSequence
