import KnotHolonomy.ProofExecution20261113.OriginalUniformHolderBoundsForTheTrueSmoothReadOfAFiniteTupleWithAnExactSupportCutoff
import KnotHolonomy.ProofExecution20261113.OriginalTheActualBasedInteriorAtomConvergesInTheSameAlignedDeterminantFrame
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
open OriginalUniformHolderBoundsForTheTrueSmoothReadOfAFiniteTupleWithAnExactSupportCutoff
open private read_weight_in_frame from KnotHolonomy.ProofExecution20261113.OriginalTheActualBasedInteriorAtomConvergesInTheSameAlignedDeterminantFrame
set_option maxHeartbeats 166000000
set_option maxRecDepth 55000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualSelfDualAtomHasTheDerivativeOfItsSmoothAmbientReadWithTheSameGaugeAndCutoff

universe u

private theorem adjoint_matrix_reading :
    ∃ R : ASDAdjoint.AdjointModel →L[ℝ] Matrix2,
      ∀ z, R z = ASDAdjoint.modelMatrix z := by
  let inclusion := ASDAdjoint.AdjointFiber.endInclusion SU2Model
  let entry := fun (i j : Fin 2) (A : ASDAdjoint.EndModel) =>
    A (EuclideanSpace.basisFun (Fin 2) ℂ j) i
  let R : ASDAdjoint.AdjointModel →ₗ[ℝ] Matrix2 :=
    { toFun := ASDAdjoint.modelMatrix
      map_add' := by
        intro x y
        funext i j
        exact congrArg (entry i j) (map_add inclusion x y)
      map_smul' := by
        intro r x
        funext i j
        exact congrArg (entry i j) (map_smul inclusion r x) }
  exact ⟨R.toContinuousLinearMap, fun _ => rfl⟩

/-- Smoothness of the uncut reading in both parameter and tuple. -/
private theorem smooth_parameter_read
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {m : ℕ} {Ω : Set (Model 4)}
    (A : (Fin m → Matrix2) → Matrix2)
    (a : Model 4 → ℝ) (J : Model 4 → Matrix2 →L[ℝ] G)
    (hA : ContDiff ℝ ∞ A) (ha : ContDiffOn ℝ ∞ a Ω)
    (hJ : ContDiffOn ℝ ∞ J Ω) :
    ContDiffOn ℝ ∞
      (fun z : Model 4 × (Fin m → Matrix2) => J z.1 (a z.1 • A z.2))
      (Ω ×ˢ Set.univ) := by
  let D : Set (Model 4 × (Fin m → Matrix2)) := Ω ×ˢ Set.univ
  have hfst : ContDiffOn ℝ ∞ (Prod.fst : Model 4 × (Fin m → Matrix2) → Model 4) D :=
    contDiff_fst.contDiffOn
  have hmap : MapsTo Prod.fst D Ω := by
    intro z hz
    exact hz.1
  have hcoeff : ContDiffOn ℝ ∞ (fun z => a z.1) D :=
    ha.comp hfst hmap
  have hreader : ContDiffOn ℝ ∞ (fun z => J z.1) D :=
    hJ.comp hfst hmap
  have hvalue : ContDiffOn ℝ ∞ (fun z => A z.2) D :=
    (hA.comp contDiff_snd).contDiffOn
  have hweighted : ContDiffOn ℝ ∞ (fun z => a z.1 • A z.2) D :=
    hcoeff.smul hvalue
  exact hreader.clm_apply hweighted

variable {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}

/-- At one point use the constant extension of the selected gauge. -/
private theorem read_at_point
    (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S)
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (R : ASDAdjoint.AdjointModel →L[ℝ] Matrix2)
    (hR : ∀ z, R z = ASDAdjoint.modelMatrix z)
    (H : P S → Fin X.arity → SU2)
    (g : SU2) (J : Matrix2 →L[ℝ] G) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let U := fun q => normalizedActualAdjointFrame S.bundle X.frameChart q
    let T := localBodyAtom S X.ζ X.η (fun q => (U q).symm (X.Φ (H q)))
    ∀ (q : P S) (v : Fin 2 → TangentSpace (𝓡 4) q),
      J ((g : Matrix2) * ASDAdjoint.modelMatrix (U q (T q v)) * (g⁻¹ : SU2)) =
      X.ζ q • J (X.η q v • ASDAdjoint.modelMatrix
        (X.Φambient (fun i => ((g * H q i * g⁻¹ : SU2) : Matrix2)))) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro U T q v
  let z : Fin X.arity → SU2 := fun i => g * H q i * g⁻¹
  have hstable :
      ASDAdjoint.modelMatrix (X.Φambient (fun i => (z i : Matrix2))) =
        ASDAdjoint.modelMatrix (X.Φ z) :=
    congrArg ASDAdjoint.modelMatrix (X.stableΦ z)
  have hequiv :
      ASDAdjoint.modelMatrix (X.Φ z) =
        (g : Matrix2) * ASDAdjoint.modelMatrix (X.Φ (H q)) * (g⁻¹ : SU2) :=
    X.equivariantΦ g (H q)
  have hw :
      (g : Matrix2) * ASDAdjoint.modelMatrix (U q (T q v)) * (g⁻¹ : SU2) =
        (X.ζ q * X.η q v) •
          ((g : Matrix2) * ASDAdjoint.modelMatrix (X.Φ (H q)) * (g⁻¹ : SU2)) :=
    read_weight_in_frame S X R hR H (fun _ => g) q v
  have hmatrix :
      (g : Matrix2) * ASDAdjoint.modelMatrix (U q (T q v)) * (g⁻¹ : SU2) =
        X.ζ q • (X.η q v •
          ASDAdjoint.modelMatrix (X.Φambient (fun i => (z i : Matrix2)))) := by
    rw [hw, hstable, hequiv, smul_smul]
  exact (congrArg J hmatrix).trans (map_smul J (X.ζ q) _)

/-- At zero weight no convergence of the tuple is needed. -/
private theorem weighted_tuple_limit
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {m : ℕ} (A : (Fin m → Matrix2) → Matrix2) (hA : Continuous A)
    (w a : ℝ) (J : Matrix2 →L[ℝ] G)
    (Z : ℕ → Fin m → Matrix2) (z : Fin m → Matrix2)
    (hZ : w ≠ 0 → ∀ i, Tendsto (fun n => Z n i) atTop (𝓝 (z i))) :
    Tendsto (fun n => w • J (a • A (Z n))) atTop (𝓝 (w • J (a • A z))) := by
  by_cases hw : w = 0
  · simp only [hw, zero_smul]
    exact tendsto_const_nhds
  · have ht : Tendsto Z atTop (𝓝 z) :=
      tendsto_pi_nhds.mpr (hZ hw)
    have htA : Tendsto (fun n => A (Z n)) atTop (𝓝 (A z)) :=
      (hA.tendsto z).comp ht
    have hta : Tendsto (fun n => a • A (Z n)) atTop (𝓝 (a • A z)) :=
      tendsto_const_nhds.smul htA
    have htJ : Tendsto (fun n => J (a • A (Z n))) atTop (𝓝 (J (a • A z))) :=
      (J.continuous.tendsto _).comp hta
    exact tendsto_const_nhds.smul htJ

theorem the_corrected_holonomy_limits_control_the_true_atom_in_the_original_determinant_frame_including_zero_cutoff :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (X : Atom S) {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G],
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let U := fun q => normalizedActualAdjointFrame S.bundle X.frameChart q
    ∀ (Ω K : Set (Model 4)), IsOpen Ω → IsCompact K → Convex ℝ K → K ⊆ Ω →
    ∀ (q : Model 4 → P S) (v : ∀ x, Fin 2 → TangentSpace (𝓡 4) (q x))
      (J : Model 4 → Matrix2 →L[ℝ] G),
      ContDiffOn ℝ ∞ (fun x => X.ζ (q x)) Ω →
      ContDiffOn ℝ ∞ (fun x => X.η (q x) (v x)) Ω →
      ContDiffOn ℝ ∞ J Ω →
    ∀ L : ℝ, 0 ≤ L → ∃ C : ℝ, 0 < C ∧
    ∀ p : ℝ, 0 < p → p ≤ 1 → ∀ nextStep : Prop,
      let controlled := fun (f : Model 4 → Matrix2) =>
        (∀ x ∈ K, ‖f x‖ ≤ L) ∧
        (∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ L * dist x y ^ p) ∧
        (nextStep →
          (∀ x ∈ K, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ L) ∧
          ∀ x ∈ K, ∀ y ∈ K, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * dist x y ^ p)
      ∀ (h : Fin X.arity → Model 4 → Matrix2), (∀ j, controlled (h j)) →
      ∀ (g : Model 4 → SU2) (H : ℕ → P S → Fin X.arity → SU2)
        (T : ℕ → ASDClosedGraph.TwoForm S.bundle),
        (∀ n, T n = localBodyAtom S X.ζ X.η (fun a => (U a).symm (X.Φ (H n a)))) →
        (∀ x ∈ Ω, X.ζ (q x) ≠ 0 → ∀ i,
          Tendsto (fun n => ((g x * H n (q x) i * (g x)⁻¹ : SU2) : Matrix2))
            atTop (𝓝 (h i x))) →
        let Y := fun x => X.ζ (q x) • J x (X.η (q x) (v x) •
          ASDAdjoint.modelMatrix (X.Φambient (fun i => h i x)))
        (∀ x ∈ Ω, Tendsto (fun n => J x ((g x : Matrix2) *
          ASDAdjoint.modelMatrix (U (q x) (T n (q x) (v x))) * ((g x)⁻¹ : SU2)))
          atTop (𝓝 (Y x))) ∧
        (∀ x ∈ K, ‖Y x‖ ≤ C) ∧
        (∀ x ∈ K, ∀ y ∈ K, ‖Y x - Y y‖ ≤ C * dist x y ^ p) ∧
        (nextStep →
          (∀ x ∈ K, HasFDerivAt Y (fderiv ℝ Y x) x ∧ ‖fderiv ℝ Y x‖ ≤ C) ∧
          ∀ x ∈ K, ∀ y ∈ K, ‖fderiv ℝ Y x - fderiv ℝ Y y‖ ≤ C * dist x y ^ p) := by
  intro Knot₀ disk₀ ν₀ omega₀ S X G _ _
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro U Ω K ho hk hc hs q v J hz ha hJ L hL
  obtain ⟨R, hR⟩ := adjoint_matrix_reading
  let A : (Fin X.arity → Matrix2) → Matrix2 :=
    fun z => ASDAdjoint.modelMatrix (X.Φambient z)
  have hA : ContDiff ℝ ∞ A := by
    have heq : A = R ∘ X.Φambient := by
      funext z
      exact (hR (X.Φambient z)).symm
    rw [heq]
    exact R.contDiff.comp X.smoothΦ
  let a : Model 4 → ℝ := fun x => X.η (q x) (v x)
  let ζ : Model 4 → ℝ := fun x => X.ζ (q x)
  let Q : Model 4 × (Fin X.arity → Matrix2) → G :=
    fun z => J z.1 (a z.1 • A z.2)
  have hQ : ContDiffOn ℝ ∞ Q (Ω ×ˢ Set.univ) :=
    smooth_parameter_read A a J hA ha hJ
  obtain ⟨C, hC, hread⟩ :=
    finite_component_estimates_control_the_smooth_tuple_read_after_cutoff_even_where_the_parameter_is_not_based
      X.arity Ω K ho hk hc hs ζ Q hz hQ L hL
  refine ⟨C, hC, ?_⟩
  intro p hp hp1 nextStep controlled h hh g H T hT ht Y
  let z : Model 4 → Fin X.arity → Matrix2 := fun x i => h i x
  let Z : Model 4 → ℕ → Fin X.arity → Matrix2 :=
    fun x n i => ((g x * H n (q x) i * (g x)⁻¹ : SU2) : Matrix2)
  have hY : ∀ x, Y x = ζ x • Q (x, z x) := by
    intro x
    rfl
  constructor
  · intro x hx
    have hZ : ζ x ≠ 0 → ∀ i,
        Tendsto (fun n => Z x n i) atTop (𝓝 (z x i)) :=
      ht x hx
    have hlim :
        Tendsto (fun n => ζ x • J x (a x • A (Z x n))) atTop (𝓝 (Y x)) :=
      weighted_tuple_limit A hA.continuous (ζ x) (a x) (J x) (Z x) (z x) hZ
    have hident : ∀ n,
        J x ((g x : Matrix2) *
          ASDAdjoint.modelMatrix (U (q x) (T n (q x) (v x))) * ((g x)⁻¹ : SU2)) =
        ζ x • J x (a x • A (Z x n)) := by
      intro n
      rw [hT n]
      exact read_at_point S X R hR (H n) (g x) (J x) (q x) (v x)
    apply hlim.congr'
    exact Filter.Eventually.of_forall (fun n => (hident n).symm)
  · have hzero : ∀ x ∈ Ω, ζ x = 0 → Y x = 0 := by
      intro x _ hx
      rw [hY x, hx, zero_smul]
    have hnonzero : ∀ x ∈ Ω, ζ x ≠ 0 →
        Y x = ζ x • Q (x, fun i => h i x) := by
      intro x _ _
      exact hY x
    exact hread p hp hp1 nextStep h hh Y hzero hnonzero

end KnotHolonomy.ProofExecution20261113.OriginalTheActualSelfDualAtomHasTheDerivativeOfItsSmoothAmbientReadWithTheSameGaugeAndCutoff
